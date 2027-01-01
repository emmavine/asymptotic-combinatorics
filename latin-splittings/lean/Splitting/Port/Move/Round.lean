module

/- Adapted from ProperPlex/Move/Round.lean of the library ProperPlex. -/

public import Splitting.Port.Move.Fine

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Selection Probabilities Fourier Covariance Window Stein
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Γ : Gauges A ok}
  {U : Directions b A q w D p} {M : ℕ} [NeZero M] {L : ℝ} {a z : Domain b V M}
  {e : E} {i j : Fin m}

variable {K : ℝ}

variable {f : E} {N R P : ℝ} {h : Fine (n : ℝ) r M}

structure Rounded (n : ℕ) (x : Angles b V) (z : Domain b V M) : Prop where
  bound : ∀ i v, |angles z i v| ≤ 2*step n
  close : ∀ i v, |(angles z - step n • x) i v| ≤ 1/(M : ℝ)

theorem rounded_exists (h : Fine (n : ℝ) r M) (hx : sizeOne x ≤ (r : ℝ)/n) :
    ∃ z : Domain b V M, Rounded n x z := by
  have he (i v) : |x i v| ≤ 1 := by
    refine (site_abs x i v).trans ?_
    have ht := single_le_sum (f := site x) (fun v _ => site_pos x v) (mem_univ v)
    rw [size_site] at ht
    exact ht.trans (hx.trans ((div_le_one h.n_pos).mpr h.r_le))
  have hy (i v) : |(step n • x) i v| ≤ step n := by
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos h.step_pos]
    exact mul_le_of_le_one_right h.step_pos.le (he i v)
  obtain ⟨z,hz⟩ := approx_angles M (step n • x)
  have hc (i v) : turnDist (angles z i v - (step n • x) i v) ≤ 1 / (M : ℝ) :=
    (hz i v).trans (one_div_le_one_div_of_le h.pos (by linarith only [h.pos]))
  have hb (i v) : |angles z i v| ≤ 2*step n := by
    rw [← angles_dist]
    calc
      _ = turnDist (angles z i v - (step n • x) i v + (step n • x) i v) := by
        rw [sub_add_cancel]
      _ ≤ _ := (turnDist_add_le _ _).trans ((add_le_add ((hc i v).trans h.substep)
        ((turnDist_le_abs _).trans (hy i v))).trans_eq (by ring))
  refine ⟨z,hb,fun i v => ?_⟩
  have ht := hc i v
  rw [turnDist_eq_abs ((abs_sub _ _).trans ((add_le_add (hb i v) (hy i v)).trans
    (by linarith only [h.small])))] at ht
  exact ht

theorem Rounded.mem (hz : Rounded n x z) (h : Fine (n : ℝ) r M) (Γ : Gauges A ok) :
    z ∈ box Γ b M (width n r / 2) :=
  mem_box_of_abs Γ fun i v => (hz.bound i v).trans h.half_width

theorem Rounded.sum_mem (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (ha : a ∈ box Γ b M (width n r)) :
    z + a ∈ box Γ b M (2*width n r) :=
  shift_subset_large_box h.width_pos.le (hz.mem h Γ) (mem_image_of_mem _ ha)

end

end ProperPlex.Central
