module

/- Adapted from ProperPlex/Low/Energy.lean of the library ProperPlex. -/

public import Splitting.Port.Central.Main
public import Splitting.Port.Gradient.Base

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

structure Low (A : E → Finset V) (D : Finset E) (r : ℕ) (a : Domain b V M) : Prop where
  energy : sumEnergy A D (angles a) ≤ (r : ℝ)^4
  short : ∀ e ∈ D, ∀ i, |center (cell A (angles a) e i)| ≤ 1/(r : ℝ)^6

theorem Low.of_action (ha : 0 < α) (hc : Common A n r X G)
    (hl : Law A n r ρ α k b (active A X) G p)
    (hh : action A (active A X) p (angles a) ≤ α^2 * (r : ℝ)^4) :
    Low A (active A X) r a := by
  have hw := le_of_mul_le_mul_left ((action_bounds ha hl (angles a)).1.trans hh)
    (sq_pos_of_pos ha)
  refine ⟨hw,fun e he i => ?_⟩
  by_cases hi : i = b
  · subst i
    simp only [cell_b,center,round_zero,Int.cast_zero,sub_zero,abs_zero]
    positivity
  · let j : Free b := ⟨i,hi⟩
    have hu : restrictedEnergy A (active A X) (angles a j) ≤ (r : ℝ)^4 :=
      (single_le_sum (f := fun t => restrictedEnergy A (active A X) (angles a t))
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)).trans hw
    rw [cell, extend_ne _ hi]
    exact hc.flat _ hu e he

theorem Low.fit (hl : Law A n r ρ α k b D G p) (h : Low A D r a) (j : Free b) :
    Fits (fun e => p e j) (k j) (angles a j) (residual A (angles a j)) (1 / (n : ℝ)^10) := by
  apply hl.phases j j.property
  exact (single_le_sum (f := fun t => restrictedEnergy A D (angles a t))
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)).trans h.energy

theorem Low.lift_le (h : Low A D r a) (he : e ∈ D) (i : Fin m) :
    |cellLift A a e i| ≤ 8 / (r : ℝ)^6 := by
  rw [cellLift,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact (mul_le_mul (by linarith only [Real.pi_lt_four] : 2*Real.pi ≤ 8)
    (h.short e he i) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem Low.noise_le (h : Low A D r a) (hl : Law A n r ρ α k b D G p)
    (he : e ∈ D) (i : Fin m) : |noise A p a e i| ≤ 16 / (r : ℝ)^6 := by
  apply (abs_sub _ _).trans
  exact (add_le_add (h.lift_le he i)
    (Covariance.mean_bound (hl.nonneg e) (hl.total e) (h.lift_le he))).trans_eq (by ring)

theorem short_scale (hs : Scale n r) : 16 / (r : ℝ)^6 ≤ 1/16 := by
  have hh : 1000 ≤ (r : ℝ)^6 := by exact_mod_cast hs.large.trans (Nat.le_self_pow (by decide : 6 ≠ 0) r)
  rw [div_le_iff₀ (by linarith : 0 < (r : ℝ)^6)]
  linarith

theorem turns_center (t : ℝ) : Turns t (center t) :=
  ⟨round t, by simp [center]⟩

theorem Low.diff (h : Low A D r a) (hs : Scale n r) (he : e ∈ D) (i j : Fin m) :
    d A (angles a) e i j = cellLift A a e i - cellLift A a e j := by
  have hu := (turns_center (cell A (angles a) e i)).sub
    (turns_center (cell A (angles a) e j))
  rw [d,hu.center_of_small,cellLift,cellLift,mul_sub]
  apply (abs_sub _ _).trans_lt
  exact (add_le_add (h.short e he i) (h.short e he j)).trans_lt (by
    rw [show 1 / (r : ℝ)^6 + 1 / (r : ℝ)^6 = 16 / (r : ℝ)^6 / 8 by ring]
    linarith only [short_scale hs])

theorem Low.action_eq (h : Low A D r a) (hs : Scale n r) (hl : Law A n r ρ α k b D G p) :
    action A D p (angles a) = ∑ e ∈ D, ∑ i, p e i * noise A p a e i ^ 2 := by
  rw [action,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),sum_mul]
  refine sum_congr rfl fun e he => ?_
  simp_rw [h.diff hs he, sq, ← mul_assoc,cov_pairs (hl.total e)]
  rw [mul_comm]
  rfl

end

end ProperPlex.Central
