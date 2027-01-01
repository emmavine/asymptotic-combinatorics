module

/- Adapted from ProperPlex/Diagonal/Error.lean of the library ProperPlex. -/

public import Splitting.Port.Diagonal.Star

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Z : ℝ} {e f : E} {i j : Fin m} {v : V}

theorem local_change (hl : Law A n r ρ α k b D G p) (he : e ∈ G)
    (v : V) (x : Angles b V) (i : Fin m) (f : E) :
    |p f i * part p f i x v - p f i * part p e i x v| ≤
      (if f ∈ G then 200 * (m : ℝ) / (r : ℝ)^3 else 1) * (8 * site x v) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (hl.nonneg _ _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hl.le_one f i)).trans
  split
  next hf => exact part_diff p i x v (by positivity) (typical_diff hl he hf)
  next =>
    exact part_diff p i x v zero_le_one fun j => by
      rw [abs_le]
      constructor <;> linarith only [hl.le_one f j,hl.le_one e j,hl.nonneg e j,hl.nonneg f j]

theorem local_error (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hl : Law A n r ρ α k b (active A X) G p)
    (he : e ∈ G) (hv : v ∈ A e) (x : Angles b V) (i : Fin m)
    (hx : sizeOne x ≤ Z / n) :
    |(∑ f ∈ star A v, p f i * part p f i x v) - k i * part p e i x v| ≤
      (1600 * m + 16) * Z / (r : ℝ)^3 := by
  have hn := hs.n_pos
  have hnv : v ∉ X := disjoint_left.mp (hc.avoid _ he) hv
  have hs' : ∑ f ∈ star A v, p f i = (k i : ℝ) := hl.stars i v
  have hst : site x v ≤ Z / n := by
    apply le_trans _ hx
    rw [← size_site]
    exact single_le_sum (fun u _ => site_pos x u) (mem_univ v)
  rw [← hs',sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun f _ => local_change hl he v x i f).trans
  rw [← sum_mul]
  have hv' := site_pos x v
  apply (mul_le_mul (scale_star (m := m) hs hg hc v hnv)
    (mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 8)) (by positivity)
    (by positivity)).trans_eq
  have hr := hs.r_pos
  field_simp
  ring

def errorC (m : ℕ) (α : ℝ) := (1600*(m:ℝ)+32) * totalC m α

variable (U : Directions b A q w (active A X) p)

theorem Directions.letter_estimate (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G) (hV : Fintype.card V ≤ 3*n)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p)
    (he : e ∈ G) (i : Fin m) (hv : v ∈ A e) :
    |(1-p e i) - k i * part p e i (U.u e i) v| ≤ errorC m α/(r : ℝ)^3 := by
  have ht := U.total hg hs hc hV ha hu hl e i
  have h₁ := local_error hs hg hc hl he hv (U.u e i) i ht
  have h₂ := off_error hg.linear hl v i (U.u e i)
  rw [U.star_eval hl _ _ hv] at h₂
  have hr := hs.r_pos
  have hx : sizeOne (U.u e i) ≤ totalC m α / (r : ℝ)^3 :=
    ht.trans (div_le_div_of_nonneg_left (totalC_nonneg m ha) (by positivity)
      (by exact_mod_cast hs.pow_le (by decide : 3 ≤ 1000)))
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add (h₂.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) h₁).trans_eq
  rw [errorC]
  ring

end

end ProperPlex.Covariance
