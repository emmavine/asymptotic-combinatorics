module

/- Adapted from ProperPlex/Rows/Cross.lean of the library ProperPlex. -/

public import Splitting.Port.Rows.Basic

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {U : Directions b A q w D p}

def Apart (x y : Angles b V) : Prop := ∀ v, site x v = 0 ∨ site y v = 0

theorem star_load (hl : LinearTriples A) (y : Angles b V)
    {v : V} (hv : site y v = 0) : ∑ e ∈ star A v, load A y e ≤ sizeOne y := by
  change starSum A (cellSum A (site y)) v ≤ _
  rw [sum_on_star,← size_site]
  apply sum_le_sum
  intro u _
  by_cases hu : v = u
  · subst u; simp [hv]
  rw [nsmul_eq_mul]
  exact mul_le_of_le_one_left (site_pos _ _) (by exact_mod_cast hl _ _ hu)

theorem load_cross (hl : LinearTriples A) (hx : Apart x y) :
    ∑ e, load A x e * load A y e ≤ sizeOne x * sizeOne y := by
  unfold load
  rw [Phases.incidence_product,← size_site x,Finset.sum_mul]
  apply sum_le_sum
  intro v _
  rcases hx v with h|h
  · simp [h]
  exact mul_le_mul_of_nonneg_left (star_load hl y h) (site_pos _ _)

theorem gram_cross (hl : LinearTriples A) (hp : Law A n r ρ α k b D G p) (hx : Apart x y) :
    |gram A D p x y| ≤ 256 * (sizeOne x * sizeOne y) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (load_cross hl hx)
    (by norm_num : (0 : ℝ) ≤ 256))
  rw [Finset.mul_sum]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := D) fun e => by
    have := load_pos A x e; have := load_pos A y e; positivity)
  apply sum_le_sum
  intro e _
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, p e i * (16 * load A x e) * (16 * load A y e) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_mul,abs_of_nonneg (hp.nonneg _ _)]
      have := hp.nonneg e i
      have := load_pos A x e
      gcongr <;> exact form_load hp _ _ _
    _ = _ := by
      rw [← sum_mul,← sum_mul,hp.total]
      ring

theorem colour_size (x : Angles b V) (i : Free b) : |∑ v, x i v| ≤ sizeOne x := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← size_site]
  exact sum_le_sum fun _ _ => site_abs x _ _

theorem colour_cross (hl : LinearTriples A) (hx : Apart x y) (i : Free b) :
    |∑ e, cellSum A (x i) e * cellSum A (y i) e| ≤ sizeOne x * sizeOne y := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (load_cross hl hx)
  apply sum_le_sum
  intro e _
  rw [abs_mul]
  have hu (z : Angles b V) : |cellSum A (z i) e| ≤ load A z e := by
    simpa only [cell_free] using load_abs A z i.val e
  exact mul_le_mul (hu x) (hu y) (abs_nonneg _) (load_pos _ _ _)

theorem site_vanish (x : Angles b V) {v : V} (h : site x v = 0) (i : Free b) :
    x i v = 0 := abs_eq_zero.mp (le_antisymm ((site_abs x i v).trans_eq h) (abs_nonneg _))

theorem penalty_cross (hl : LinearTriples A) (hw : w ≤ 3) (q : ℕ)
    (hx : Apart x y) (i : Free b) :
    |penalty A q w (x i) (y i)| ≤ 2 * (sizeOne x * sizeOne y) := by
  have he (v) : x i v * y i v = 0 := by
    rcases hx v with h|h
    · rw [site_vanish x h, zero_mul]
    rw [site_vanish y h,mul_zero]
  rw [penalty_eq, sum_eq_zero (fun v _ => he v),mul_zero,zero_add,two_mul]
  apply (abs_sub _ _).trans
  apply add_le_add _ (colour_cross hl hx i)
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (w : ℝ)/3)]
  have hw' : (w : ℝ)/3 ≤ 1 := by
    have : (w : ℝ) ≤ 3 := by exact_mod_cast hw
    linarith
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hw').trans (colour_size x i))
    (colour_size y i) (abs_nonneg _) (size_pos _)

end

end ProperPlex.Covariance
