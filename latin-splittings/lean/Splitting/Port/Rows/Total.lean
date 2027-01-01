module

/- Adapted from ProperPlex/Rows/Total.lean of the library ProperPlex. -/

public import Splitting.Port.Rows.Split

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

def tailC (m : ℕ) (α : ℝ) : ℝ := 3 * m * crossC m / strength α

def totalC (m : ℕ) (α : ℝ) : ℝ := (1 + tailC m α) * (3 * m * pointC α)

theorem tailC_nonneg (m : ℕ) (ha : 0 < α) : 0 ≤ tailC m α := by
  have := strength_pos ha
  have := crossC_pos m
  unfold tailC
  positivity

theorem totalC_nonneg (m : ℕ) (ha : 0 < α) : 0 ≤ totalC m α := by
  have := tailC_nonneg m ha
  have := pointC_pos ha
  unfold totalC
  positivity

theorem exterior_size (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G) (hV : Fintype.card V ≤ 3*n)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p)
    (hx : Apart x y) (he : full A q w (active A X) p (x+y) y = 0) :
    sizeOne y ≤ tailC m α * sizeOne x := by
  rw [full_add] at he
  have hh : strength α * n * sizeSq y ≤ crossC m * (sizeOne x * sizeOne y) := by
    apply (coercive hg hs hc ha hu hl y).trans
    apply le_trans _ (full_cross hg hl hx)
    linarith only [he,neg_le_abs (full A q w (active A X) p x y)]
  have hp := size_pos y
  have hα := strength_pos ha
  rcases hp.eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg (tailC_nonneg m ha) (size_pos x)
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [tailC,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hα]
  have h₁ := mul_le_mul_of_nonneg_right (cauchy hV y) hα.le
  have h₂ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3*(m:ℝ))
  linarith only [h₁,h₂]

namespace Directions

variable (U : Directions b A q w (active A X) p)

theorem total (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G) (hV : Fintype.card V ≤ 3*n)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p)
    (e : E) (i : Fin m) :
    sizeOne (U.u e i) ≤ totalC m α / n := by
  let z := U.u e i
  have he : full A q w (active A X) p (inside (A e) z + outside (A e) z)
      (outside (A e) z) = 0 := by
    rw [split,show z = U.u e i by rfl,U.extended,outside_form]
  have hh := exterior_size hg hs hc hV ha hu hl (split_apart (A e) z) he
  have hn := hs.n_pos
  have h₁ := inside_size hg.three (div_nonneg (pointC_pos ha).le (Nat.cast_nonneg _))
    (U.point hg hs hc ha hu hl e i) e
  rw [split_size (A e)]
  apply (add_le_add_right hh _).trans
  rw [← one_add_mul]
  exact (mul_le_mul_of_nonneg_left h₁ (by
    linarith only [tailC_nonneg m ha] : 0 ≤ 1 + tailC m α)).trans_eq (by unfold totalC; ring)

theorem row (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G) (hV : Fintype.card V ≤ 3*n)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p)
    (e : E) (i : Fin m) :
    ∑ f, ∑ j, |U.sigma e i f j| ≤ 16 * m * totalC m α := by
  have hn := hs.n_pos
  have hl' : ∑ f, load A (U.u e i) f ≤ totalC m α := by
    rw [load_sum hg.reg]
    have hρ : (ρ : ℝ) ≤ n := by exact_mod_cast hg.degree_hi
    exact (mul_le_mul hρ (U.total hg hs hc hV ha hu hl e i) (size_pos _) (Nat.cast_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  apply (sum_le_sum fun f (_ : f ∈ univ) =>
    sum_le_sum fun j (_ : j ∈ univ) => form_load hl (U.u e i) f j).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl' (by norm_num : (0 : ℝ) ≤ 16))
    (Nat.cast_nonneg (α := ℝ) m)).trans_eq (by ring)

end Directions

end

end ProperPlex.Covariance
