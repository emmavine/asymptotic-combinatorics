module

/- Adapted from ProperPlex/Covariance/Angles.lean of the library ProperPlex. -/

public import Splitting.Port.Covariance.Cell
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

theorem variance_lower {p t : Fin m → ℝ}
    (ht : t b = 0) (hp : ∑ i, p i = 1) (ha : 0 ≤ α) (hl : ∀ i, α ≤ p i) :
    α^2 * (∑ i : Free b, t i.val ^ 2) ≤ cov p t t := by
  let f := fun i j => p i * p j * (t i - t j) * (t i - t j)
  have hn (i j) : 0 ≤ f i j := by
    dsimp only [f]
    rw [mul_assoc (p i * p j), ← pow_two]
    exact mul_nonneg (mul_nonneg (ha.trans (hl _)) (ha.trans (hl _))) (sq_nonneg _)
  have h₁ (i) : α^2 * t i ^ 2 ≤ f i b := by
    dsimp only [f]
    rw [ht, sub_zero, mul_assoc (p i * p b), ← pow_two,pow_two α]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hl _) (hl _) ha (ha.trans (hl _))) (sq_nonneg _)
  have h₂ (i) : α^2 * t i ^ 2 ≤ f b i := by
    have he : f b i = f i b := by dsimp [f]; ring
    exact (h₁ i).trans_eq he.symm
  have hh : ∑ i, ∑ j, f i j = 2 * cov p t t := cov_pairs hp t t
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  rw [← hh,Fintype.sum_eq_add_sum_subtype_ne _ b,two_mul,Finset.mul_sum]
  apply add_le_add
  · rw [Fintype.sum_eq_add_sum_subtype_ne (fun j => f b j) b]
    exact (sum_le_sum fun i _ => h₂ i.val).trans (le_add_of_nonneg_left (hn b b))
  · exact sum_le_sum fun i _ => (h₁ i.val).trans
      (single_le_sum (fun j _ => hn i.val j) (mem_univ b))

/-- Each cell angle has one entry for every colour, in radians. -/
def radians (A : E → Finset V) (x : Angles b V) (e : E) (i : Fin m) :=
  2 * Real.pi * cell A x e i

def form (A : E → Finset V) (p : E → Fin m → ℝ)
    (e : E) (i : Fin m) (x : Angles b V) : ℝ :=
  centered (p e) (radians A x e) i

@[simp] theorem radians_b (A : E → Finset V) (x : Angles b V) (e : E) :
    radians A x e b = 0 := by simp [radians]

@[simp] theorem radians_free (A : E → Finset V) (x : Angles b V) (e : E) (i : Free b) :
    radians A x e i.val = 2 * Real.pi * cellSum A (x i) e := by simp [radians]

theorem radians_sub (A : E → Finset V) (x : Angles b V) (e : E) (i j : Fin m) :
    radians A x e i - radians A x e j =
      2 * Real.pi * (cell A x e i - cell A x e j) := by simp [radians,mul_sub]

theorem cell_lower (ha : 0 < α) (hl : Law A n r ρ α k b D G p)
    (x : Angles b V) {e : E} (he : e ∈ D) :
    α^2/16 * (∑ i, cellSum A (x i) e ^ 2) ≤ cov (p e) (radians A x e) (radians A x e) := by
  apply le_trans _ (variance_lower (radians_b A x e) (hl.total e)
    (div_nonneg ha.le (by norm_num)) (hl.lower e he))
  rw [show α^2/16 = (α/4)^2 by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum
  intro i _
  rw [radians_free,mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [Real.pi_gt_three]))

end

end ProperPlex.Covariance
