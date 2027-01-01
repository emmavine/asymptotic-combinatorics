module

public import PerfectCovers.Multiplicities.Skeleton
public import PerfectCovers.LocalLaw.Norms
public import PerfectCovers.Stability.Angles

@[expose] public section

/-! Comparing two approximate character columns costs at most twice the geometric mean. -/

namespace PerfectCovers.Labelling.Multiplicity

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half
open PerfectCovers.Rigidity (vertex badCells defect)
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {d M D ε : ℝ} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Coord n → G} {p : AddChar G ℂ → Point n} {χ : AddChar G ℂ}

def pairing (r t : Fin n → ℂ) : ℂ := ∑ x, conj (r x)*t x

theorem pairing_bound {X Y : ℝ} (r t : Fin n → ℂ)
    (hr : ∑ x, ‖r x‖^2 ≤ X) (ht : ∑ x, ‖t x‖^2 ≤ Y) :
    ‖pairing r t‖ ≤ Real.sqrt X * Real.sqrt Y := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact Local.cs _ _ _ hr ht

theorem pairing_error (r t x y : Fin n → ℂ)
    (ht : ∑ i, ‖t i‖^2 ≤ (n:ℝ)) (hx : ∑ i, ‖x i‖^2 ≤ (n:ℝ))
    (hr : ∑ i, ‖r i - x i‖^2 ≤ M) (hy : ∑ i, ‖t i-y i‖^2 ≤ M) :
    ‖pairing x y‖ ≤ ‖pairing r t‖ + 2*(Real.sqrt M * Real.sqrt n) := by
  have he : pairing r t - pairing x y = pairing (r-x) t + pairing x (t-y) := by
    simp only [pairing,← sum_sub_distrib,← sum_add_distrib,Pi.sub_apply,map_sub]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hh := norm_le_norm_sub_add (pairing x y) (pairing r t)
  rw [norm_sub_rev,he] at hh
  have ha := (norm_add_le _ _).trans (add_le_add
    (pairing_bound (r-x) t hr ht) (pairing_bound x (t-y) hx hy))
  linarith

theorem pairing_character (a : Coord n → G) (χ : AddChar G ℂ) (i : Fin 3)
    {c e : ℂ} (hc : ‖c‖ = 1) (he : ‖e‖ = 1) :
    ‖pairing (fun x => c*frequency a 0 (i,x))
      (fun x => e*frequency a χ (i,x))‖ = ‖coeff a χ i‖ := by
  simp only [pairing,frequency,AddChar.zero_apply,mul_one,← mul_sum,
    norm_mul,Complex.norm_conj,hc,he,one_mul,coeff]

theorem sqrt_bound (hn : 100*M ≤ n) (hm : 0 < M) :
    Real.sqrt M * Real.sqrt n ≤ (n:ℝ)/10 := by
  rw [← Real.sqrt_mul hm.le]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) n)]

theorem initial : Initial := by
  intro n G _ _ a p M ε hn h χ hχ i
  obtain ⟨c,hc,hr⟩ := h.near 0 i
  obtain ⟨e,he,ht⟩ := h.near χ i
  let r := fun j => scaled (p 0) (i,j)
  let t := fun j => scaled (p χ) (i,j)
  let x := fun j => c * frequency a 0 (i,j)
  let y := fun j => e * frequency a χ (i,j)
  have hx : ∑ j, ‖x j‖^2 ≤ (n:ℝ) := by simp [x,frequency,norm_mul,hc]
  have hh := pairing_error r t x y ((h.unit χ).scaled_square i).le hx hr ht
  have hu : Apart (ε*n/n) (p 0) (p χ) := by
    rw [mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact h.apart _ _ hχ.symm
  have hp : ‖pairing r t‖ ≤ 12*(ε*n) := Stability.overlap_scaled hn hu i
  rw [← pairing_character a χ i hc he]
  exact hh.trans (by linarith only [hp,sqrt_bound h.size h.positive,
    mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) n])

end

end PerfectCovers.Labelling.Multiplicity
