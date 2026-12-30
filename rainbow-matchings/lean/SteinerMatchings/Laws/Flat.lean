module

public import SteinerMatchings.Laws.Forms

@[expose] public section

/-! All three flattenings contract for arbitrary balanced densities. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox

namespace Laws

variable {d n r : ℕ}

theorem weighted_sq {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (z : ι → ℂ) :
    ‖∑ i, (a i:ℂ)*z i‖^2 ≤ (∑ i, a i) * ∑ i, a i*‖z i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ha i)
    (fun i _ => mul_nonneg (ha i) (sq_nonneg _)) ?_
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha i)]
  exact le_of_eq (by ring)

theorem flatten {ι β γ : Type*} [Fintype ι] [Fintype β] [Fintype γ]
    {a : ι → β → γ → ℝ} (ha : ∀ i j k, 0 ≤ a i j k)
    {A B s : ℝ} (hA : ∀ j k, ∑ i, a i j k = A)
    (hB : ∀ i, ∑ j, ∑ k, a i j k = B) (hs : 0 < s) (hab : A*B = s^2)
    (z : ι → ℂ) :
    ∑ j, ∑ k, ‖∑ i, ((a i j k : ℂ) / (s:ℂ)) * z i‖^2 ≤ ∑ i, ‖z i‖^2 := by
  have hh (j k) : ‖∑ i, ((a i j k : ℂ) / (s:ℂ)) * z i‖^2 ≤
      A*(∑ i, a i j k * ‖z i‖^2)/s^2 := by
    simp only [div_mul_eq_mul_div,← sum_div,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hs,div_pow]
    rw [← hA j k]
    exact div_le_div_of_nonneg_right (weighted_sq _ (fun i => ha i j k) z) (sq_nonneg _)
  refine (sum_le_sum (fun j _ => sum_le_sum (fun k _ => hh j k))).trans_eq ?_
  simp only [← sum_div,← mul_sum]
  have hid : (∑ j, ∑ k, ∑ i, a i j k * ‖z i‖^2) = B*∑ i, ‖z i‖^2 := by
    conv_lhs =>
      arg 2
      ext j
      rw [sum_comm]
    rw [sum_comm]
    simp only [← sum_mul,hB,mul_sum]
  rw [hid,← mul_assoc,hab,mul_div_cancel_left₀ _ (by positivity)]

def pieces (w : Table (r+2) n) : Slices.Array (Fin n) (Fin n) (Word r n) :=
  fun i j y => coefficient w (cons i (cons j y))

theorem Balanced.flat {w : Table (r+2) n} (h : Balanced w) (hn : 0 < n) (hr : 0 < r) :
    Slices.Flat (pieces w) := by
  let a := fun i j (x : Word r n) => w (cons i (cons j x))
  let s := (√(n:ℝ))^(r+2)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = (n:ℝ)^(r+2) := by
    unfold s
    rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by positivity)]
  have hi (j y) : ∑ i, a i j y = (n:ℝ) := h.head hn _
  have hj (i y) : ∑ j, a i j y = (n:ℝ) := (h.tail i).head hn _
  have hy (i j) : ∑ y, a i j y = (n:ℝ)^r := ((h.tail i).tail j).mass hr
  have h₁ (i) : ∑ j, ∑ y, a i j y = (n:ℝ)^(r+1) := by
    simp only [hy,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ']
  have h₂ (j) : ∑ y, ∑ i, a i j y = (n:ℝ)^(r+1) := by
    simp only [hi,sum_const,card_univ,card_word,nsmul_eq_mul,Nat.cast_pow,pow_succ]
  have h₃ (y) : ∑ i, ∑ j, a i j y = (n:ℝ)^2 := by
    simp only [hj,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq]
  refine ⟨fun z => flatten (a := a) (fun _ _ _ => h.nonneg _) hi h₁ hs ?_ z,
    fun z => flatten (a := fun j y i => a i j y) (fun _ _ _ => h.nonneg _)
      (fun y i => hj i y) h₂ hs ?_ z,
    fun z => flatten (a := fun y i j => a i j y) (fun _ _ _ => h.nonneg _) hy h₃ hs ?_ z⟩
  · rw [he,pow_succ' _ (r+1)]
  · rw [he,pow_succ' _ (r+1)]
  · rw [he,pow_add]

end Laws

end

end SteinerMatchings
