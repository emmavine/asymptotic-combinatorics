module

public import SteinerMaxima.Mean.Diagonal

@[expose] public section

/-! Quantitative assumptions and the common error scale. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned FreeRows Mean

namespace Rank

variable {n : ℕ}

/-- Bounds for all local calculations, including the constant direction. -/
structure Regular (u : Phase n) (t : Table n) (τ : ℝ) : Prop where
  centered : Centered u t
  control : Control u t τ
  four : FourBound t
  piled : Piled t
  height : τ ≤ 1
  rate : ∑ x, rho t x ≤ 100 * n * Real.sqrt τ

/-- The extra identities for a nonconstant direction. -/
structure Profile (u : Phase n) (t : Table n) (τ c e : ℝ) : Prop extends Regular u t τ where
  lower : 0 ≤ c
  upper : c ≤ 6
  diag : Diagonal u t τ c
  weight : ∃ W, Match W e u t τ

variable {u : Phase n} {t : Table n} {τ T c e : ℝ} {H : Site n} {A j : ℕ}

def rest (M P T : ℝ) (n : ℕ) :=
  10^17 * (M * (1+10*T)^2 + P) / n + 10^19 * M * Real.sqrt (T/n)

def cubeCost (M T : ℝ) (A : ℕ) (b D : ℝ) (n : ℕ) :=
  10^10/n * (8*M) + 50*Real.sqrt (T/n)*M + (8*D + (3+3*(A:ℝ))/n*(8*M+2^A * |b|))

lemma tau_le (hm : Control u t τ) (hn : 0 < n) (hT : (A:ℝ) + n*τ ≤ T) : τ ≤ T/n := by
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith only [hT, Nat.cast_nonneg (α:=ℝ) A]

lemma Regular.error (h : Regular u t τ) (hn : 0 < n) (hT : (A:ℝ)+n*τ ≤ T)
    (hl : H.card ≤ A) {M : ℝ} (hm : 0 ≤ M) (P : ℝ) :
    totalError M P (∑ i, loss u H i) (∑ x, rho t x) n ≤ rest M P T n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he := h.control.loss_sum H ((add_le_add_left (Nat.cast_le.mpr hl) _).trans hT)
  have he₀ := sum_nonneg (s:=univ) (fun i _ => loss_nonneg u H i)
  have ht := tau_le h.control hn hT
  have ha := h.rate.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by positivity))
  unfold totalError rest
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right he (1:ℝ)) 2) hm) P)
    (mul_le_mul_of_nonneg_left ha hm)) (by norm_num : (0:ℝ) ≤ 10^17)) hn'.le).trans ?_
  exact le_of_eq (by field_simp; ring)

lemma Profile.cube (h : Profile u t τ c e) (hB : Budget n T)
    (hT : (A:ℝ)+n*τ ≤ T) (hl : H.card+4*(j+1) ≤ A)
    {D b : ℝ} (hd : 0 ≤ D)
    (g : ∀ I : Site n, I.card+4*j ≤ A →
      ‖prev u t j I ∅ - free u I * (b:ℂ)‖ ≤ D) :
    ‖cubic u t (prev u t j) H - (e:ℂ) * (free u H * (b:ℂ))‖ ≤
      cubeCost (amount A T) T A b D n := by
  obtain ⟨W,hw⟩ := h.weight
  have hM := amount_nonneg A hB.nonneg
  have hf := (norm_free_two h.control.unit H).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show H.card ≤ A by omega))
  have hs : H.card+3+4*j ≤ A := by omega
  have he := hw.compare h.control hB.order hf hM hd
    (prev_small h.centered h.control hB hT hs) (fun I hi => g I (by omega))
  rw [Complex.norm_real,Real.norm_eq_abs] at he
  refine he.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (tau_le h.control hB.order hT))
      (by norm_num)) hM)) (add_le_add le_rfl ?_))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : H.card ≤ A))
      (by norm_num)) _) (by positivity)) (by positivity)

end Rank

end

end SteinerMaxima
