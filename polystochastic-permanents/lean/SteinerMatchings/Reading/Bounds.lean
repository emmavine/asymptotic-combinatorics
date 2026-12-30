module

public import SteinerMatchings.Reading.Singles

@[expose] public section

/-! Uniform bounds for all subsets of deleted coordinates. -/

namespace SteinerMatchings.Reading

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Sectors
open scoped Real

variable {n M : ℕ} {β : ℝ} {D T : Finset (Fin n)} {v : Vec (Fin n)} {ι : Type}

theorem multiplier_bound (ha : ∀ i, Directions.amplitude v i ≤ 2) (ht : T ⊆ D) :
    ‖multiplier D v T‖ ≤ (4 : ℝ)^(D.card - T.card) := by
  rw [multiplier, norm_prod, ← card_sdiff_of_subset ht, ← prod_const]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro x _
  exact (ha x).trans (by norm_num)

theorem term_bound (h : SmallScale n M β) (hv : energy v = 1)
    (ha : ∀ i, Directions.amplitude v i ≤ 2) (s : Finset ι) (f : ι → Fin n)
    (hs : s.card + D.card ≤ 3 * M) (ht : T ⊆ D) :
    ‖multiplier D v T * reading (augmented v s f T)‖ ≤
      (32^(s.card + D.card) * 4^D.card) * weight β D v s f := by
  have hc := card_le_card ht
  have hw := weight_nonneg h D v s f
  rw [norm_mul]
  calc
    _ ≤ 4^(D.card - T.card) * (32^(s.card + T.card) * (4^T.card * weight β D v s f)) :=
      mul_le_mul (multiplier_bound ha ht) (augmented_bound h hv ha s f hs ht)
        (norm_nonneg _) (by positivity)
    _ = (32^(s.card + T.card) * 4^D.card) * weight β D v s f := by
      rw [mul_left_comm, ← mul_assoc (4 ^ (D.card - T.card) : ℝ), ← pow_add,
        Nat.sub_add_cancel hc, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hw
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem total_factor (a b : ℕ) :
    (2 : ℝ)^b * (32^(a+b) * 4^b) ≤ 256^(a+b) := by
  calc
    _ = (2 * 4 : ℝ)^b * 32^(a+b) := by rw [mul_pow]; ring
    _ ≤ (2 * 4 : ℝ)^(a+b) * 32^(a+b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

theorem full_bound : FullBound := by
  intro n M β h D v hv ha ι s f hs
  rw [full_expansion h.order D v s f (by have := h.cube; omega)]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := D.powerset) (fun T hT => term_bound h hv ha s f hs (mem_powerset.mp hT))).trans
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (total_factor _ _) (weight_nonneg h D v s f)

end

end SteinerMatchings.Reading
