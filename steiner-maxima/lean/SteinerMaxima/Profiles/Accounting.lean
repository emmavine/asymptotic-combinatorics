module

public import SteinerMaxima.Profiles.Contribution

@[expose] public section

/-! Counting nearly optimal terms and controlling the unseeded directions. -/

namespace SteinerMaxima.Profiles

open Finset
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n : ℕ} {ξ γ : ℝ}

variable {ι : Type*} {S U : Finset ι} {f : ι → ℝ} {a : ℝ}

theorem sum_bounds (h : ∀ i ∈ S, f i ≤ a) : ∑ i ∈ S, f i ≤ S.card * a := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem lower_sum (h : ∀ i ∈ S, a ≤ f i) : S.card * a ≤ ∑ i ∈ S, f i := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem seeded (hn : 100 ≤ n) (hsub : U ⊆ S) (hm : n ≤ U.card + 1)
    (hc : (S.card:ℝ) ≤ (1+ξ)*n) (hf : ∀ i ∈ U, 1-100/(n:ℝ) ≤ f i)
    (hb : ∀ i ∈ S, |f i| ≤ 729) :
    (n:ℝ) - 830 - 729*ξ*n ≤ ∑ i ∈ S, f i := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hU : (n:ℝ) ≤ U.card + 1 := by exact_mod_cast hm
  have hR : ((S \ U).card:ℝ) + U.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  have hR' : ((S \ U).card:ℝ) ≤ ξ*n+1 := by linarith
  have hs : -729*((S \ U).card:ℝ) ≤ ∑ i ∈ S \ U, f i := by
    rw [mul_comm]
    exact lower_sum fun i hi => (abs_le.mp (hb i (mem_sdiff.mp hi).1)).1
  have hl : (n:ℝ)-101 ≤ ∑ i ∈ U, f i := by
    apply le_trans _ (lower_sum hf)
    have hx : 0 ≤ 1-100/(n:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
    apply le_trans _ (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)-1 ≤ U.card) hx)
    field_simp
    linarith
  rw [← sum_sdiff hsub]
  linarith

theorem small_tail (hξ : 0 < ξ) (hu : ξ ≤ 1) (hg : 0 < γ)
    (hc : (S.card:ℝ) ≤ (1+ξ)*n) (hf : ∀ i ∈ S, f i ≤ 1+ξ)
    (hl : (1-4*ξ)*n ≤ ∑ i ∈ S, f i) :
    (1-5*ξ)*(n:ℝ) - 7*ξ*n/γ ≤ ((S.filter fun i => 1-γ ≤ f i).card:ℝ) := by
  let U := S.filter fun i => 1-γ ≤ f i
  have hsub : U ⊆ S := filter_subset _ _
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hs := sum_sdiff (f := f) hsub
  have he : ((S \ U).card:ℝ) + U.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  have hbad : ∑ i ∈ S \ U, f i ≤ ((S \ U).card:ℝ) * (1-γ) := by
    apply sum_bounds
    intro i hi
    have hh := mem_sdiff.mp hi
    exact le_of_not_ge (fun hz => hh.2 (mem_filter.mpr ⟨hh.1,hz⟩))
  have hgood := sum_bounds (S := U) (fun i hi => hf i (hsub hi))
  have hcard : (1-5*ξ)*(n:ℝ) ≤ S.card := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1+ξ)
    apply le_trans _ (hl.trans (sum_bounds hf))
    linarith [mul_nonneg (sq_nonneg ξ) hn]
  have hrest : ((S \ U).card:ℝ) ≤ 7*ξ*n/γ := by
    rw [le_div_iff₀ hg]
    have ha := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ 1+ξ)
    have hh := congrArg (fun t => (1+ξ)*t) he
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : ξ^2 ≤ ξ) hn,
      mul_nonneg (Nat.cast_nonneg (S \ U).card) hξ.le]
  change _ ≤ (U.card:ℝ)
  linarith

end

end SteinerMaxima.Profiles
