module

public import ProperPlex.Arithmetic.Defect
public import Mathlib.Tactic.ByContra

@[expose] public section

namespace ProperPlex
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n : ℕ}
  {δ : E → ℝ} {θ b : V → ℝ} {K : ℕ} {P : ℝ}

/-- The exact integral remainder after removing the common value. -/
structure Remainder (A : E → Finset V) (ρ q w n K : ℕ) (δ : E → ℝ)
    (P : ℝ) (j : E → ℤ) (J : ℤ) : Prop where
  value : ∀ e, P - psi A q δ e = j e
  order : ρ * P - w * ∑ e, δ e = J
  same : ∀ v, starSum A j v = J
  small : ∑ e, (j e).natAbs ≤ n * (8*K)

theorem weight_total_defect (hw : WeightLaw A q w) (ht : triples A) (hr : regular A ρ)
    (hq : q ≤ n) (hρ : ρ ≤ n) (h : ∑ e, |δ e - cellSum A b e| ≤ (K : ℝ)) :
    ∑ f, |psi A q δ f - w * ∑ v, b v| ≤ 4 * (n : ℝ) * K :=
  Supported.defect (D := univ) (G := univ)
    (fun _ _ e he => (he (mem_univ e)).elim) hw ht hr hq hρ h

theorem close_of_frequent (hw : WeightLaw A q w) (ht : triples A) (hr : regular A ρ)
    (hq : q ≤ n) (hρ : ρ ≤ n) (h : ∑ e, |δ e - cellSum A b e| ≤ (K : ℝ))
    {G : Finset E} (hG : 16*n*K < G.card) (hg : ∀ f ∈ G, psi A q δ f = P) :
    |P - w * ∑ v, b v| < 1 / 4 := by
  have hc : (G.card : ℝ) * |P - w * ∑ v, b v| ≤ 4 * (n : ℝ) * K := by
    calc
      _ = ∑ f ∈ G, |psi A q δ f - w * ∑ v, b v| := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun f hf => by rw [hg f hf]
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        abs_nonneg _).trans (weight_total_defect hw ht hr hq hρ h)
  have hc' : 16*(n:ℝ)*K < G.card := by exact_mod_cast hG
  by_contra! hlow
  have he := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) G.card)
  linarith

theorem remainder_abs (t P x : ℝ) (j : ℤ) (h : P - x = (j : ℝ)) (hc : |P - t| < 1/4) :
    (j.natAbs : ℝ) ≤ 2 * |x - t| := by
  have he : (j.natAbs : ℝ) = |(j : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [he]
  by_cases hj : j = 0
  · simp [hj,abs_nonneg]
  have hl : (1:ℝ) ≤ |(j : ℝ)| := by
    rw [← he]
    exact_mod_cast (show 1 ≤ j.natAbs by omega)
  rw [← h] at hl ⊢
  have hu := abs_sub_le P t x
  rw [abs_sub_comm t x] at hu
  linarith

theorem exists_remainder (hw : WeightLaw A q w) (ht : triples A) (hr : regular A ρ)
    (hq : q ≤ n) (hρ : ρ ≤ n) (h : ∑ e, |δ e - cellSum A b e| ≤ (K : ℝ))
    (hl : Lifts A θ δ) (hp : Turns P (w * ∑ v, θ v))
    (hc : |P - w * ∑ v, b v| < 1/4) (v₀ : V) :
    ∃ j J, Remainder A ρ q w n K δ P j J := by
  have hu (e : E) := (hp.trans (hl.psi_turns hw e).symm).integral
  choose j hj using hu
  have he (v : V) : ρ * P - w * ∑ e, δ e = ((starSum A j v : ℤ) : ℝ) := by
    rw [← hw.psi_star δ v,starSum,starSum,Int.cast_sum]
    simp_rw [← hj, sum_sub_distrib, sum_const, hr v,nsmul_eq_mul]
  refine ⟨j,starSum A j v₀,hj,he v₀,?_,?_⟩
  · intro v
    exact Int.cast_injective (α := ℝ) ((he v).symm.trans (he v₀))
  · have hs : ∑ e, ((j e).natAbs : ℝ) ≤ (n : ℝ) * (8*K) := by
      calc
        _ ≤ ∑ e, 2 * |psi A q δ e - w * ∑ v, b v| :=
          sum_le_sum fun e _ => remainder_abs _ _ _ _ (hj e) hc
        _ ≤ _ := by
          rw [← mul_sum]
          linarith [weight_total_defect hw ht hr hq hρ h]
    exact_mod_cast hs

end ProperPlex
