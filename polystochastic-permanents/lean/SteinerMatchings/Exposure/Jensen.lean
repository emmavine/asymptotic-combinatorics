module

public import SteinerMatchings.Exposure.Conditional

@[expose] public section

/-! Taking the geometric mean over the orders of the rows. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {d n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

variable {β H : ℝ} {D : Fin n → ℝ} {S : I → Finset (Fin d)} {a : I → ℝ}

def weight (β : ℝ) (D : Fin n → ℝ) (S : I → Finset (Fin d)) (v : I → Word d n) :=
  ∏ x ∈ Words.singles (Words.hist (slots S) (readSlot v)), (β + D x)

theorem weight_pos (h : Charge β (H^6) D) (S : I → Finset (Fin d)) (v : I → Word d n) :
    0 ≤ weight β D S v := prod_nonneg fun _ _ => h.weight _

theorem lower (hd : 4 ≤ d) (hp : 0 < β) (hs : ∀ i, (S i).Nonempty)
    (b : ∀ i, Allow β H (a i) (S i).card) (v : I → Word d n) :
    (β⁻¹)^(∑ i, width (S i).card) * (∏ i, a i) ≤
    𝔼 σ : Ranking I, exp (∑ i, logGain β (a i) S v i σ) := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  have he := sum_le_sum (s := univ) fun i _ => log_lower S v i hd (hs i) (b i)
  rw [sum_add_distrib,← sum_mul,← Nat.cast_sum,← expect_sum_comm] at he
  have hh := (exp_le_exp.mpr he).trans (exp_expect_le _)
  rw [exp_add,exp_nat_mul,exp_log (inv_pos.mpr hp),exp_sum] at hh
  have hu (i : I) := exp_log (b i).apos
  simpa only [hu] using hh

def factors (β H : ℝ) (D : Fin n → ℝ) (a : I → ℝ) (S : I → Finset (Fin d))
    (v : I → Word d n) (σ : Ranking I) (i : I) :=
  conditional β H (a i) D (seen (supports S v) σ i) (S i) (v i)

theorem deterministic (h : Charge β (H^6) D) (b : ∀ i, Allow β H (a i) (S i).card)
    (v : I → Word d n) (σ : Ranking I) :
    exp (∑ i, logGain β (a i) S v i σ) * weight β D S v ≤
    (4^d)^Fintype.card I * ∏ i, factors β H D a S v σ i := by
  rw [weight,unique_product,exp_sum,← prod_mul_distrib,
    ← card_univ (α := I),← prod_const,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (exp_pos _).le (h.weight_nonneg _))
    (fun i _ => row_bound S v i σ h (b i))

theorem jensen (hd : 4 ≤ d) (h : Charge β (H^6) D) (hs : ∀ i, (S i).Nonempty)
    (b : ∀ i, Allow β H (a i) (S i).card) (v : I → Word d n) :
    ((β⁻¹)^(∑ i, width (S i).card) * (∏ i, a i)) * weight β D S v ≤
    (4^d)^Fintype.card I * 𝔼 σ : Ranking I, ∏ i, factors β H D a S v σ i := by
  refine (mul_le_mul_of_nonneg_right (lower hd h.pos hs b v) (weight_pos h S v)).trans ?_
  rw [expect_mul,mul_expect]
  exact expect_le_expect fun σ _ => deterministic h b v σ

end Exposure

end

end SteinerMatchings
