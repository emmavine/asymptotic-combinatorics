module

public import ArrayPermanents.Coefficients.Words

@[expose] public section

/-! Exact extraction of unordered partial diagonals, including the endpoint. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


theorem ordered_permanent (w : Weights d n) (k : ℕ) :
    (∑ v : Rows d n k with unordered v ∈ diagonals d n k, sample w v) =
      k.factorial * permanent w k / ((n:ℝ)^(d-1))^k := by
  have hc : ∀ S ∈ diagonals d n k, S.card = k :=
    fun S hS => (mem_powersetCard.mp (mem_filter.mp hS).1).2
  simp only [sample,prob,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← sum_div]
  rw [ordering_sum _ _ hc,permanent]

theorem extraction_identity (hd : 0 < d) (hn : 0 < n) (w : Weights d n) (hk : k ≤ n) :
    pair (power w k) test =
      (k.factorial * permanent w k / ((n:ℝ)^(d-1))^k : ℝ) *
        NearTransversals.Moments.weight n k ^ d := by
  rw [power_ordered hd hn,pair_sum _ ordered _ (fun v _ => ordered_poly hn v) test_poly,
    ← ordered_permanent,Complex.ofReal_sum,sum_mul,sum_filter]
  exact sum_congr rfl fun v _ => by rw [ordered_pair hd hk,mul_ite,mul_zero]

theorem extraction (hd : 0 < d) : Extraction d := by
  intro n hn w k hk
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : (n.descFactorial k:ℂ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [extraction_identity hd hn w hk,normalized,NearTransversals.Moments.weight]
  push_cast
  rw [div_pow,← pow_mul,← pow_mul,show k*d = (d-1)*k+k by
    rw [Nat.mul_comm k d,← Nat.succ_mul,show (d-1).succ = d by omega],pow_add]
  field_simp

end

end ArrayPermanents.Coefficients
