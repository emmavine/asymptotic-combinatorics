module

public import NearTransversals.MatchMass
public import NearTransversals.MatchRead

@[expose] public section

/-! Exact extraction and sector decomposition of the number of Steiner matchings. -/

namespace NearTransversals.OneBlock

open Finset Function
open scoped Classical

noncomputable section

variable {n k : ℕ} {E : System n}

open Moments

theorem extraction_identity (hE : IsSteiner E) (hn : 0 < n) (hk : 3*k ≤ n) :
    pair (partialPower (incidence E) k) blockTest =
      (((k.factorial:ℝ) * ((matchingCount E k:ℝ) * (6/(n:ℝ)^2)^k) : ℝ) : ℂ) * weight n (3*k) := by
  rw [partial_match hn,pair_sum _ matchWord _ (fun v _ => matchWord_poly v) test_poly,
    ← match_mass hE k,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [match_read hk]
  split <;> simp

theorem exact_test (hE : IsSteiner E) (hk : k < n/3) :
    (normalizedCount E k:ℂ) = pair (partialPower (incidence E) k) blockTest := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hd : (n.descFactorial (3*k):ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show 3*k ≤ n by omega)).ne'
  rw [extraction_identity hE (by omega) (by omega),normalizedCount,steinerFactor,falling,weight]
  push_cast
  have he (j : ℕ) : (n:ℂ)^(j*k) = ((n:ℂ)^k)^j := by rw [← pow_mul,Nat.mul_comm]
  rw [mul_pow,div_pow,← pow_mul,he 2,he 3]
  field_simp

theorem extraction (p : Parameters) : Extraction p := by
  intro n hn E hE k hk A _
  rw [exact_test hE hk,pair_sectors]

end

end NearTransversals.OneBlock
