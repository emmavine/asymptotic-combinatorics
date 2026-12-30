module

public import NearTransversals.OrderedWords

@[expose] public section

/-! Exact extraction of the unordered weighted permanent for every size. -/

namespace NearTransversals

open Finset Moments
open scoped Classical

noncomputable section

variable {n k : ℕ}

def entryValue (w : Array3 n) (x : Entry n) : ℂ := w x.1 x.2.1 x.2.2

theorem form_entries (hn : 0 < n) (w : Array3 n) (z : Point n) :
    form w z = ∑ x, (entryValue w x / (n:ℂ)^2) * boxProd (scaled z) (putEquiv n 0 x) := by
  rw [form_scaled hn,cubic,← Equiv.sum_comp (putEquiv n 0)]
  simp only [probability,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  rfl

theorem partial_ordered (hn : 0 < n) (w : Array3 n) (k : ℕ) :
    partialForm w k = fun z =>
      ∑ v : Fin k → Entry n, ((∏ t, entryValue w (v t)) / ((n:ℂ)^2)^k) * orderedForm v z := by
  funext z
  rw [partialForm,form_entries hn,Fintype.sum_pow,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [ordered_eq hn,prod_mul_distrib,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin,mul_assoc]

theorem ordered_permanent (w : Array3 n) (k : ℕ) :
    (∑ v : Fin k → Entry n with unordered v ∈ diagonals n k,
      ∏ t, entryValue w (v t)) = k.factorial * (permanent w k:ℂ) := by
  have hc : ∀ S ∈ diagonals n k, S.card = k :=
    fun S hS => (mem_powersetCard.mp (mem_filter.mp hS).1).2
  rw [ordering_sum _ _ hc,permanent,Complex.ofReal_sum]
  simp only [Complex.ofReal_prod,entryValue]

theorem extraction_identity (w : Array3 n) (hk : k < n) :
    pairing (partialForm w k) test =
      (k.factorial * (permanent w k:ℂ) / ((n:ℂ)^2)^k) * weight n k ^ 3 := by
  have hn := Nat.zero_lt_of_lt hk
  rw [partial_ordered hn, pairing_sum _ orderedForm _ (fun v _ => ordered_poly hn v) test_poly,
    ← ordered_permanent, sum_div, sum_mul,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [ordered_pairing hk.le,mul_ite,mul_zero]

theorem exact_test (w : Array3 n) (hk : k < n) :
    (normalized w k:ℂ) = pairing (partialForm w k) test := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hk).ne'
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hd : (n.descFactorial k:ℂ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hk.le).ne'
  rw [extraction_identity w hk,normalized,latinFactor,falling,weight]
  push_cast
  rw [← pow_mul, Nat.mul_comm 2 k,pow_mul]
  field_simp

theorem test_evaluation (sizes : ℕ → ℕ → Prop) (p : Parameters) : TestEvaluation sizes p :=
  fun _ _ w _ _ hk _ => exact_test w hk

theorem extraction (sizes : ℕ → ℕ → Prop) (p : Parameters) : Extraction sizes p :=
  extraction_of_evaluation (test_evaluation sizes p)

end

end NearTransversals
