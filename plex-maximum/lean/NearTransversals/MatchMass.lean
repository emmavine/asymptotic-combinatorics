module

public import NearTransversals.MatchOrders

@[expose] public section

/-! Summing the independent row weights over disjoint supports. -/

namespace NearTransversals.OneBlock

open Finset Function
open scoped Classical

noncomputable section

variable {n k : ℕ} {E : System n}

/-- Passing from finite families to the corresponding sets in `matchingCount`
preserves the filter and cardinality. -/
theorem matchFamilies_card (E : System n) (k : ℕ) :
    (matchFamilies E k).card = matchingCount E k := by
  let f : System n → Set (Finset (Fin n)) := fun M => ↑M
  have he : (E.powersetCard k >>= fun M => pure (f M)) = (E.powersetCard k).image f :=
    bind_pure_comp _ _
  rw [matchingCount,he,filter_image,card_image_of_injective _ (show Injective f from Finset.coe_injective)]
  apply congrArg Finset.card
  ext M
  simp only [matchFamilies,mem_filter,f]

theorem ordered_family_mass (hE : IsSteiner E) (k : ℕ) :
    (∑ A : Fin k → Finset (Fin n) with unordered A ∈ matchFamilies E k,
      ∏ t, Reveal.push (probability (incidence E)) unordered (A t)) =
      (k.factorial:ℝ) * ((matchingCount E k:ℝ) * (6/(n:ℝ)^2)^k) := by
  let μ : Finset (Fin n) → ℝ := Reveal.push (probability (incidence E)) unordered
  have hc (M) (hM : M ∈ matchFamilies E k) : M.card = k :=
    (mem_matchFamilies.mp hM).1.2
  have he (M) (hM : M ∈ matchFamilies E k) : (∏ t ∈ M, μ t) = (6/(n:ℝ)^2)^k := by
    have ht (t) (ht : t ∈ M) : μ t = 6/(n:ℝ)^2 :=
      triple_mass hE ((mem_matchFamilies.mp hM).1.1 ht)
    rw [prod_congr rfl ht,prod_const,hc M hM]
  rw [ordering_sum μ _ hc,sum_congr rfl he,sum_const,nsmul_eq_mul,matchFamilies_card]

theorem match_mass (hE : IsSteiner E) (k : ℕ) :
    (∑ v : Fin k → Box n,
      if Injective (matchLetter v) then ∏ t, probability (incidence E) (v t) else 0) =
      (k.factorial:ℝ) * ((matchingCount E k:ℝ) * (6/(n:ℝ)^2)^k) := by
  let pick (A : Fin k → Finset (Fin n)) := if unordered A ∈ matchFamilies E k then (1:ℝ) else 0
  have hh := Reveal.prod_push (Ω' := fun _ : Fin k => Box n)
    (fun _ => probability (incidence E)) (fun _ => unordered) pick
  simp only [Reveal.mass,pick,mul_ite,mul_one,mul_zero] at hh
  rw [← ordered_family_mass hE k,sum_filter,hh]
  refine sum_congr rfl fun v _ => ?_
  by_cases hp : (∏ t, probability (incidence E) (v t)) = 0
  · simp [hp]
  have hi : Injective (matchLetter v) ↔ matchFamily v ∈ matchFamilies E k :=
    ⟨family_of_distinct hp,distinct_match_letters hE⟩
  simp only [hi,matchFamily]

end

end NearTransversals.OneBlock
