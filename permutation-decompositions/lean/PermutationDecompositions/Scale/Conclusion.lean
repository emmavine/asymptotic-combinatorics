module

public import PermutationDecompositions.Scale.Control

@[expose] public section

/-! Uniform thresholds before the graphs and their parameters. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Decomp Filter

namespace Scale

/-- Uniform reduction to a growth estimate and the structural hypotheses. -/
theorem apply_reduction (reduce : Reduction) {P : ℕ} (hP : 2 ≤ P)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ {V A ι : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι] [DecidableEq ι]
      {G : SimpleGraph V} (M : Moves G A ι) {L : ℝ},
      Growth P r (Fintype.card V) (Fintype.card A) L →
      (3402 ≤ (Fintype.card A : ℝ)^η → M.Room 1701) →
      M.Thin (P * (Fintype.card A : ℝ)^(1-η)) → Control G L →
      Estimate G (Fintype.card A) ε := by
  let a := η/32
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := by unfold a; linarith
  have he : η = 32*a := by unfold a; ring
  obtain ⟨k,hk⟩ := grow ha 3402
  choose nn hn using fun E => log_cost P E ha
  have hB : 1 ≤ ((2*(5*P+5):ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*(5*P+5) by omega)
  have hR : 2 ≤ ((2*P:ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2*P by omega)
  obtain ⟨N,hN⟩ := reduce a _ _ ha ha' hB hR nn ε hε
  refine ⟨16+P^2+4*k+4*N,?_⟩
  intro r hr V A ι _ _ _ _ _ _ _ _ G M L h hm ht hc
  have hr0 : 16 ≤ r := by omega
  have hp : P^2 ≤ r := by omega
  have hs : N ≤ Fintype.card V := by have := size h; omega
  have hl : r ≤ 4 * scale V := lower_scale hr0 h Fintype.card_pos
  obtain ⟨hu,hv⟩ : r ≤ (scale V)^2 ∧ scale V ≤ (Fintype.card A)^8 :=
    scales hr0 hp h Fintype.card_pos
  have hw : 1 ≤ scale V := by omega
  obtain ⟨hd,hb⟩ := ratio ha hη' he hw hv (hk (scale V) (by omega))
  apply hN M hs _ (hm hd) (by positivity) ht hc
  refine ⟨hw,degree h hu,hb,gap hr0 h hu,?_⟩
  intro E hE
  exact local_estimate ha he hw hv (hn E (scale V) hE)

end Scale

end

end PermutationDecompositions
