module

public import Schedules.Statement
public import OneFactorizations.Tests

/-!
# Tests of the definitions on `N = 4` and `N = 6`
-/

@[expose] public section


namespace Schedules

open Sequential Finset

variable {N : ℕ}

/-- The uniform law is not empty: there are factorizations for every even `N > 0`. -/
theorem factorizations_nonempty {n : ℕ} (hn : 0 < n) : (factorizations (2 * n)).Nonempty := by
  classical
  obtain ⟨F, hF⟩ := OneFactorizations.exists_oneFactorization hn
  exact ⟨F, mem_filter.2 ⟨mem_univ _, hF⟩⟩

theorem prob_true {n : ℕ} (hn : 0 < n) : prob (2 * n) (fun _ => True) = 1 := by
  classical
  have h := card_pos.2 (factorizations_nonempty hn)
  unfold prob
  simp only [filter_true]
  rw [div_self (by exact_mod_cast h.ne')]

/-! ## `N = 4`: the three rounds form three 4-cycles and one sub-factorization of order 4 -/

theorem fourCycles_four (σ τ : Equiv.Perm (Fin 4)) : fourCycles σ τ = 1 := by
  unfold fourCycles
  rw [show (univ : Finset (Fin 4)).powersetCard 4 = {univ} from by decide, filter_singleton, if_pos (by simp),
    card_singleton]

theorem X_four (F : Fin (4 - 1) → Equiv.Perm (Fin 4)) : bichromaticFourCycles F = 3 := by
  unfold bichromaticFourCycles
  simp only [fourCycles_four, sum_const, smul_eq_mul, mul_one]
  decide

theorem subOfOrderFour_four (F : Fin (4 - 1) → Equiv.Perm (Fin 4)) : subOfOrderFour F = 1 := by
  classical
  unfold subOfOrderFour
  rw [show (univ : Finset (Fin 4)).powersetCard 4 = {univ} from by decide, filter_singleton,
    if_pos, card_singleton]
  exact ⟨univ, by simp, by simp⟩

/-! ## `N = 6`: every pair of rounds is a 6-cycle -/

/-- Two disjoint matchings have no common stable set whose complement has two elements. -/
theorem not_stable_of_compl_two {σ τ : Equiv.Perm (Fin N)} (hσ : IsMatching σ) (hτ : IsMatching τ)
    (hd : ∀ v, σ v ≠ τ v) {W : Finset (Fin N)} (hW : (univ \ W).card = 2) :
    ¬ ∀ v ∈ W, σ v ∈ W ∧ τ v ∈ W := by
  intro h
  obtain ⟨a, b, -, hab⟩ := card_eq_two.1 hW
  have ha : a ∉ W := by
    have : a ∈ univ \ W := by rw [hab]; simp
    exact (mem_sdiff.1 this).2
  have key : ∀ ρ : Equiv.Perm (Fin N), IsMatching ρ → (∀ v ∈ W, ρ v ∈ W) → ρ a = b := by
    intro ρ hρ hs
    have h1 : ρ a ∈ univ \ W := mem_sdiff.2 ⟨mem_univ _, fun hm => ha (by simpa [hρ.2 a] using hs _ hm)⟩
    rw [hab, mem_insert, mem_singleton] at h1
    exact h1.resolve_left (hρ.1 a)
  exact hd a ((key σ hσ fun v hv => (h v hv).1).trans (key τ hτ fun v hv => (h v hv).2).symm)

theorem fourCycles_six {σ τ : Equiv.Perm (Fin 6)} (hσ : IsMatching σ) (hτ : IsMatching τ)
    (hd : ∀ v, σ v ≠ τ v) : fourCycles σ τ = 0 := by
  unfold fourCycles
  rw [card_eq_zero, filter_eq_empty_iff]
  intro W hW
  refine not_stable_of_compl_two hσ hτ hd ?_
  rw [card_sdiff_of_subset (subset_univ _), (mem_powersetCard.1 hW).2]
  rfl

theorem X_six {F : Fin (6 - 1) → Equiv.Perm (Fin 6)} (hF : IsOneFactorization F) : bichromaticFourCycles F = 0 := by
  unfold bichromaticFourCycles
  refine sum_eq_zero fun p hp => fourCycles_six (hF.1 _) (hF.1 _) fun v h => ?_
  have hne : p.1 ≠ p.2 := (mem_filter.1 hp).2.ne
  obtain ⟨c, -, hu⟩ := hF.2 v (F p.1 v) ((hF.1 p.1).1 v).symm
  exact hne ((hu p.1 rfl).trans (hu p.2 h.symm).symm)

/-! ## Cycles of the union of two matchings -/

/-- `N = 4`: matchings `01|23` and `02|13`, whose union is one 4-cycle. -/
example : bicolourCycles 2 (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)
    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) = 1 := by
  have e : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3)
      = Equiv.swap 0 3 * Equiv.swap 1 2 := by
    ext v; fin_cases v <;> decide
  have d : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 4) 3) (Equiv.swap 1 2) := by
    intro v; fin_cases v <;> decide
  have c : ∀ a b : Fin 4, a ≠ b → (Equiv.swap a b).cycleType = {2} := by
    intro a b h
    rw [(Equiv.Perm.isCycle_swap h).cycleType, Equiv.Perm.card_support_swap h]
  unfold bicolourCycles
  rw [e, d.cycleType_mul, c 0 3 (by decide), c 1 2 (by decide)]
  decide

/-- `N = 6`: matchings `01|23|45` and `12|34|50`, whose union is one 6-cycle. -/
example : bicolourCycles 3 (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 2 3 * Equiv.swap 4 5)
    (Equiv.swap (1 : Fin 6) 2 * Equiv.swap 3 4 * Equiv.swap 5 0) = 1 := by
  have e : (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 2 3 * Equiv.swap 4 5)
        * (Equiv.swap (1 : Fin 6) 2 * Equiv.swap 3 4 * Equiv.swap 5 0)
      = (Equiv.swap 0 2 * Equiv.swap 0 4) * (Equiv.swap 1 5 * Equiv.swap 1 3) := by
    ext v; fin_cases v <;> decide
  have d : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 6) 2 * Equiv.swap 0 4) (Equiv.swap 1 5 * Equiv.swap 1 3) := by
    intro v; fin_cases v <;> decide
  have c : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → (Equiv.swap a b * Equiv.swap a c).cycleType = {3} :=
    fun a b c h1 h2 h3 => (Equiv.Perm.isThreeCycle_swap_mul_swap_same h1 h2 h3).cycleType
  unfold bicolourCycles
  rw [e, d.cycleType_mul, c 0 2 4 (by decide) (by decide) (by decide), c 1 5 3 (by decide) (by decide) (by decide)]
  decide

example : (disjointPairs 4).card = 6 := by decide

end Schedules
