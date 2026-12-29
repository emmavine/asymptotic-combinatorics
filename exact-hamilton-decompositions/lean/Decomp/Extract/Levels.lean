module

public import Decomp.Extract.Peel
public import Decomp.Finish.Window

@[expose] public section

/-!
# The extraction hypothesis at the decisive transitions

`extractionTheorem : ExtractionTheorem` proves `LevelData.Extraction`, which is the hypothesis of `Decomp.finish`, from the hypothesis that the
free arcs of the initial family form a sector for each suffix. `finish_of_sectors` is the termination with this hypothesis.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Extract

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector Decomp.Thin

noncomputable section

variable {V C : Type} {K T : ℕ} {L : LevelData V K T} {g : C → ℕ} {σ : C → Equiv.Perm V}

/-- A free arc keeps the digits after `j` and changes the digit `j`. -/
lemma freeArc_word (hσ : Family L g σ) {j : Fin T} {x y : V} (h : L.FreeArc g σ j x y) : L.word y j ≠ L.word x j ∧ suf L j x = suf L j y := by
  obtain ⟨hx, c, hc, rfl⟩ := h
  have h1 := (hσ.allowed c x).free j hx hc
  exact ⟨h1.1, funext fun i => (h1.2 i i.2).symm⟩

/-- **Extraction at the decisive transitions.** -/
theorem extractionTheorem : ExtractionTheorem := by
  intro a B D F ha hB hD hF
  obtain ⟨δ, δ0, h0⟩ := peeling a B D F 1 ha hB hD hF zero_le_one
  refine ⟨δ, δ0, fun T nn => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn
  refine ⟨max n₁ (3 ^ T), fun n hn V C _ _ _ K L g σ hσ j hs hlow hpos ψ hψ => ?_⟩
  classical
  let e := Finite.equivFin {c // g c = (j : ℕ)}
  have hι : (Fintype.card ({i : Fin T // j < i} → ZMod 3) : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    refine le_trans ?_ (Nat.cast_le.2 ((le_max_right _ _).trans hn))
    rw [Fintype.card_fun, ZMod.card]
    refine Nat.cast_le.2 (Nat.pow_le_pow_right (by norm_num) ?_)
    simpa using Fintype.card_subtype_le fun i : Fin T => j < i
  have hcard : Nat.card {c // (j : ℕ) ≤ g c} = Nat.card {c // (j : ℕ) < g c} + Nat.card {c // g c = (j : ℕ)} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← card_union_of_disjoint (disjoint_filter.2 fun c _ h h' => by omega)]
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  have t1 : ∀ c (y : L.In j), suf L j (ψ c y : V) = turn {i : Fin T // j < i} (suf L j y) := by
    intro c y
    have h2 := (hψ c y).1
    refine Eq.trans ?_ (turn_suffix (L.word y) j)
    exact funext fun i' => h2 i' i'.2
  have t2 : ∀ c (x : L.Out j) (y : L.In j), L.FreeArc g σ j x y → ψ c y ≠ x := by
    intro c x y h hxy
    have h2 := (hψ c y).2
    rw [hxy] at h2
    exact (freeArc_word hσ h).1 h2.symm
  obtain ⟨M, m1, m2, m3, -⟩ := h1 n ((le_max_left _ _).trans hn) (L.Out j) (L.In j) ({i : Fin T // j < i} → ZMod 3) (fun x => suf L j x)
    (fun y => suf L j y) (fun x y => L.FreeArc g σ j x y) _ _ _ (fun i => ψ (e.symm i)) (fun _ => turn {i : Fin T // j < i}) hι
    (fun x y h => (freeArc_word hσ h).2) hs hcard hlow hpos (fun _ => isCircuit_turn _) (fun i y => t1 _ y) fun i x y h => t2 _ x y h
  refine ⟨fun c => M (e c), fun c x => m1 _ x, fun x c c' h => e.injective (m2 x h), fun c => ?_⟩
  have := m3 (e c)
  rwa [e.symm_apply_apply] at this

/-- **Termination from sectors** (Proposition 10.2 of the article): the free arcs at each decisive transition form a sector for each suffix, the degrees decrease
by a factor at most `n ^ δ`, and there is a window for each colour of the last group. Then the arcs decompose into Hamilton circuits. -/
theorem finish_of_sectors : ∀ a B D F : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℕ) (nn : ℕ → ℕ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] (K : ℕ) (L : LevelData V K T) (g : C → ℕ) (σ₀ : C → Equiv.Perm V),
      Family L g σ₀ →
      (∀ (j : Fin T) s, IsSector a B D F nn n (blk (fun x : L.Out j => suf L j x) (fun y : L.In j => suf L j y)
        (scaled (fun x y => L.FreeArc g σ₀ j x y) (Nat.card {c // (j : ℕ) ≤ g c})) s)) →
      (∀ j : Fin T, (Nat.card {c // (j : ℕ) ≤ g c} : ℝ) * (n : ℝ) ^ (-δ) ≤ Nat.card {c // (j : ℕ) < g c}) →
      (∃ c, T ≤ g c) → ∀ {l : Fin T}, (∀ i, i ≤ l) → ∀ w : ∀ c, T ≤ g c → Window L g σ₀ l c,
      (∀ c hc c' hc', c ≠ c' → (w c hc).b ≤ (w c' hc').a ∨ (w c' hc').b ≤ (w c hc).a) →
      ∃ σ : C → Equiv.Perm V, (∀ c, Decomp.IsCircuit (σ c)) ∧ (∀ x, Function.Injective fun c => σ c x) ∧
        ∀ x y, (∃ c, σ c x = y) ↔ ∃ c, σ₀ c x = y := by
  intro a B D F ha hB hD hF
  obtain ⟨δ, δ0, h0⟩ := extractionTheorem a B D F ha hB hD hF
  refine ⟨δ, δ0, fun T nn => ?_⟩
  obtain ⟨n₀, h1⟩ := h0 T nn
  refine ⟨n₀, fun n hn V C _ _ _ K L g σ₀ hσ hs hlow hT l hl w hw => ?_⟩
  refine finish hσ (fun j => h1 n hn V C K L g σ₀ hσ j (hs j) (hlow j) ?_) hl w hw
  obtain ⟨c, hc⟩ := hT
  have : Nonempty {c // (j : ℕ) < g c} := ⟨⟨c, j.2.trans_le hc⟩⟩
  exact Nat.card_pos

end

end Decomp.Extract
