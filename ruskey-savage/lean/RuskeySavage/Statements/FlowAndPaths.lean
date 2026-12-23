module

public import RuskeySavage.Statements.Selection

@[expose] public section

/-!
# Statements: from the selection to the paths

* `StepFlow`: the flow theorem.
* `StepOpen`: the opening lemma.
* `StepMarks`: the marking proposition.
* `StepPlaces`: the block law lemma and the proposition on paths and their ends.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-! ## The flow after the selection -/

/-- Conclusion of the flow theorem in a state `(G, T)`. -/
structure FlowOK (B₁ : ℝ) (M G : Finset (Sym2 (V n))) (T : Finset (V n))
    (W : Sym2 (V n) → ℝ) : Prop where
  weight : IsWeight (freeE M) W
  deg_eq : ∀ v, wdeg W v = dOf M G v
  floor : ∀ e ∈ freeE M, (n : ℝ) ^ (-B₁) ≤ W e
  quot : QuotLe W (2 * qP n)
  chord : ∀ u v, s(u, v) ∈ chords M G T →
    W s(u, v) ≤ deltaP n / 1000 * (wdeg W u * wdeg W v)

/-- **The flow theorem.** `B₁ = B₀ + 20`, and `v_n → 0` depends on `B₀, c, C` only. The law is any law that
satisfies (T1), (T2), (T3) and (T6); (T4) and (T5) are not assumed. -/
def StepFlow : Prop :=
  ∀ B₀ c C : ℝ, 0 < B₀ → 0 < c → 0 < C → ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧ ∃ n₀ : ℕ,
    ∀ n ≥ n₀, ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (k : V n → ℝ)
      (x Y : Sym2 (V n) → ℝ) (BB : Finset (Sym2 (V n))), DrawData B₀ M o k x Y BB →
      ∀ μ : FinDist (DrawState n), LawCore c C M k x Y BB μ →
        μ.prob (fun ω => ¬ ∃ W, FlowOK (B₀ + 20) M ω.1 ω.2 W) ≤ v n

/-! ## Opening the last doubles -/

/-- Hypotheses of the opening lemma on a selection `G`, its weight `W` and its late doubles `T`: floor `n^{-B}`,
quotient `n^{-a}`, at most `n^C` late doubles per ball of radius `H`, at most `m n^{-p}` on the vertical free
edges. -/
structure OpenHyp (a B C : ℝ) (H p : ℕ) (M : Finset (Sym2 (V n))) (o : Option (Fin n))
    (G : Finset (Sym2 (V n))) (W : Sym2 (V n) → ℝ) (T : Finset (V n)) : Prop where
  maximal : IsMaximalMatchingOf (Q n) M
  inCase : InCase M o
  sel_free : G ⊆ freeE M
  sel_deg : ∀ v, deg G v ≤ bdem M v
  weight : IsWeight (freeE M) W
  deg_eq : ∀ v, wdeg W v = dOf M G v
  floor : ∀ e ∈ freeE M, (n : ℝ) ^ (-B) ≤ W e
  quot : QuotLe W ((n : ℝ) ^ (-a))
  late : ∀ t ∈ T, deg (M ∪ G) t = 2 ∧ 0 < deg G t
  cycles : CyclesHit (M ∪ G) T
  late_ball : ∀ v, ((T ∩ ball v H).card : ℝ) ≤ (n : ℝ) ^ C
  late_vert : ∀ s, o = some s → ((T.filter fun t => 0 < deg (freeVert M o) t).card : ℝ) ≤
    freeDir M s * (n : ℝ) ^ (-(p : ℝ))
  chord : ∀ u v, s(u, v) ∈ chords M G T →
    W s(u, v) ≤ deltaP n / 1000 * (wdeg W u * wdeg W v)

/-- A forest `F` of free edges and its reserve `Y`: degrees `b - (1 - ε) deg_F`, floor `n^{-B}`, quotient
`n^{-a}`, terminal chords at most `ε κ₀ d_u d_v`. This is the conclusion of the opening lemma (`κ₀ = 1/1000`) and that
of the marking proposition (`κ₀ = 1/500`). -/
structure ForestState (a B ε κ₀ : ℝ) (M F : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ) : Prop where
  F_free : F ⊆ freeE M
  forest : IsLinearForest (M ∪ F)
  weight : IsWeight (freeE M) Y
  deg_eq : ∀ v, wdeg Y v = bdem M v - (1 - ε) * deg F v
  floor : ∀ e ∈ freeE M, (n : ℝ) ^ (-B) ≤ Y e
  quot : QuotLe Y ((n : ℝ) ^ (-a))
  chord : ∀ u v, s(u, v) ∈ chords M F ∅ → Y s(u, v) ≤ ε * κ₀ * (wdeg Y u * wdeg Y v)

/-- **The opening lemma.** The radius `H` depends on `a, B, C` only. The precision is `p = ⌈2 B + 3⌉`.
Exponents: `(a, B)` becomes `(a/2, B+1)`. -/
def StepOpen : Prop :=
  ∀ a B C : ℝ, 0 < a → a ≤ 1 → 0 < B → ∃ H : ℕ, 1 ≤ H ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (G : Finset (Sym2 (V n)))
      (W : Sym2 (V n) → ℝ) (T : Finset (V n)), OpenHyp a B C H ⌈2 * B + 3⌉₊ M o G W T →
      ∃ (F : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ), F ⊆ G ∧ (∀ t ∈ T, deg F t < deg G t) ∧
        ForestState (a / 2) (B + 1) (10 * deltaP n) (1 / 1000) M F Y

/-! ## Cutting and marking -/

/-- `ε'` defined by `1 - ε' = (1 - ε)/(1 - π)`, `π = ε / log n`, `ε = 10 δ`. -/
noncomputable def epsCut (n : ℕ) : ℝ :=
  1 - (1 - 10 * deltaP n) / (1 - 10 * deltaP n / Real.log n)

/-- `L₀ = ⌈ε⁻¹ (log n)³⌉`. -/
noncomputable def lenCut (n : ℕ) : ℕ := ⌈(10 * deltaP n)⁻¹ * Real.log n ^ 3⌉₊

open Classical in
/-- **Marks** (the marking proposition (i) and (ii)): `U` is the set of marked positions, `K` a family of couples of
prescribed verticals (irrelevant if there is only one region). We replaced `n θ³`, `θ` and `θ²` by their
values `n^{7/10}`, `n^{-1/10}`, `n^{-1/5}`. -/
structure Marks (c : ℝ) (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (U : Finset (V n))
    (K : Finset (V n × Fin n)) : Prop where
  l1 : ∀ x, c * (n : ℝ) ^ (7 / 10 : ℝ) ≤ ((list1 M o x).filter fun i => fl i x ∈ U).card
  l2 : ∀ i x, GoodPair M o i x → c * (n : ℝ) ^ (7 / 10 : ℝ) ≤
    ((list2 M o i x).filter fun j => fl j x ∈ U ∧ fl i (fl j x) ∈ U).card
  l3 : ∀ x i i', i ≠ i' → Detour M o i x → Detour M o i' x → c * (n : ℝ) ^ (7 / 10 : ℝ) ≤
    ((list3 M o i i' x).filter fun j => fl j (fl i x) ∈ U ∧ fl j x ∈ U ∧ fl j (fl i' x) ∈ U).card
  l4 : ∀ j, ∀ i ∈ hdirs o, c * regSize o * (n : ℝ) ^ (-(1 / 5) : ℝ) ≤
    ((list4 M o j i).filter fun x => x ∈ U ∧ fl i x ∈ U).card
  one : o = none → c * 2 ^ n * (n : ℝ) ^ (-(1 / 10) : ℝ) ≤ (M.filter fun e => ∀ v ∈ e, v ∈ U).card
  two_free : ∀ s, o = some s → c * freeDir M s * (n : ℝ) ^ (-(1 / 5) : ℝ) ≤
    ((freeVert M o).filter fun e => ∀ v ∈ e, v ∈ U).card
  two_couple : ∀ s, o = some s → ∀ κ ∈ K, κ.2 ≠ s ∧ κ.1 s = false ∧ couplePos s κ ⊆ U ∧
    s(κ.1, fl s κ.1) ∈ M ∧ s(fl κ.2 κ.1, fl s (fl κ.2 κ.1)) ∈ M
  two_disjoint : ∀ s, o = some s → ∀ κ ∈ K, ∀ κ' ∈ K, κ ≠ κ' →
    Disjoint (couplePos s κ) (couplePos s κ')
  two_card : ∀ s, o = some s → c * 2 ^ n * (n : ℝ) ^ (-(1 / 5) : ℝ) ≤ K.card

open Classical in
/-- **The marking proposition.** `c` is absolute; `(a, B)` becomes `(a/2, B+1)`. -/
def StepMarks : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a B : ℝ, 0 < a → a ≤ 1 → 0 < B → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (F : Finset (Sym2 (V n)))
      (Y : Sym2 (V n) → ℝ), IsMaximalMatchingOf (Q n) M → InCase M o →
      ForestState a B (10 * deltaP n) (1 / 1000) M F Y →
      ∃ (F' : Finset (Sym2 (V n))) (Y' : Sym2 (V n) → ℝ) (K : Finset (V n × Fin n)), F' ⊆ F ∧
        ForestState (a / 2) (B + 1) (epsCut n) (1 / 500) M F' Y' ∧
        (∀ u, (F'.filter fun g => InComp (M ∪ F') u g).card < lenCut n) ∧
        Marks c M o (marked M F') K

/-! ## From paths to places -/

/-- **Conclusion of the proposition on paths and their ends.** The blocks are the components of `M ∪ F`. `P` is the
forest of paths, `Z`
the weight between blocks. -/
structure PlacesState (a B : ℝ) (M F P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ) : Prop where
  sub : M ⊆ P
  le : P ⊆ M ∪ freeE M
  forest : IsLinearForest P
  /-- the paths stay inside the blocks -/
  block : ∀ u v, Reach P u v → Reach (M ∪ F) u v
  weight : IsWeight (freeE M) Z
  /-- `Z` charges only the edges between distinct blocks -/
  between : ∀ u v, Reach (M ∪ F) u v → Z s(u, v) = 0
  deg_eq : ∀ v, wdeg Z v = 2 - deg P v
  quot : QuotLe Z ((n : ℝ) ^ (-a))
  /-- floor on every free edge between distinct blocks and active positions -/
  floor : ∀ u v, s(u, v) ∈ freeE M → ¬ Reach (M ∪ F) u v → deg P u ≤ 1 → deg P v ≤ 1 →
    (n : ℝ) ^ (-B) ≤ Z s(u, v)
  /-- the marked pairs and holes are intact components of `P` -/
  intact : ∀ v ∈ marked M F, ∀ e ∈ P, v ∈ e → e ∈ M

open Classical in
/-- **The block law lemma and the proposition on paths and their ends.** The hypotheses contain the bound `L₀` on the
blocks and
the marks. `(a, B)` becomes `(a/2, B+1)`. -/
def StepPlaces : Prop :=
  ∀ c a B : ℝ, 0 < c → 0 < a → a ≤ 1 → 0 < B → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (F : Finset (Sym2 (V n)))
      (Y : Sym2 (V n) → ℝ) (K : Finset (V n × Fin n)), IsMaximalMatchingOf (Q n) M → InCase M o →
      ForestState a B (epsCut n) (1 / 500) M F Y →
      (∀ u, (F.filter fun g => InComp (M ∪ F) u g).card < lenCut n) →
      Marks c M o (marked M F) K →
      ∃ (P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ), PlacesState (a / 2) (B + 1) M F P Z

end Combined
