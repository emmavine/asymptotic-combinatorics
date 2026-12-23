module

public import RuskeySavage.Statements.Selection

@[expose] public section

/-!
# Statements of the tools

*Convention on the spectral gap.* `HasGap Y c` holds for all `c` if `Y` has at most one vertex of nonzero degree: a
region without active position satisfies every hypothesis on the gap (`hasGap_of_subsingleton`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage

/-- Convention `λ = +∞` for zero or one vertex of nonzero degree. -/
theorem hasGap_of_subsingleton {α : Type*} [Fintype α] [DecidableEq α] {R : Finset (Sym2 α)}
    {Y : Sym2 α → ℝ} (hY : IsWeight R Y) (h : ∀ u v, wdeg Y u ≠ 0 → wdeg Y v ≠ 0 → u = v)
    (c : ℝ) : HasGap Y c := by
  intro g
  have hE : 0 ≤ energy Y g := sum_nonneg fun e _ => mul_nonneg (hY.nonneg e) (by
    induction e using Sym2.ind with | h u v => exact sq_nonneg _)
  by_cases hex : ∃ u, wdeg Y u ≠ 0
  · obtain ⟨u, hu⟩ := hex
    refine ⟨g u, ?_⟩
    rw [sum_eq_zero, mul_zero]
    · exact hE
    · intro v _
      by_cases hv : wdeg Y v = 0
      · rw [hv, zero_mul]
      · rw [h v u hv hu, sub_self]; ring
  · push Not at hex
    refine ⟨0, ?_⟩
    rw [sum_eq_zero fun v _ => by rw [hex v, zero_mul], mul_zero]
    exact hE

variable {n : ℕ}

/-! ## Geometry -/

/-- Horizontal edges of the cube, free or prescribed. -/
noncomputable def cubeHor (o : Option (Fin n)) : Finset (Sym2 (V n)) := by
  classical exact univ.filter fun e => e ∈ (Q n).edgeSet ∧ ∀ s, o = some s → ¬ IsDir s e

/-- **The Poincaré inequality in a region (i).** -/
def ToolPoincare : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)),
    IsMaximalMatchingOf (Q n) M → InCase M o → ∀ (j : Bool) (g : V n → ℝ),
      ∑ v ∈ region o j, (g v - (∑ w ∈ region o j, g w) / (region o j).card) ^ 2 ≤
        151 * energy (restrictTo (indic (freeHor M o)) (region o j)) g

open Classical in
/-- **The Poincaré inequality in a region (ii)**: a set with small boundary is almost constant on each region. -/
def ToolTwoValues : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)),
    IsMaximalMatchingOf (Q n) M → InCase M o → ∀ g : V n → Bool, ∀ j₀ : ℕ,
      ((freeE M).filter fun e => ∃ u v, e = s(u, v) ∧ g u ≠ g v).card ≤ j₀ →
      ∃ g₀ : Bool → Bool, (univ.filter fun v => g v ≠ g₀ (regBit o v)).card ≤ 302 * j₀ ∧
        ∀ s, o = some s → g₀ false ≠ g₀ true → freeDir M s ≤ 302 * j₀

/-- **The lemma on the lists.** (i): `∑_i t_i(x) ≤ d`; the pairs that are not good form a matching; at most four
directions give a pair outside the detour graph. (ii): lists 1 to 3 have at least `n/4` rows, for
`n ≥ 40`. (iii): lists 4 have at least `L/100` rows. That the rows of a list are pairwise disjoint in
positions follows from the definitions and is not restated. -/
def ToolLists : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)),
    IsMaximalMatchingOf (Q n) M → InCase M o →
      (∀ x, ∑ i ∈ hdirs o, tcount M o i x ≤ (hdirs o).card) ∧
      (∀ x, ∀ i ∈ hdirs o, ∀ i' ∈ hdirs o, ¬ GoodPair M o i x → ¬ GoodPair M o i' x → i = i') ∧
      (∀ x, (hdirs o).card ≤ (list1 M o x).card + 4) ∧
      (40 ≤ n → (∀ x, n ≤ 4 * (list1 M o x).card) ∧
        (∀ i x, GoodPair M o i x → n ≤ 4 * (list2 M o i x).card) ∧
        ∀ x i i', i ≠ i' → Detour M o i x → Detour M o i' x → n ≤ 4 * (list3 M o i i' x).card) ∧
      ∀ j, ∀ i ∈ hdirs o, regSize o ≤ 100 * (list4 M o j i).card

/-- **The relay lemma** (Poincaré through relays). Places `α` above the region `j`, at most two per
position; `H` a set of edges between places, `Ω ≥ n^{-C}` on `H`. The threshold on `n` is explicit. The path
between two members of `A x` is a walk of `H` with at most `l₀` edges, whose positions stay at distance at
most `ρ₀` from `x`. -/
def ToolRelay : Prop :=
  ∀ (C : ℝ) (l₀ ρ₀ : ℕ), 0 ≤ C → 1 ≤ l₀ → 1 ≤ ρ₀ → ∀ n : ℕ, 7 ≤ n →
    (2 * l₀ + 1) * (2 * n) * (n + 1) ^ ρ₀ ≤ n ^ (ρ₀ + 2) →
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool), IsMatchingOf (Q n) M →
    ∀ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (pos : α → V n) (H : Finset (Sym2 α))
      (Ω : Sym2 α → ℝ) (A : V n → Finset α),
      (∀ p, pos p ∈ region o j) → (∀ x, (univ.filter fun p => pos p = x).card ≤ 2) →
      (∀ p q, s(p, q) ∈ H → s(pos p, pos q) ∈ cubeHor o) →
      IsWeight H Ω → (∀ e ∈ H, (n : ℝ) ^ (-C) ≤ Ω e) →
      -- (i)
      (∀ x ∈ region o j, (A x).Nonempty ∧ (∀ p ∈ A x, s(x, pos p) ∈ cubeHor o) ∧
        (∀ p, pos p = x → ∀ q ∈ A x, s(p, q) ∈ H) ∧
        ∀ p ∈ A x, ∀ q ∈ A x, ∃ w : (edgeGraph H).Walk p q, w.length ≤ l₀ ∧
          ∀ r ∈ w.support, hammingDist x (pos r) ≤ ρ₀) →
      -- (ii)
      (∀ x ∈ region o j, ∀ i, GoodPair M o i x → ∃ p ∈ A x, ∃ q ∈ A (fl i x), s(p, q) ∈ H) →
      -- (iii)
      (∀ i ∈ hdirs o, (n : ℝ) ^ (-C) * (2 : ℝ) ^ (hdirs o).card ≤
        (univ.filter fun x : V n => x ∈ region o j ∧ x i = false ∧
          ∃ p q, pos p = x ∧ pos q = fl i x ∧ s(p, q) ∈ H).card) →
      ∀ g : α → ℝ, ∑ p, (g p - (∑ q, g q) / Fintype.card α) ^ 2 ≤
        (n : ℝ) ^ (2 * C + ρ₀ + 5) * energy Ω g

/-! ## Simultaneous tests -/

open Classical in
/-- **Admissible family of tests**, of exponent `C` in dimension `n`. `loc t` says whether the test `t` is
local; `Mt t` is the scale of a global test. -/
structure TestFamily (C : ℝ) (n : ℕ) (Pr : FinProd) {τ : Type} [Fintype τ]
    (bad : τ → Pr.Outcome → Prop) : Prop where
  exists_data : ∃ (I : τ → Finset Pr.ι) (loc : τ → Prop) (Mt : τ → ℝ),
    (∀ t, Pr.DependsOn (bad t) (I t)) ∧
    (∀ t, loc t → ((I t).card : ℝ) ≤ (n : ℝ) ^ C ∧
      Pr.prob (bad t) ≤ Real.exp (-(Real.log n) ^ 2)) ∧
    (∀ i, ((univ.filter fun t => loc t ∧ i ∈ I t).card : ℝ) ≤ (n : ℝ) ^ C) ∧
    ((univ.filter fun t => ¬ loc t).card : ℝ) ≤ (n : ℝ) ^ C ∧
    ∀ t, ¬ loc t → (2 : ℝ) ^ (freeExp * (n : ℝ)) * (n : ℝ) ^ (-C) ≤ Mt t ∧
      ((I t).card : ℝ) ≤ Mt t * (n : ℝ) ^ C ∧
      Pr.prob (bad t) ≤ Real.exp (-(Mt t) * (n : ℝ) ^ (-C))

/-- **The lemma on admissible tests**: all the tests of an admissible family succeed together. -/
def ToolTests : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (Pr : FinProd) (τ : Type) (_ : Fintype τ)
    (bad : τ → Pr.Outcome → Prop), TestFamily C n Pr bad → ∃ ω, ∀ t, ¬ bad t ω

/-- **The lemma on averages.** -/
def ToolMean : Prop :=
  ∀ C p : ℝ, 0 < C → 0 < p → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (Pr : FinProd) (α : Type) (_ : Fintype α)
    (_ : DecidableEq α) (ξ : α → Pr.Outcome → ℝ) (I : α → Finset Pr.ι) (K : α → ℝ),
    (∀ v ω, |ξ v ω| ≤ (n : ℝ) ^ C) → (∀ v, Pr.DependsOn (ξ v) (I v)) →
    (∀ v, ((I v).card : ℝ) ≤ (n : ℝ) ^ C) →
    (∀ i, ((univ.filter fun v => i ∈ I v).card : ℝ) ≤ (n : ℝ) ^ C) →
    (Nat.card {v // Pr.expect (ξ v) ≠ 0} : ℝ) ≤ (n : ℝ) ^ C →
    ∑ v, |K v| ≤ (n : ℝ) ^ C → (∀ v, |K v| ≤ (n : ℝ) ^ (-(5 * C) - 2 * p - 5)) →
      Pr.prob (fun ω => (n : ℝ) ^ (-p) < |∑ v, K v * ξ v ω|) ≤ 2 * Real.exp (-(n : ℝ) ^ 2)

/-! ## Dispersion and diffusion -/

/-- Power of a transition matrix, applied to a function: `(P^j f)(u)`. -/
def iterP {α : Type*} [Fintype α] (P : α → α → ℝ) : ℕ → (α → ℝ) → α → ℝ
  | 0, f => f
  | j + 1, f => fun u => ∑ v, P u v * iterP P j f v

/-- The walk `P_{uv} = Y_{uv} / r_u` of a weight. -/
noncomputable def walkOf {α : Type*} [Fintype α] (Y : Sym2 α → ℝ) (u v : α) : ℝ :=
  Y s(u, v) / wdeg Y u

open Classical in
/-- **The dispersion lemma (i)**: after `j = ⌊2(p+1)/a⌋ + 1` steps every entry of the walk is at most `n^{-p}`,
as soon as `n ≥ (8 j c₀)^{j/2}`. -/
def ToolDispersion : Prop :=
  ∀ a p c₀ : ℝ, 0 < a → 0 < p → 1 ≤ c₀ → ∀ j : ℕ, j = ⌊2 * (p + 1) / a⌋₊ + 1 → ∀ n : ℕ, 1 ≤ n →
    (8 * j * c₀) ^ ((j : ℝ) / 2) ≤ n → ∀ (α : Type) (_ : Fintype α) (pos : α → V n) (P : α → α → ℝ), (∀ u v, 0 ≤ P u v) → (∀ u, ∑ v, P u v ≤ 1) →
    (∀ u v, P u v ≠ 0 → (Q n).Adj (pos u) (pos v)) →
    (∀ u x, ∑ v ∈ univ.filter (fun v => pos v = x), P u v ≤ c₀ * (n : ℝ) ^ (-a)) →
    ∀ j' ≥ j, ∀ u v, iterP P j' (fun w => if w = v then 1 else 0) u ≤ (n : ℝ) ^ (-p)

open Classical in
/-- Product `P_0 P_1 ⋯ P_{m-1}` of a sequence of transition matrices, applied to a function. -/
noncomputable def seqP {α : Type*} [Fintype α] (P : ℕ → α → α → ℝ) : ℕ → (α → ℝ) → α → ℝ
  | 0, f => f
  | m + 1, f => fun u => ∑ v, P 0 u v * seqP (fun s => P (s + 1)) m f v

open Classical in
/-- **The dispersion lemma (ii)**: products of different matrices. The states are placed on the cube by `pd s`
before the step `s` and by `pa s` after it, with multiplicity at most `c₀`. The integer `j` depends on
`a, p` only. -/
def ToolDispersionSeq : Prop :=
  ∀ a p : ℝ, 0 < a → 0 < p → ∃ j : ℕ, ∀ c₀ : ℝ, 1 ≤ c₀ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α : Type) (_ : Fintype α) (pd pa : ℕ → α → V n) (P : ℕ → α → α → ℝ),
      (∀ s u v, 0 ≤ P s u v ∧ P s u v ≤ c₀ * (n : ℝ) ^ (-a)) →
      (∀ s u, ∑ v, P s u v ≤ 1) → (∀ s v, ∑ u, P s u v ≤ 1) →
      (∀ s u v, P s u v ≠ 0 → (Q n).Adj (pd s u) (pa s v)) →
      (∀ s x, ((univ.filter fun u => pd s u = x).card : ℝ) ≤ c₀ ∧
        ((univ.filter fun u => pa s u = x).card : ℝ) ≤ c₀) →
      (∀ s u, ((univ.filter fun v => P s u v ≠ 0).card : ℝ) ≤ c₀ * n ∧
        ((univ.filter fun v => P s v u ≠ 0).card : ℝ) ≤ c₀ * n) →
      ∀ m ≥ j, ∀ u v, seqP P m (fun w => if w = v then 1 else 0) u ≤ (n : ℝ) ^ (-p)

/-- **The diffusion lemma**, with the explicit constant `2 (C₂ + 3)`. `σ` is the sign of
the classes of the bipartite graph. -/
def ToolDiffusion : Prop :=
  ∀ (n : ℕ) (B C₂ : ℝ) (j : ℕ), 1 ≤ n → 0 ≤ B → 1 ≤ C₂ → ∀ (α : Type) (_ : Fintype α)
    (_ : DecidableEq α) (E : Finset (Sym2 α)) (Y : Sym2 α → ℝ) (σ z : α → ℝ), IsWeight E Y →
    (∀ v, σ v = 1 ∨ σ v = -1) → (∀ u v, s(u, v) ∈ E → σ u = -σ v) → (∀ v, 0 < wdeg Y v) →
    HasGap Y ((n : ℝ) ^ (-B)) → (∀ v, ∑ u, wdeg Y u ≤ Real.exp (C₂ * n) * wdeg Y v) →
    ∑ v, σ v * z v = 0 →
    ∃ L : Sym2 α → ℝ, (∀ e, Y e = 0 → L e = 0) ∧ (∀ v, ∑ u, L s(v, u) = z v) ∧
      ∀ m₁ m₂ : ℝ, (∀ v, |σ v * z v / wdeg Y v| ≤ m₁) →
        (∀ v, |iterP (walkOf Y) j (fun w => σ w * z w / wdeg Y w) v| ≤ m₂) →
        ∀ e, |L e| ≤ 2 * (C₂ + 3) * Y e * (j * m₁ + (n : ℝ) ^ (B + 1) * m₂)

/-- **The cut criterion**, for a finite bipartite graph. -/
def ToolFlow : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (E : Finset (Sym2 α)) (left : α → Prop)
    (cap : Sym2 α → ℝ) (d : α → ℝ), (∀ u v, s(u, v) ∈ E → (left u ↔ ¬ left v)) →
    IsWeight E cap → (∀ v, 0 ≤ d v) →
    (Finset.sum univ (fun v => open Classical in if left v then d v else 0) =
      Finset.sum univ (fun v => open Classical in if left v then 0 else d v)) →
    ((∃ W, IsWeight E W ∧ (∀ e, W e ≤ cap e) ∧ ∀ v, wdeg W v = d v) ↔
      ∀ I : Finset α, ∑ v ∈ I, d v - (∑ v, d v) / 2 ≤ massIn cap I)

/-! ## The small-change lemma -/

/-- Hypotheses of the small-change lemma: weight `W`, active positions, variables, reading sets `I v`. -/
structure SmallHyp (a B C C₀ h : ℝ) (o : Option (Fin n)) (act : Finset (V n)) (W : Sym2 (V n) → ℝ)
    (Pr : FinProd) (I : V n → Finset Pr.ι) (z : V n → Pr.Outcome → ℝ) : Prop where
  /-- the laws are positive: there are only states of positive probability -/
  pos : ∀ i x, 0 < Pr.p i x
  weight : IsWeight (cubeHor o) W
  active : ∀ u v, W s(u, v) ≠ 0 → u ∈ act ∧ v ∈ act
  deg_low : ∀ v ∈ act, 1 / 3 ≤ wdeg W v
  deg_high : ∀ v ∈ act, wdeg W v ≤ 2
  trans : ∀ u v, W s(u, v) ≤ (n : ℝ) ^ (-a) * wdeg W u
  gap : ∀ j, HasGap (restrictTo W (region o j)) ((n : ℝ) ^ (-B))
  reads : ∀ v ∈ act, Pr.DependsOn (z v) (I v)
  /-- (i) -/
  small : ∀ ω, ∀ v ∈ act, |z v ω| ≤ C₀ * h
  balance : ∀ ω j, ∑ v ∈ act ∩ region o j, sgn v * z v ω = 0
  /-- (ii) -/
  read_card : ∀ v ∈ act, ((I v).card : ℝ) ≤ (n : ℝ) ^ C
  read_mult : ∀ i, ((act.filter fun v => i ∈ I v).card : ℝ) ≤ (n : ℝ) ^ C
  /-- (iii) -/
  mean : (Nat.card {v // v ∈ act ∧ Pr.expect (z v) ≠ 0} : ℝ) ≤ (n : ℝ) ^ C

/-- **The small-change lemma**, a tool of the crossing proposition. -/
def ToolSmall : Prop :=
  ∀ a B C C₀ : ℝ, 0 < a → 0 < B → 0 < C → 0 < C₀ → ∃ (n₁ : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ n ≥ n₁,
    ∀ h : ℝ, 0 < h → h ≤ 1 / (2 * K) → ∀ (o : Option (Fin n)) (act : Finset (V n))
      (W : Sym2 (V n) → ℝ) (Pr : FinProd) (I : V n → Finset Pr.ι) (z : V n → Pr.Outcome → ℝ),
      SmallHyp a B C C₀ h o act W Pr I z →
      ∃ (ω : Pr.Outcome) (W' : Sym2 (V n) → ℝ), IsWeight (cubeHor o) W' ∧
        (∀ e, W' e = 0 ↔ W e = 0) ∧ (∀ v ∈ act, wdeg W' v = wdeg W v + z v ω) ∧
        (∀ e, |W' e - W e| ≤ K * h * W e) ∧
        (∀ u v, W' s(u, v) ≤ 3 * (n : ℝ) ^ (-a) * wdeg W' u) ∧
        ∀ j, ∀ c : ℝ, 0 ≤ c → HasGap (restrictTo W (region o j)) c →
          HasGap (restrictTo W' (region o j)) (c / 3)

end Combined
