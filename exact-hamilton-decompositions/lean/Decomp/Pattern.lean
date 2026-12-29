module

public import Decomp.Host
public import Decomp.Final.Main
public import Decomp.Count.Main

@[expose] public section

/-!
# The criterion with an explicit pattern

The hypotheses of `HostCriterion` mention the commutator `Commutator.commutator`, which is constructed together with proofs of its properties. Here the
graph is described directly by its paths, with tables of numbers, and the criterion is stated with this description (`CriterionTheorem`). This is the
statement of `Challenge.lean`; `criterion` proves it, from `hostCriterion` and `hostCounting`.
-/

namespace Decomp.Pattern

open Finset Realization

/-! ## The pattern -/

/-- The `8340` places. `(i, false, m)` and `(i, true, m)`, with `m < 10`: the left and the right vertices of the copy `i` of the middle levels graph `M₂`,
`i < 27`. `(i, c, w, r)`: the `r`-th inner vertex, `r < 10`, of the path of the colour `c` on the wire `w`, between the copies `i` and `i + 1`. -/
abbrev Place : Type := (Fin 27 × Bool × Fin 10) ⊕ (Fin 26 × Fin 3 × Fin 10 × Fin 10)

/-- Three disjoint perfect matchings of `M₂`: the colour `c` joins the left vertex `m` and the right vertex `matching c m`. The left vertices are the ten
pairs of `{0, …, 4}` in lexicographic order; the right vertex `m` is the complement of the `m`-th pair. -/
def matching : Fin 3 → Fin 10 → Fin 10 :=
  ![![7, 5, 6, 4, 9, 8, 1, 3, 2, 0], ![8, 9, 4, 5, 2, 3, 7, 6, 0, 1], ![9, 6, 8, 7, 3, 1, 2, 0, 5, 4]]

/-- The left vertices on the ten wires of the colour `1`, in the copies `3 s` and `3 s + 1`. -/
def wiresA : Fin 9 → Fin 10 → Fin 10 :=
  ![![4, 5, 9, 8, 0, 1, 2, 3, 6, 7], ![4, 9, 5, 8, 0, 1, 2, 3, 6, 7], ![4, 9, 8, 5, 0, 1, 2, 3, 6, 7],
    ![4, 9, 8, 0, 5, 1, 2, 3, 6, 7], ![4, 9, 8, 0, 1, 5, 2, 3, 6, 7], ![4, 9, 8, 0, 1, 2, 5, 3, 6, 7],
    ![4, 9, 8, 0, 1, 2, 3, 5, 6, 7], ![4, 9, 8, 0, 1, 2, 3, 6, 5, 7], ![4, 9, 8, 0, 1, 2, 3, 6, 7, 5]]

/-- The left vertices on the ten wires of the colour `1`, in the copy `3 s + 2`. -/
def wiresB : Fin 9 → Fin 10 → Fin 10 :=
  ![![4, 9, 5, 8, 0, 1, 2, 3, 6, 7], ![4, 5, 9, 8, 0, 1, 2, 3, 6, 7], ![4, 5, 8, 9, 0, 1, 2, 3, 6, 7],
    ![4, 5, 8, 0, 9, 1, 2, 3, 6, 7], ![4, 5, 8, 0, 1, 9, 2, 3, 6, 7], ![4, 5, 8, 0, 1, 2, 9, 3, 6, 7],
    ![4, 5, 8, 0, 1, 2, 3, 9, 6, 7], ![4, 5, 8, 0, 1, 2, 3, 6, 9, 7], ![4, 5, 8, 0, 1, 2, 3, 6, 7, 9]]

/-- The left vertex on the wire `w` of the colour `c` in the copy `i`. -/
def left (c : Fin 3) (i : Fin 27) (w : Fin 10) : Fin 10 :=
  if c = 0 then ![6, 8, 9, 0, 1, 2, 3, 4, 5, 7] w
  else if c = 2 then ![4, 6, 5, 0, 1, 2, 3, 7, 8, 9] w
  else if (i : ℕ) % 3 = 2 then wiresB (Fin.ofNat 9 (i / 3)) w
  else wiresA (Fin.ofNat 9 (i / 3)) w

/-- The path of the colour `c` on the wire `w` is `place c 0 w, place c 1 w, …, place c 313 w`. -/
def place (c : Fin 3) (t : ℕ) (w : Fin 10) : Place :=
  if t % 12 = 0 then .inl (Fin.ofNat 27 (t / 12), false, left c (Fin.ofNat 27 (t / 12)) w)
  else if t % 12 = 1 then .inl (Fin.ofNat 27 (t / 12), true, matching c (left c (Fin.ofNat 27 (t / 12)) w))
  else .inr (Fin.ofNat 26 (t / 12), c, w, Fin.ofNat 10 (t % 12 - 2))

/-- The arcs of the pattern: the steps of the thirty paths. -/
def Arc (p q : Place) : Prop := ∃ t < 313, ∃ c w, place c t w = p ∧ place c (t + 1) w = q

/-- The stage of a place: its position on the paths. -/
def stage : Place → ℕ
  | .inl (i, false, _) => 12 * i
  | .inl (i, true, _) => 12 * i + 1
  | .inr (i, _, _, r) => 12 * i + 2 + r

/-! ## The criterion -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Hypotheses on the law of the copies of the pattern.** `ν` is a law on the injective maps from the places to the vertices of `G` which send arcs to
edges, the even stages to `I` and the odd stages to `J`.
* An arc of the pattern falls on a given arc of `G` with probability at most `A / (|I| d)`.
* Given the image of a place, each image of another place has probability at most `w ^ (-a)`.
* The image of each place is uniform on `I` or `J`, up to a defect carried by a flow of relative size `w ^ (-ρ)`. -/
structure CopyLaw (a A ρ : ℝ) (w : ℕ) (G : SimpleGraph V) (d : ℕ) (I J : Finset V) (ν : (Place → V) → ℝ) : Prop where
  nonneg : ∀ φ, 0 ≤ ν φ
  sum_one : ∑ φ, ν φ = 1
  injective : ∀ φ, ν φ ≠ 0 → Function.Injective φ
  edge : ∀ φ, ν φ ≠ 0 → ∀ p q, Arc p q → G.Adj (φ p) (φ q)
  even : ∀ φ, ν φ ≠ 0 → ∀ p, Even (stage p) → φ p ∈ I
  odd : ∀ φ, ν φ ≠ 0 → ∀ p, Odd (stage p) → φ p ∈ J
  arcs : ∀ p q, Arc p q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ A / (I.card * d)
  partner : ∀ p q, p ≠ q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ (w : ℝ) ^ (-a) * prob ν fun φ => φ p = x
  uniform_even : ∀ p, Even (stage p) →
    TransportRows (walkMatrix G d) I J ((w : ℝ) ^ (-ρ)) fun x => I.card * prob ν (fun φ => φ p = x) - 1
  uniform_odd : ∀ p, Odd (stage p) →
    TransportRows (fun y x => walkMatrix G d x y) J I ((w : ℝ) ^ (-ρ)) fun y => J.card * prob ν (fun φ => φ p = y) - 1

/-- The scale `w = ⌈log (2N)⌉`, `N` the number of vertices. -/
noncomputable def logScale (V : Type) [Fintype V] : ℕ := ⌈Real.log ((2 * Fintype.card V : ℕ) : ℝ)⌉₊

/-- **The criterion**, when the degree is at most a fixed power `w ^ A` of the scale `w`: existence, and the logarithm of the number of the
decompositions. The thresholds depend on the exponents, on the function `nn` and on `ε`, not on the graph. -/
def CriterionTheorem : Prop :=
  ∀ a B A ρ : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ A → 0 < ρ → ∀ nn : ℕ → ℕ,
    (∃ N₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), N₀ ≤ Fintype.card V →
      IsHost a B A nn (logScale V) G d I J → (∃ ν, CopyLaw a A ρ (logScale V) G d I J ν) → HasExactDecomposition G d) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), N₀ ≤ Fintype.card V →
      IsHost a B A nn (logScale V) G d I J → (∃ ν, CopyLaw a A ρ (logScale V) G d I J ν) → Count.CountEstimate G d ε

/-! ## Proof: the pattern is the commutator -/

lemma logScale_eq (V : Type) [Fintype V] : logScale V = scale V := by simp [logScale, scale]

lemma left_eq : ∀ c i w, left c i w = Commutator.num c i w := by decide +kernel

lemma matching_eq : ∀ c m, matching c m = Commutator.F c m := by decide +kernel

lemma place_eq (c : Fin 3) (t : ℕ) (w : Fin 10) : place c t w = Commutator.commutator.place c t w := by
  change place c t w = Commutator.placeOf c t w
  simp only [place, Commutator.placeOf, left_eq, matching_eq]

lemma arc_iff (p q : Place) : Arc p q ↔ Commutator.commutator.Arc p q := by
  simp only [Arc, Commutator.Gadget.Arc, place_eq]

lemma stage_eq (p : Place) : stage p = Commutator.commutator.stage p := by
  change stage p = Commutator.stageOf p
  rcases p with ⟨i, _ | _, m⟩ | ⟨i, c, w, r⟩ <;> rfl

lemma CopyLaw.patternLaw {a A ρ : ℝ} {w : ℕ} {G : SimpleGraph V} {d : ℕ} {I J : Finset V} {ν : (Place → V) → ℝ}
    (h : CopyLaw a A ρ w G d I J ν) : PatternLaw a A ρ w G d I J ν where
  nonneg := h.nonneg
  sum_one := h.sum_one
  injective := h.injective
  edge φ hφ p q e := h.edge φ hφ p q ((arc_iff p q).2 e)
  even φ hφ p e := h.even φ hφ p (by rwa [stage_eq])
  odd φ hφ p e := h.odd φ hφ p (by rwa [stage_eq])
  arcs p q e := h.arcs p q ((arc_iff p q).2 e)
  partner := h.partner
  uniform_even p e := h.uniform_even p (by rwa [stage_eq])
  uniform_odd p e := h.uniform_odd p (by rwa [stage_eq])

/-- **The criterion**, in the form of `Challenge.lean`. -/
theorem criterion : CriterionTheorem := by
  intro a B A ρ ha ha1 hB hA hρ nn
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨N₀, h⟩ := hostCriterion a B A ρ ha ha1 hB hA hρ nn
    exact ⟨N₀, fun V _ _ G d I J hN hG ⟨ν, hν⟩ => by
      rw [logScale_eq] at hG hν
      exact h V G d I J hN hG ⟨ν, hν.patternLaw⟩⟩
  · obtain ⟨N₀, h⟩ := Count.hostCounting a B A ρ ha ha1 hB hA hρ nn ε hε
    exact ⟨N₀, fun V _ _ G d I J hN hG ⟨ν, hν⟩ => by
      rw [logScale_eq] at hG hν
      exact h V G d I J hN hG ⟨ν, hν.patternLaw⟩⟩

/-- For large `k` the pattern is a subgraph of the odd graph `O_k`; so the hypotheses are not void for this family. -/
theorem in_oddGraph {k : ℕ} (hk : 850 < k) :
    ∃ f : Place → Subsets (2 * k + 1) k, Function.Injective f ∧ ∀ p q, Arc p q → (oddGraph k).Adj (f p) (f q) := by
  obtain ⟨f, h1, h2⟩ := Commutator.commutator_oddGraph hk
  exact ⟨f, h1, fun p q h => h2 p q ((arc_iff p q).1 h)⟩

end Decomp.Pattern
