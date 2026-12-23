module

public import RuskeySavage.Basic.Forests
public import RuskeySavage.Basic.Parameters
public import RuskeySavage.Basic.FiniteLaws

@[expose] public section

/-!
# Statement of the selection theorem

`DrawData` gathers the selection data (D1) to (D4). `LawCore` gathers (T1), (T2), (T3) and (T6) for a finite law of pairs
`(G, T)`, where `G` is the selection and `T` the set of unresolved vertices ("late doubles"); `LawT` adds (T4), and (T5) is
`LateSparse`. The selection theorem is the statement `InterfaceT`. It is proved in `Selection/Lists/Main.lean`.

The properties (T1) to (T6) are those of the selection theorem of the article.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-! ## The data -/

open Classical in
/-- `S`: ends of the *special* prescriptions, whose odd end has a rank strictly larger than that of the even
end. -/
noncomputable def specialEnds (M : Finset (Sym2 (V n))) (k : V n → ℝ) : Finset (V n) :=
  univ.filter fun v => ∃ a b, s(a, b) ∈ M ∧ IsEvenV a ∧ ¬ IsEvenV b ∧ k a < k b ∧ (v = a ∨ v = b)

open Classical in
/-- Vertices of the prescriptions of `M^=`: both ends have the same rank. -/
noncomputable def levelEnds (M : Finset (Sym2 (V n))) (k : V n → ℝ) : Finset (V n) :=
  univ.filter fun v => ∃ w, s(v, w) ∈ M ∧ k v = k w

/-- `h` is a *double* hole: both its edges are in `G`. -/
def DoubleHole (M G : Finset (Sym2 (V n))) (h : V n) : Prop := h ∈ holes M ∧ deg G h = 2

/-- `g` is an edge of `G` in the component of `u`, of maximal rank among these. -/
def TopEdge (F G : Finset (Sym2 (V n))) (k : V n → ℝ) (u : V n) (g : Sym2 (V n)) : Prop :=
  g ∈ G ∧ InComp F u g ∧ ∀ g' ∈ G, InComp F u g' → ∀ w ∈ g, ∀ w' ∈ g', k w' ≤ k w

/-- `g` is an edge of `G` in the component of `u`, of minimal rank among these. -/
def BottomEdge (F G : Finset (Sym2 (V n))) (k : V n → ℝ) (u : V n) (g : Sym2 (V n)) : Prop :=
  g ∈ G ∧ InComp F u g ∧ ∀ g' ∈ G, InComp F u g' → ∀ w ∈ g, ∀ w' ∈ g', k w ≤ k w'

/-- The component of `u` in `M ∪ G` has no vertex in `S` and has at least one edge of `G`. -/
def CleanComp (M G : Finset (Sym2 (V n))) (k : V n → ℝ) (u : V n) : Prop :=
  (∀ v ∈ specialEnds M k, ¬ Reach (M ∪ G) u v) ∧ ∃ g ∈ G, InComp (M ∪ G) u g

/-- **(D4)** for a selection `G`: conclusion of the lemma on extreme ranks on the components of `M ∪ G` that have
no vertex in `S` and at least one edge of `G`. The ranks of the edges of `G` are read at their ends. A
double hole of a path has degree two, hence is interior: this is not repeated. -/
structure ExtremeRanks (M : Finset (Sym2 (V n))) (k : V n → ℝ) (BB G : Finset (Sym2 (V n))) :
    Prop where
  /-- Cycle: the maximum of the ranks is strictly larger than the minimum. -/
  cycle_lt : ∀ u, IsCycleComp (M ∪ G) u → CleanComp M G k u →
    ∃ g ∈ G, ∃ g' ∈ G, InComp (M ∪ G) u g ∧ InComp (M ∪ G) u g' ∧ ∃ w ∈ g, ∃ w' ∈ g', k w < k w'
  /-- Cycle: every edge of maximal rank touches a double odd hole. -/
  cycle_top : ∀ u, IsCycleComp (M ∪ G) u → CleanComp M G k u →
    ∀ g, TopEdge (M ∪ G) G k u g → ∃ h ∈ g, ¬ IsEvenV h ∧ DoubleHole M G h
  /-- Cycle: every edge of minimal rank touches a double even hole. -/
  cycle_bottom : ∀ u, IsCycleComp (M ∪ G) u → CleanComp M G k u →
    ∀ g, BottomEdge (M ∪ G) G k u g → ∃ h ∈ g, IsEvenV h ∧ DoubleHole M G h
  /-- Chord `uv ∈ 𝓑`, `v` odd and covered: the maximum is strictly larger than `k v`, and every edge of this
  rank touches a double odd hole. -/
  chord_top : ∀ u v, s(u, v) ∈ chords M G ∅ → s(u, v) ∈ BB → IsEvenV u → ¬ IsEvenV v →
    CleanComp M G k u → v ∉ holes M →
    ∀ g, TopEdge (M ∪ G) G k u g → (∀ w ∈ g, k v < k w) ∧ ∃ h ∈ g, ¬ IsEvenV h ∧ DoubleHole M G h
  /-- Chord `uv ∈ 𝓑`, `u` even and covered: symmetric statement for the minimum. -/
  chord_bottom : ∀ u v, s(u, v) ∈ chords M G ∅ → s(u, v) ∈ BB → IsEvenV u → ¬ IsEvenV v →
    CleanComp M G k u → u ∉ holes M →
    ∀ g, BottomEdge (M ∪ G) G k u g → (∀ w ∈ g, k w < k u) ∧ ∃ h ∈ g, IsEvenV h ∧ DoubleHole M G h

/-- **Selection data**, (D1) to (D4), for the constant `B₀`. The set `M^=` of the article is
`levelEnds`. -/
structure DrawData (B₀ : ℝ) (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (k : V n → ℝ)
    (x Y : Sym2 (V n) → ℝ) (BB : Finset (Sym2 (V n))) : Prop where
  maximal : IsMaximalMatchingOf (Q n) M
  inCase : InCase M o
  BB_sub : BB ⊆ freeE M
  /-- (D1) -/
  order : ∀ u v, s(u, v) ∈ freeE M → IsEvenV u → ¬ IsEvenV v → k v ≤ k u
  /-- (D2) -/
  x_weight : IsWeight (freeE M) x
  x_grid : ∀ e, ∃ j : ℕ, x e = j * qP n
  x_forest : IsAcyc (wsupp x)
  x_rank : ∀ u v, s(u, v) ∈ wsupp x → k u = k v
  x_special : ∀ v ∈ specialEnds M k, wdeg x v ≤ qP n
  x_hole : ∀ v ∈ holes M, wdeg x v ≤ 1 + qP n
  x_covered : ∀ v, v ∉ holes M → wdeg x v ≤ 1
  x_level : ∀ u v, s(u, v) ∈ wsupp x → u ∈ levelEnds M k → v ∉ levelEnds M k ∧ v ∉ holes M
  /-- (D3) -/
  Y_weight : IsWeight (freeE M) Y
  Y_deg : ∀ v, wdeg Y v = bdem M v - wP n * wdeg x v
  Y_low : ∀ v, 10 * deltaP n ≤ wdeg Y v
  Y_high : ∀ v, wdeg Y v ≤ 2
  Y_floor : ∀ e ∈ freeE M, (n : ℝ) ^ (-B₀) ≤ Y e
  Y_quot : QuotLe Y (qP n ^ 50)
  Y_quot_off : ∀ u v, s(u, v) ∈ freeE M → s(u, v) ∉ BB →
    Y s(u, v) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (wdeg Y u * wdeg Y v)
  /-- (D4) -/
  extremes : ∀ G ⊆ wsupp x, (∀ v, deg G v ≤ bdem M v) → ExtremeRanks M k BB G

/-! ## The statement -/

/-- A state of the draw: the selection `G` and the set of late doubles. -/
abbrev DrawState (n : ℕ) := Finset (Sym2 (V n)) × Finset (V n)

/-- `d_v = b_v - w deg_G v`. -/
noncomputable def dOf (M G : Finset (Sym2 (V n))) (v : V n) : ℝ := bdem M v - wP n * deg G v

/-- `ℓ_v = d_v / r_v`. -/
noncomputable def ellOf (M G : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ) (v : V n) : ℝ :=
  dOf M G v / wdeg Y v

/-- `μ_d(A) = ∑_{v ∈ A} d_v - ½ ∑_v d_v`. -/
noncomputable def muOf (d : V n → ℝ) (A : Finset (V n)) : ℝ := ∑ v ∈ A, d v - (∑ v, d v) / 2

open Classical in
/-- `B(A)`: number of free edges with both ends in `A` or both ends outside `A`. -/
noncomputable def innerCount (M : Finset (Sym2 (V n))) (A : Finset (V n)) : ℕ :=
  ((freeE M).filter fun e => (∀ v ∈ e, v ∈ A) ∨ (∀ v ∈ e, v ∉ A)).card

/-- (T1), (T2), (T3) and (T6), with constants `c, C`. "In every state" reads "for every `ω` of the support".
The bounds on `log E exp` are written without logarithm. -/
structure LawCore (c C : ℝ) (M : Finset (Sym2 (V n))) (k : V n → ℝ) (x Y : Sym2 (V n) → ℝ)
    (BB : Finset (Sym2 (V n))) (μ : FinDist (DrawState n)) : Prop where
  /-- the law is positive in every state -/
  pos : ∀ ω ∈ μ.supp, 0 < μ.w ω
  /-- (T1) -/
  sub : ∀ ω ∈ μ.supp, ω.1 ⊆ wsupp x
  deg_le : ∀ ω ∈ μ.supp, ∀ v, deg ω.1 v ≤ bdem M v
  marginal : ∀ e ∈ freeE M, μ.prob (fun ω => e ∈ ω.1) = x e
  late_pos : ∀ ω ∈ μ.supp, ω.2 ⊆ holes M ∪ specialEnds M k
  late : ∀ ω ∈ μ.supp, ∀ t ∈ ω.2, deg (M ∪ ω.1) t = 2 ∧ 0 < deg ω.1 t
  /-- (T2) -/
  subgauss : ∀ a : V n → ℝ,
    expec μ (fun ω => Real.exp (∑ v, a v * ((deg ω.1 v : ℝ) - wdeg x v))) ≤
      Real.exp (2 * ∑ v, a v ^ 2)
  /-- (T3) -/
  balance : ∀ (A : Finset (V n)) (l : ℝ),
    expec μ (fun ω => Real.exp (l * (muOf (dOf M ω.1) A - (massIn Y A - massIn Y Aᶜ)))) ≤
      Real.exp (C * l ^ 2 * innerCount M A)
  /-- (T6) -/
  lists : ∀ L ⊆ freeE M, (∀ v, deg L v ≤ 1) → L.Nonempty →
    ∀ y : Sym2 (V n) → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → ∀ z : ℝ, 0 < z →
      μ.prob (fun ω => ∑ e ∈ L \ (chords M ω.1 ω.2 ∩ BB), y e * prodEnds (ellOf M ω.1 Y) e <
          (1 - C * zetaP n) * ∑ e ∈ L, y e - z) ≤
        C * Real.exp (-c * qP n ^ 4 * z ^ 2 / L.card)

/-- (T1), (T2), (T3), (T4) and (T6). -/
structure LawT (c C : ℝ) (M : Finset (Sym2 (V n))) (k : V n → ℝ) (x Y : Sym2 (V n) → ℝ)
    (BB : Finset (Sym2 (V n))) (μ : FinDist (DrawState n)) : Prop where
  core : LawCore c C M k x Y BB μ
  /-- (T4) -/
  cycles : ∀ ω ∈ μ.supp, CyclesHit (M ∪ ω.1) ω.2

/-- (T5), in a state, both bounds together: at most `n²` late doubles per ball of radius `H`; with two
regions, at most `m n^{-p}` of them touch a vertical free edge, `m` being the number of vertical free
edges. -/
def LateSparse (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (H p : ℕ) (T : Finset (V n)) : Prop :=
  (∀ v, (T ∩ ball v H).card ≤ n ^ 2) ∧
    ∀ s, o = some s → ((T.filter fun t => 0 < deg (freeVert M o) t).card : ℝ) ≤
      freeDir M s * (n : ℝ) ^ (-(p : ℝ))

/-- **The selection theorem** (statement). The constants `c, C, n_T` and the sequences `u(H, p)` depend on `B₀`
only. The law is chosen before `H` and `p`. -/
def InterfaceT : Prop :=
  ∀ B₀ : ℝ, 0 < B₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ nT : ℕ, ∃ u : ℕ → ℕ → ℕ → ℝ,
    (∀ H p, Tendsto (u H p) atTop (𝓝 0)) ∧
    ∀ n ≥ nT, ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (k : V n → ℝ)
      (x Y : Sym2 (V n) → ℝ) (BB : Finset (Sym2 (V n))), DrawData B₀ M o k x Y BB →
      ∃ μ : FinDist (DrawState n), LawT c C M k x Y BB μ ∧
        ∀ H p : ℕ, 1 ≤ H → 1 ≤ p → μ.prob (fun ω => ¬ LateSparse M o H p ω.2) ≤ u H p n

/-- **Existence of a selection datum**, for the constant `B₀ = 33`. Stated separately
from `InterfaceT`. -/
def StepDrawData : Prop :=
  ∃ nD : ℕ, ∀ n ≥ nD, ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)),
    IsMaximalMatchingOf (Q n) M → InCase M o →
      ∃ (k : V n → ℝ) (x Y : Sym2 (V n) → ℝ) (BB : Finset (Sym2 (V n))), DrawData 33 M o k x Y BB

end Combined
