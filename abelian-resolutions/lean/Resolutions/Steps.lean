module

public import Resolutions.Defs

/-!
# The intermediate results, as named propositions

The numbers are those of the thirteen steps. Constants and thresholds never depend on the group, on `V`, `E`, `U` or on the
draw. `n = |W|`; `a` is symbolic, every step is for all small `a`. The arrows `Step...` say what each step may use.
-/

@[expose] public section

namespace Resolutions

open Finset
open Groups (bb qq Signs Forbidden Rect Gen Carried ZeroMargins uses)

/-! ## 1. The upper bound (section 2.3) -/

/-- The number of the packings with at most `n / 2 + K` classes. -/
def UpperPacking : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (ι : Type) [Fintype ι] [DecidableEq ι]
    (V : Finset W) (E : Finset (Finset W)), n₀ ≤ Fintype.card W → ZeroSumSystem K V E →
      2 * Fintype.card ι ≤ Fintype.card W + 2 * K → 0 < Nat.card {f : {e // e ∈ E} → ι // IsPacking K V E f} →
        Real.log (Nat.card {f : {e // e ∈ E} → ι // IsPacking K V E f}) ≤
          E.card * (Real.log (Fintype.card W / 2) - 3) + C * (Fintype.card W : ℝ) ^ (2 - 1 / 4 : ℝ)

/-! ## 2, 3. The random sets (section 3) -/

/-- **Typical sets** (Lemma 3.1). -/
def Typical : Prop :=
  ∀ a, Groups.Small a → ∀ K : ℕ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (ι : Type) [Fintype ι] [DecidableEq ι]
    (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W), n₀ ≤ Fintype.card W → Setting K V E U →
      ∃ (d : Draw W ι) (pt : Finset W → W) (R₁ : ι → Finset W), d.Valid V E U ∧ d.Sizes a V ∧ d.Rich a V E U pt R₁

/-- **Closing** (Proposition 3.2). -/
def ClosingSets : Prop :=
  ∀ a, Groups.Small a → ∀ K : ℕ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (ι : Type) [Fintype ι] [DecidableEq ι]
    (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W), n₀ ≤ Fintype.card W → Setting K V E U →
      ∃ d : Draw W ι, d.Valid V E U ∧ d.Sizes a V ∧ d.Closing a V E U

/-! ## 4, 5. Weights and greedy procedure (section 4) -/

/-- **Weights with margins `1 ± C ξ`** on the resources `S` which remain (Lemma 4.1). -/
def Weights : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℕ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (ι : Type) [Fintype ι]
    [DecidableEq ι] (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W), n₀ ≤ Fintype.card W → Setting K V E U →
    ∀ (ϑ ξ : ℝ) (S : Finset (Res E ι)), 0 < ξ → ξ ≤ ϑ → C * ϑ ≤ 1 →
    (∀ u ∈ S, (1 - ϑ) * Fintype.card ι ≤
      ((univ.filter fun f : ι × {e // e ∈ E} => Inc f u ∧ ∀ u', Inc f u' → u' ∈ S).card : ℝ)) →
    (∀ v ∈ V, |((univ.filter fun i : ι => (.inr (i, v) : Res E ι) ∈ S).card : ℝ) -
      (univ.filter fun e : {e // e ∈ E} => v ∈ e.1 ∧ (.inl e : Res E ι) ∈ S).card| ≤ ξ * Fintype.card W) →
    ∃ w : ι × {e // e ∈ E} → ℝ, (∀ f, 0 ≤ w f) ∧ (∀ f, (¬∀ u, Inc f u → u ∈ S) → w f = 0) ∧
      (∀ f, (∀ u, Inc f u → u ∈ S) → |Fintype.card ι * w f - 1| ≤ C * ϑ) ∧
      ∀ u ∈ S, |∑ f ∈ univ.filter (fun f => Inc f u), w f - 1| ≤ C * ξ

/-- **The greedy procedure** (Proposition 4.2) for `4 M` resources and weights `1 / D`. In `Groups/` this is known for
`M = n²` and `D = n` only. -/
def GreedyM : Prop :=
  ∀ a, Groups.Small a → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V F τ : Type) [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    [Fintype τ] (X : Groups.Hyp V F) (w : F → ℝ) (θ M D : ℝ) (S : τ → Finset V) (m : τ → ℝ), bb a n ≤ θ → θ * Real.log n ≤ 1 →
    (n : ℝ) ^ (19 / 10 : ℝ) ≤ M → M ≤ (n : ℝ) ^ 2 → (n : ℝ) / 8 ≤ D → D ≤ n →
    4 * M * (1 - θ) ≤ Fintype.card V → (Fintype.card V : ℝ) ≤ 4 * M →
    (∀ f, 0 ≤ w f ∧ w f ≤ (1 + θ) / D) →
    (∀ u, |∑ f ∈ univ.filter (fun f => ∃ i, X.inc f i = u), w f - 1| ≤ (n : ℝ) ^ (-(1 / 4) : ℝ)) →
    (Fintype.card τ : ℝ) ≤ (n : ℝ) ^ 3 →
    (∀ s, ((S s).card : ℝ) ≤ m s ∧ (n : ℝ) ^ (7 / 10 : ℝ) ≤ m s ∧ m s ≤ 4 * (n : ℝ) ^ 2) →
      ∃ 𝓜 : Finset (Finset F),
        Real.exp (M * (Real.log D - 3) - C * θ * (n : ℝ) ^ 2 * Real.log n) ≤ 𝓜.card ∧
        ∀ Q ∈ 𝓜, X.Matching Q ∧ M * (1 - C * θ) ≤ Q.card ∧ (∀ f ∈ Q, w f ≠ 0) ∧
          ∀ s, ∀ N ⊆ S s, (∀ u ∈ N, ¬X.Covers Q u) → (N.card : ℝ) ≤ bb a n * m s / 2

/-! ## 6. Rectangles in wide tables (Proposition 5.4, second case) -/

/-- **Lists of rectangles**, up to four times as many columns as rows. -/
def RectWide : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (J X : Type) [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
    (sg : J × X → ℤ) (Φ : Finset (J × X)), n₀ ≤ Fintype.card J → Fintype.card X ≤ 4 * Fintype.card J →
    (Fintype.card J : ℝ) ≤ Fintype.card X * Real.log (Fintype.card J) ^ 2 →
    Signs sg ((Fintype.card J : ℝ) ^ (1 - α)) → Forbidden sg Φ ((Fintype.card J : ℝ) ^ (1 - α)) →
    ∃ l : Finset (Rect J X), (∀ r ∈ l, r.Ok) ∧
      (∀ D, Carried sg D → ZeroMargins D → Gen l D) ∧
      (∀ r ∈ l, ∀ p, (r.Pos p → sg p ≠ -1 ∧ p ∉ Φ) ∧ (r.Neg p → sg p ≠ 1 ∧ p ∉ Φ)) ∧
      (∀ p, (uses l p : ℝ) ≤ C) ∧
      (∀ p j, (l.filter fun r => r.Pos p ∧ r.Rows p.1 j).card ≤ 1 ∧ (l.filter fun r => r.Neg p ∧ r.Rows p.1 j).card ≤ 1) ∧
      (∀ i, ((univ.filter fun x => 0 < uses l (i, x)).card : ℝ) ≤ (Fintype.card J : ℝ) ^ (1 - 33 / 100 * α)) ∧
      ∀ x, ((univ.filter fun i => 0 < uses l (i, x)).card : ℝ) ≤ (Fintype.card J : ℝ) ^ (1 - 33 / 100 * α)

/-! ## 7. Moves (Proposition 5.3) -/

/-- **Moves of blocks** which make the row sums zero. After the moves `Q`, the table is carried by the signs `sg - ∑ ent`: the old ones,
and on the places used by the moves the opposite of the sign of the move. -/
def Moves : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (ι : Type)
    [Fintype ι] [DecidableEq ι] (V : Finset W) (E Ψ : Finset (Finset W)) (U : ι → Finset W) (sg : ι × W → ℤ) (Φ : Finset (ι × W)),
    n₀ ≤ Fintype.card W → Setting K V E U → Ψ ⊆ E → (Ψ.card : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 / 100 →
    Signs sg ((Fintype.card W : ℝ) ^ (1 - α)) → Forbidden sg Φ ((Fintype.card W : ℝ) ^ (1 - α)) →
    ∃ mv : Finset (Move W ι), MoveList E Ψ sg Φ (C * ((Fintype.card W : ℝ) ^ (1 - α) * Real.log (Fintype.card W))) mv ∧
      ∀ D, Defect sg D → ∃ Q ⊆ mv, Defect₀ (fun p => sg p - ∑ x ∈ mv, x.ent p) fun p => D p - ∑ x ∈ Q, x.ent p

/-! ## 8. Balanced operations (sections 5.4, 5.5) -/

/-- **Lists of balanced operations** for tables with row sums zero. `Ck` depends on `a` only. -/
def LabelLists : Prop :=
  ∀ a, Groups.Small a → ∃ Ck : ℝ, ∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (ι : Type)
    [Fintype ι] [DecidableEq ι] (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) (sg : ι × W → ℤ) (Φ : Finset (ι × W)),
    n₀ ≤ Fintype.card W → Setting K V E U → (∀ p, sg p ≠ 0 → p.2 ∈ V) →
    Signs sg ((Fintype.card W : ℝ) ^ (1 - 98 / 100 * a)) → Forbidden sg Φ ((Fintype.card W : ℝ) ^ (1 - 98 / 100 * a)) →
    ∃ l : Finset (Op W ι), OpList V sg Φ (Ck * Real.log (Fintype.card W)) C (qq a (Fintype.card W) * Fintype.card W) l ∧
      ∀ D, Defect₀ sg D → ∃ S ⊆ l, (∀ p, (S.filter fun o => o.Pos p).card ≤ 1 ∧ (S.filter fun o => o.Neg p).card ≤ 1) ∧
        ∀ p, ∑ o ∈ S, o.ent p = D p

/-- **Lists of corrections** (Theorem 5.2). -/
def Lists : Prop :=
  ∀ a, Groups.Small a → ∃ Ck : ℝ, ∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (ι : Type)
    [Fintype ι] [DecidableEq ι] (V : Finset W) (E Ψ : Finset (Finset W)) (U : ι → Finset W) (sg : ι × W → ℤ) (Φ : Finset (ι × W)),
    n₀ ≤ Fintype.card W → Setting K V E U → Ψ ⊆ E → (Ψ.card : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 / 100 → (∀ p, sg p ≠ 0 → p.2 ∈ V) →
    Signs sg ((Fintype.card W : ℝ) ^ (1 - 99 / 100 * a)) → Forbidden sg Φ ((Fintype.card W : ℝ) ^ (1 - 99 / 100 * a)) →
    ∃ (mv : Finset (Move W ι)) (l : Finset (Op W ι)),
      Corrections V E Ψ sg Φ (Ck * Real.log (Fintype.card W)) C (qq a (Fintype.card W) * Fintype.card W) mv l

/-! ## 9. Exchanges (section 8.2) -/

/-- **Explicit exchanges** in zero-sum systems. -/
def Exchanges : Prop :=
  ∀ (Ck : ℝ) (K : ℕ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (V : Finset W)
    (E : Finset (Finset W)), n₀ ≤ Fintype.card W → ZeroSumSystem K V E → HasExchanges E Ck C

/-! ## 10. Installation (section 6) -/

/-- **Installation of the corrections** (Proposition 6.1). `Ck` depends on `a` only. -/
def Installation : Prop :=
  ∀ a, Groups.Small a → ∃ Ck : ℝ, ∀ (Cp : ℝ) (K : ℕ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W]
    (V : Finset W) (E : Finset (Finset W)), n₀ ≤ Fintype.card W → HasExchanges E Ck Cp →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : ι → Finset W) (d : Draw W ι), Setting K V E U → d.Valid V E U → d.Sizes a V →
      ∃ P, Installed a C E U d P

/-! ## 11. The lower bound (section 7) -/

/-- **The lower bound** for every system which has exchanges. -/
def CoreLower : Prop :=
  ∃ c > (0 : ℝ), ∃ Ck : ℝ, ∀ (Cp : ℝ) (K : ℕ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W]
    (V : Finset W) (E : Finset (Finset W)), n₀ ≤ Fintype.card W → HasExchanges E Ck Cp →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : ι → Finset W), Setting K V E U → (∀ i, ∑ v ∈ V \ U i, v = 0) →
      0 < numFamilies E (fun i => V \ U i) ∧
        E.card * (Real.log (Fintype.card W / 2) - 3) - C * (Fintype.card W : ℝ) ^ (2 - c) ≤
          Real.log (numFamilies E fun i => V \ U i)

/-! ## The arrows: what each step proves -/

def StepClosing : Prop := Typical → ClosingSets
def StepGreedy : Prop := Groups.Freedman → GreedyM
def StepWide : Prop := Groups.RectLists → Groups.CarryLists → RectWide
def StepMoves : Prop := Groups.CarryLists → Moves
def StepLabels : Prop := RectWide → Groups.Alphabet → Groups.CarryLists → LabelLists
def StepLists : Prop := Moves → LabelLists → Lists
def StepInstall : Prop := Lists → Installation
def StepCore : Prop := ClosingSets → Weights → GreedyM → Installation → CoreLower
def StepZeroSum : Prop := UpperPacking → CoreLower → Exchanges → TheoremZeroSum
def StepGeometries : Prop := TheoremZeroSum → TheoremGeometries
def StepEven : Prop := UpperPacking → TheoremZeroSum → TheoremEven

end Resolutions
