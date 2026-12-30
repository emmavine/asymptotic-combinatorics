module

public import Decomp.Color.Defs

@[expose] public section

/-!
# The colouring lemma (Lemma 9.1 of the article): statement

The list of properties is exactly what the proof of the absorption theorem uses.
Vertices without arcs are allowed (virtual places), so the degrees are only bounded by `a`.
-/

namespace Decomp.Color

open Finset Function ArcMarginals

section

variable {V E κ Λ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ]

/-- The probability, up to a small error, of an event on the state and the label of `x` for the colour `c`: the vertex has an
outgoing arc of this colour with probability `d⁺(x) / p`, an incoming one with probability `d⁻(x) / p`. -/
noncomputable def nominal (G : OGraph V E) (q : V × κ → Λ → ℝ) (c : κ) (φ : V → State → Λ → Prop) (x : V) : ℝ := by
  classical exact
  let o : ℝ := #{e | G.tail e = x} / Fintype.card κ
  let i : ℝ := #{e | G.head e = x} / Fintype.card κ
  o * (∑ b, if φ x .out b then q (x, c) b else 0) + i * (∑ b, if φ x .inn b then q (x, c) b else 0) +
    (1 - o - i) * ∑ b, if φ x .free b then q (x, c) b else 0

open Classical in
/-- The indicator of `Active`. -/
noncomputable def ind {R : ℕ} {q : V × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1} (G : OGraph V E) (c : κ)
    (φ : V → State → Λ → Prop) (x : V) (ω : (space R E q q0 q1).Outcome) : ℝ := if Active G c φ x ω then 1 else 0

open Classical in
/-- **The conclusions of the colouring lemma** for a given graph, at the scale `n`, with `R` rounds. -/
structure Conclusion (R : ℕ) (A C ε C₃ D η ρ : ℝ) (n : ℕ) (G : OGraph V E) (q : V × κ → Λ → ℝ) (q0 : ∀ l b, 0 ≤ q l b)
    (q1 : ∀ l, ∑ b, q l b = 1) : Prop where
  /-- (L1) The colouring is proper, for every outcome. -/
  proper : ∀ (ω : (space R E q q0 q1).Outcome) e f, G.Adj e f → colour G (props ω) e ≠ none →
    colour G (props ω) e ≠ colour G (props ω) f
  /-- (L2) The colour of an arc depends only on the proposals of the arcs at distance at most `R`. -/
  reads : ∀ e, (space R E q q0 q1).DependsOn (fun ω => colour G (props ω) e) {i | ∃ f j, Reach G.Adj R e f ∧ i = .inl (f, j)}
  /-- (L2) There are polynomially many of them. As `Reach G.Adj` is symmetric, a proposal influences polynomially many arcs. -/
  near : ∀ e, (#{f | Reach G.Adj R e f} : ℝ) ≤ (n : ℝ) ^ D
  near_symm : ∀ e f, Reach G.Adj R e f → Reach G.Adj R f e
  /-- (L3) An arc remains uncoloured with small probability. -/
  fail : ∀ e, (space R E q q0 q1).prob (fun ω => colour G (props ω) e = none) ≤ (n : ℝ) ^ (-A)
  /-- (L4) The law of one state with its label. -/
  mean : ∀ c φ x, |(space R E q q0 q1).prob (Active G c φ x) - nominal G q c φ x| ≤ (n : ℝ) ^ (-A)
  /-- (L5) An arc has the colour `c`, and the colour `c'` is missing at both ends. -/
  pair : ∀ e c c', c ≠ c' → 3 / (4 * Fintype.card κ : ℝ) ≤ (space R E q q0 q1).prob fun ω =>
    colour G (props ω) e = some c ∧ ∀ f, G.Adj e f → colour G (props ω) f ≠ some c'
  /-- (L6) Many arcs of a polynomial family remain uncoloured with very small probability. -/
  failures : ∀ S : Finset E, (#S : ℝ) ≤ (n : ℝ) ^ C → (space R E q q0 q1).prob
    (fun ω => ⌈(n : ℝ) ^ ε⌉₊ ≤ #{e ∈ S | colour G (props ω) e = none}) ≤ Real.exp (-(n : ℝ) ^ ε)
  /-- (L7) The covariance of two events at different vertices, for the same colour. -/
  covariance : ∀ c φ φ' x y, x ≠ y → |(space R E q q0 q1).prob (fun ω => Active G c φ x ω ∧ Active G c φ' y ω) -
    (space R E q q0 q1).prob (Active G c φ x) * (space R E q q0 q1).prob (Active G c φ' y)| ≤ C₃ / Fintype.card κ
  /-- (L8) The deviation of weighted sums of such indicators. -/
  tail : ∀ c φ (S : Finset V) (w : V → ℝ), (#S : ℝ) ≤ (n : ℝ) ^ C → ∑ x ∈ S, w x ^ 2 ≤ (n : ℝ) ^ (-η) →
    (space R E q q0 q1).prob (fun ω => (n : ℝ) ^ (-η / 4) / 2 < |∑ x ∈ S, w x * ind G c φ x ω -
      (space R E q q0 q1).expect (fun ω => ∑ x ∈ S, w x * ind G c φ x ω)|) ≤ Real.exp (-(n : ℝ) ^ ρ)

end

/-- **The colouring lemma.** The number of rounds `R` and the constants `C₃`, `D` depend only on `β, K, A, C, ε`; the exponent `ρ`
and the threshold depend also on `η`. Everything is uniform in the graph, the colours, the degree and the laws of the labels. -/
def ColouringLemma : Prop :=
  ∀ β K A C ε : ℝ, 0 < β → 0 < K → 0 < A → 0 < C → 0 < ε → ε < 1 / 10 → ∃ (R : ℕ) (C₃ D : ℝ), ∀ η : ℝ, 0 < η →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (V E κ Λ : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
        [Fintype Λ] [DecidableEq Λ] (G : OGraph V E) (a : ℕ) (q : V × κ → Λ → ℝ) (q0 : ∀ l b, 0 ≤ q l b)
        (q1 : ∀ l, ∑ b, q l b = 1), G.DegLE a → (n : ℝ) ^ (1 / 2 : ℝ) ≤ Fintype.card κ → (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) →
          (a : ℝ) ≤ K * (n : ℝ) ^ (-β) * Fintype.card κ → Conclusion R A C ε C₃ D η ρ n G q q0 q1

end Decomp.Color
