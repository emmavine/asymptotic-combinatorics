module

public import Splitting.Statement
public import ProperPlex.Probabilities.Families

@[expose] public section

/-! # The inequality for one relation, and the balanced weight

Definitions of propositions only. `Skeleton.lean` proves that together with the assembly of
the law they give the theorem. -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Total size of the residuals which may be used to absorb an error. Retained cells carry
no jump and count on both sides, the other active cells only on the positive side. -/
def room (A : E → Finset V) (X : Finset V) (G : Finset E) (j : E → ℤ) (b : V → ℝ) : ℝ :=
  (∑ e ∈ G, |cellSum A b e|) +
    ∑ e ∈ active A X \ G, max ((j e : ℝ) - cellSum A b e) 0

/-- The one-sided inequality for a single relation. Its left side is the gap between the moment
of the average weight and that of a potential. The right side is the largest moment of a weight
which is one on retained cells and anything between zero and one on the other active cells,
with a small multiplicative margin. -/
def Absorbs (A : E → Finset V) (r ρ w : ℕ) (X : Finset V) (G : Finset E)
    (j : E → ℤ) (J : ℤ) : Prop :=
  ∀ b : V → ℝ, (3 * ρ / w : ℝ) * J - ρ * ∑ v, b v ≤
    (∑ e ∈ G, -cellSum A b e) +
      (∑ e ∈ active A X \ G, max ((j e : ℝ) - cellSum A b e) 0) +
      1 / (2 * (r : ℝ) ^ 3) * room A X G j b

/-- All integral relations of polylogarithmic size satisfy the inequality. -/
def Core (A : E → Finset V) (n r ρ q w : ℕ) : Prop :=
  ∀ X G, Common A n r X G → G ⊆ active A X →
    ∀ (θ : V → ℝ) (δ : E → ℝ) (P : ℝ) (j : E → ℤ) (J : ℤ), Lifts A θ δ →
      Remainder A ρ q w n (r ^ 50) δ P j J → (∀ e ∈ G, j e = 0) → Absorbs A r ρ w X G j J

/-- The inequality holds in every large Latin square. Proved in `Latin.lean`. -/
def LatinCore : Prop :=
  ∃ R : ℕ, ∀ n r, Scale n r → R ≤ r → ∀ L : Square n, IsLatin L → Core (latin L) n r n n 2

/-- The inequality holds in every large Steiner system. Proved in `Steiner.lean`. -/
def SteinerCore : Prop :=
  ∃ R : ℕ, ∀ n r, Scale n r → R ≤ r → ∀ B : System n, IsSteiner B →
    Core (steiner B) n r ((n - 1) / 2) ((n - 1) / 2 - 1) 3

/-- A weight with the moments of the average weight on all short integral relations, close to
one on retained cells and never much larger than one. -/
structure Balanced (A : E → Finset V) (n ρ q w : ℕ) {r : ℕ} (s : Stage V E r) (W : E → ℝ) :
    Prop where
  support : ∀ e ∉ active A s.X, W e = 0
  nonneg : ∀ e, 0 ≤ W e
  upper : ∀ e, W e ≤ 1 + 1 / (r : ℝ) ^ 3
  near : ∀ e ∈ retained A s.X s.B, |W e - 1| ≤ 1 / (r : ℝ) ^ 3
  stars : ∀ v, starSum A W v = ρ
  moments : ∀ a : Fin r → ℤ, (∀ i, |(a i : ℝ)| ≤ (n : ℝ) ^ 20) → ∀ b : V → ℝ,
    (∑ e ∈ active A s.X, |combination (s.rows A) a e - cellSum A b e|) < (r : ℝ) ^ 10 →
      ∑ e, W e * combination (s.rows A) a e =
        ∑ e, meanWeight A q w ρ (retained A s.X s.B) e * combination (s.rows A) a e

/-- The inequality gives a balanced weight, by convex separation and rounding of real
relations. Proved in `Duality.lean`. -/
def Duality : Prop :=
  ∃ R : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {A : E → Finset V} {n r ρ q w : ℕ} {ok : ℕ → Prop} {Γ : Gauges A ok} {C : ℝ}
    {s : Stage V E r},
    Scale n r → R ≤ r → C ≤ (r : ℝ) ^ 2 → Geometry A n ρ q w → ok 0 →
      s.Final C n q A Γ ((n : ℝ) ^ 20) → Core A n r ρ q w → ∃ W, Balanced A n ρ q w s W

end Splitting

end
