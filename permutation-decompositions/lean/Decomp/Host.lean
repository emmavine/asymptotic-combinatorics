module

public import Mathlib
public import ArcMarginals.Realization.Statement
public import Decomp.Statement
public import Decomp.Commutator.Assembly

@[expose] public section

/-!
# The general criterion on a host graph (existence, polynomial degree): statement

This is the existence part of the criterion (Theorem 4.3 of the article) in the regime `d ≤ w ^ A`. The images of the pattern may be
slightly non uniform, as in condition (G4)(a) of the article. The pattern is the commutator (Lemma 3.1 of the article).
-/

namespace Decomp

open Finset Realization

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The uniform walk on a `d`-regular graph. -/
noncomputable def walkMatrix (G : SimpleGraph V) (d : ℕ) (x y : V) : ℝ := by
  classical exact if G.Adj x y then (d : ℝ)⁻¹ else 0

/-- The scale `w = ⌈log (2N)⌉`. -/
noncomputable def scale (V : Type) [Fintype V] : ℕ := ⌈Real.log (2 * Fintype.card V)⌉₊

/-- **Hypotheses on the host.** `G` is `d`-regular; either we work on all the vertices (`I = J = V`), or `G` is bipartite with
parts `I, J`. The block `I × J` of the walk has a polynomial gap in `w` and is dispersed on the sets of polynomial size; the
degree is polynomial in `w`. The thresholds `nn` say from where on the dispersion holds for each exponent. -/
structure IsHost (a B A : ℝ) (nn : ℕ → ℕ) (w : ℕ) (G : SimpleGraph V) (d : ℕ) (I J : Finset V) : Prop where
  regular : IsRegular G d
  shape : (I = univ ∧ J = univ) ∨ (J = Iᶜ ∧ ∀ x y, G.Adj x y → (x ∈ I ↔ y ∈ J))
  gap : HasBlockGap (walkMatrix G d) I J ((w : ℝ) ^ (-B))
  dispersion : ∀ E : ℕ, nn E ≤ w → ∀ S ⊆ I, ∀ T ⊆ J, (S.card : ℝ) ≤ (w : ℝ) ^ E → (T.card : ℝ) ≤ (w : ℝ) ^ E →
    LocalNormLE (walkMatrix G d) S T ((w : ℝ) ^ (-a))
  degree : (d : ℝ) ≤ (w : ℝ) ^ A

/-- The defect of uniformity `β` on the rows is carried by a flow of size at most `w ^ (-ρ)` relatively to the walk. -/
def TransportRows (W : V → V → ℝ) (I J : Finset V) (s : ℝ) (β : V → ℝ) : Prop :=
  ∃ F : V → V → ℝ, (∀ x ∈ I, ∀ y ∈ J, |F x y| ≤ s * W x y) ∧ (∀ x ∈ I, ∑ y ∈ J, F x y = β x) ∧
    ∀ y ∈ J, ∑ x ∈ I, F x y = 0

/-- **Hypotheses on the law of the copies of the commutator.** `ν` is a law on the injective embeddings, the even stages in `I`,
the odd stages in `J`.
* An arc of the pattern falls on a given arc of the host with probability at most `A / (|I| d)`.
* Given the image of a vertex, each image of another vertex has probability at most `w ^ (-a)`.
* The image of each vertex is uniform on its side up to a defect carried by a flow of relative size `w ^ (-ρ)` (no defect
  if the image is exactly uniform). -/
structure PatternLaw (a A ρ : ℝ) (w : ℕ) (G : SimpleGraph V) (d : ℕ) (I J : Finset V)
    (ν : (Commutator.Vertex → V) → ℝ) : Prop where
  nonneg : ∀ φ, 0 ≤ ν φ
  sum_one : ∑ φ, ν φ = 1
  injective : ∀ φ, ν φ ≠ 0 → Function.Injective φ
  edge : ∀ φ, ν φ ≠ 0 → ∀ p q, Commutator.commutator.Arc p q → G.Adj (φ p) (φ q)
  even : ∀ φ, ν φ ≠ 0 → ∀ p, Even (Commutator.commutator.stage p) → φ p ∈ I
  odd : ∀ φ, ν φ ≠ 0 → ∀ p, Odd (Commutator.commutator.stage p) → φ p ∈ J
  arcs : ∀ p q, Commutator.commutator.Arc p q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ A / (I.card * d)
  partner : ∀ p q, p ≠ q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ (w : ℝ) ^ (-a) * prob ν fun φ => φ p = x
  uniform_even : ∀ p, Even (Commutator.commutator.stage p) →
    TransportRows (walkMatrix G d) I J ((w : ℝ) ^ (-ρ)) fun x => I.card * prob ν (fun φ => φ p = x) - 1
  uniform_odd : ∀ p, Odd (Commutator.commutator.stage p) →
    TransportRows (fun y x => walkMatrix G d x y) J I ((w : ℝ) ^ (-ρ)) fun y => J.card * prob ν (fun φ => φ p = y) - 1

/-- **The criterion** (existence, polynomial degree). -/
def HostCriterion : Prop :=
  ∀ a B A ρ : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ A → 0 < ρ → ∀ nn : ℕ → ℕ, ∃ N₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), N₀ ≤ Fintype.card V →
      IsHost a B A nn (scale V) G d I J → (∃ ν, PatternLaw a A ρ (scale V) G d I J ν) → HasExactDecomposition G d

/-- An exactly uniform image has no defect to transport. -/
lemma transportRows_of_uniform {W : V → V → ℝ} {I J : Finset V} {s : ℝ} (hs : 0 ≤ s) (hW : ∀ x y, 0 ≤ W x y) {β : V → ℝ}
    (hβ : ∀ x ∈ I, β x = 0) : TransportRows W I J s β :=
  ⟨fun _ _ => 0, fun x _ y _ => by simpa using mul_nonneg hs (hW x y), fun x hx => by simp [hβ x hx], fun y _ => by simp⟩

end Decomp
