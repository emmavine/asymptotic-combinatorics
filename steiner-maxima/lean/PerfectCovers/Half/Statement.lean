module

public import PerfectCovers.Rigidity.Statement
public import PerfectCovers.Stability.Many
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

/-! Finite quantitative inputs for stability above half of the reference value. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Rigidity

namespace Half

variable {n : ℕ} {L : Square n} {u : Point n}
  {G : Type} [AddCommGroup G] [Fintype G]

/-- Squared distance to a ray, in mean-square-one coordinates.
The scalar may be chosen separately in each of the three parts. -/
def Rays (M : ℝ) (u v : Point n) : Prop :=
  ∀ i : Fin 3, ∃ c : ℂ, ‖c‖ = 1 ∧ ∑ x, ‖u (i,x) - c*v (i,x)‖^2 ≤ M

def flat (v : Point n) := ∀ p : Coord n, ‖v p‖ = 1

def productAt (L : Square n) (v : Point n) (p : Cell n) := ∏ i, v (vertex L p i)

def slack (L : Square n) (v : Point n) := ∑ p, ‖productAt L v p - 1‖^2

def faithful (L : Square n) (M : ℝ) (v : Point n) := flat v ∧ slack L v ≤ M*n

def frequency (a : Coord n → G) (χ : AddChar G ℂ) : Point n := fun p => χ (a p)

def weight (L : Square n) (v : Point n) := (‖form (graph L) v‖:ℂ)^n * Z v

/-- A partial basis with a fixed positive excess over half the dimension. -/
structure Dense (L : Square n) (δ K ε : ℝ) (A : Finset (Point n)) : Prop where
  reps : Representatives (graph L) ε AllBlocks A
  size : (1/2+δ)*n ≤ (Stability.keep L A K).card

/-- An approximate abelian character table, indexed by a genuine finite abelian group. -/
structure Catalogue (L : Square n) (K M : ℝ) (A : Finset (Point n))
    (p s : G → Point n) : Prop where
  distinct : Function.Injective p
  mem : ∀ g, p g ∈ A
  covers : ∀ u ∈ Stability.keep L A K, ∃ g, p g = u
  good : ∀ g, faithful L M (s g)
  realizes : ∀ g, Rays M (scaled (p g)) (s g)
  mul : ∀ g h, Rays M (s (g+h)) (s g * s h)

/-- The labels need not be bijections. -/
structure Labels (L : Square n) (K : ℝ) (A : Finset (Point n)) (C : ℕ)
    (a : Coord n → G) (p : AddChar G ℂ → Point n) : Prop where
  distinct : Function.Injective p
  mem : ∀ χ, p χ ∈ A
  covers : ∀ u ∈ Stability.keep L A K, ∃ χ, p χ = u
  size : Fintype.card G ≤ n+C
  support : ∀ i, n ≤ (univ.image (fun x => a (i,x))).card + C
  bad : (badCells L a).card ≤ C*n
  close : ∀ χ, Rays C (scaled (p χ)) (frequency a χ)

/-- Construct a catalogue by rounding products at a fixed cutoff. -/
def Rounding : Prop :=
  ∀ δ K : ℝ, 0 < δ → 0 < K → ∃ ε₀ M : ℝ, 0 < ε₀ ∧ 0 < M ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ (L : Square n) (A : Finset (Point n)), IsLatin L → Dense L δ K ε A →
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (p s : H → Point n),
        Catalogue L K M A p s

/-- Recover labels in the dual group. -/
def Reconstruction : Prop :=
  ∀ δ K M : ℝ, 0 < δ → 0 < K → 0 < M → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∃ C N : ℕ, 1 ≤ C ∧ 1 ≤ N ∧ ∀ n ≥ N, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ (L : Square n) (A : Finset (Point n)), IsLatin L → Dense L δ K ε A →
    ∀ (H : Type) [AddCommGroup H] [Fintype H] (p s : H → Point n), Catalogue L K M A p s →
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : Coord n → G)
      (q : AddChar G ℂ → Point n), Labels L K A C a q

/-- One local contribution, with a Bernoulli trial for each ordinary cell. -/
def LocalLaw : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ B : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (L : Square n) (G : Type)
      [AddCommGroup G] [Fintype G] (a : Coord n → G) (E : Finset (Coord n)),
    IsLatin L → E.card ≤ B → (badCells L a).card ≤ C*n →
    (∀ v ∉ E, ((badStar L a v).card : ℝ) ≤ ρ*n) →
    ∀ (χ : AddChar G ℂ) (u : Point n), Peak (graph L) (1/4) u →
      Rays C (scaled u) (frequency a χ) →
      ‖weight L u - term L a E χ‖ ≤ δ

theorem unit_example (L : Square n) : faithful L 0 (fun _ => 1) := by
  simp [faithful,flat,slack,productAt]

theorem trivial_ray (p : Point n) : Rays 0 p p := by
  intro i
  exact ⟨1,norm_one,by simp⟩

end Half

end

end PerfectCovers
