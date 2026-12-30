module

public import PerfectCovers.Half.Statement
public import PerfectCovers.Stability.Phases

@[expose] public section

/-! Quantitative assumptions for rounding products in a dense set of stationary classes. -/

namespace PerfectCovers.Half.Round

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {u v w z : Point n}
  {A B : Finset (Point n)} {K M N P R δ ε : ℝ}

def spin (u : Point n) : Point n := fun p => Stability.unit (scaled u p)

/-- The set B is large inside A and a translate of B can be rounded back into A. -/
structure Pool (L : Square n) (A B : Finset (Point n)) (P : ℝ) : Prop where
  pos : 0 < P
  large : 2000000*P < n
  many : A.card < 2*B.card
  subset : B ⊆ A
  unit : ∀ b ∈ B, faithful L P (spin b)
  close : ∀ b ∈ B, Rays P (scaled b) (spin b)
  separate : ∀ u ∈ A, ∀ v ∈ A, ∀ R : ℝ, R < n → Rays R (scaled u) (scaled v) → u = v
  nearby : ∀ R : ℝ, 0 < R → R ≤ 34*P → ∀ w, faithful L R w →
    ∃ p ∈ A, Rays (100*R) (scaled p) w

/-- All representatives that can be obtained from a small-error flat point. -/
def core (L : Square n) (A : Finset (Point n)) (P : ℝ) : Finset (Point n) :=
  A.filter fun p => ∃ a, faithful L (4*P) a ∧ Rays (400*P) (scaled p) a

/-- An abstract collection of separated spins closed up to an explicit squared distance. -/
structure ClosedFamily {H : Type} (L : Square n) (P : ℝ) (s : H → Point n) : Prop where
  pos : 0 < P
  good : ∀ g, faithful L (4*P) (s g)
  unique : ∀ g h, Rays (16*(20000*P)) (s g) (s h) → g = h
  approx : ∀ w, faithful L (16*P) w → ∃ g, Rays (20000*P) (s g) w

theorem spin_flat (u : Point n) : flat (spin u) := fun _ => Stability.norm_unit _

theorem constant_example (L : Square n) (hn : 0 < n) :
    Catalogue L K 0 {center n} (fun _ : ZMod 1 => center n) (fun _ => 1) := by
  constructor
  · intro g h _
    exact Subsingleton.elim _ _
  · intro g
    simp
  · intro u hu
    exact ⟨0,(mem_singleton.mp (mem_filter.mp hu).1).symm⟩
  · exact fun _ => unit_example L
  · intro g
    rw [scaled_center hn]
    exact trivial_ray _
  · intro g h
    rw [one_mul]
    exact trivial_ray _

end

end PerfectCovers.Half.Round
