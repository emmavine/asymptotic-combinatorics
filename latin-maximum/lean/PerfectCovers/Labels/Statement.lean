module

public import PerfectCovers.Half.Statement
public import PerfectCovers.Rounding.Rays

@[expose] public section

/-! Fourier decoding, correction by a common shift, and the size of the dual group. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Labelling

variable {n : ℕ} {L : Square n} {A : Finset (Point n)} {M K d ε : ℝ}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

/-- A scalar is allowed independently for each character and each part. -/
def Block (f g : Fin n → ℂ) (M : ℝ) :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∑ x, ‖f x - c*g x‖^2 ≤ M

def fiber (a : Coord n → G) (i : Fin 3) (y : G) :=
  (univ.filter fun x => a (i,x) = y).card

def support (a : Coord n → G) (i : Fin 3) := univ.image fun x => a (i,x)

def defectBudget (M : ℝ) := 2000*M

def cost (M : ℝ) := 80*M

def cap (D d : ℝ) := 64*D^2 + 64*D^2/d

/-- Label one part by characters of a finite group. -/
def Decode : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] (n : ℕ), 0 < n →
    ∀ M : ℝ, 0 < M → ∀ s : H → Fin n → ℂ, (∀ g x, ‖s g x‖ = 1) →
    (∀ g h, Block (s (g+h)) (s g * s h) M) →
    ∃ a : Fin n → AddChar H ℂ, ∀ g, Block (s g) (fun x => a x g) (34*M)

/-- Remove the common shift in the three labels. -/
def Shift : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ), 0 < n →
    ∀ (L : Square n), IsLatin L → ∀ M : ℝ, 0 < M → ∀ a : Coord n → G,
      ∀ s : AddChar G ℂ → Point n, (∀ χ, faithful L M (s χ)) →
      (∀ χ, Rays (34*M) (s χ) (frequency a χ)) →
      ∃ b : Coord n → G, ((badCells L b).card:ℝ) ≤ defectBudget M*n ∧
        ∀ χ, Rays (34*M) (s χ) (frequency b χ)

/-- For almost injective labels, all cardinality errors are bounded. -/
def Sizes : Prop :=
  ∀ d M ε : ℝ, 0 < d → 0 < M → 0 < ε → ε ≤ 1/100 →
    ∀ n : ℕ, 0 < n → 100*M ≤ n →
    ∀ (L : Square n) (G : Type) [AddCommGroup G] [Fintype G] (a : Coord n → G)
      (p : AddChar G ℂ → Point n), IsLatin L →
      (1/2+d)*n ≤ Fintype.card G → (Fintype.card G:ℝ) ≤ 2*n →
      (∀ χ, UnitBlocks (p χ)) → (∀ χ ψ, χ ≠ ψ → Apart ε (p χ) (p ψ)) →
      (∀ χ, Rays M (scaled (p χ)) (frequency a χ)) →
      ∀ D : ℝ, 0 < D → ((badCells L a).card:ℝ) ≤ D*n →
        (Fintype.card G:ℝ) ≤ n+cap D d ∧ ∀ i, (n:ℝ) ≤ (support a i).card + cap D d

theorem block_self (s : Fin n → ℂ) : Block s s 0 := ⟨1,norm_one,by simp⟩

theorem bad_none (L : Square n) :
    badCells L (fun _ => (0:G)) = ∅ := by simp [badCells,defect]

end Labelling

end

end PerfectCovers
