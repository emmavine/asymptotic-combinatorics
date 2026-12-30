module

public import PerfectCovers.Groups.Statement

@[expose] public section

/-! Maximum and stability statements for the full number of transversals. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- Closeness to the reference count implies a small edit distance in cells.
The order threshold is independent of the Latin square. -/
def ForwardStability : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, ∀ L : Square n, IsLatin L → (1-η)*latinTop n ≤ (count L n:ℝ) →
    ∃ A : Square n, Admissible A ∧ (editDistance L A:ℝ) ≤ δ*n

def StableTables : Prop := ForwardStability ∧ ReverseStability

/-- All Latin squares of the given order are competitors. -/
def Maximizes {n : ℕ} (L : Square n) : Prop :=
  IsLatin L ∧ ∀ M : Square n, IsLatin M → count M n ≤ count L n

def AdmissibleMaximizers : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Odd n ∨ 4 ∣ n →
    (∃ L : Square n, Maximizes L) ∧ ∀ L : Square n, Maximizes L → Admissible L

/-- Upper bound on every square together with existence of a matching lower bound. -/
def MaximumAt (n : ℕ) (c δ : ℝ) : Prop :=
  (∀ L : Square n, IsLatin L → (count L n:ℝ) ≤ (c+δ)*latinTop n) ∧
  (∃ L : Square n, IsLatin L ∧ (c-δ)*latinTop n ≤ (count L n:ℝ))

def MaximumAdmissibleOrders : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Odd n ∨ 4 ∣ n → MaximumAt n 1 δ

def MaximumAllOrders : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    MaximumAt n (if n % 4 = 2 then 1/2 else 1) δ

/-- A fixed positive gap above half precedes both constants. -/
def HalfStability : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n,
    IsLatin L → (1/2+δ)*latinTop n ≤ (count L n : ℝ) →
      ∃ A : Square n, Admissible A ∧ (editDistance L A : ℝ) ≤ C*n

theorem admissible_example :
    IsLatin cyclicThree ∧ Admissible cyclicThree ∧ editDistance cyclicThree cyclicThree = 0 ∧
      0 < count cyclicThree 3 :=
  ⟨cyclicThree_latin,cyclic_admissible,edit_self _,card_pos.mpr
    ⟨{(0,0),(1,1),(2,2)},mem_transversals.mpr (by unfold IsPartialTransversal; decide)⟩⟩

theorem nonlatin_example :
    ¬ Maximizes (fun _ _ : Fin 3 => (0:Fin 3)) := by
  intro h
  have he : (0:Fin 3) = 1 := (h.1.1 0).1 rfl
  exact (by decide : (0:Fin 3) ≠ 1) he

end

end PerfectCovers
