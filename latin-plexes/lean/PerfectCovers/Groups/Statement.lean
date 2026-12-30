module

public import PerfectCovers.Statement

@[expose] public section

/-! Abelian tables, local edits, and stability in the direction of sufficiency. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- An abelian addition table up to independent bijections of all three parts. -/
def Isotope (L : Square n) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (a b c : Fin n ≃ G),
    ∀ i j, c (L i j) = a i + b j

/-- Admissibility requires the sum of all group elements to vanish. -/
def Admissible (L : Square n) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (a b c : Fin n ≃ G),
    (∀ i j, c (L i j) = a i + b j) ∧ ∑ i, a i = 0

def editSet (L M : Square n) : Finset (Cell n) :=
  univ.filter fun c => L c.1 c.2 ≠ M c.1 c.2

def editDistance (L M : Square n) : ℕ := (editSet L M).card

/-- The order and the three labelings are chosen after the threshold. -/
def AdmissibleSharp : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ A : Square n, Admissible A →
    |(count A n : ℝ) - latinTop n| ≤ δ * latinTop n

/-- A uniform first-order bound for arbitrary pairs of Latin squares. -/
def EditBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L M : Square n, IsLatin L → IsLatin M →
    |(count L n : ℝ) - (count M n : ℝ)| ≤ C * editDistance L M / n * latinTop n

/-- A square within a small multiple of the order of an admissible table is near optimal. -/
def ReverseStability : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible A →
      (editDistance L A : ℝ) ≤ η * n → |(count L n : ℝ) - latinTop n| ≤ δ * latinTop n

/-- Uniform local cost relative to the number of transversals in the unedited table. -/
def EditCost : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible A →
    |(count L n : ℝ) - (count A n : ℝ) * (1 - (editDistance L A : ℝ) / n)| ≤
      C * ((editDistance L A : ℝ) / n)^2 * count A n

def StrictLoss : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible A →
    0 < editDistance L A → (editDistance L A : ℝ) ≤ η * n → count L n < count A n

theorem Admissible.isotope {A : Square n} (h : Admissible A) : Isotope A := by
  obtain ⟨G,hd,a,b,c,hc,_⟩ := h
  exact ⟨G,hd,a,b,c,hc⟩

theorem edit_self (L : Square n) : editDistance L L = 0 := by
  simp [editDistance,editSet]

open scoped Fin.CommRing in
theorem cyclic_admissible : Admissible cyclicThree := by
  refine ⟨Fin 3,inferInstance,Equiv.refl _,Equiv.refl _,Equiv.refl _,fun _ _ => rfl,?_⟩
  rw [Fin.sum_univ_three]
  decide

end

end PerfectCovers
