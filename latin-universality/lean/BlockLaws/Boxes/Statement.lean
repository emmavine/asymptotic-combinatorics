module

public import BlockLaws.Statement
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# Congruences for all free blocks of a Latin square

The three partitions are independent. Each free block has its own modulus,
and all residue classes are tested at once.
-/

namespace BlockLaws.Boxes
open Finset

noncomputable section

variable {n i j k : ℕ}

def Interior (n : ℕ) (η : ℝ) (s : Sizes i) : Prop :=
  (∑ c, s c) = n ∧ ∀ c, η ≤ prob n s c

def peak (ℓ : Block 1 i j k → ℕ) : ℕ := univ.sup ℓ

def volume (ℓ : Block 1 i j k → ℕ) : ℕ := ∏ b, ℓ b

/-- All the specified congruences are imposed simultaneously. -/
def residue (Q : Square n) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (ℓ : Block 1 i j k → ℕ) (a : Block 1 i j k → ℤ) : ℝ :=
  draw n s t u (fun X Y Z => ∀ b,
    a b ≡ free (incidence Q) X Y Z b [ZMOD (ℓ b : ℤ)])

/-- Quantitative relative error for moduli bounded by a fixed small
    multiple of the order. The dimensions and the proportion bound are fixed. -/
def BoxEstimate : Prop :=
  ∀ (i j k : ℕ), 0 < i → 0 < j → 0 < k → ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      ∀ (Q : Square n) (s : Sizes i) (t : Sizes j) (u : Sizes k), Latin Q →
      Interior n η s → Interior n η t → Interior n η u →
      ∀ (ℓ : Block 1 i j k → ℕ), (∀ b, 1 ≤ ℓ b) → C * (peak ℓ : ℝ) ≤ n →
      ∀ a, |(volume ℓ : ℝ) * residue Q s t u ℓ a - 1| ≤
        C * ((peak ℓ : ℝ) / n + 1 / scale n ^ 21)

example (r : ℕ) : volume (fun _ : Block 1 1 1 1 => r) = r := by
  simp [volume,Block,Pair]

example (r : ℕ) : volume (fun _ : Block 1 2 2 2 => r) = r^8 := by
  simp [volume,Block,Pair]

end
end BlockLaws.Boxes
