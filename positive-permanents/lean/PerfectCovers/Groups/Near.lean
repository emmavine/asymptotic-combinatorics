module

public import PerfectCovers.Groups.Algebra

@[expose] public section

/-! A direct route from the estimate one step below the maximum. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

def ExactDeletion : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Square n, Admissible A → n * count A n = count A (n-1)

def AdmissibleEstimate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ A : Square n, Admissible A →
    RelativeEstimate K n (count A n) (latinTop n)

def TransferNear : Prop :=
  ∀ n : ℕ, 0 < n → ∀ C : ℝ, 0 < C → ∀ x : ℝ,
    RelativeEstimate C n ((n:ℝ)*x) (latinMain n (n-1)) →
      RelativeEstimate (2*(C+1)) n x (latinTop n)

theorem of_near (hn : NearEstimate) (hd : ExactDeletion) (ht : TransferNear) :
    AdmissibleEstimate := by
  obtain ⟨C,hC,N,hN,h⟩ := hn
  refine ⟨2*(C+1),by positivity,N,hN,?_⟩
  intro n hN' A hA
  have hp : 0 < n := hN.trans hN'
  have he := h n hN' A hA.latin
  rw [← hd n hp A hA,Nat.cast_mul] at he
  exact ht n hp C hC _ he

end

end PerfectCovers.Groups
