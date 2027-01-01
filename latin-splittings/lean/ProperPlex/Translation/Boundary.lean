module

public import ProperPlex.Translation.Shift

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

variable {ε h : ℝ} {x x' dx y y' dy : ℂ} {α β p q K₁ K₂ : ℝ}

variable [DecidableEq Ω]

/-- A translation costs at most the weight of the two boundary strips. -/
theorem sum_delta (S T : Finset Ω) (w : Ω → ℝ) (g : Ω → ℂ)
    (hs : ∀ ω ∈ S, ‖g ω‖ ≤ 1) (ht : ∀ ω ∈ T, ‖g ω‖ ≤ 1) :
    ‖(∑ ω ∈ T, (w ω : ℂ) * g ω) - ∑ ω ∈ S, (w ω : ℂ) * g ω‖ ≤
      (∑ ω ∈ T \ S, |w ω|) + ∑ ω ∈ S \ T, |w ω| := by
  let f := fun ω => (w ω : ℂ) * g ω
  have he (A D : Finset Ω) (ha : ∀ ω ∈ A, ‖g ω‖ ≤ 1) :
      ‖∑ ω ∈ A \ D, f ω‖ ≤ ∑ ω ∈ A \ D, |w ω| := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro ω hω
    dsimp only [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (ha _ (mem_sdiff.mp hω).1)
  have he' : (∑ ω ∈ T, f ω) - ∑ ω ∈ S, f ω =
      (∑ ω ∈ T \ S, f ω) - ∑ ω ∈ S \ T, f ω := by
    have h₁ := sum_sdiff (show T ∩ S ⊆ T from inter_subset_left) (f := f)
    have h₂ := sum_sdiff (show T ∩ S ⊆ S from inter_subset_right) (f := f)
    rw [show T \ (T ∩ S) = T \ S by ext; simp] at h₁
    rw [show S \ (T ∩ S) = S \ T by ext; simp] at h₂
    rw [← h₁,← h₂,add_sub_add_right_eq_sub]
  rw [he']
  exact (norm_sub_le _ _).trans (add_le_add (he T S ht) (he S T hs))

namespace Shift

variable (s : Shift B ε h u a)

theorem boundary_control (hs : s.Boundary)
    {g : Ω → ℝ} (hg : ∀ ω ∈ B.S, |g ω| ≤ 1) (hg' : ∀ ω ∈ B.S, |g (s.τ ω)| ≤ 1) (t : ℝ) :
    ‖(∑ ω ∈ B.S, (B.μ (s.τ ω) : ℂ) * (Box.char (t * B.F (s.τ ω)) * g (s.τ ω))) -
      ∑ ω ∈ B.S, (B.μ ω : ℂ) * (Box.char (t * B.F ω) * g ω)‖ ≤ ε*(u^6/2) := by
  let f := fun ω => Box.char (t * B.F ω) * g ω
  have he (ω) : ‖f ω‖ = |g ω| := by
    dsimp only [f]
    rw [norm_mul,Box.norm_char,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₁ (ω) (hω : ω ∈ B.S) : ‖f ω‖ ≤ 1 := (he ω).trans_le (hg _ hω)
  have h₂ (ω) (hω : ω ∈ B.S.image s.τ) : ‖f ω‖ ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hω
    exact (he _).trans_le (hg' _ hx)
  have hx := (sum_delta _ _ B.μ f h₁ h₂).trans hs
  rwa [sum_image s.τ.injective.injOn] at hx

end Shift

end

end ProperPlex.Stein
