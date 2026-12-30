module

public import SteinerMatchings.Slices.Product

@[expose] public section

/-! Block-diagonal trilinear arrays preserve all flattening estimates. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings

namespace Direct

variable {ι β γ κ : Type*} [Fintype ι] [Fintype β] [Fintype γ] [Fintype κ] [DecidableEq κ]
  {T : κ → Slices.Array ι β γ}

def stack (T : κ → Slices.Array ι β γ) : Slices.Array (κ × ι) (κ × β) (κ × γ) :=
  fun x y z => if x.1 = y.1 ∧ z.1 = y.1 then T y.1 x.2 y.2 z.2 else 0

def first (T : Slices.Array ι β γ) :=
  ∀ v : ι → ℂ, ∑ j, ∑ k, ‖∑ i, T i j k * v i‖^2 ≤ ∑ i, ‖v i‖^2

theorem first_stack (h : ∀ a, first (T a)) : first (stack T) := by
  intro v
  have he (a : κ) (j : β) (b : κ) (k : γ) :
      ‖∑ x, stack T x (a,j) (b,k) * v x‖^2 =
        if b = a then ‖∑ i, T a i j k * v (a,i)‖^2 else 0 := by
    by_cases hab : b = a
    · subst b
      simp [stack,Fintype.sum_prod_type,ite_mul]
    · simp [stack,hab]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => ?_
  have hx (j : β) :
      (∑ z, ‖∑ x, stack T x (a,j) z * v x‖^2) = ∑ k, ‖∑ i, T a i j k * v (a,i)‖^2 := by
    rw [Fintype.sum_prod_type]
    simp only [he]
    rw [sum_comm]
    simp
  simp_rw [hx]
  exact h a (fun i => v (a,i))

def rot (S : Slices.Array ι β γ) : Slices.Array β γ ι := fun j k i => S i j k

theorem rot_stack (T : κ → Slices.Array ι β γ) :
    rot (stack T) = stack (fun a => rot (T a)) := by
  funext y z x
  simp only [rot,stack]
  split_ifs with h₁ h₂ h₃
  · rw [h₁.2]
  · exact False.elim (h₂ ⟨h₁.2.symm,h₁.1.trans h₁.2.symm⟩)
  · exact False.elim (h₁ ⟨h₃.2.trans h₃.1.symm,h₃.1.symm⟩)
  · rfl

theorem stack_flat (h : ∀ a, Slices.Flat (T a)) : Slices.Flat (stack T) where
  first := first_stack (fun a => (h a).first)
  second := by
    change first (rot (stack T))
    rw [rot_stack]
    exact first_stack (fun a => (h a).second)
  third := by
    change first (rot (rot (stack T)))
    rw [rot_stack,rot_stack]
    exact first_stack (fun a => (h a).third)

def pad (a : κ) (z : Space ι) : Space (κ × ι) := writeVec fun p =>
  if p.1 = a then z p.2 else 0

theorem pad_apply (a : κ) (z : Space ι) (x : κ × ι) :
    pad a z x = if x.1 = a then z x.2 else 0 := rfl

theorem pad_norm (a : κ) (z : Space ι) : ‖pad a z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp [pad_apply,apply_ite norm,ite_pow]

theorem triple (T : κ → Slices.Array ι β γ) (a : κ)
    (x : Space (κ × ι)) (y : Space β) (z : Space γ) :
    Slices.triple (stack T) x (pad a y) (pad a z) =
      Slices.triple (T a) (writeVec (fun i => x (a,i))) y z := by
  rw [Slices.triple_sum,Slices.triple_sum]
  simp only [Fintype.sum_prod_type,pad_apply,writeVec_apply]
  have hy (b : κ) (i : ι) (c : κ) (j : β) :
      (∑ e : κ, ∑ k : γ, stack T (b,i) (c,j) (e,k) * x (b,i) *
        (if c = a then y j else 0) * (if e = a then z k else 0)) =
        if c = a then ∑ k : γ, stack T (b,i) (a,j) (a,k) * x (b,i)*y j*z k else 0 := by
    by_cases hc : c = a
    · subst c
      simp [mul_ite]
    · simp [hc]
  simp_rw [hy]
  simp [stack,ite_mul]

end Direct

end

end ArrayPermanents
