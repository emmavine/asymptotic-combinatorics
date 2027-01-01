module

public import BlockLaws.Exposure.Average

@[expose] public section

/-!
# Resampling an arbitrary set of coordinates

Conditioning is implemented by an explicit averaging operator. Swapping
the selected coordinates preserves the joint law even at zero atoms.
-/

namespace BlockLaws.High

open Finset Exposure

noncomputable section

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    {p : β → ℝ} {q : γ → ℝ}

def joint (p : β → ℝ) (z : β × β) : ℝ := p z.1 * p z.2

theorem joint_law (hp : IsLaw p) : IsLaw (joint p) := by
  refine ⟨fun z => mul_nonneg (hp.1 _) (hp.1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint, ← mul_sum, hp.2, mul_one]

def zipEquiv : ((α → β) × (α → β)) ≃ (α → β × β) where
  toFun z a := (z.1 a, z.2 a)
  invFun r := (fun a => (r a).1, fun a => (r a).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem joint_avg (p : β → ℝ) (f : (α → β × β) → ℝ) :
    avg (iid (joint p)) f = avg (iid p) (fun X => avg (iid p)
      (fun Z => f (fun a => (X a,Z a)))) := by
  have he := Equiv.sum_comp (zipEquiv (α := α) (β := β)) (fun r => iid (joint p) r * f r)
  rw [Fintype.sum_prod_type] at he
  unfold avg
  rw [← he]
  simp only [iid,joint,zipEquiv,Equiv.coe_fn_mk,prod_mul_distrib,mul_assoc,mul_sum]

def replace (S : Finset α) (X Z : α → β) (a : α) : β := if a ∈ S then Z a else X a

theorem replace_twice (S : Finset α) (X Z R : α → β) :
    replace S (replace S X Z) R = replace S X R := by
  funext a
  by_cases ha : a ∈ S <;> simp [replace,ha]

theorem replace_swap (S : Finset α) (X Z : α → β) :
    replace S (replace S X Z) (replace S Z X) = X := by
  funext a
  by_cases ha : a ∈ S <;> simp [replace,ha]

def swapRows (S : Finset α) : ((α → β) × (α → β)) ≃ ((α → β) × (α → β)) where
  toFun z := (replace S z.1 z.2, replace S z.2 z.1)
  invFun z := (replace S z.1 z.2, replace S z.2 z.1)
  left_inv z := by simp [replace_swap]
  right_inv z := by simp [replace_swap]

theorem replace_weight (p : β → ℝ) (S : Finset α) (X Z : α → β) :
    iid p (replace S X Z) * iid p (replace S Z X) = iid p X * iid p Z := by
  unfold iid
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  by_cases ha : a ∈ S <;> simp [replace,ha,mul_comm]

theorem replace_avg (hp : IsLaw p) (S : Finset α) (f : (α → β) → ℝ) :
    avg (iid p) (fun X => avg (iid p) (fun Z => f (replace S X Z))) = avg (iid p) f := by
  let F (z : (α → β) × (α → β)) := iid p z.1 * iid p z.2 * f z.1
  have he := Equiv.sum_comp (swapRows (β := β) S) F
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [F,swapRows,Equiv.coe_fn_mk,replace_weight] at he
  simp only [mul_assoc] at he
  simp only [avg,mul_sum]
  refine he.trans ?_
  apply sum_congr rfl
  intro X _
  rw [← mul_sum, ← sum_mul, (iid_law α hp).2, one_mul]

theorem avg_square (hp : IsLaw p) (f : β → ℝ) :
    (avg p f)^2 ≤ avg p (fun x => (f x)^2) := by
  have he : avg p (fun x => f x * (2 * avg p f) - (avg p f)^2) ≤
      avg p (fun x => (f x)^2) :=
    avg_mono hp fun x => by nlinarith [sq_nonneg (f x - avg p f)]
  rw [avg_sub,avg_mul,avg_const hp] at he
  linarith

/-- Two independent samples that agree off S. -/
theorem resampled_square (hp : IsLaw p) (S : Finset α) (f : (α → β) → ℝ) :
    (avg (iid p) f)^2 ≤
      avg (iid p) (fun X => avg (iid p) (fun Z => f X * f (replace S X Z))) := by
  let F (X : α → β) := avg (iid p) fun Z => f (replace S X Z)
  have he : avg (iid p) F = avg (iid p) f := replace_avg hp S f
  have hs (X Z : α → β) : F (replace S X Z) = F X := by simp only [F,replace_twice]
  have h := avg_square (iid_law α hp) F
  rw [he] at h
  refine h.trans_eq ?_
  calc
    _ = avg (iid p) (fun X => f X * F X) := by
      conv_rhs => rw [← replace_avg hp S]
      simp only [hs,avg_mul,sq,F]
    _ = _ := by simp only [mul_avg,F]

/-- A common independent second axis is held fixed during the resampling. -/
theorem resampled_pair (hp : IsLaw p) (hq : IsLaw q) (S : Finset α)
    (f : (α → β) → γ → ℝ) :
    (avg (iid p) (fun X => avg q (f X)))^2 ≤
      avg (iid (joint p)) (fun R => avg q fun Y =>
        f (fun x => (R x).1) Y * f (replace S (fun x => (R x).1)
          (fun x => (R x).2)) Y) := by
  rw [avg_exchange]
  refine (avg_square hq _).trans ?_
  rw [avg_exchange (iid (joint p)) q]
  apply avg_mono hq
  intro Y
  rw [joint_avg]
  exact resampled_square hp S (fun X => f X Y)

end
end BlockLaws.High
