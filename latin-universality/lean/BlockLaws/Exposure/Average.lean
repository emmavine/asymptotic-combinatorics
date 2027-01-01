module

public import BlockLaws.Exposure.Statement

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] {p : β → ℝ}

theorem atom_le_one (hp : IsLaw p) (x : β) : p x ≤ 1 :=
  (single_le_sum (f := p) (fun y _ => hp.1 y) (mem_univ x)).trans_eq hp.2

theorem avg_const (hp : IsLaw p) (r : ℝ) : avg p (fun _ => r) = r := by
  rw [avg, ← sum_mul, hp.2, one_mul]

theorem avg_mono (hp : IsLaw p) {f g : β → ℝ} (h : ∀ x, f x ≤ g x) :
    avg p f ≤ avg p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp.1 x)

theorem avg_le (hp : IsLaw p) {f : β → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : avg p f ≤ a :=
  (avg_mono hp (g := fun _ => a) h).trans_eq (avg_const hp a)

theorem abs_avg_le (hp : IsLaw p) (f : β → ℝ) : |avg p f| ≤ avg p (fun x => |f x|) := by
  unfold avg
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun x _ => by rw [abs_mul, abs_of_nonneg (hp.1 x)]

theorem avg_abs_bound (hp : IsLaw p) {f : β → ℝ} {a : ℝ} (h : ∀ x, |f x| ≤ a) :
    |avg p f| ≤ a :=
  (abs_avg_le hp f).trans (avg_le hp h)

theorem avg_add (p f g : β → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (p f g : β → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (p f : β → ℝ) (r : ℝ) :
    avg p (fun x => f x * r) = avg p f * r := by
  simp only [avg, ← mul_assoc, sum_mul]

theorem mul_avg (p : β → ℝ) (r : ℝ) (f : β → ℝ) :
    avg p (fun x => r * f x) = r * avg p f := by
  simp only [avg, mul_sum, mul_left_comm r]

theorem avg_sum (p : β → ℝ) (s : Finset γ) (f : β → γ → ℝ) :
    avg p (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg p (fun x => f x i) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem avg_exchange (p : β → ℝ) (q : α → ℝ) (f : β → α → ℝ) :
    avg p (fun x => avg q (f x)) = avg q (fun y => avg p (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

section Product

variable [DecidableEq α]

theorem iid_law (α : Type) [Fintype α] [DecidableEq α] (hp : IsLaw p) :
    IsLaw (iid p : (α → β) → ℝ) := by
  refine ⟨fun X => prod_nonneg fun a _ => hp.1 (X a), ?_⟩
  have h := Fintype.prod_sum (κ := fun _ : α => β) (fun _ x => p x)
  simpa only [hp.2,prod_const_one,iid] using h.symm

def swapAt (a : α) : ((α → β) × β) ≃ ((α → β) × β) where
  toFun z := (Function.update z.1 a z.2, z.1 a)
  invFun z := (Function.update z.1 a z.2, z.1 a)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

theorem swap_weight (a : α) (X : α → β) (b : β) :
    iid p (Function.update X a b) * p (X a) = iid p X * p b := by
  unfold iid
  rw [← prod_erase_mul _ _ (mem_univ a), ← prod_erase_mul _ (fun x => p (X x)) (mem_univ a)]
  have he : (∏ x ∈ univ.erase a, p (Function.update X a b x)) =
      ∏ x ∈ univ.erase a, p (X x) :=
    prod_congr rfl fun x hx => by rw [Function.update_of_ne (mem_erase.mp hx).1]
  rw [he, Function.update_self, mul_right_comm]

/-- Resampling one coordinate preserves the product law, including zero atoms. -/
theorem resample (hp : IsLaw p) (a : α) (f : (α → β) → ℝ) :
    avg (iid p) (fun X => avg p (fun b => f (Function.update X a b))) = avg (iid p) f := by
  let F : ((α → β) × β) → ℝ := fun z => iid p z.1 * p z.2 * f z.1
  have h := Equiv.sum_comp (swapAt (β := β) a) F
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [F,swapAt,Equiv.coe_fn_mk,swap_weight] at h
  simp only [mul_assoc] at h
  unfold avg
  simp only [mul_sum]
  refine h.trans ?_
  apply sum_congr rfl
  intro X _
  rw [← mul_sum, ← sum_mul, hp.2, one_mul]

theorem avg_coord (hp : IsLaw p) (a : α) (g : β → ℝ) :
    avg (iid p) (fun X => g (X a)) = avg p g := by
  rw [← resample hp a]
  simp only [Function.update_self]
  exact avg_const (iid_law α hp) _

end Product
end
end BlockLaws.Exposure
