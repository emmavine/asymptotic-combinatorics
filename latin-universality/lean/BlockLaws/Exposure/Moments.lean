module

public import BlockLaws.Exposure.Average

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {i n : ℕ} {p : Colour i → ℝ}

theorem dev_bound (hp : IsLaw p) (x : Colour i) (a : Fin i) : |dev p x a| ≤ 1 := by
  have h := hp.1 (some a)
  have he := atom_le_one hp (some a)
  unfold dev hit
  rw [abs_le]
  split <;> constructor <;> linarith

theorem dev_change (hp : IsLaw p) (x y : Colour i) (a : Fin i) :
    |dev p x a - dev p y a| ≤ 2 := by
  exact (abs_sub _ _).trans ((add_le_add (dev_bound hp x a) (dev_bound hp y a)).trans_eq
    (by norm_num))

theorem dev_total (hp : IsLaw p) (x : Colour i) : ∑ a, |dev p x a| ≤ 2 := by
  have he := hp.2
  rw [Fintype.sum_option] at he
  have ht : ∑ a : Fin i, hit x (some a) ≤ 1 := by
    cases x <;> simp [hit]
  calc
    _ ≤ ∑ a : Fin i, (hit x (some a) + p (some a)) := by
      apply sum_le_sum
      intro a _
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (hp.1 _),abs_of_nonneg (show 0 ≤ hit x (some a) by unfold hit; split <;> simp)]
    _ ≤ _ := by rw [sum_add_distrib]; linarith [hp.1 none]

theorem dev_total_change (hp : IsLaw p) (x y : Colour i) :
    ∑ a, |dev p x a - dev p y a| ≤ 4 := by
  calc
    _ ≤ ∑ a, (|dev p x a| + |dev p y a|) := sum_le_sum fun _ _ => abs_sub _ _
    _ ≤ _ := by rw [sum_add_distrib]; linarith [dev_total hp x,dev_total hp y]

theorem avg_dev (hp : IsLaw p) (a : Fin i) : avg p (fun x => dev p x a) = 0 := by
  unfold dev
  rw [avg_sub,avg_const hp]
  simp [avg,hit,mul_ite]

theorem avg_dev_pair (hp : IsLaw p) (a b : Fin i) :
    avg p (fun x => dev p x a * dev p x b) = cov p a b := by
  change avg p (fun x => (hit x (some a) - p (some a)) * dev p x b) = _
  simp only [sub_mul,avg_sub,mul_avg,avg_dev hp,mul_zero,sub_zero]
  have h : avg p (fun x => hit x (some a) * dev p x b) =
      p (some a) * dev p (some a) b := by simp [avg,hit,ite_mul,mul_ite]
  rw [h]
  by_cases e : a = b <;> simp [cov,dev,hit,e,mul_sub]

theorem cov_bound (hp : IsLaw p) (a b : Fin i) : |cov p a b| ≤ 1 := by
  rw [← avg_dev_pair hp]
  apply avg_abs_bound hp
  intro x
  rw [abs_mul]
  exact (mul_le_mul (dev_bound hp x a) (dev_bound hp x b) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

theorem avg_dev_coord (hp : IsLaw p) (a : Fin i) (x : Fin n) :
    avg (iid p) (fun X => dev p (X x) a) = 0 := by
  exact (avg_coord hp x (fun y => dev p y a)).trans (avg_dev hp a)

theorem avg_two_coords (hp : IsLaw p) (a b : Fin i) (x y : Fin n) :
    avg (iid p) (fun X => dev p (X x) a * dev p (X y) b) =
      if x = y then cov p a b else 0 := by
  by_cases he : x = y
  · subst y
    rw [if_pos rfl]
    exact (avg_coord hp x (fun z => dev p z a * dev p z b)).trans (avg_dev_pair hp a b)
  rw [if_neg he,← resample hp x]
  simp only [Function.update_self,Function.update_of_ne (Ne.symm he),avg_mul,avg_dev hp,zero_mul]
  exact avg_const (iid_law (Fin n) hp) 0

theorem avg_linear_pair (hp : IsLaw p) (a b : Fin i) (u v : Fin n → ℝ) :
    avg (iid p) (fun X => (∑ x, u x * dev p (X x) a) * (∑ y, v y * dev p (X y) b)) =
      cov p a b * ∑ x, u x * v x := by
  simp only [sum_mul]
  simp only [mul_sum,avg_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ y, (u x * v y) * (if x = y then cov p a b else 0) := by
      apply sum_congr rfl
      intro y _
      rw [← avg_two_coords hp,← mul_avg]
      congr 1
      funext X
      ring
    _ = _ := by simp [mul_ite]; ring

end
end BlockLaws.Exposure
