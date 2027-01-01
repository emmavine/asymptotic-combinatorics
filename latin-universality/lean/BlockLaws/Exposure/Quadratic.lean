module

public import BlockLaws.Exposure.Increments

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {n j : ℕ} {q : Colour j → ℝ} {K H : ℝ} {M μ : Kernel n}

/-- Split ordered pairs by their last index. Symmetry of the matrix
    is neither assumed nor needed. -/
theorem ordered_split (f : Fin n → Fin n → ℝ) :
    (∑ y, ∑ t, f y t) =
      ∑ t, (f t t + (∑ y ∈ earlier t, f t y) + ∑ y ∈ earlier t, f y t) := by
  calc
    _ = ∑ y, ∑ t, ((if t = y then f y t else 0) +
        (if t < y then f y t else 0) + (if y < t then f y t else 0)) := by
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro t _
      rcases lt_trichotomy t y with h | h | h
      · simp [h,h.ne,not_lt.mpr h.le]
      · simp [h]
      · simp [h,ne_of_gt h,not_lt.mpr h.le]
    _ = _ := by
      simp only [earlier,sum_filter,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
      congr 1
      exact sum_comm

theorem increment_sum (a b : Fin j) (Y : Paint n j) (h : SafePast q a b M K H Y) :
    (∑ t, increment q a b M (cap n K H) t Y) =
      quadratic q a b M Y - diagonal q a b M := by
  unfold quadratic diagonal
  rw [ordered_split,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  have hr : (∑ y ∈ earlier t, M t y * dev q (Y t) a * dev q (Y y) b) =
      dev q (Y t) a * history q b (M t) t Y := by
    rw [history,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hc : (∑ y ∈ earlier t, M y t * dev q (Y y) a * dev q (Y t) b) =
      dev q (Y t) b * history q a (fun y => M y t) t Y := by
    rw [history,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [increment,cut_eq (h t).1,cut_eq (h t).2,hr,hc]
  ring

theorem quadratic_tail (hn : 0 < n) (hq : IsLaw q) (hK : 0 < K) (hH : 1 ≤ H)
    (a b : Fin j) (h : Controlled M μ K H) :
    mass (iid q) (fun Y => 16384 * (n:ℝ)*K*Real.sqrt n*H^3 <
      |quadratic q a b M Y - diagonal q a b M|) ≤
      (n:ℝ) * (4 * risk H) + 2 * risk H := by
  refine le_trans (mass_cover (iid_law (Fin n) hq) ?_) (add_le_add
    (past_tail hn hq hK hH a b h) (increment_tail hn hq hK hH a b h))
  intro Y hy
  by_cases hs : SafePast q a b M K H Y
  · right
    rw [increment_sum a b Y hs]
    exact le_of_lt hy
  · exact Or.inl hs

end
end BlockLaws.Exposure
