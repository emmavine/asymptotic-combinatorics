module

public import BlockLaws.High.Engine

@[expose] public section

/-!
# Counting conflicts between rows

A product of weights pays for every collision of two nonzero marks. This
works for vector-valued signed arrays since a nonzero mark has weight at
least one.
-/

namespace BlockLaws.High

open Finset

noncomputable section

variable {n D : ℕ} {L : ℝ} {A : Array3 n D} {v : Mark D}

theorem weight_nn (w : Mark D) : 0 ≤ weight w := sum_nonneg fun _ _ => abs_nonneg _

theorem unit_weight (hv : v ≠ 0) : 1 ≤ weight v := by
  obtain ⟨d,hd⟩ : ∃ d, v d ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have he : (1:ℤ) ≤ |v d| := by
    have := abs_pos.mpr hd
    omega
  have he' : (1:ℝ) ≤ |(v d : ℝ)| := by exact_mod_cast he
  exact he'.trans (single_le_sum (f := fun e => |(v e : ℝ)|)
    (fun _ _ => abs_nonneg _) (mem_univ d))

theorem sum_rotate {α β γ : Type} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℝ) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, f x y z) =
      ∑ y ∈ t, ∑ z ∈ u, ∑ x ∈ s, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def rowCount (A : Array3 n D) (v : Mark D) (x : Fin n) : ℝ :=
  ∑ y, ∑ z, if A x y z = v then 1 else 0

def clash (A : Array3 n D) (x w y z : Fin n) : ℝ :=
  if x = w then 0 else weight (A x y z) * weight (A w y z)

def overlap (A : Array3 n D) (x w : Fin n) : ℝ := ∑ y, ∑ z, clash A x w y z

/-- An isolated occurrence in row x, relative to a set S of rows. -/
def Isolated (A : Array3 n D) (v : Mark D) (S : Finset (Fin n)) (x y z : Fin n) : Prop :=
  A x y z = v ∧ ∀ w ∈ S, w ≠ x → A w y z = 0

def token (A : Array3 n D) (v : Mark D) (S : Finset (Fin n)) (x y z : Fin n) : ℝ := by
  classical
  exact if Isolated A v S x y z then 1 else 0

def reward (A : Array3 n D) (v : Mark D) (S : Finset (Fin n)) (x : Fin n) : ℝ :=
  ∑ y, ∑ z, token A v S x y z

variable (S : Finset (Fin n)) (x w y z : Fin n)

theorem rowCount_sum (A : Array3 n D) (v : Mark D) :
    (∑ x, rowCount A v x) = occurrences A v := by
  simp [rowCount,occurrences]

theorem row_weight (hA : Bounded A L) :
    ∑ y, ∑ z, weight (A x y z) ≤ L * n := by
  exact (sum_le_sum (fun y _ => hA.2.2 x y)).trans_eq (by simp [mul_comm])

theorem rowCount_le (hA : Bounded A L) (hv : v ≠ 0) : rowCount A v x ≤ L * n := by
  refine le_trans ?_ (row_weight x hA)
  exact sum_le_sum fun y _ => sum_le_sum fun z _ => by
    split
    · next he => rw [he]; exact unit_weight hv
    · exact weight_nn _

theorem clash_nn (A : Array3 n D) : 0 ≤ clash A x w y z := by
  unfold clash
  split
  · exact le_rfl
  · exact mul_nonneg (weight_nn _) (weight_nn _)

theorem overlap_nn (A : Array3 n D) : 0 ≤ overlap A x w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => clash_nn _ _ _ _ _

theorem overlap_symm (A : Array3 n D) : overlap A x w = overlap A w x := by
  unfold overlap
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  unfold clash
  by_cases h : x = w
  · subst w
    rfl
  · rw [if_neg h, if_neg (Ne.symm h), mul_comm]

theorem overlap_diag (A : Array3 n D) : overlap A x x = 0 := by simp [overlap,clash]

theorem total_overlap (hA : Bounded A L) : ∑ w, overlap A x w ≤ L^2 * n := by
  unfold overlap
  rw [sum_rotate]
  calc
    _ ≤ ∑ y, ∑ z, weight (A x y z) * L := by
      refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
      calc
        _ ≤ ∑ w, weight (A x y z) * weight (A w y z) := by
          apply sum_le_sum
          intro w _
          unfold clash
          split
          · exact mul_nonneg (weight_nn _) (weight_nn _)
          · exact le_rfl
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hA.1 y z) (weight_nn _)
    _ ≤ _ := by
      simp only [← sum_mul]
      have hL := (sum_nonneg fun w _ => weight_nn (A x w x)).trans (hA.2.1 x x)
      exact (mul_le_mul_of_nonneg_right (row_weight x hA) hL).trans_eq (by ring)

theorem token_nn (A : Array3 n D) (v : Mark D) : 0 ≤ token A v S x y z := by
  unfold token
  split <;> norm_num

theorem token_le_weight (A : Array3 n D) (hv : v ≠ 0) :
    token A v S x y z ≤ weight (A x y z) := by
  unfold token
  split
  · next hi => rw [hi.1]; exact unit_weight hv
  · exact weight_nn _

theorem reward_nn (A : Array3 n D) (v : Mark D) : 0 ≤ reward A v S x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => token_nn _ _ _ _ _ _

theorem reward_le (hA : Bounded A L) (hv : v ≠ 0) : reward A v S x ≤ L * n :=
  le_trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => token_le_weight _ _ _ _ _ hv)
    (row_weight x hA)

/-- Each loss of isolation is charged to some other row in S. -/
theorem penalty_le (A : Array3 n D) (hv : v ≠ 0) :
    (if A x y z = v then (1:ℝ) else 0) - (∑ w ∈ S, clash A x w y z) ≤
      token A v S x y z := by
  have hnn : 0 ≤ ∑ w ∈ S, clash A x w y z := sum_nonneg fun _ _ => clash_nn _ _ _ _ _
  by_cases he : A x y z = v
  · rw [if_pos he]
    unfold token
    split
    · linarith
    · next hi =>
      have hn : ¬ ∀ w ∈ S, w ≠ x → A w y z = 0 := fun h => hi ⟨he,h⟩
      push Not at hn
      obtain ⟨t,ht,htx,htv⟩ := hn
      have hh : 1 ≤ clash A x t y z := by
        rw [clash, if_neg (Ne.symm htx), he]
        simpa using mul_le_mul (unit_weight hv) (unit_weight htv) zero_le_one (weight_nn _)
      have := hh.trans (single_le_sum (f := fun w => clash A x w y z)
        (fun _ _ => clash_nn _ _ _ _ _) ht)
      linarith
  · rw [if_neg he]
    exact (sub_nonpos.mpr hnn).trans (token_nn _ _ _ _ _ _)

theorem row_score_le (A : Array3 n D) (hv : v ≠ 0) :
    rowCount A v x - (∑ w ∈ S, overlap A x w) ≤ reward A v S x := by
  unfold rowCount overlap reward
  rw [sum_rotate S]
  simp only [← sum_sub_distrib]
  exact sum_le_sum fun y _ => sum_le_sum fun z _ => penalty_le S x y z A hv

end
end BlockLaws.High
