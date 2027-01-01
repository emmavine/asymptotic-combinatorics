module

public import BlockLaws.High.Resample
public import BlockLaws.High.Separation

@[expose] public section

/-!
# Cancellation in the coupled angles

The resulting phase is a sum of independent column contributions once
the paired row colours have been fixed.
-/

namespace BlockLaws.High

open Finset Exposure Real

noncomputable section

abbrev Pairing (n i : ℕ) := Fin n → Colour i × Colour i

variable {n D i j : ℕ} {u : ℝ} {p : Colour i → ℝ} {q : Colour j → ℝ}

def entry (w : Mark D) (T : Pair D i j → ℝ) (r : Colour i × Colour i) (c : Colour j) : ℝ :=
  markPhase w (fun d => T0 T d r.1 c) - markPhase w (fun d => T0 T d r.2 c)

def column (A : Array3 n D) (T : Pair D i j → ℝ)
    (S : Finset (Fin n)) (R : Pairing n i) (z y : Fin n) (c : Colour j) : ℝ :=
  ∑ x ∈ S, entry (A x y z) T (R x) c

def drift (A : Array3 n D) (T : Pair D i j → ℝ)
    (S : Finset (Fin n)) (R : Pairing n i) (z : Fin n) (Y : Paint n j) : ℝ :=
  ∑ y, column A T S R z y (Y y)

def coupledLoss (A : Array3 n D) (T : Pair D i j → ℝ)
    (S : Finset (Fin n)) (R : Pairing n i) (Y : Paint n j) : ℝ :=
  ∑ z, (1 - cos (drift A T S R z Y))

variable (A : Array3 n D) (T : Pair D i j → ℝ)
    (S : Finset (Fin n)) (R : Pairing n i) (z y : Fin n) (Y : Paint n j)

def first (R : Pairing n i) : Paint n i := fun x => (R x).1
def second (R : Pairing n i) : Paint n i := fun x => (R x).2

theorem entry_zero (r : Colour i × Colour i) (c : Colour j) : entry 0 T r c = 0 := by
  simp [entry,markPhase]

theorem entry_none (w : Mark D) (r : Colour i × Colour i) : entry w T r none = 0 := by
  have he (d : Fin D) (a : Colour i) : T0 T d a none = 0 := by cases a <;> rfl
  simp [entry,markPhase,he]

theorem column_none : column A T S R z y none = 0 := by simp [column,entry_none]

theorem drift_eq (b : ℝ) :
    drift A T S R z Y = angle A T b (first R) Y z -
      angle A T b (replace S (first R) (second R)) Y z := by
  unfold drift column angle
  rw [sum_comm, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  let g (x : Fin n) := (∑ y, ∑ d, (A x y z d : ℝ) * T0 T d (first R x) (Y y)) -
    (∑ y, ∑ d, (A x y z d : ℝ) * T0 T d (replace S (first R) (second R) x) (Y y))
  have hg (x : Fin n) (_ : x ∈ univ) (hx : x ∉ S) : g x = 0 := by
    simp [g,replace,hx]
  rw [← sum_subset (subset_univ S) hg]
  apply sum_congr rfl
  intro x hx
  simp only [g,replace,if_pos hx,first,second,entry,markPhase,sum_sub_distrib]

theorem coupledLoss_nn : 0 ≤ coupledLoss A T S R Y :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (cos_le_one _)

theorem coupledLoss_bound (b : ℝ) :
    coupledLoss A T S R Y ≤ 2 * (loss A T b (first R) Y +
      loss A T b (replace S (first R) (second R)) Y) := by
  unfold loss coupledLoss
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro z _
  rw [drift_eq A T S R z Y b]
  exact sub_loss _ _

theorem coupled_point (b : ℝ) {h : ℝ} (hh : 1 ≤ h) :
    exp (-loss A T b (first R) Y / (4*h^2)) *
      exp (-loss A T b (replace S (first R) (second R)) Y / (4*h^2)) ≤
        exp (-coupledLoss A T S R Y / (8*h^2)) := by
  rw [← exp_add,exp_le_exp,← add_div]
  have hz : 0 < 4*h^2 := by positivity
  rw [show 8*h^2 = 2 * (4*h^2) by ring,
    show ∀ v : ℝ, v / (2 * (4*h^2)) = v / 2 / (4*h^2) by intro v; ring]
  exact div_le_div_of_nonneg_right (by linarith [coupledLoss_bound A T S R Y b]) hz.le

/-- All dependence on the offset has disappeared. -/
theorem couple (hp : IsLaw p) (hq : IsLaw q) (b : ℝ) {h : ℝ} (hh : 1 ≤ h) :
    (avg (iid p) (fun X => avg (iid q) (fun Y =>
      exp (-loss A T b X Y / (4*h^2))))) ^ 2 ≤
    avg (iid (joint p)) (fun R => avg (iid q) (fun Y =>
      exp (-coupledLoss A T S R Y / (8*h^2)))) := by
  refine (resampled_pair hp (iid_law (Fin n) hq) S
    (fun X Y => exp (-loss A T b X Y / (4*h^2)))).trans ?_
  exact avg_mono (iid_law (Fin n) (joint_law hp)) fun R =>
    avg_mono (iid_law (Fin n) hq) fun Y => coupled_point A T S R Y b hh

end
end BlockLaws.High
