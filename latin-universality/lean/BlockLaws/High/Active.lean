module

public import BlockLaws.High.Coupled
public import BlockLaws.High.Isolation

@[expose] public section

/-!
# Isolated occurrences on active rows

Each row is active when its two sampled colours are the distinguished
colour and the reference colour, in this order. At a fixed column and
symbol at most one isolated row can contribute.
-/

namespace BlockLaws.High

open Finset Exposure

noncomputable section

variable {n D i j : ℕ} {L h : ℝ} {A : Array3 n D} {v : Mark D} {p : Colour i → ℝ}

def active (a : Fin i) (r : Colour i × Colour i) : ℝ :=
  if r = (some a, none) then 1 else 0

def activeWeight (A : Array3 n D) (v : Mark D) (S : Finset (Fin n)) (a : Fin i)
    (R : Pairing n i) : ℝ := ∑ x ∈ S, active a (R x) * reward A v S x

def activeAt (A : Array3 n D) (v : Mark D) (S : Finset (Fin n)) (a : Fin i)
    (R : Pairing n i) (z y : Fin n) : ℝ :=
  ∑ x ∈ S, active a (R x) * token A v S x y z

def activeCount (A : Array3 n D) (v : Mark D) (S : Finset (Fin n)) (a : Fin i)
    (R : Pairing n i) (z : Fin n) : ℝ := ∑ y, activeAt A v S a R z y

variable (S : Finset (Fin n)) (a : Fin i) (R : Pairing n i) (z y : Fin n)

theorem active_nn (r : Colour i × Colour i) : 0 ≤ active a r := by
  unfold active
  split <;> norm_num

theorem active_le (r : Colour i × Colour i) : active a r ≤ 1 := by
  unfold active
  split <;> norm_num

theorem activeCount_nn (A : Array3 n D) (v : Mark D) : 0 ≤ activeCount A v S a R z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (active_nn _ _) (token_nn _ _ _ _ _ _)

theorem activeCount_le (hA : Bounded A L) (hv : v ≠ 0) :
    activeCount A v S a R z ≤ (S.card:ℝ) * L := by
  unfold activeCount activeAt
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ S, ∑ y, weight (A x y z) := by
      exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
        (mul_le_of_le_one_left (token_nn _ _ _ _ _ _) (active_le _ _)).trans
          (token_le_weight S x y z A hv)
    _ ≤ _ := (sum_le_sum (fun x _ => hA.2.1 x z)).trans_eq (by simp)

theorem activeCount_sum (A : Array3 n D) (v : Mark D) :
    (∑ z, activeCount A v S a R z) = activeWeight A v S a R := by
  unfold activeCount activeAt activeWeight reward
  rw [sum_comm]
  simp only [mul_sum]
  exact (sum_rotate S univ univ (fun x y z => active a (R x) * token A v S x y z)).symm

theorem activeAt_cases (A : Array3 n D) (hv : v ≠ 0) (T : Pair D i j → ℝ) (b : Fin j) :
    activeAt A v S a R z y = 0 ∨
      (activeAt A v S a R z y = 1 ∧
        column A T S R z y (some b) = markPhase v (fun d => T (d,a,b))) := by
  classical
  by_cases he : ∃ x ∈ S, R x = (some a, none) ∧ Isolated A v S x y z
  · obtain ⟨x,hx,hr,hi⟩ := he
    right
    constructor
    · unfold activeAt
      rw [sum_eq_single_of_mem x hx]
      · simp [active,token,hr,hi]
      · intro w hw hne
        have hn : ¬ Isolated A v S w y z := by
          intro h
          exact hv (h.1.symm.trans (hi.2 w hw hne))
        simp [token,hn]
    · unfold column
      rw [sum_eq_single_of_mem x hx]
      · rw [hr,hi.1]
        simp [entry,markPhase,T0]
      · intro w hw hne
        rw [hi.2 w hw hne,entry_zero]
  · left
    apply sum_eq_zero
    intro x hx
    by_cases hr : R x = (some a, none)
    · have hni : ¬ Isolated A v S x y z := fun hi => he ⟨x,hx,hr,hi⟩
      simp [token,hni]
    · simp [active,hr]

theorem active_mean (hp : IsLaw p) :
    avg (joint p) (active a) = p (some a) * p none := by
  simp [avg,active,joint]

theorem activeWeight_mean (A : Array3 n D) (v : Mark D) (hp : IsLaw p) :
    avg (iid (joint p)) (activeWeight A v S a) =
      p (some a) * p none * ∑ x ∈ S, reward A v S x := by
  unfold activeWeight
  rw [avg_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [avg_mul, avg_coord (joint_law hp) x (active a), active_mean a hp]

/-- Every pair of atoms has mass at least 1 / h². -/
theorem atom_pair_lower {β : Type} {q : β → ℝ}
    (hh : 1 ≤ h) (hq : ∀ c, 1 ≤ h*q c) (a b : β) :
    1 / h^2 ≤ q a * q b := by
  have he := mul_le_mul (hq a) (hq b) zero_le_one (zero_le_one.trans (hq a))
  rw [div_le_iff₀ (by positivity : 0 < h^2)]
  linarith

theorem activeWeight_change (hA : Bounded A L) (hv : v ≠ 0) (x : Fin n)
    (U : Pairing n i) (he : ∀ w, w ≠ x → R w = U w) :
    |activeWeight A v S a R - activeWeight A v S a U| ≤ if x ∈ S then L*n else 0 := by
  unfold activeWeight
  rw [← sum_sub_distrib]
  by_cases hx : x ∈ S
  · rw [sum_eq_single_of_mem x hx]
    · rw [if_pos hx,← sub_mul,abs_mul,abs_of_nonneg (reward_nn S x A v)]
      have ha : |active a (R x) - active a (U x)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [active_nn a (R x),active_nn a (U x),
          active_le a (R x),active_le a (U x)]
      exact (mul_le_of_le_one_left (reward_nn S x A v) ha).trans (reward_le S x hA hv)
    · intro w _ hw
      rw [he w hw,sub_self]
  · rw [if_neg hx,sum_eq_zero,abs_zero]
    intro w hw
    rw [he w (by rintro rfl; contradiction),sub_self]

end
end BlockLaws.High
