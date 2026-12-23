module

public import RuskeySavage.Landmarks.GlobalStates

@[expose] public section

/-!
# The landmark theorem: iterates of the doubly substochastic matrix `P` and fibers of the chain sums
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n k : ℕ}
  (F : Frame ι κ n k)

def dlt (z : ι) : ι → ℝ := fun x => if x = z then 1 else 0

lemma dlt0 (z : ι) : ∀ x, 0 ≤ dlt z x := fun x => by unfold dlt; split_ifs <;> norm_num

lemma iterP_nn {P : ι → ι → ℝ} (P0 : ∀ x y, 0 ≤ P x y) {g : ι → ℝ} (g0 : ∀ x, 0 ≤ g x) (j : ℕ) :
    ∀ x, 0 ≤ iterP P j g x := by
  induction j with
  | zero => exact g0
  | succ j ih => exact fun x => sum_nonneg fun y _ => mul_nonneg (P0 x y) (ih y)

lemma iterP_le_one (j : ℕ) {g : ι → ℝ} (g1 : ∀ x, g x ≤ 1) : ∀ x, iterP F.P j g x ≤ 1 := by
  induction j with
  | zero => exact g1
  | succ j ih =>
    intro x
    refine le_trans (sum_le_sum fun y _ => mul_le_of_le_one_right (F.P0 x y) (ih y)) ?_
    rcases F.row x with h | ⟨_, h⟩ <;> rw [h]
    norm_num

lemma sum_iterP_le (j : ℕ) {g : ι → ℝ} (g0 : ∀ x, 0 ≤ g x) : ∑ x, iterP F.P j g x ≤ ∑ x, g x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine le_trans ?_ ih
    change ∑ x, ∑ y, F.P x y * iterP F.P j g y ≤ ∑ y, iterP F.P j g y
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (iterP_nn F.P0 g0 j y) (F.col y)

lemma sum_dlt (z : ι) : ∑ x, dlt z x = 1 := by simp [dlt]

open Classical in
/-- Weight of the chains of length `r` from `u` to `z`. -/
def W (w : Equiv.Perm ι) (r : ℕ) (u z : ι) : ℝ :=
  ∑ l ∈ words κ r, if ok F w l u ∧ walk F w l u = z then wt F w l else 0

lemma W_nn (w : Equiv.Perm ι) (r : ℕ) (u z : ι) : 0 ≤ W F w r u z :=
  sum_nonneg fun l _ => by
    split_ifs
    · exact wt_nonneg F _ _
    · exact le_rfl

lemma W_le {w : Equiv.Perm ι} (hw : w ∈ F.Om) (r : ℕ) (u z : ι) :
    W F w r u z ≤ F.C₂ ^ r * iterP F.P r (dlt z) u := by
  classical
  refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) (chain_le F hw r (dlt z) (dlt0 z) u)
  unfold dlt
  by_cases h : ok F w l u
  · simp [h]
  · simp [h]

open Classical in
lemma ok_sum_le {w : Equiv.Perm ι} (hw : w ∈ F.Om) (r : ℕ) (u : ι) :
    ∑ l ∈ words κ r, (if ok F w l u then wt F w l else 0) ≤ F.C₂ ^ r := by
  have := chain_le F hw r (fun _ => 1) (fun _ => by norm_num) u
  simp only [mul_one] at this
  exact this.trans (mul_le_of_le_one_right (pow_nonneg F.C₂0 _)
    (iterP_le_one F r (fun _ => le_rfl) u))

lemma words_add (i s : ℕ) (f : List κ → ℝ) :
    ∑ l ∈ words κ (i + s), f l = ∑ a ∈ words κ i, ∑ b ∈ words κ s, f (a ++ b) := by
  induction i generalizing f with
  | zero => simp [words]
  | succ i ih =>
    rw [Nat.add_right_comm, sum_words_succ, sum_words_succ]
    exact sum_congr rfl fun c _ => by rw [ih]; rfl

lemma walk_append (w : Equiv.Perm ι) (a b : List κ) (u : ι) :
    walk F w (a ++ b) u = walk F w b (walk F w a u) := by
  induction a generalizing u with
  | nil => rfl
  | cons c a ih => exact ih _

lemma ok_append (w : Equiv.Perm ι) (a b : List κ) (u : ι) :
    ok F w (a ++ b) u ↔ ok F w a u ∧ ok F w b (walk F w a u) := by
  induction a generalizing u with
  | nil => simp [ok, walk]
  | cons c a ih => simp only [List.cons_append, ok, walk, ih, and_assoc]

lemma wt_append (w : Equiv.Perm ι) (a b : List κ) : wt F w (a ++ b) = wt F w a * wt F w b := by
  unfold wt; rw [List.map_append, List.prod_append]

lemma sum_ofFn (m : ℕ) (f : List κ → ℝ) :
    ∑ c : Fin m → κ, f (List.ofFn c) = ∑ l ∈ words κ m, f l := by
  have e : words κ m = univ.image (List.ofFn : (Fin m → κ) → List κ) := by
    ext l
    rw [mem_words, mem_image]
    constructor
    · intro h
      subst h
      exact ⟨l.get, mem_univ _, List.ofFn_get l⟩
    · rintro ⟨c, _, rfl⟩
      exact List.length_ofFn
  rw [e, sum_image List.ofFn_injective.injOn]

/-- Total weight of the circuits whose support contains `v`. -/
lemma sum_U_le {w : Equiv.Perm ι} (hw : w ∈ F.Om) (v : ι) :
    ∑ c ∈ univ.filter (fun c => v ∈ F.U c), F.K w c ≤ F.N * F.C₂ := by
  have h1 : ∑ c ∈ univ.filter (fun c => v ∈ F.U c), F.K w c ≤
      ∑ u ∈ F.near v, ∑ c ∈ univ.filter (fun c => u ∈ F.rows c), F.K w c := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun c _ => ?_
    split_ifs with h
    · obtain ⟨u, hu, hr⟩ := F.near_spec v c h
      refine le_trans (le_of_eq (if_pos hr).symm) (single_le_sum (f := fun u =>
        if u ∈ F.rows c then F.K w c else 0) (fun _ _ => ?_) hu)
      split_ifs
      · exact F.K0 _ _
      · exact le_rfl
    · exact sum_nonneg fun _ _ => by
        split_ifs
        · exact F.K0 _ _
        · exact le_rfl
  refine h1.trans ?_
  refine (sum_le_sum fun u _ => F.sum_le w hw u).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast F.near_card v) F.C₂0

/-- Levels advance by one at each step. -/
lemma lev_iter {w : Equiv.Perm ι} (hw : w ∈ F.Om) (m : ℕ) (x : ι) :
    F.lev ((w : ι → ι)^[m] x) = F.lev x + (m : ZMod k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', F.levw w hw, ih, Nat.cast_succ, add_assoc]

end

end Combined.Landmarks
