module

public import ArcMarginals.Realization.RoutingMain.Smallness
public import ArcMarginals.Realization.Families.Mixing

@[expose] public section

/-!
# Balls, the matrix families, and masses of words
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Families

open Finset ArcMarginals Toolbox Toolbox.Skel Toolbox.Paths Realization.Network Realization.RoutingMain
  Realization.System

open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Balls -/

/-- At distance at most `r` in `Γ`. -/
def Near (Γ : SimpleGraph ι) (r : ℕ) (x y : ι) : Prop := ∃ w : Γ.Walk x y, w.length ≤ r

noncomputable def ball (Γ : SimpleGraph ι) (r : ℕ) (x : ι) : Finset ι := univ.filter fun y => Near Γ r x y

variable {Γ : SimpleGraph ι} {r s : ℕ} {x y z : ι}

lemma mem_ball : y ∈ ball Γ r x ↔ Near Γ r x y := by simp [ball]

lemma Near.refl (Γ : SimpleGraph ι) (r : ℕ) (x : ι) : Near Γ r x x := ⟨.nil, by simp⟩

lemma Near.symm (h : Near Γ r x y) : Near Γ r y x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by simpa using hw⟩

lemma Near.trans (h : Near Γ r x y) (h' : Near Γ s y z) : Near Γ (r + s) x z := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  exact ⟨w.append w', by rw [SimpleGraph.Walk.length_append]; omega⟩

lemma Near.mono (h : Near Γ r x y) (hr : r ≤ s) : Near Γ s x y := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.trans hr⟩

lemma Near.step (h : x = y ∨ Γ.Adj x y) : Near Γ 1 x y := by
  rcases h with rfl | h
  · exact Near.refl _ _ _
  · exact ⟨.cons h .nil, by simp⟩

lemma card_ball {Δ : ℕ} (deg : ∀ x, (univ.filter fun y => Γ.Adj x y).card ≤ Δ) :
    ∀ r x, (ball Γ r x).card ≤ (Δ + 1) ^ r := by
  intro r
  induction r with
  | zero =>
    intro x
    refine le_trans (card_le_card (t := {x}) fun y hy => ?_) (by simp)
    obtain ⟨w, hw⟩ := mem_ball.1 hy
    exact mem_singleton.2 (w.eq_of_length_eq_zero (by omega)).symm
  | succ r ih =>
    intro x
    have sub : ball Γ (r + 1) x ⊆ {x} ∪ (univ.filter fun y => Γ.Adj x y).biUnion (ball Γ r) := by
      intro z hz
      obtain ⟨w, hw⟩ := mem_ball.1 hz
      cases w with
      | nil => exact mem_union_left _ (mem_singleton_self _)
      | cons h w =>
        refine mem_union_right _ (mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, h⟩, mem_ball.2 ⟨w, ?_⟩⟩)
        rw [SimpleGraph.Walk.length_cons] at hw
        omega
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    have h1 := card_biUnion_le_card_mul (univ.filter fun y => Γ.Adj x y) (ball Γ r) _ fun y _ => ih y
    have h2 := Nat.mul_le_mul_right ((Δ + 1) ^ r) (deg x)
    have h3 : 1 ≤ (Δ + 1) ^ r := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [card_singleton, pow_succ, Nat.mul_add, mul_one, Nat.mul_comm ((Δ + 1) ^ r) Δ]
    omega

/-! ## The family -/

variable {k : ℕ}

/-- The walk of the sector between the levels `0` and `1`, and back. -/
noncomputable def Q0 (lev : ι → ZMod k) (P : ι → ι → ℝ) (x y : ι) : ℝ :=
  if lev x = 0 ∧ lev y = 1 then P x y else if lev x = 1 ∧ lev y = 0 then P y x else 0

noncomputable def fam (lev : ι → ZMod k) (P : ι → ι → ℝ) : Fin 3 → ι → ι → ℝ :=
  ![P, fun x y => P y x, Q0 lev P]

def ftr : Fin 3 → Fin 3 := ![1, 0, 2]

variable {lev : ι → ZMod k} {P : ι → ι → ℝ}

lemma fam0 : fam lev P 0 = P := rfl
lemma fam2 : fam lev P 2 = Q0 lev P := rfl

/-- What is used of `P` below. -/
structure Walk3 (lev : ι → ZMod k) (P : ι → ι → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y = 1
  col : ∀ y, ∑ x, P x y = 1
  step : ∀ x y, P x y ≠ 0 → lev y = lev x + 1
  two : (1 : ZMod k) ≠ 0

variable (W : Walk3 lev P)
include W

lemma Walk3.stoch : Stoch P := ⟨W.nonneg, W.row⟩

lemma Walk3.stochT : Stoch (fun x y => P y x) := ⟨fun x y => W.nonneg y x, W.col⟩

lemma Q0_nonneg (x y : ι) : 0 ≤ Q0 lev P x y := by
  unfold Q0
  split_ifs
  exacts [W.nonneg _ _, W.nonneg _ _, le_rfl]

lemma Q0_le (x y : ι) : Q0 lev P x y ≤ P x y + P y x := by
  have h1 := W.nonneg x y
  have h2 := W.nonneg y x
  unfold Q0
  split_ifs <;> linarith

lemma Q0_symm (x y : ι) : Q0 lev P x y = Q0 lev P y x := by
  unfold Q0
  by_cases a : lev x = 0 ∧ lev y = 1
  · have b : ¬ (lev y = 0 ∧ lev x = 1) := fun b => W.two (a.2.symm.trans b.1)
    rw [if_pos a, if_neg b, if_pos ⟨a.2, a.1⟩]
  · by_cases b : lev x = 1 ∧ lev y = 0
    · rw [if_neg a, if_pos b, if_pos ⟨b.2, b.1⟩]
    · rw [if_neg a, if_neg b, if_neg fun c => b ⟨c.2, c.1⟩, if_neg fun c => a ⟨c.2, c.1⟩]

lemma Q0_row_V0 {x : ι} (hx : lev x = 0) (y : ι) : Q0 lev P x y = P x y := by
  unfold Q0
  by_cases c : lev y = 1
  · rw [if_pos ⟨hx, c⟩]
  · rw [if_neg fun h => c h.2, if_neg fun h => W.two (h.1.symm.trans hx)]
    by_contra h
    exact c (by rw [W.step x y (Ne.symm h), hx, zero_add])

lemma Q0_row_V1 {x : ι} (hx : lev x = 1) (y : ι) : Q0 lev P x y = P y x := by
  unfold Q0
  rw [if_neg fun h => W.two (hx.symm.trans h.1)]
  by_cases c : lev y = 0
  · rw [if_pos ⟨hx, c⟩]
  · rw [if_neg fun h => c h.2]
    by_contra h
    refine c ?_
    have e := W.step y x (Ne.symm h)
    rw [hx] at e
    exact add_right_cancel (e.symm.trans (zero_add 1).symm)

lemma mats : Mats (fam lev P) ftr := by
  have nn : ∀ i x y, 0 ≤ fam lev P i x y := by
    intro i x y
    fin_cases i
    exacts [W.nonneg _ _, W.nonneg _ _, Q0_nonneg W _ _]
  refine ⟨nn, fun i x => ?_, fun i x y => ?_, fun i => by fin_cases i <;> rfl⟩
  · fin_cases i
    · exact (W.row x).le
    · exact (W.col x).le
    · show ∑ y, Q0 lev P x y ≤ 1
      by_cases h0 : lev x = 0
      · rw [sum_congr rfl fun y _ => Q0_row_V0 W h0 y]
        exact (W.row x).le
      by_cases h1 : lev x = 1
      · rw [sum_congr rfl fun y _ => Q0_row_V1 W h1 y]
        exact (W.col x).le
      refine le_trans (sum_eq_zero fun y _ => ?_).le zero_le_one
      unfold Q0
      rw [if_neg fun h => h0 h.1, if_neg fun h => h1 h.1]
  · fin_cases i
    · rfl
    · rfl
    · exact Q0_symm W x y

/-! ## Words -/

omit W

variable {κ : Type} [Fintype κ] {U : κ → ι → ι → ℝ} {tr : κ → κ}

lemma op_add (l : List κ) (f g : ι → ℝ) (x : ι) : op U l (fun y => f y + g y) x = op U l f x + op U l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons k l ih =>
    change ∑ y, U k x y * op U l _ y = (∑ y, U k x y * op U l f y) + ∑ y, U k x y * op U l g y
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by rw [ih y, mul_add]

lemma op_lin (l : List κ) (g : ι → ℝ) (x : ι) : ∑ w, op U l (indS {w}) x * g w = op U l g x := by
  induction l generalizing x with
  | nil =>
    change ∑ w, indS {w} x * g w = g x
    simp [indS, sum_ite_eq]
  | cons k l ih =>
    change ∑ w, (∑ y, U k x y * op U l (indS {w}) y) * g w = ∑ y, U k x y * op U l g y
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← ih y, mul_sum]
    exact sum_congr rfl fun w _ => by ring

lemma op_mono (hU : Mats U tr) {f g : ι → ℝ} (h : ∀ x, f x ≤ g x) (l : List κ) (x : ι) :
    op U l f x ≤ op U l g x := by
  induction l generalizing x with
  | nil => exact h x
  | cons k l ih => exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hU.nonneg _ _ _)

/-- Words of length at least `h` put mass at most `c` on `S`. -/
def Mass (U : κ → ι → ι → ℝ) (h : ℕ) (S : Finset ι) (c : ℝ) : Prop :=
  ∀ l : List κ, h ≤ l.length → ∀ x, op U l (indS S) x ≤ c

lemma mass_of_eq (hU : Mats U tr) {h : ℕ} {S : Finset ι} {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ l : List κ, l.length = h → ∀ x, op U l (indS S) x ≤ c) : Mass U h S c := by
  intro l hl x
  rw [← List.take_append_drop (l.length - h) l, op_append]
  exact op_le hU hc (H _ (by rw [List.length_drop]; omega)) _ x

lemma mass_subset (hU : Mats U tr) {h : ℕ} {S T T' : Finset ι} {c c' : ℝ} (sub : T' ⊆ S ∪ T)
    (H : Mass U h S c) (H' : Mass U h T c') : Mass U h T' (c + c') := by
  intro l hl x
  refine le_trans ?_ (add_le_add (H l hl x) (H' l hl x))
  rw [← op_add]
  refine op_mono hU (fun y => ?_) l x
  unfold indS
  by_cases a : y ∈ T'
  · rcases mem_union.1 (sub a) with b | b
    · rw [if_pos a, if_pos b]; split_ifs <;> norm_num
    · rw [if_pos a, if_pos b]; split_ifs <;> norm_num
  · rw [if_neg a]; split_ifs <;> norm_num

end Realization.Families
