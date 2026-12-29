module

public import Decomp.Sector.Final

@[expose] public section

/-!
# At most one entry in each class

`choice cls p`: for each class `q`, independently, the entry `e` of `q` is chosen with probability `p e`, or no entry.
* `choice_tail`: a Bernstein inequality for `∑ c e (1_e - p e)`, without any condition on the number of entries of a class.
* `choice_var`: the second moment is at most `∑ p e (c e) ^ 2`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset ArcMarginals Realization.Slicing Decomp.Sector

noncomputable section

variable {E Q : Type} [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q]

/-- The random choice. -/
@[reducible] def choice (cls : E → Q) (p : E → ℝ) (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1) : FinProd where
  ι := Q
  Ω _ := Option E
  p q o := match o with
    | none => 1 - ∑ e, if cls e = q then p e else 0
    | some e => if cls e = q then p e else 0
  p_nonneg q o := by
    rcases o with _ | e
    · exact sub_nonneg.2 (h1 q)
    · simp only; split_ifs; exacts [h0 e, le_rfl]
  p_sum q := by rw [Fintype.sum_option]; simp

variable {cls : E → Q} {p : E → ℝ} {h0 : ∀ e, 0 ≤ p e} {h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1}

/-- The entry `e` is chosen. -/
def hit (cls : E → Q) (ω : Q → Option E) (e : E) : ℝ := if ω (cls e) = some e then 1 else 0

lemma hit01 (ω : Q → Option E) (e : E) : hit cls ω e = 0 ∨ hit cls ω e = 1 := by unfold hit; split_ifs <;> simp

/-- The centred weighted sum. -/
def csum (cls : E → Q) (p c : E → ℝ) (ω : Q → Option E) : ℝ := ∑ e, c e * (hit cls ω e - p e)

/-- The contribution of one class. -/
def part (cls : E → Q) (p c : E → ℝ) (q : Q) (o : Option E) : ℝ :=
  (∑ e, if cls e = q ∧ o = some e then c e else 0) - ∑ e, if cls e = q then p e * c e else 0

lemma csum_eq (c : E → ℝ) (ω : Q → Option E) : csum cls p c ω = ∑ q, part cls p c q (ω q) := by
  unfold csum part hit
  rw [sum_sub_distrib, sum_comm, sum_comm (s := (univ : Finset Q)) (t := (univ : Finset E)) (f := fun q e => if cls e = q then p e * c e else 0),
    ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _)]
  have : ∑ q, (if cls e = q ∧ ω q = some e then c e else 0) = if ω (cls e) = some e then c e else 0 := by
    rw [sum_eq_single (cls e) (fun q _ hq => if_neg fun h => hq h.1.symm) (by simp)]
    simp
  rw [this]
  split_ifs <;> ring

lemma part_none (c : E → ℝ) (q : Q) : part cls p c q none = -∑ e, if cls e = q then p e * c e else 0 := by
  simp [part]

lemma part_some (c : E → ℝ) (q : Q) {e : E} (h : cls e = q) :
    part cls p c q (some e) = c e - ∑ e, if cls e = q then p e * c e else 0 := by
  unfold part
  congr 1
  rw [sum_eq_single e (fun e' _ he => if_neg fun h' => he (Option.some.inj h'.2).symm) (by simp)]
  simp [h]

/-- The expectation of a function of the choice in one class. -/
lemma sum_choice (q : Q) (φ : Option E → ℝ) :
    ∑ o, (choice cls p h0 h1).p q o * φ o = φ none + ∑ e, if cls e = q then p e * (φ (some e) - φ none) else 0 := by
  rw [Fintype.sum_option]
  change (1 - ∑ e, if cls e = q then p e else 0) * φ none + ∑ e, (if cls e = q then p e else 0) * φ (some e) = _
  rw [sub_mul, one_mul, sum_mul, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun e _ => by split_ifs <;> ring

/-- Independence of the classes. -/
lemma expect_prod (P : FinProd) (φ : ∀ i, P.Ω i → ℝ) : P.expect (fun ω => ∏ i, φ i (ω i)) = ∏ i, ∑ a, P.p i a * φ i a := by
  unfold FinProd.expect FinProd.weight
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun ω _ => by rw [← prod_mul_distrib]

lemma part_mean (c : E → ℝ) (q : Q) : ∑ o, (choice cls p h0 h1).p q o * part cls p c q o = 0 := by
  rw [sum_choice, part_none]
  rw [sum_congr rfl fun e _ => show (if cls e = q then p e * (part cls p c q (some e) - -∑ e, if cls e = q then p e * c e else 0) else 0)
      = if cls e = q then p e * c e else 0 by
    split_ifs with h
    · rw [part_some c q h]; ring
    · rfl]
  ring

lemma part_exp {c : E → ℝ} (hc : ∀ e, |c e| ≤ 1) (q : Q) :
    ∑ o, (choice cls p h0 h1).p q o * Real.exp (part cls p c q o) ≤ Real.exp (∑ e, if cls e = q then p e * c e ^ 2 else 0) := by
  rw [sum_choice, part_none]
  set m := ∑ e, if cls e = q then p e * c e else 0 with hm
  have e1 : ∀ e, (if cls e = q then p e * (Real.exp (part cls p c q (some e)) - Real.exp (-m)) else 0)
      = Real.exp (-m) * if cls e = q then p e * (Real.exp (c e) - 1) else 0 := by
    intro e
    split_ifs with h
    · rw [part_some c q h, ← hm, sub_eq_add_neg (c e) m, Real.exp_add]; ring
    · simp
  rw [sum_congr rfl fun e _ => e1 e, ← mul_sum]
  have e2 : ∑ e, (if cls e = q then p e * (Real.exp (c e) - 1) else 0) ≤ m + ∑ e, if cls e = q then p e * c e ^ 2 else 0 := by
    rw [hm, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    split_ifs
    · have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hc e))).2
      have := mul_le_mul_of_nonneg_left this (h0 e)
      linarith
    · simp
  calc Real.exp (-m) + Real.exp (-m) * _ = Real.exp (-m) * (1 + ∑ e, if cls e = q then p e * (Real.exp (c e) - 1) else 0) := by ring
    _ ≤ Real.exp (-m) * Real.exp (m + ∑ e, if cls e = q then p e * c e ^ 2 else 0) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have := Real.add_one_le_exp (m + ∑ e, if cls e = q then p e * c e ^ 2 else 0)
        linarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma sum_classes (f : E → ℝ) : ∑ q, ∑ e, (if cls e = q then f e else 0) = ∑ e, f e := by
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [sum_ite_eq, if_pos (mem_univ _)]

lemma csum_smul (c : E → ℝ) (r : ℝ) (ω : Q → Option E) : csum cls p (fun e => r * c e) ω = r * csum cls p c ω := by
  unfold csum; rw [mul_sum]; exact sum_congr rfl fun e _ => by ring

/-- The Laplace transform. -/
lemma csum_exp {c : E → ℝ} (hc : ∀ e, |c e| ≤ 1) :
    (choice cls p h0 h1).expect (fun ω => Real.exp (csum cls p c ω)) ≤ Real.exp (∑ e, p e * c e ^ 2) := by
  have e1 : (fun ω : (choice cls p h0 h1).Outcome => Real.exp (csum cls p c ω)) = fun ω => ∏ q, Real.exp (part cls p c q (ω q)) := by
    funext ω; rw [csum_eq, Real.exp_sum]
  rw [e1, expect_prod (choice cls p h0 h1) fun q o => Real.exp (part cls p c q o), ← sum_classes (cls := cls), Real.exp_sum]
  exact prod_le_prod₀ (fun q _ => sum_nonneg fun o _ => mul_nonneg ((choice cls p h0 h1).p_nonneg q o) (Real.exp_pos _).le)
    fun q _ => part_exp hc q

/-- **Tail bound.** -/
theorem choice_tail {c : E → ℝ} {V t : ℝ} (V0 : 0 < V) (t0 : 0 ≤ t) (hV : ∑ e, p e * c e ^ 2 ≤ V) (hc : ∀ e, |c e| * t ≤ 2 * V) :
    (choice cls p h0 h1).prob (fun ω => t ≤ |csum cls p c ω|) ≤ 2 * Real.exp (-(t ^ 2 / (4 * V))) := by
  set P := choice cls p h0 h1 with hP
  set r := t / (2 * V) with hr
  have r0 : 0 ≤ r := by positivity
  have side : ∀ s : ℝ, |s| = r → P.expect (fun ω => Real.exp (s * csum cls p c ω)) ≤ Real.exp (r ^ 2 * V) := by
    intro s hs
    have h2 := csum_exp (cls := cls) (p := p) (h0 := h0) (h1 := h1) (c := fun e => s * c e) fun e => by
      rw [abs_mul, hs, hr, div_mul_eq_mul_div, div_le_one (by positivity), mul_comm]; exact hc e
    simp only [csum_smul] at h2
    refine h2.trans (Real.exp_le_exp.2 ?_)
    have : ∑ e, p e * (s * c e) ^ 2 = r ^ 2 * ∑ e, p e * c e ^ 2 := by
      rw [mul_sum, ← hs, sq_abs]; exact sum_congr rfl fun e _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hV (sq_nonneg _)
  have key : P.prob (fun ω => t ≤ |csum cls p c ω|) * Real.exp (r * t) ≤ 2 * Real.exp (r ^ 2 * V) := by
    have a1 := side r (abs_of_nonneg r0)
    have a2 := side (-r) (by rw [abs_neg, abs_of_nonneg r0])
    refine le_trans ?_ ((add_le_add a1 a2).trans_eq (by ring))
    classical
    rw [P.prob_eq, sum_mul]
    unfold FinProd.expect
    rw [← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have w := P.weight_nonneg ω
    rw [← mul_add]
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ w
      rcases le_abs.1 h with h | h
      · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h r0)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h r0)).trans ?_
        rw [mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [zero_mul]; positivity
  have e1 : 2 * Real.exp (-(t ^ 2 / (4 * V))) * Real.exp (r * t) = 2 * Real.exp (r ^ 2 * V) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [hr]; field_simp; ring
  rw [← e1] at key
  exact le_of_mul_le_mul_right key (Real.exp_pos _)

lemma part_sq (c : E → ℝ) (q : Q) :
    ∑ o, (choice cls p h0 h1).p q o * part cls p c q o ^ 2 ≤ ∑ e, if cls e = q then p e * c e ^ 2 else 0 := by
  rw [sum_choice, part_none]
  set m := ∑ e, if cls e = q then p e * c e else 0 with hm
  have e1 : ∑ e, (if cls e = q then p e * (part cls p c q (some e) ^ 2 - (-m) ^ 2) else 0)
      = (∑ e, if cls e = q then p e * c e ^ 2 else 0) - 2 * m * m := by
    conv_rhs => rw [hm]
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [← hm]
    split_ifs with h
    · rw [part_some c q h, ← hm]; ring
    · simp
  rw [e1]
  nlinarith [sq_nonneg m]

/-- **Second moment.** -/
theorem choice_var (c : E → ℝ) : (choice cls p h0 h1).expect (fun ω => csum cls p c ω ^ 2) ≤ ∑ e, p e * c e ^ 2 := by
  set P := choice cls p h0 h1 with hP
  have e1 : (fun ω : P.Outcome => csum cls p c ω ^ 2) = fun ω => ∑ q, ∑ q', part cls p c q (ω q) * part cls p c q' (ω q') := by
    funext ω; rw [csum_eq, sq, sum_mul_sum]
  rw [e1, expect_sum]
  rw [← sum_classes (cls := cls)]
  refine sum_le_sum fun q _ => ?_
  rw [expect_sum, sum_eq_single q]
  · refine le_trans (le_of_eq ?_) (part_sq (h0 := h0) (h1 := h1) c q)
    rw [← ExpectTools.expect_coord P q fun o => part cls p c q o ^ 2]
    exact P.expect_congr fun ω => (sq _).symm
  · intro q' _ hq
    have := ExpectTools.expect_indep P q (fun o => part cls p c q o) (fun ω => part cls p c q' (ω q')) fun ω a => by
      simp only [Function.update_of_ne hq]
    rw [this, part_mean, zero_mul]
  · simp

lemma csum_mean (c : E → ℝ) : (choice cls p h0 h1).expect (fun ω => csum cls p c ω) = 0 := by
  have e1 : (fun ω : (choice cls p h0 h1).Outcome => csum cls p c ω) = fun ω => ∑ q, part cls p c q (ω q) := by
    funext ω; rw [csum_eq]
  rw [e1, expect_sum]
  exact sum_eq_zero fun q _ => (ExpectTools.expect_coord (choice cls p h0 h1) q fun o => part cls p c q o).trans (part_mean c q)

end

end Decomp.Thin
