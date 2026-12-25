module

public import ArcMarginals.Common.Hypercube

@[expose] public section

/-!
# The edge isoperimetric inequality of the hypercube
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ArcMarginals

open Finset Real SimpleGraph

/-- Edge isoperimetry: `|∂S| ≥ |S| (n - log₂ |S|)`, where `|∂S|` counts the adjacent pairs `(u, v)` with `u ∈ S`, `v ∉ S`. -/
def EdgeIso : Prop :=
  ∀ n : ℕ, ∀ S : Finset (V n),
    (S.card : ℝ) * (n - Real.logb 2 S.card) ≤
      ((univ.filter (fun p : V n × V n => p.1 ∈ S ∧ p.2 ∉ S ∧ (Q n).Adj p.1 p.2)).card : ℝ)

/-- `H₂(p) ≥ 2p` on `[0, 1/2]` (natural logarithm), by concavity. -/
lemma two_mul_log_two_le_binEntropy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    2 * p * log 2 ≤ binEntropy p := by
  have hc := Real.strictConcave_binEntropy.concaveOn
  have h := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (2⁻¹ : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (0 : ℝ) ≤ 1 - 2 * p by linarith) (show (0 : ℝ) ≤ 2 * p by linarith) (by ring)
  have hp : (1 - 2 * p) • (0 : ℝ) + (2 * p) • (2⁻¹ : ℝ) = p := by
    simp only [smul_eq_mul]; ring
  rw [hp] at h
  simp only [smul_eq_mul, binEntropy_zero, binEntropy_two_inv, mul_zero, zero_add] at h
  linarith

lemma xlogx_split {x s : ℝ} (hs : s ≠ 0) : x * log x = x * log (x / s) + x * log s := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_div hx hs]; ring

/-- For `0 ≤ a ≤ b`: `a log a + b log b + 2 a log 2 ≤ (a + b) log (a + b)`. -/
lemma key_ineq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * log a + b * log b + 2 * a * log 2 ≤ (a + b) * log (a + b) := by
  rcases eq_or_lt_of_le (add_nonneg ha (ha.trans hab) : 0 ≤ a + b) with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp
  have hs0 : a + b ≠ 0 := hs.ne'
  have hp0 : 0 ≤ a / (a + b) := div_nonneg ha hs.le
  have hp1 : a / (a + b) ≤ 1 / 2 := by
    rw [div_le_iff₀ hs]; linarith
  have h1p : b / (a + b) = 1 - a / (a + b) := by
    field_simp; ring
  have hH := two_mul_log_two_le_binEntropy hp0 hp1
  have hbin : binEntropy (a / (a + b)) = -(a / (a + b) * log (a / (a + b))) -
      (1 - a / (a + b)) * log (1 - a / (a + b)) := by
    simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog]; ring
  rw [hbin] at hH
  rw [xlogx_split (x := a) hs0, xlogx_split (x := b) hs0, h1p]
  have hap : a = a / (a + b) * (a + b) := by field_simp
  have hbp : b = (1 - a / (a + b)) * (a + b) := by field_simp; ring
  set p := a / (a + b)
  set s := a + b
  have e1 : a * log p + a * log s + (b * log (1 - p) + b * log s) + 2 * a * log 2 =
      s * (p * log p + (1 - p) * log (1 - p) + 2 * p * log 2) + s * log s := by
    rw [hap, hbp]; ring
  rw [e1]
  have : s * (p * log p + (1 - p) * log (1 - p) + 2 * p * log 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith)
  linarith

/-- The same in base 2. -/
lemma key_ineq_logb {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * logb 2 a + b * logb 2 b + 2 * a ≤ (a + b) * logb 2 (a + b) := by
  have h := key_ineq ha hab
  have hl : 0 < log 2 := log_pos (by norm_num)
  simp only [logb]
  rw [← sub_nonneg]
  have : (a + b) * (log (a + b) / log 2) - (a * (log a / log 2) + b * (log b / log 2) + 2 * a) =
      ((a + b) * log (a + b) - (a * log a + b * log b + 2 * a * log 2)) / log 2 := by
    field_simp
  rw [this]
  exact div_nonneg (by linarith) hl.le

section Split

variable {n : ℕ}

/-- The number of adjacent pairs `(u, v)` with `u ∈ S`, `v ∉ S`. -/
def bd (S : Finset (V n)) : ℕ :=
  (univ.filter (fun p : V n × V n => p.1 ∈ S ∧ p.2 ∉ S ∧ (Q n).Adj p.1 p.2)).card

/-- The half of `S` with first coordinate `b`, seen in `Q_n`. -/
def half (b : Bool) (S : Finset (V (n + 1))) : Finset (V n) :=
  univ.filter (fun x => Hypercube.cb b x ∈ S)

lemma mem_half {b : Bool} {S : Finset (V (n + 1))} {x : V n} :
    x ∈ half b S ↔ Hypercube.cb b x ∈ S := by simp [half]

lemma sum_V_succ {M : Type*} [AddCommMonoid M] (g : V (n + 1) → M) :
    ∑ u, g u = ∑ x, g (Hypercube.cb true x) + ∑ x, g (Hypercube.cb false x) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma adj_cb_same (b : Bool) (x y : V n) :
    (Q (n + 1)).Adj (Hypercube.cb b x) (Hypercube.cb b y) ↔ (Q n).Adj x y := by
  rw [Hypercube.Q_adj_cb]; simp; rfl

lemma adj_cb_ne {b b' : Bool} (h : b ≠ b') (x y : V n) :
    (Q (n + 1)).Adj (Hypercube.cb b x) (Hypercube.cb b' y) ↔ x = y := by
  rw [Hypercube.Q_adj_cb]; simp [h, hammingDist_eq_zero]

lemma card_eq_sum (S : Finset (V n)) : S.card = ∑ u, if u ∈ S then 1 else 0 := by
  simp

lemma card_split (S : Finset (V (n + 1))) :
    S.card = (half true S).card + (half false S).card := by
  rw [card_eq_sum, card_eq_sum (half true S), card_eq_sum (half false S), sum_V_succ]
  simp only [mem_half]

lemma bd_eq_sum (S : Finset (V n)) :
    bd S = ∑ u, ∑ v, if u ∈ S ∧ v ∉ S ∧ (Q n).Adj u v then 1 else 0 := by
  rw [bd, Finset.card_filter, Fintype.sum_prod_type]

lemma sdiff_card_eq_sum (A B : Finset (V n)) :
    (A \ B).card = ∑ x, if x ∈ A ∧ x ∉ B then 1 else 0 := by
  rw [card_eq_sum]; simp only [Finset.mem_sdiff]

lemma cross_sum (A B : Finset (V n)) (x : V n) :
    (∑ y, if x ∈ A ∧ y ∉ B ∧ x = y then 1 else 0) = if x ∈ A ∧ x ∉ B then 1 else 0 := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

lemma bd_split (S : Finset (V (n + 1))) :
    bd S = bd (half true S) + bd (half false S) + (half true S \ half false S).card +
      (half false S \ half true S).card := by
  rw [bd_eq_sum, bd_eq_sum, bd_eq_sum, sdiff_card_eq_sum, sdiff_card_eq_sum, sum_V_succ]
  simp only [sum_V_succ, adj_cb_same, adj_cb_ne (show true ≠ false by decide),
    adj_cb_ne (show false ≠ true by decide), ← mem_half, cross_sum, Finset.sum_add_distrib]
  ring

end Split

/-- The isoperimetric inequality, in terms of `bd`. -/
lemma edgeIso_bd : ∀ n : ℕ, ∀ S : Finset (V n), (S.card : ℝ) * (n - logb 2 S.card) ≤ bd S := by
  intro n
  induction n with
  | zero =>
    intro S
    have hS : S.card ≤ 1 := by
      calc S.card ≤ (univ : Finset (V 0)).card := card_le_univ S
        _ = 1 := by simp
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h | h <;> rw [h] <;> simp
  | succ n ih =>
    intro S
    have h1 := ih (half true S)
    have h0 := ih (half false S)
    rw [bd_split, card_split]
    set A1 := half true S
    set A0 := half false S
    have hT1 : (A1.card : ℝ) - A0.card ≤ (A1 \ A0).card := by
      have e := card_sdiff_add_card_inter A1 A0
      have : (A1 ∩ A0).card ≤ A0.card := card_le_card inter_subset_right
      have e' : ((A1 \ A0).card : ℝ) + (A1 ∩ A0).card = A1.card := by exact_mod_cast e
      have : ((A1 ∩ A0).card : ℝ) ≤ A0.card := by exact_mod_cast this
      linarith
    have hT0 : (A0.card : ℝ) - A1.card ≤ (A0 \ A1).card := by
      have e := card_sdiff_add_card_inter A0 A1
      have : (A0 ∩ A1).card ≤ A1.card := card_le_card inter_subset_right
      have e' : ((A0 \ A1).card : ℝ) + (A0 ∩ A1).card = A0.card := by exact_mod_cast e
      have : ((A0 ∩ A1).card : ℝ) ≤ A1.card := by exact_mod_cast this
      linarith
    push_cast
    set b : ℝ := (A1.card : ℝ)
    set a : ℝ := (A0.card : ℝ)
    have ha : 0 ≤ a := Nat.cast_nonneg _
    have hb : 0 ≤ b := Nat.cast_nonneg _
    have hc1 : (0 : ℝ) ≤ (A1 \ A0).card := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ (A0 \ A1).card := Nat.cast_nonneg _
    rcases le_total a b with hab | hab
    · have k := key_ineq_logb ha hab
      rw [add_comm a b] at k
      nlinarith
    · have k := key_ineq_logb hb hab
      nlinarith

theorem edgeIso_proved : EdgeIso := fun n S => edgeIso_bd n S

end ArcMarginals
