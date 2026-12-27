module

public import ArcMarginals.Common.FiniteProbability
public import Jackson.Expander

/-! # Random sparse subgraphs -/

@[expose] public section

namespace Jackson
open Finset Real ArcMarginals

/-- Independent coins with probability `p`. -/
noncomputable def coins (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FinProd where
  ι := ι
  Ω := fun _ => Bool
  p := fun _ a => if a then p else 1 - p
  p_nonneg := fun _ a => by split_ifs <;> linarith
  p_sum := fun _ => by simp

section Coins
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)

/-- Number of successes in `A`. -/
def hits (A : Finset ι) (ω : ι → Bool) : ℕ := (A.filter fun i => ω i = true).card

lemma mgf_hits (A : Finset ι) (t : ℝ) :
    (coins ι p h0 h1).expect (fun ω => exp (t * hits A ω)) ≤ exp (A.card * (p * (exp t - 1))) := by
  classical
  have e1 : ∀ ω : ι → Bool, exp (t * hits A ω) = ∏ i, if i ∈ A ∧ ω i = true then exp t else 1 := fun ω => by
    rw [prod_ite, prod_const, prod_const_one, mul_one, mul_comm, exp_nat_mul]
    have : (univ.filter fun i => i ∈ A ∧ ω i = true) = A.filter fun i => ω i = true := by ext; simp
    rw [this]; rfl
  have e2 : (coins ι p h0 h1).expect (fun ω => exp (t * hits A ω)) =
      ∏ i, ∑ a : Bool, (if a then p else 1 - p) * (if i ∈ A ∧ a = true then exp t else 1) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [prod_mul_distrib]
    exact congrArg ((coins ι p h0 h1).weight ω * ·) (e1 ω)
  rw [e2]
  have e3 : ∀ i, ∑ a : Bool, (if a then p else 1 - p) * (if i ∈ A ∧ a = true then exp t else 1) ≤
      if i ∈ A then exp (p * (exp t - 1)) else 1 := fun i => by
    rw [Fintype.sum_bool]
    by_cases h : i ∈ A
    · simp only [h, true_and, if_true]
      have := add_one_le_exp (p * (exp t - 1))
      simp; linarith
    · simp [h]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => ?_) fun i _ => e3 i).trans (le_of_eq ?_)
  · refine mul_nonneg ?_ (by split_ifs <;> positivity)
    split_ifs <;> linarith
  · rw [prod_ite_mem, univ_inter, prod_const, ← exp_nat_mul]

lemma markov (P : FinProd) (f : P.Outcome → ℝ) (hf : ∀ ω, 0 ≤ f ω) (c : ℝ) (hc : 0 < c) (A : P.Outcome → Prop)
    (h : ∀ ω, A ω → c ≤ f ω) : P.prob A ≤ P.expect f / c := by
  classical
  rw [le_div_iff₀ hc, P.prob_eq, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  split_ifs with hA
  · exact mul_le_mul_of_nonneg_left (h ω hA) (P.weight_nonneg ω)
  · rw [zero_mul]; exact mul_nonneg (P.weight_nonneg ω) (hf ω)

lemma upper_tail (A : Finset ι) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    (coins ι p h0 h1).prob (fun ω => a ≤ hits A ω) ≤ exp (A.card * (p * (exp t - 1)) - t * a) := by
  refine (markov (coins ι p h0 h1) (fun ω : ι → Bool => exp (t * hits A ω)) (fun _ => (exp_pos _).le) (exp (t * a)) (exp_pos _) (fun ω : ι → Bool => a ≤ hits A ω)
    fun ω h => exp_le_exp.2 (mul_le_mul_of_nonneg_left h ht)).trans ?_
  rw [exp_sub]
  exact div_le_div_of_nonneg_right (mgf_hits h0 h1 A t) (exp_pos _).le

lemma lower_tail (A : Finset ι) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    (coins ι p h0 h1).prob (fun ω => (hits A ω : ℝ) ≤ a) ≤ exp (A.card * (p * (exp (-t) - 1)) + t * a) := by
  refine (markov (coins ι p h0 h1) (fun ω : ι → Bool => exp (-t * hits A ω)) (fun _ => (exp_pos _).le) (exp (-t * a)) (exp_pos _) (fun ω : ι → Bool => (hits A ω : ℝ) ≤ a)
    fun ω h => exp_le_exp.2 (mul_le_mul_of_nonpos_left h (by linarith))).trans ?_
  have : exp (A.card * (p * (exp (-t) - 1)) + t * a) = exp (A.card * (p * (exp (-t) - 1))) / exp (-t * a) := by
    rw [← exp_sub]; congr 1; ring
  rw [this]
  exact div_le_div_of_nonneg_right (mgf_hits h0 h1 A (-t)) (exp_pos _).le

lemma deviation (A : Finset ι) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (coins ι p h0 h1).prob (fun ω => ¬ |(hits A ω : ℝ) - A.card * p| ≤ 2 * δ * (A.card * p)) ≤
      2 * exp (-(δ ^ 2 * (A.card * p))) := by
  set μ := A.card * p with hμ
  have μ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) h0
  have b1 := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := δ) (by rw [abs_of_nonneg hδ]; exact hδ1))).2
  have b2 := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -δ) (by rw [abs_neg, abs_of_nonneg hδ]; exact hδ1))).2
  have t1 := upper_tail h0 h1 A hδ (μ + 2 * δ * μ)
  have t2 := lower_tail h0 h1 A hδ (μ - 2 * δ * μ)
  refine ((coins ι p h0 h1).prob_mono (B := fun ω => μ + 2 * δ * μ ≤ hits A ω ∨ (hits A ω : ℝ) ≤ μ - 2 * δ * μ)
    fun ω h => ?_).trans ((ProbTools.prob_or_le _ _ _).trans ?_)
  · rw [not_le, lt_abs] at h
    rcases h with h | h
    · left; linarith
    · right; linarith
  · rw [two_mul (exp _)]
    refine add_le_add (t1.trans (exp_le_exp.2 ?_)) (t2.trans (exp_le_exp.2 ?_))
    · rw [← mul_assoc, ← hμ]; nlinarith
    · rw [← mul_assoc, ← hμ]; nlinarith

end Coins

section Good
variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The sampled graph. -/
def sub (B : Q → Q → Prop) (ω : Q × Q → Bool) (x y : Q) : Prop := B x y ∧ ω (x, y) = true

open Classical in
/-- Indicator matrix. -/
noncomputable def ind (a : Q → Q → Prop) (x y : Q) : ℝ := if a x y then 1 else 0

open Classical in
/-- Properties of a typical sparse subgraph of mean degree `q`. -/
structure Good (a : Q → Q → Prop) (q δ h N₀ : ℝ) (K : ℕ) : Prop where
  row : ∀ x, |((univ.filter fun y => a x y).card : ℝ) - q| ≤ δ * q
  col : ∀ y, |((univ.filter fun x => a x y).card : ℝ) - q| ≤ δ * q
  exp : ∀ S T : Finset Q, S.card + T.card ≤ Fintype.card Q → h * q * (S.card + T.card) ≤ bdry (ind a) S T
  sparse : ∀ S T : Finset Q, (S.card : ℝ) ≤ N₀ → (T.card : ℝ) ≤ N₀ →
    ((S ×ˢ T).filter fun z => a z.1 z.2).card ≤ K * (S.card + T.card)

lemma sum_pow_pairs (r : ℝ) : ∑ z : Finset Q × Finset Q, r ^ (z.1.card + z.2.card) = (1 + r) ^ (2 * Fintype.card Q) := by
  have h : ∑ S : Finset Q, r ^ S.card = (1 + r) ^ Fintype.card Q := by
    have := Finset.sum_pow_mul_eq_add_pow r 1 (univ : Finset Q)
    simp only [one_pow, mul_one, powerset_univ, card_univ] at this
    rw [this, add_comm]
  simp only [pow_add, Fintype.sum_prod_type]
  rw [← sum_mul_sum, h]; ring

lemma union_pairs (P : FinProd) (A : Finset Q → Finset Q → P.Outcome → Prop) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : 2 * (Fintype.card Q) * r ≤ 1) (h0 : ∀ ω, ¬ A ∅ ∅ ω)
    (h : ∀ S T, 0 < S.card + T.card → P.prob (A S T) ≤ r ^ (S.card + T.card)) :
    P.prob (fun ω => ∃ S T, A S T ω) ≤ 4 * (Fintype.card Q) * r := by
  classical
  let U : Finset (Finset Q × Finset Q) := univ.erase (∅, ∅)
  refine (P.prob_mono (B := fun ω => ∃ z ∈ U, A z.1 z.2 ω) ?_).trans ((ProbTools.prob_exists_le P U fun z => A z.1 z.2).trans ?_)
  · rintro ω ⟨S, T, hA⟩
    refine ⟨(S, T), mem_erase.2 ⟨fun e => ?_, mem_univ _⟩, hA⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact h0 ω hA
  · have h1 : ∑ z ∈ U, P.prob (A z.1 z.2) ≤ ∑ z ∈ U, r ^ (z.1.card + z.2.card) := by
      refine sum_le_sum fun z hz => h _ _ ?_
      by_contra hc
      have h2 : z.1.card = 0 ∧ z.2.card = 0 := by omega
      exact (mem_erase.1 hz).1 (Prod.ext (card_eq_zero.1 h2.1) (card_eq_zero.1 h2.2))
    refine h1.trans ?_
    have h2 : ∑ z ∈ U, r ^ (z.1.card + z.2.card) = (1 + r) ^ (2 * Fintype.card Q) - 1 := by
      rw [← sum_pow_pairs, ← sum_erase_add _ _ (mem_univ ((∅, ∅) : Finset Q × Finset Q))]; simp [U]
    rw [h2]
    have h3 : (1 + r) ^ (2 * Fintype.card Q) ≤ exp (2 * (Fintype.card Q) * r) := by
      have := pow_le_pow_left₀ (by linarith) (add_one_le_exp r) (2 * Fintype.card Q)
      rw [← exp_nat_mul] at this
      push_cast at this
      rwa [add_comm] at this
    have hx : 0 ≤ 2 * (Fintype.card Q) * r := by positivity
    have h4 := (abs_le.1 (abs_exp_sub_one_le (x := 2 * (Fintype.card Q) * r) (by rwa [abs_of_nonneg hx]))).2
    rw [abs_of_nonneg hx] at h4
    linarith

set_option maxHeartbeats 1600000 in
/-- A random sparse subgraph is good with high probability. -/
theorem prob_good (B : Q → Q → Prop) (hu : 2 ≤ Fintype.card Q) {Δ p δ₁ N₀ : ℝ} {K : ℕ} (hΔ : 0 < Δ) (h0 : 0 < p) (h1 : p ≤ 1)
    (hδ0 : 0 ≤ δ₁) (hδ1 : δ₁ ≤ 1 / 4)
    (row : ∀ x, |((univ.filter fun y => (by classical exact decide (B x y)) = true).card : ℝ) - Δ| ≤ δ₁ * Δ)
    (col : ∀ y, |((univ.filter fun x => (by classical exact decide (B x y)) = true).card : ℝ) - Δ| ≤ δ₁ * Δ)
    (hexp : ∀ S T : Finset Q, S.card + T.card ≤ Fintype.card Q → Δ * (S.card + T.card) ≤ 6 * bdry (ind B) S T)
    (n1 : 8 * log (Fintype.card Q) ≤ δ₁ ^ 2 * (p * Δ)) (n2 : 384 * log (Fintype.card Q) ≤ p * Δ)
    (hN : 0 < N₀) (n3 : 4 * log (Fintype.card Q) + 1 ≤ K * log (1 / (N₀ * p))) (hNp : N₀ * p ≤ 1) :
    (coins (Q × Q) p h0.le h1).prob (fun ω => ¬ Good (sub B ω) (p * Δ) (5 * δ₁) (1 / 12) N₀ K) ≤
      12 / (Fintype.card Q : ℝ) ^ 3 := by
  classical
  set u := Fintype.card Q
  set q := p * Δ with hq
  have q0 : 0 < q := mul_pos h0 hΔ
  have u0 : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have u2 : (2:ℝ) ≤ u := by exact_mod_cast hu
  set P := coins (Q × Q) p h0.le h1
  set r := exp (-(4 * log u)) with hr
  have r_eq : r = 1 / (u:ℝ) ^ 4 := by
    rw [hr, exp_neg, one_div]; congr 1
    rw [show (4:ℝ) * log u = ((4:ℕ):ℝ) * log u by norm_num, exp_nat_mul, exp_log u0]
  have rpow : ∀ s : ℕ, r ^ s = exp (-(4 * log u * s)) := fun s => by rw [hr, ← exp_nat_mul]; congr 1; ring
  have ur : (u:ℝ) * r = 1 / (u:ℝ) ^ 3 := by rw [r_eq]; field_simp
  have ur1 : 2 * (u:ℝ) * r ≤ 1 := by
    rw [mul_assoc, ur, mul_one_div, div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num) u2 3]
  -- degrees
  have deg : ∀ A : Finset (Q × Q), |(A.card : ℝ) - Δ| ≤ δ₁ * Δ →
      P.prob (fun ω => ¬ |(hits A ω : ℝ) - q| ≤ 5 * δ₁ * q) ≤ 2 * r := fun A hA => by
    obtain ⟨a1, a2⟩ := abs_le.1 hA
    set μ := A.card * p with hμ
    have m1 : q * (1 - δ₁) ≤ μ := by rw [hμ, hq]; nlinarith
    have m2 : μ ≤ q * (1 + δ₁) := by rw [hμ, hq]; nlinarith
    have d := deviation h0.le h1 A hδ0 (by linarith)
    refine (P.prob_mono fun ω h => ?_).trans (d.trans ?_)
    · intro h'
      refine h (abs_le.2 ?_)
      obtain ⟨c1, c2⟩ := abs_le.1 h'
      have hm : 2 * δ₁ * μ ≤ 2 * δ₁ * (q * 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      constructor <;> nlinarith
    · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
      have : q / 2 ≤ μ := by nlinarith
      have := mul_le_mul_of_nonneg_left this (sq_nonneg δ₁)
      linarith
  have rowA : ∀ x, P.prob (fun ω => ¬ |((univ.filter fun y => sub B ω x y).card : ℝ) - q| ≤ 5 * δ₁ * q) ≤ 2 * r := fun x => by
    have e : ∀ ω, (univ.filter fun y => sub B ω x y).card = hits (((univ : Finset Q).filter fun y => B x y).image (Prod.mk x)) ω := fun ω => by
      rw [hits, filter_image, card_image_of_injective _ (Prod.mk_right_injective x), filter_filter]
      exact congrArg card (Finset.ext fun z => by rw [mem_filter, mem_filter]; rfl)
    refine (P.prob_mono fun (ω : Q × Q → Bool) h => ?_).trans (deg (((univ : Finset Q).filter fun y => B x y).image (Prod.mk x)) ?_)
    · exact (e ω) ▸ h
    rw [card_image_of_injective _ (Prod.mk_right_injective x)]
    simpa using row x
  have colA : ∀ y, P.prob (fun ω => ¬ |((univ.filter fun x => sub B ω x y).card : ℝ) - q| ≤ 5 * δ₁ * q) ≤ 2 * r := fun y => by
    have e : ∀ ω, (univ.filter fun x => sub B ω x y).card = hits (((univ : Finset Q).filter fun x => B x y).image fun x => (x, y)) ω := fun ω => by
      rw [hits, filter_image, card_image_of_injective _ (Prod.mk_left_injective y), filter_filter]
      exact congrArg card (Finset.ext fun z => by rw [mem_filter, mem_filter]; rfl)
    refine (P.prob_mono fun (ω : Q × Q → Bool) h => ?_).trans (deg (((univ : Finset Q).filter fun x => B x y).image fun x => (x, y)) ?_)
    · exact (e ω) ▸ h
    rw [card_image_of_injective _ (Prod.mk_left_injective y)]
    simpa using col y
  -- expansion
  have b_eq : ∀ (a : Q → Q → Prop) (S T : Finset Q), bdry (ind a) S T =
      ((univ : Finset (Q × Q)).filter fun z => a z.1 z.2 ∧ ((z.1 ∈ S ∧ z.2 ∉ T) ∨ (z.1 ∉ S ∧ z.2 ∈ T))).card := fun a S T => by
    rw [bdry, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : a x y <;> by_cases h' : (x ∈ S ∧ y ∉ T) ∨ (x ∉ S ∧ y ∈ T) <;> simp [ind, h, h']
  have expA := union_pairs (Q := Q) P (fun S T ω => S.card + T.card ≤ u ∧
      ¬ 1 / 12 * q * (S.card + T.card) ≤ bdry (ind (sub B ω)) S T) r (exp_pos _).le ur1
    (fun ω h => h.2 (by simp [bdry])) (fun S T hs => by
      by_cases hle : S.card + T.card ≤ u
      swap
      · simp only [hle, false_and, P.prob_false]; positivity
      set A := (univ : Finset (Q × Q)).filter fun z => B z.1 z.2 ∧ ((z.1 ∈ S ∧ z.2 ∉ T) ∨ (z.1 ∉ S ∧ z.2 ∈ T)) with hA
      have e : ∀ ω, bdry (ind (sub B ω)) S T = hits A ω := fun ω => by
        rw [b_eq, hits, hA, filter_filter]; congr 2
        ext z; rw [mem_filter, mem_filter]
        exact ⟨fun ⟨a, ⟨b, c⟩, d⟩ => ⟨a, ⟨b, d⟩, c⟩, fun ⟨a, ⟨b, d⟩, c⟩ => ⟨a, ⟨b, c⟩, d⟩⟩
      have hx := hexp S T hle
      rw [b_eq B S T] at hx
      set s : ℝ := S.card + T.card with hsdef
      have s1 : (0:ℝ) ≤ s := by positivity
      set μ := (A.card : ℝ) * p with hμ
      have m1 : q * s ≤ 6 * μ := by rw [hμ, hq]; nlinarith
      have t := lower_tail h0.le h1 A (t := 1 / 4) (by norm_num) (μ / 2)
      refine (P.prob_mono fun (ω : Q × Q → Bool) h => ?_).trans (t.trans ?_)
      · have h2 := not_le.1 h.2; rw [e ω] at h2; linarith
      · rw [rpow]
        refine exp_le_exp.2 ?_
        have b2 := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -(1/4 : ℝ)) (by rw [abs_neg, abs_of_nonneg] <;> norm_num))).2
        have m0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) h0.le
        rw [← mul_assoc, ← hμ]; push_cast
        rw [← hsdef]
        have := mul_le_mul_of_nonneg_right n2 s1
        nlinarith)
  -- sparsity
  have spA := union_pairs (Q := Q) P (fun S T ω => ((S.card : ℝ) ≤ N₀ ∧ (T.card : ℝ) ≤ N₀) ∧
      ¬ ((S ×ˢ T).filter fun z => sub B ω z.1 z.2).card ≤ K * (S.card + T.card)) r (exp_pos _).le ur1
    (fun ω h => h.2 (by simp)) (fun S T hs => by
      by_cases hle : (S.card : ℝ) ≤ N₀ ∧ (T.card : ℝ) ≤ N₀
      swap
      · simp only [hle, false_and, P.prob_false]; positivity
      set A := (S ×ˢ T).filter fun z => B z.1 z.2 with hA
      have e : ∀ ω, ((S ×ˢ T).filter fun z => sub B ω z.1 z.2).card = hits A ω := fun ω => by
        rw [hits, hA, filter_filter]
        exact congrArg card (Finset.ext fun z => by rw [mem_filter, mem_filter]; rfl)
      set s : ℝ := S.card + T.card with hsdef
      have s1 : (0:ℝ) ≤ s := by positivity
      have hAc : (A.card : ℝ) ≤ N₀ * s := by
        have : (A.card : ℝ) ≤ S.card * T.card := by
          rw [← Nat.cast_mul, ← card_product]; exact Nat.cast_le.2 (card_filter_le _ _)
        have a1 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
        have a2 : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
        rw [hsdef]; nlinarith [hle.1, hle.2]
      have hNp0 : 0 < N₀ * p := mul_pos hN h0
      set t := log (1 / (N₀ * p)) with ht
      have t0 : 0 ≤ t := log_nonneg (by rw [le_div_iff₀ hNp0]; linarith)
      have et : exp t = 1 / (N₀ * p) := exp_log (by positivity)
      have tl := upper_tail h0.le h1 A t0 (K * s)
      refine (P.prob_mono fun (ω : Q × Q → Bool) h => ?_).trans (tl.trans ?_)
      · have h2 := not_le.1 h.2; rw [e ω] at h2
        have := h2.le
        rw [hsdef]; exact_mod_cast this
      · rw [rpow]
        refine exp_le_exp.2 ?_
        have k1 : (A.card : ℝ) * (p * (exp t - 1)) ≤ s := by
          have : (A.card : ℝ) * (p * (exp t - 1)) ≤ (N₀ * s) * (p * exp t) :=
            mul_le_mul hAc (by nlinarith) (mul_nonneg h0.le (by linarith [add_one_le_exp t])) (by positivity)
          refine this.trans (le_of_eq ?_)
          rw [et]; field_simp
        have := mul_le_mul_of_nonneg_right n3 s1
        push_cast; rw [← hsdef]; nlinarith)
  -- union
  have rowU := ProbTools.prob_exists_le P (univ : Finset Q) fun x ω => ¬ |((univ.filter fun y => sub B ω x y).card : ℝ) - q| ≤ 5 * δ₁ * q
  have colU := ProbTools.prob_exists_le P (univ : Finset Q) fun y ω => ¬ |((univ.filter fun x => sub B ω x y).card : ℝ) - q| ≤ 5 * δ₁ * q
  have rowU' := rowU.trans ((sum_le_sum fun x _ => rowA x).trans (by rw [sum_const, card_univ, nsmul_eq_mul]))
  have colU' := colU.trans ((sum_le_sum fun x _ => colA x).trans (by rw [sum_const, card_univ, nsmul_eq_mul]))
  refine (P.prob_mono fun ω h => ?_).trans ((ProbTools.prob_or_le P _ _).trans (add_le_add
    ((ProbTools.prob_or_le P _ _).trans (add_le_add rowU' colU')) ((ProbTools.prob_or_le P _ _).trans (add_le_add expA spA)))
    |>.trans ?_)
  · by_contra hc
    push Not at hc
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
    exact h ⟨fun x => by convert c1 x (mem_univ x), fun y => by convert c2 y (mem_univ y), fun S T hS => c3 S T hS,
      fun S T h1 h2 => by convert c4 S T ⟨h1, h2⟩⟩
  · have : (u:ℝ) * (2 * r) + u * (2 * r) + (4 * u * r + 4 * u * r) = 12 * (u * r) := by ring
    refine le_of_eq ?_
    change (u:ℝ) * (2 * r) + u * (2 * r) + (4 * u * r + 4 * u * r) = _
    rw [this, ur]; ring

end Good
end Jackson
