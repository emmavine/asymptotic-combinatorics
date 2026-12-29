module

public import Decomp.Place.Draw

@[expose] public section

/-!
# Means and correlations of the labels
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place.Sys

open Finset ArcMarginals

noncomputable section

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
  {X : Sys V E C} {b Δ : ℕ} {δ ε : ℝ} {h : X.Good b Δ δ ε}

/-- The candidates containing a vertex. -/
def cand (X : Sys V E C) (v : V) : Finset E := univ.filter fun e => v ∈ X.verts e

lemma mem_cand {v : V} {e : E} : e ∈ X.cand v ↔ v ∈ X.verts e := by simp [cand]

/-- The variables of the candidates. -/
def cvars (h : X.Good b Δ δ ε) : Finset (X.space h).ι := univ.image (iC h)

/-- The indicator of the label. -/
def mark (U : Finset C) (v : V) (ω : (X.space h).Outcome) : ℝ := if lab ω v ∈ U then 1 else 0

/-- The indicator that the label given by a candidate is in `U`. -/
def om (X : Sys V E C) (U : Finset C) (v : V) (e : E) : ℝ := if X.ol e v ∈ U then 1 else 0

/-- The probability that the free label is in `U`. -/
def fp (X : Sys V E C) (U : Finset C) (v : V) : ℝ := ∑ c ∈ U, X.fr v c

lemma om01 (U : Finset C) (v : V) (e : E) : X.om U v e = 0 ∨ X.om U v e = 1 := by unfold om; split_ifs <;> simp

lemma fp0 (h : X.Good b Δ δ ε) (U : Finset C) (v : V) : 0 ≤ X.fp U v := sum_nonneg fun c _ => h.fr0 v c

lemma fp1 (h : X.Good b Δ δ ε) (U : Finset C) (v : V) : X.fp U v ≤ 1 := by
  rw [← h.fr1 v]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => h.fr0 v c

/-- The indicator of the label, in terms of the kept candidates. -/
lemma mark_eq (U : Finset C) (v : V) (ω : (X.space h).Outcome) :
    mark U v ω = ∑ e ∈ X.cand v, kp ω e * X.om U v e + (1 - ∑ e ∈ X.cand v, kp ω e) * if fl ω v ∈ U then 1 else 0 := by
  by_cases H : ∃ e, Kept ω e ∧ v ∈ X.verts e
  · obtain ⟨e, he, hv⟩ := H
    have z : ∀ f ∈ X.cand v, f ≠ e → kp ω f = 0 := fun f hf hne => if_neg fun c => hne (c.unique he (mem_cand.1 hf) hv)
    have e1 : kp ω e = 1 := if_pos he
    rw [sum_eq_single_of_mem e (mem_cand.2 hv) fun f hf hne => by rw [z f hf hne, zero_mul], sum_eq_single_of_mem e (mem_cand.2 hv) z, e1]
    unfold mark om
    rw [lab_kept he hv]; ring
  · have z : ∀ f ∈ X.cand v, kp ω f = 0 := fun f hf => if_neg fun c => H ⟨f, c, mem_cand.1 hf⟩
    rw [sum_eq_zero fun f hf => by rw [z f hf, zero_mul], sum_eq_zero z]
    unfold mark
    rw [lab_free H]; ring

lemma st_dep (e : E) : (X.space h).DependsOn (fun ω => st ω e) ↑({iC h e} : Finset (X.space h).ι) := fun ω η H => H (iC h e) (by simp)

lemma kp_dep (e : E) : (X.space h).DependsOn (fun ω => kp ω e) ↑((insert e (X.nb e)).image (iC h) : Finset (X.space h).ι) := by
  intro ω η H
  have s : ∀ f ∈ insert e (X.nb e), st ω f = st η f := fun f hf => H (iC h f) (mem_coe.2 (mem_image_of_mem _ hf))
  have : Kept ω e ↔ Kept η e := by
    unfold Kept
    rw [s e (mem_insert_self _ _)]
    exact and_congr Iff.rfl (forall₂_congr fun f hf => by rw [s f (mem_insert_of_mem hf)])
  exact if_congr this rfl rfl

lemma kp_dep' (e : E) : (X.space h).DependsOn (fun ω => kp ω e) ↑(cvars h) := fun ω η H => kp_dep e ω η fun i hi => by
  obtain ⟨f, _, rfl⟩ := mem_image.1 (mem_coe.1 hi)
  exact H _ (mem_coe.2 (mem_image_of_mem _ (mem_univ f)))

lemma sum_kp_dep (s : Finset E) (c : E → ℝ) : (X.space h).DependsOn (fun ω => ∑ e ∈ s, kp ω e * c e) ↑(cvars h) := fun ω η H =>
  sum_congr rfl fun e _ => congrArg (· * c e) (kp_dep' e ω η H)

lemma expect_fl (h : X.Good b Δ δ ε) (U : Finset C) (v : V) : (X.space h).expect (fun ω => if fl ω v ∈ U then 1 else 0) = X.fp U v := by
  refine (ExpectTools.expect_coord (X.space h) (iV h v) fun c : C => if c ∈ U then (1 : ℝ) else 0).trans ?_
  change ∑ c : C, X.fr v c * (if c ∈ U then 1 else 0) = _
  simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]; rfl

/-- A function of the candidates and a function of free labels are independent. -/
lemma indep (h : X.Good b Δ δ ε) {f g : (X.space h).Outcome → ℝ} (hf : (X.space h).DependsOn f ↑(cvars h)) (T : Finset V)
    (hg : (X.space h).DependsOn g ↑(T.image (iV h) : Finset (X.space h).ι)) :
    (X.space h).expect (fun ω => f ω * g ω) = (X.space h).expect f * (X.space h).expect g := by
  refine (X.space h).expect_independent hf hg (disjoint_left.2 fun i hi hj => ?_)
  obtain ⟨e, _, rfl⟩ := mem_image.1 hi
  obtain ⟨v, _, hv⟩ := mem_image.1 hj
  exact absurd hv.symm (iC_ne_iV e v)

lemma fl_dep (U : Finset C) (v : V) : (X.space h).DependsOn (fun ω => if fl ω v ∈ U then (1 : ℝ) else 0) ↑(({v} : Finset V).image (iV h) : Finset (X.space h).ι) := by
  intro ω η H
  have : fl ω v = fl η v := H (iV h v) (by simp)
  simp only [this]

lemma expect_sum_kp (h : X.Good b Δ δ ε) (s : Finset E) (c : E → ℝ) : (X.space h).expect (fun ω => ∑ e ∈ s, kp ω e * c e) = ∑ e ∈ s, X.pi e * c e := by
  rw [Prob.expect_sum]
  refine sum_congr rfl fun e _ => ?_
  have : (fun ω : (X.space h).Outcome => kp ω e * c e) = fun ω => c e * kp ω e := funext fun ω => mul_comm _ _
  rw [this, ExpectTools.expect_const_mul'', expect_kp h, mul_comm]

/-- The coefficient of a candidate. -/
def cf (X : Sys V E C) (U : Finset C) (v : V) (e : E) : ℝ := X.om U v e - X.fp U v

lemma abs_cf (h : X.Good b Δ δ ε) (U : Finset C) (v : V) (e : E) : |X.cf U v e| ≤ 1 := by
  have h1 := fp0 h U v
  have h2 := fp1 h U v
  unfold cf
  rcases X.om01 U v e with c | c <;> rw [c] <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Means.** -/
theorem expect_mark (h : X.Good b Δ δ ε) (U : Finset C) (v : V) :
    (X.space h).expect (mark U v) = X.fp U v + ∑ e ∈ X.cand v, X.pi e * X.cf U v e := by
  have e1 : ∀ ω : (X.space h).Outcome, mark U v ω = ∑ e ∈ X.cand v, kp ω e * X.om U v e +
      ((if fl ω v ∈ U then 1 else 0) - (∑ e ∈ X.cand v, kp ω e * 1) * if fl ω v ∈ U then 1 else 0) := fun ω => by
    rw [mark_eq]; simp only [mul_one]; ring
  rw [FinProd.expect_congr _ e1, Prob.expect_add, Prob.expect_sub, expect_sum_kp h, expect_fl, indep h (sum_kp_dep _ _) {v} (fl_dep U v), expect_sum_kp h, expect_fl]
  simp only [cf, mul_sub, sum_sub_distrib, sum_mul, mul_one]; ring

/-- The product of two marks has the mean of the product of the averaged marks. -/
lemma expect_mark_mul (h : X.Good b Δ δ ε) (U U' : Finset C) {v w : V} (hvw : v ≠ w) :
    (X.space h).expect (fun ω => mark U v ω * mark U' w ω) = (X.space h).expect fun ω =>
      (X.fp U v + ∑ e ∈ X.cand v, kp ω e * X.cf U v e) * (X.fp U' w + ∑ e ∈ X.cand w, kp ω e * X.cf U' w e) := by
  set a : (X.space h).Outcome → ℝ := fun ω => ∑ e ∈ X.cand v, kp ω e * X.om U v e with ha
  set a' : (X.space h).Outcome → ℝ := fun ω => ∑ e ∈ X.cand w, kp ω e * X.om U' w e with ha'
  set o : (X.space h).Outcome → ℝ := fun ω => 1 - ∑ e ∈ X.cand v, kp ω e * 1 with ho
  set o' : (X.space h).Outcome → ℝ := fun ω => 1 - ∑ e ∈ X.cand w, kp ω e * 1 with ho'
  set φ : (X.space h).Outcome → ℝ := fun ω => if fl ω v ∈ U then 1 else 0 with hφ
  set φ' : (X.space h).Outcome → ℝ := fun ω => if fl ω w ∈ U' then 1 else 0 with hφ'
  have da : (X.space h).DependsOn a ↑(cvars h) := sum_kp_dep _ _
  have da' : (X.space h).DependsOn a' ↑(cvars h) := sum_kp_dep _ _
  have dso : (X.space h).DependsOn o ↑(cvars h) := fun ω η H => congrArg (1 - ·) (sum_kp_dep _ _ ω η H)
  have dso' : (X.space h).DependsOn o' ↑(cvars h) := fun ω η H => congrArg (1 - ·) (sum_kp_dep _ _ ω η H)
  have mul : ∀ {f g : (X.space h).Outcome → ℝ}, (X.space h).DependsOn f ↑(cvars h) → (X.space h).DependsOn g ↑(cvars h) →
      (X.space h).DependsOn (fun ω => f ω * g ω) ↑(cvars h) := fun hf hg ω η H => by simp only [hf ω η H, hg ω η H]
  have pp : (X.space h).expect (fun ω => φ ω * φ' ω) = X.fp U v * X.fp U' w := by
    rw [← expect_fl h U v, ← expect_fl h U' w]
    refine (X.space h).expect_independent (fl_dep U v) (fl_dep U' w) (disjoint_left.2 fun i hi hj => hvw ?_)
    simp only [image_singleton, mem_singleton] at hi hj
    exact iV_inj.1 (hi.symm.trans hj)
  have dpp : (X.space h).DependsOn (fun ω => φ ω * φ' ω) ↑(({v, w} : Finset V).image (iV h) : Finset (X.space h).ι) := by
    intro ω η H
    have h1 : fl ω v = fl η v := H (iV h v) (by simp)
    have h2 : fl ω w = fl η w := H (iV h w) (by simp)
    simp only [hφ, hφ', h1, h2]
  have L : (X.space h).expect (fun ω => mark U v ω * mark U' w ω) = (X.space h).expect (fun ω => a ω * a' ω) +
      (X.space h).expect (fun ω => a ω * o' ω) * X.fp U' w + (X.space h).expect (fun ω => o ω * a' ω) * X.fp U v +
      (X.space h).expect (fun ω => o ω * o' ω) * (X.fp U v * X.fp U' w) := by
    rw [← expect_fl h U' w, ← expect_fl h U v, ← indep h (mul da dso') {w} (fl_dep U' w), ← indep h (mul dso da') {v} (fl_dep U v),
      expect_fl, expect_fl, ← pp, ← indep h (mul dso dso') {v, w} dpp, ← Prob.expect_add, ← Prob.expect_add, ← Prob.expect_add]
    refine FinProd.expect_congr _ fun ω => ?_
    rw [mark_eq, mark_eq]; simp only [ha, ha', ho, ho', mul_one]; ring
  have R : (X.space h).expect (fun ω => (X.fp U v + ∑ e ∈ X.cand v, kp ω e * X.cf U v e) * (X.fp U' w + ∑ e ∈ X.cand w, kp ω e * X.cf U' w e)) =
      (X.space h).expect (fun ω => a ω * a' ω) + X.fp U' w * (X.space h).expect (fun ω => a ω * o' ω) + X.fp U v * (X.space h).expect (fun ω => o ω * a' ω) +
      X.fp U v * X.fp U' w * (X.space h).expect (fun ω => o ω * o' ω) := by
    rw [← ExpectTools.expect_const_mul'', ← ExpectTools.expect_const_mul'', ← ExpectTools.expect_const_mul'', ← Prob.expect_add, ← Prob.expect_add, ← Prob.expect_add]
    refine FinProd.expect_congr _ fun ω => ?_
    simp only [ha, ha', ho, ho', cf, mul_sub, sum_sub_distrib, ← sum_mul, mul_one]; ring
  rw [L, R]; ring

/-- The load of the pairs of candidates with a common vertex. -/
lemma sum_common (h : X.Good b Δ δ ε) {v w : V} (hvw : v ≠ w) :
    ∑ e ∈ X.cand v, ∑ f ∈ X.cand w, (if Disjoint (X.verts e) (X.verts f) then 0 else X.pi e * X.pi f) ≤ (δ + b * δ) * ε := by
  set s : V → V → ℝ := fun x y => ∑ e, if x ∈ X.verts e ∧ y ∈ X.verts e then X.pi e else 0 with hs
  have s0 : ∀ x y, 0 ≤ s x y := fun x y => sum_nonneg fun e _ => by split_ifs; exacts [h.pi0 e, le_rfl]
  have s1 : ∀ x y, x ≠ y → s x y ≤ ε := fun x y hxy => by rw [hs]; simp only [← sum_filter]; exact h.pair x y hxy
  have s2 : s v v ≤ δ := by rw [hs]; simp only [and_self, ← sum_filter]; exact h.load v
  have s3 : ∑ u, s w u ≤ b * δ := by
    rw [hs]; simp only
    rw [sum_comm]
    have : ∀ e, ∑ u, (if w ∈ X.verts e ∧ u ∈ X.verts e then X.pi e else 0) = if w ∈ X.verts e then #(X.verts e) * X.pi e else 0 := by
      intro e
      by_cases c : w ∈ X.verts e
      · simp [c, sum_ite_mem]
      · simp [c]
    rw [sum_congr rfl fun e _ => this e, ← sum_filter]
    calc _ ≤ ∑ e ∈ univ.filter (fun e => w ∈ X.verts e), b * X.pi e := sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast h.card e) (h.pi0 e)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h.load w) (Nat.cast_nonneg _)
  have key : ∑ e ∈ X.cand v, ∑ f ∈ X.cand w, (if Disjoint (X.verts e) (X.verts f) then 0 else X.pi e * X.pi f) ≤ ∑ u, s v u * s w u := by
    have e1 : ∑ u, s v u * s w u = ∑ e, ∑ f, ∑ u, (if v ∈ X.verts e ∧ u ∈ X.verts e then X.pi e else 0) * if w ∈ X.verts f ∧ u ∈ X.verts f then X.pi f else 0 := by
      simp only [hs, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun e _ => sum_comm
    rw [e1]
    have nn : ∀ e f u, 0 ≤ (if v ∈ X.verts e ∧ u ∈ X.verts e then X.pi e else 0) * if w ∈ X.verts f ∧ u ∈ X.verts f then X.pi f else 0 := fun e f u =>
      mul_nonneg (by split_ifs; exacts [h.pi0 e, le_rfl]) (by split_ifs; exacts [h.pi0 f, le_rfl])
    unfold cand
    rw [sum_filter]
    refine sum_le_sum fun e _ => ?_
    split_ifs with he
    · rw [sum_filter]
      refine sum_le_sum fun f _ => ?_
      split_ifs with hf hd
      · exact sum_nonneg fun u _ => nn e f u
      · obtain ⟨u, u1, u2⟩ := not_disjoint_iff.1 hd
        refine le_trans (le_of_eq ?_) (single_le_sum (fun u _ => nn e f u) (mem_univ u))
        rw [if_pos ⟨he, u1⟩, if_pos ⟨hf, u2⟩]
      · exact sum_nonneg fun u _ => nn e f u
    · exact sum_nonneg fun f _ => sum_nonneg fun u _ => nn e f u
  refine key.trans ?_
  have eps := h.eps0
  calc ∑ u, s v u * s w u = s v v * s w v + ∑ u ∈ univ.erase v, s v u * s w u := (add_sum_erase _ _ (mem_univ v)).symm
    _ ≤ δ * ε + ∑ u ∈ univ.erase v, ε * s w u := by
        refine add_le_add (mul_le_mul s2 (s1 _ _ hvw.symm) (s0 _ _) ((s0 _ _).trans s2)) (sum_le_sum fun u hu => ?_)
        exact mul_le_mul_of_nonneg_right (s1 _ _ (ne_of_mem_erase hu).symm) (s0 _ _)
    _ ≤ δ * ε + ε * (b * δ) := by
        rw [← mul_sum]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans ?_ s3) eps)
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun u _ _ => s0 _ _
    _ = _ := by ring

/-- **Correlations.** The labels of two different vertices are almost independent. -/
theorem cov_mark (h : X.Good b Δ δ ε) (U U' : Finset C) {v w : V} (hvw : v ≠ w) :
    |(X.space h).expect (fun ω => mark U v ω * mark U' w ω) - (X.space h).expect (mark U v) * (X.space h).expect (mark U' w)| ≤ 2 * ε := by
  rcases isEmpty_or_nonempty E with hE | hE
  · rw [expect_mark_mul h U U' hvw, expect_mark, expect_mark]
    simp only [univ_eq_empty, cand, filter_empty, sum_empty, add_zero, FinProd.expect_const, sub_self, abs_zero]
    linarith [h.eps0]
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast h.one_le_b
  obtain ⟨d1, d0⟩ := h.delta_le
  have eps := h.eps0
  set Q : E → E → ℝ := fun e f => (X.space h).expect (fun ω => kp ω e * kp ω f) with hQ
  have E1 : (X.space h).expect (fun ω => mark U v ω * mark U' w ω) - (X.space h).expect (mark U v) * (X.space h).expect (mark U' w) =
      ∑ e ∈ X.cand v, ∑ f ∈ X.cand w, X.cf U v e * X.cf U' w f * (Q e f - X.pi e * X.pi f) := by
    rw [expect_mark_mul h U U' hvw, expect_mark, expect_mark]
    set l := X.fp U v
    set l' := X.fp U' w
    have e1 : ∀ ω : (X.space h).Outcome, (l + ∑ e ∈ X.cand v, kp ω e * X.cf U v e) * (l' + ∑ e ∈ X.cand w, kp ω e * X.cf U' w e) =
        l * l' + (l * ∑ e ∈ X.cand w, kp ω e * X.cf U' w e) + (l' * ∑ e ∈ X.cand v, kp ω e * X.cf U v e) +
          ∑ e ∈ X.cand v, ∑ f ∈ X.cand w, X.cf U v e * X.cf U' w f * (kp ω e * kp ω f) := by
      intro ω
      have : (∑ e ∈ X.cand v, kp ω e * X.cf U v e) * ∑ e ∈ X.cand w, kp ω e * X.cf U' w e =
          ∑ e ∈ X.cand v, ∑ f ∈ X.cand w, X.cf U v e * X.cf U' w f * (kp ω e * kp ω f) := by
        rw [sum_mul_sum]; exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring
      rw [← this]; ring
    rw [FinProd.expect_congr _ e1, Prob.expect_add, Prob.expect_add, Prob.expect_add, FinProd.expect_const, ExpectTools.expect_const_mul'',
      ExpectTools.expect_const_mul'', expect_sum_kp h, expect_sum_kp h, Prob.expect_sum]
    have e2 : ∀ e, (X.space h).expect (fun ω => ∑ f ∈ X.cand w, X.cf U v e * X.cf U' w f * (kp ω e * kp ω f)) = ∑ f ∈ X.cand w, X.cf U v e * X.cf U' w f * Q e f := by
      intro e
      rw [Prob.expect_sum]
      exact sum_congr rfl fun f _ => ExpectTools.expect_const_mul'' _ _ _
    rw [sum_congr rfl fun e _ => e2 e]
    have e3 : (∑ e ∈ X.cand v, X.pi e * X.cf U v e) * ∑ e ∈ X.cand w, X.pi e * X.cf U' w e =
        ∑ e ∈ X.cand v, ∑ f ∈ X.cand w, X.cf U v e * X.cf U' w f * (X.pi e * X.pi f) := by
      rw [sum_mul_sum]; exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring
    simp only [mul_sub, sum_sub_distrib]
    rw [← e3]; ring
  have one : ∀ e ∈ X.cand v, ∀ f ∈ X.cand w, |X.cf U v e * X.cf U' w f * (Q e f - X.pi e * X.pi f)| ≤
      (if e = f then X.pi e else 0) + (if Disjoint (X.verts e) (X.verts f) then 0 else X.pi e * X.pi f) + 4 * b ^ 2 * ε * (X.pi e * X.pi f) := by
    intro e _ f _
    have p0 : 0 ≤ X.pi e * X.pi f := mul_nonneg (h.pi0 e) (h.pi0 f)
    have p1 : 0 ≤ 4 * b ^ 2 * ε * (X.pi e * X.pi f) := by positivity
    have c1 : |X.cf U v e * X.cf U' w f * (Q e f - X.pi e * X.pi f)| ≤ |Q e f - X.pi e * X.pi f| := by
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (abs_cf h U v e) (abs_nonneg _) (abs_cf h U' w f))
    refine c1.trans ?_
    by_cases hd : Disjoint (X.verts e) (X.verts f)
    · rw [if_pos hd]
      refine (kp_disjoint h hd).trans ?_
      have : 0 ≤ if e = f then X.pi e else 0 := by split_ifs; exacts [h.pi0 e, le_rfl]
      linarith
    · rw [if_neg hd]
      by_cases hef : e = f
      · subst hef
        have : Q e e = X.pi e := by
          rw [← expect_kp h e]
          exact FinProd.expect_congr _ fun ω => by rcases kp01 ω e with c | c <;> rw [c] <;> norm_num
        rw [this, if_pos rfl]
        have := h.pi0 e
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · have : Q e f = 0 := by
          refine (FinProd.expect_congr _ fun ω => ?_).trans (FinProd.expect_const _ 0)
          obtain ⟨u, u1, u2⟩ := not_disjoint_iff.1 hd
          by_cases a : Kept ω e
          · have a' : ¬ Kept ω f := fun a' => hef (a.unique a' u1 u2)
            simp [kp, a']
          · simp [kp, a]
        rw [this, if_neg hef, zero_sub, abs_neg, abs_of_nonneg p0]; linarith
  rw [E1]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e he => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f hf => one e he f hf)).trans ?_)
  simp only [sum_add_distrib]
  have t1 : ∑ e ∈ X.cand v, ∑ f ∈ X.cand w, (if e = f then X.pi e else 0) ≤ ε := by
    refine le_trans (le_of_eq ?_) (h.pair v w hvw)
    simp only [sum_ite_eq]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext e; simp [mem_cand]
  have t2 := sum_common h hvw
  have t3 : ∑ e ∈ X.cand v, ∑ f ∈ X.cand w, 4 * b ^ 2 * ε * (X.pi e * X.pi f) ≤ 4 * b ^ 2 * ε * (δ * δ) := by
    simp only [← mul_sum]
    rw [← sum_mul]
    have p0 : ∀ v, 0 ≤ ∑ e ∈ X.cand v, X.pi e := fun v => sum_nonneg fun e _ => h.pi0 e
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h.load v) (h.load w) (p0 w) d0) (by positivity)
  have q1 : b * δ ≤ 1 / 4 := by linarith [h.small]
  have q2 : 4 * b ^ 2 * ε * (δ * δ) ≤ 1 / 4 * ε := by
    have : (b * δ) * (b * δ) ≤ 1 / 4 * (1 / 4) := mul_le_mul q1 q1 (by positivity) (by norm_num)
    nlinarith
  nlinarith

end

end Decomp.Place.Sys
