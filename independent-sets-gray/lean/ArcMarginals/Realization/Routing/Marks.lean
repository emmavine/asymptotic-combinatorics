module

public import ArcMarginals.Realization.Network.Routing

@[expose] public section

/-!
# The marks: retention, concentration, conditioning
-/

set_option linter.unusedSectionVars false

namespace Realization.Routing

open Finset ArcMarginals Toolbox Toolbox.Proofs Toolbox.Paths

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Greedy colouring: points with intersecting neighbourhoods get different colours. -/
lemma colouring {N : V → Finset V} {b : ℕ} (sym : ∀ x y, y ∈ N x → x ∈ N y) (card : ∀ x, (N x).card ≤ b) :
    ∃ col : V → Fin (b * b + 1), ∀ x y, x ≠ y → col x = col y → Disjoint (N x) (N y) := by
  classical
  have key : ∀ s : Finset V, ∃ col : V → Fin (b * b + 1),
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → col x = col y → Disjoint (N x) (N y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert z s hz ih =>
      obtain ⟨col, h⟩ := ih
      have small : (((N z).biUnion N).image col).card < (univ : Finset (Fin (b * b + 1))).card := by
        rw [card_univ, Fintype.card_fin]
        refine Nat.lt_succ_of_le (card_image_le.trans ?_)
        exact (card_biUnion_le_card_mul _ _ b fun y _ => card y).trans (Nat.mul_le_mul_right b (card z))
      obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card small
      have far : ∀ y ∈ s, c = col y → Disjoint (N z) (N y) := by
        intro y _ e
        rw [disjoint_left]
        intro w h1 h2
        exact hc (mem_image.2 ⟨y, mem_biUnion.2 ⟨w, h1, sym _ _ h2⟩, e.symm⟩)
      refine ⟨Function.update col z c, fun x hx y hy ne e => ?_⟩
      have old : ∀ w ∈ insert z s, w ≠ z → w ∈ s ∧ Function.update col z c w = col w := fun w hw ne =>
        ⟨(mem_insert.1 hw).resolve_left ne, Function.update_of_ne ne _ _⟩
      by_cases hxz : x = z
      · subst hxz
        obtain ⟨ys, ey⟩ := old y hy ne.symm
        rw [Function.update_self, ey] at e
        exact far y ys e
      · obtain ⟨xs, ex⟩ := old x hx hxz
        by_cases hyz : y = z
        · subst hyz
          rw [Function.update_self, ex] at e
          exact (far x xs e.symm).symm
        · obtain ⟨ys, ey⟩ := old y hy hyz
          rw [ex, ey] at e
          exact h x xs y ys ne e
  obtain ⟨col, h⟩ := key univ
  exact ⟨col, fun x y => h x (mem_univ _) y (mem_univ _)⟩

/-- The independent candidates. -/
noncomputable abbrev candLaw (V : Type) [Fintype V] [DecidableEq V] (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) : FinProd where
  ι := V
  Ω _ := Bool
  p _ b := if b then p else 1 - p
  p_nonneg _ b := by split_ifs <;> linarith
  p_sum _ := by simp

variable {p : ℝ} {p0 : 0 ≤ p} {p1 : p ≤ 1} {N : V → Finset V}

/-- A kept candidate. -/
def Kept (N : V → Finset V) (ω : V → Bool) (x : V) : Prop := ω x = true ∧ ∀ y ∈ N x, y ≠ x → ω y = false

instance (ω : V → Bool) (x : V) : Decidable (Kept N ω x) := by unfold Kept; infer_instance

/-- Indicator of a proposition. -/
def one (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

lemma mean_coord (x : V) (f : Bool → ℝ) :
    (candLaw V p p0 p1).expect (fun ω => f (ω x)) = p * f true + (1 - p) * f false := by
  refine (ExpectTools.expect_coord (candLaw V p p0 p1) x f).trans ?_
  change ∑ b : Bool, (if b then p else 1 - p) * f b = _
  rw [Fintype.sum_bool]
  simp

lemma mean_cand (x : V) : (candLaw V p p0 p1).expect (fun ω => one (ω x = true)) = p := by
  refine (mean_coord x fun b => one (b = true)).trans ?_
  simp [one]

lemma mean_two {x y : V} (h : x ≠ y) :
    (candLaw V p p0 p1).expect (fun ω => one (ω x = true) * one (ω y = true)) = p * p := by
  refine ((candLaw V p p0 p1).expect_independent (S := ({x} : Finset V)) (T := ({y} : Finset V)) ?_ ?_ ?_).trans ?_
  · intro ω η he
    change one (ω x = true) = one (η x = true)
    have e : ω x = η x := he x (mem_coe.2 (mem_singleton_self x))
    rw [e]
  · intro ω η he
    change one (ω y = true) = one (η y = true)
    have e : ω y = η y := he y (mem_coe.2 (mem_singleton_self y))
    rw [e]
  · exact disjoint_singleton.2 h
  · rw [mean_cand, mean_cand]

/-- A candidate is kept with probability at least `3p/4`. -/
lemma mean_kept {x : V} {b : ℕ} (card : (N x).card ≤ b) (hb : (b : ℝ) * p ≤ 1 / 4) :
    3 / 4 * p ≤ (candLaw V p p0 p1).expect (fun ω => one (Kept N ω x)) := by
  set Pr := candLaw V p p0 p1 with hPr
  have pt : ∀ ω : Pr.Outcome, one (ω x = true) ≤ one (Kept N ω x) +
      ∑ y ∈ (N x).erase x, one (ω x = true) * one (ω y = true) := by
    intro ω
    have nn : ∀ y ∈ (N x).erase x, (0 : ℝ) ≤ one (ω x = true) * one (ω y = true) := fun y _ => by
      unfold one; split_ifs <;> norm_num
    by_cases hx : ω x = true
    · by_cases hk : Kept N ω x
      · have := sum_nonneg nn
        rw [show one (ω x = true) = 1 from if_pos hx] at this ⊢
        rw [show one (Kept N ω x) = 1 from if_pos hk]; linarith
      · have : ∃ y ∈ (N x).erase x, ω y = true := by
          by_contra c
          refine hk ⟨hx, fun y hy ne => ?_⟩
          by_contra d
          exact c ⟨y, mem_erase.2 ⟨ne, hy⟩, by simpa using d⟩
        obtain ⟨y, hy, hy'⟩ := this
        have h := single_le_sum nn hy
        rw [show one (ω x = true) = 1 from if_pos hx, show one (ω y = true) = 1 from if_pos hy', mul_one] at h
        rw [show one (ω x = true) = 1 from if_pos hx, show one (Kept N ω x) = 0 from if_neg hk, zero_add]
        exact h
    · rw [show one (ω x = true) = 0 from if_neg hx]
      simp only [zero_mul, sum_const_zero, add_zero]
      unfold one; split_ifs <;> norm_num
  have h := expect_mono Pr pt
  rw [expect_add, Proofs.expect_sum] at h
  have two : ∑ y ∈ (N x).erase x, Pr.expect (fun ω => one (ω x = true) * one (ω y = true)) ≤ (b : ℝ) * (p * p) := by
    rw [sum_congr rfl fun y hy => mean_two (p0 := p0) (p1 := p1) (mem_erase.1 hy).1.symm, sum_const,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le.trans card) (mul_nonneg p0 p0)
  have c : Pr.expect (fun ω => one (ω x = true)) = p := mean_cand x
  rw [c] at h
  have := mul_le_mul_of_nonneg_right hb p0
  nlinarith

/-- Product rule for functions of disjoint neighbourhoods. -/
lemma mean_prod (Pr : FinProd) (M : Pr.ι → Finset Pr.ι) (f : Pr.ι → Pr.Outcome → ℝ)
    (dep : ∀ x, Pr.DependsOn (f x) (M x)) :
    ∀ s : Finset Pr.ι, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (M x) (M y)) →
      Pr.expect (fun ω => ∏ x ∈ s, f x ω) = ∏ x ∈ s, Pr.expect (f x) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using Pr.expect_const 1
  | @insert z s hz ih =>
    intro d
    have e : (fun ω => ∏ x ∈ insert z s, f x ω) = fun ω => f z ω * ∏ x ∈ s, f x ω :=
      funext fun ω => prod_insert hz
    rw [e, prod_insert hz, Pr.expect_independent (S := M z) (T := s.biUnion M) (dep z)
      (fun ω η he => prod_congr rfl fun x hx => dep x ω η fun i hi =>
        he i (mem_coe.2 (mem_biUnion.2 ⟨x, hx, mem_coe.1 hi⟩)))
      ((disjoint_biUnion_right _ _ _).2 fun x hx => d z (mem_insert_self _ _) x (mem_insert_of_mem hx)
        fun c => hz (c ▸ hx)),
      ih fun x hx y hy => d x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)]

lemma exp_neg_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Real.exp (-u) ≤ 1 - u / 2 := by
  have h := Real.add_one_le_exp u
  have h2 : Real.exp (-u) ≤ (u + 1)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h
  refine h2.trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma markov (Pr : FinProd) (X : Pr.Outcome → ℝ) (E : Pr.Outcome → Prop) (θ : ℝ)
    (h : ∀ ω, E ω → θ ≤ X ω) : Pr.prob E ≤ Real.exp (-θ) * Pr.expect (fun ω => Real.exp (X ω)) := by
  classical
  rw [Pr.prob_eq_expect, ← Proofs.expect_smul]
  refine expect_mono Pr fun ω => ?_
  split_ifs with c
  · rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [h ω c])
  · positivity

/-- Upper tail of a candidate sum. -/
lemma upper_tail (w : V → ℝ) (μ : ℝ) (hμ : 0 < μ) (w0 : ∀ x, 0 ≤ w x) (wμ : ∀ x, w x ≤ μ) :
    (candLaw V p p0 p1).prob (fun ω => 3 * p * ∑ x, w x < ∑ x, w x * one (ω x = true)) ≤
      Real.exp (-(p * (∑ x, w x) / μ)) := by
  set Pr := candLaw V p p0 p1 with hPr
  set s := ∑ x, w x with hs
  have mom : Pr.expect (fun ω => Real.exp ((∑ x, w x * one (ω x = true)) / μ)) ≤ Real.exp (2 * p * s / μ) := by
    have e : (fun ω : Pr.Outcome => Real.exp ((∑ x, w x * one (ω x = true)) / μ)) =
        fun ω => ∏ x : V, Real.exp (w x * one (ω x = true) / μ) :=
      funext fun ω => by rw [sum_div, Real.exp_sum]
    rw [e, mean_prod Pr (fun x => {x}) (fun x ω => Real.exp (w x * one (ω x = true) / μ))
      (fun x ω η he => by
        have e : ω x = η x := he x (mem_coe.2 (mem_singleton_self x))
        change Real.exp (w x * one (ω x = true) / μ) = Real.exp (w x * one (η x = true) / μ)
        rw [e]) univ (fun x _ y _ h => disjoint_singleton.2 h)]
    have e2 : Real.exp (2 * p * s / μ) = ∏ x : V, Real.exp (2 * p * w x / μ) := by
      rw [← Real.exp_sum, hs, mul_sum, sum_div]
    rw [e2]
    refine prod_le_prod₀ (fun x _ => expect_nonneg Pr fun _ => (Real.exp_pos _).le) fun x _ => ?_
    have m := mean_coord (p0 := p0) (p1 := p1) x fun c => Real.exp (w x * one (c = true) / μ)
    refine m.le.trans ?_
    have t : one (true = true) = 1 := if_pos rfl
    have f : one (false = true) = 0 := if_neg Bool.false_ne_true
    rw [t, f, mul_one, mul_zero, zero_div, Real.exp_zero, mul_one]
    have u1 : w x / μ ≤ 1 := (div_le_one hμ).2 (wμ x)
    have h1 := exp_sub_one_le (div_nonneg (w0 x) hμ.le) u1
    have h2 := mul_le_mul_of_nonneg_left h1 p0
    have h3 := Real.add_one_le_exp (2 * p * w x / μ)
    have e3 : p * (2 * (w x / μ)) = 2 * p * w x / μ := by ring
    nlinarith
  refine (markov Pr (fun ω => (∑ x, w x * one (ω x = true)) / μ) _ (3 * p * s / μ)
    fun ω h => div_le_div_of_nonneg_right h.le hμ.le).trans ?_
  refine (mul_le_mul_of_nonneg_left mom (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

/-- Lower tail of the kept sum of one colour. -/
lemma colour_tail {b : ℕ} (self : ∀ x, x ∈ N x) (card : ∀ x, (N x).card ≤ b) (hb : (b : ℝ) * p ≤ 1 / 4)
    (C : Finset V) (disj : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (N x) (N y))
    (w : V → ℝ) (μ η : ℝ) (hμ : 0 < μ) (w0 : ∀ x, 0 ≤ w x) (wμ : ∀ x, w x ≤ μ) :
    (candLaw V p p0 p1).prob
        (fun ω => ∑ x ∈ C, w x * one (Kept N ω x) < 3 / 8 * p * (∑ x ∈ C, w x) - η) ≤
      Real.exp (-(η / μ)) := by
  set Pr := candLaw V p p0 p1 with hPr
  set s := ∑ x ∈ C, w x with hs
  have mom : Pr.expect (fun ω => Real.exp (-(∑ x ∈ C, w x * one (Kept N ω x)) / μ)) ≤
      Real.exp (-(3 / 8 * p * s) / μ) := by
    have e : (fun ω : Pr.Outcome => Real.exp (-(∑ x ∈ C, w x * one (Kept N ω x)) / μ)) =
        fun ω => ∏ x ∈ C, Real.exp (-(w x * one (Kept N ω x)) / μ) :=
      funext fun ω => by rw [← sum_neg_distrib, sum_div, Real.exp_sum]
    have dep : ∀ x : V, Pr.DependsOn (fun ω : Pr.Outcome => Real.exp (-(w x * one (Kept N ω x)) / μ))
        (N x) := by
      intro x ω η he
      have k : Kept N ω x = Kept N η x := by
        have e0 : ω x = η x := he x (mem_coe.2 (self x))
        unfold Kept
        rw [e0]
        refine propext (and_congr Iff.rfl (forall₂_congr fun y hy => ?_))
        have e1 : ω y = η y := he y (mem_coe.2 hy)
        rw [e1]
      change Real.exp (-(w x * one (Kept N ω x)) / μ) = Real.exp (-(w x * one (Kept N η x)) / μ)
      simp only [one, k]
    rw [e, mean_prod Pr N _ dep C disj]
    have e2 : Real.exp (-(3 / 8 * p * s) / μ) = ∏ x ∈ C, Real.exp (-(3 / 8 * p * w x) / μ) := by
      rw [← Real.exp_sum, ← sum_div, sum_neg_distrib, ← mul_sum]
    rw [e2]
    refine prod_le_prod₀ (fun x _ => expect_nonneg Pr fun _ => (Real.exp_pos _).le) fun x _ => ?_
    set u := w x / μ with hu
    have u0 : 0 ≤ u := div_nonneg (w0 x) hμ.le
    have u1 : u ≤ 1 := (div_le_one hμ).2 (wμ x)
    have pt : ∀ ω : Pr.Outcome, Real.exp (-(w x * one (Kept N ω x)) / μ) ≤
        1 + (-(u / 2)) * one (Kept N ω x) := by
      intro ω
      by_cases k : Kept N ω x
      · rw [show one (Kept N ω x) = 1 from if_pos k, mul_one, mul_one,
          show -(w x) / μ = -u by rw [hu, neg_div]]
        linarith [exp_neg_le u0 u1]
      · rw [show one (Kept N ω x) = 0 from if_neg k]
        simp
    refine (expect_mono Pr pt).trans ?_
    rw [expect_add, Pr.expect_const, Proofs.expect_smul]
    have k := mean_kept (p0 := p0) (p1 := p1) (N := N) (card x) hb
    have h1 := mul_le_mul_of_nonneg_left k (div_nonneg u0 two_pos.le)
    have h2 := Real.add_one_le_exp (-(3 / 8 * p * w x) / μ)
    have e3 : u / 2 * (3 / 4 * p) = 3 / 8 * p * w x / μ := by rw [hu]; ring
    rw [neg_div] at h2 ⊢
    nlinarith
  refine (markov Pr (fun ω => -(∑ x ∈ C, w x * one (Kept N ω x)) / μ) _ (-(3 / 8 * p * s - η) / μ)
    fun ω h => div_le_div_of_nonneg_right (neg_le_neg h.le) hμ.le).trans ?_
  refine (mul_le_mul_of_nonneg_left mom (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

open Classical in
/-- **The marks exist.** There is a law of candidate sets on which every test passes, and which at most doubles
the probability of being a candidate. -/
theorem marks_law {b : ℕ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (self : ∀ x, x ∈ N x) (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (card : ∀ x, (N x).card ≤ b) (hb : (b : ℝ) * p ≤ 1 / 4) {ρ : Type} [Fintype ρ]
    (w : ρ → V → ℝ) (μ : ρ → ℝ) (hμ : ∀ r, 0 < μ r) (w0 : ∀ r x, 0 ≤ w r x) (wμ : ∀ r x, w r x ≤ μ r)
    (small : ∑ r, ((b * b + 2 : ℕ) : ℝ) *
      Real.exp (-(p * (∑ x, w r x) / (8 * ((b * b + 1 : ℕ) : ℝ) * μ r))) ≤ 1 / 2) :
    ∃ q : (V → Bool) → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
      (∀ x, Realization.prob q (fun ω => ω x = true) ≤ 2 * p) ∧
      ∀ ω, q ω ≠ 0 → ∀ r, p * (∑ x, w r x) / 4 ≤ ∑ x, w r x * one (Kept N ω x) ∧
        ∑ x, w r x * one (ω x = true) ≤ 3 * p * ∑ x, w r x := by
  set Pr := candLaw V p p0 p1 with hPr
  set K : ℕ := b * b + 1 with hK
  obtain ⟨col, hcol⟩ : ∃ col : V → Fin K, ∀ x y, x ≠ y → col x = col y → Disjoint (N x) (N y) :=
    colouring sym card
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  set C : Fin K → Finset V := fun a => univ.filter fun x => col x = a with hC
  have disj : ∀ a, ∀ x ∈ C a, ∀ y ∈ C a, x ≠ y → Disjoint (N x) (N y) := fun a x hx y hy h =>
    hcol x y h ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  -- the failure of one test
  set bad : ρ → Pr.Outcome → Prop := fun r ω =>
    (3 * p * ∑ x, w r x < ∑ x, w r x * one (ω x = true)) ∨
    ∃ a ∈ (univ : Finset (Fin K)), ∑ x ∈ C a, w r x * one (Kept N ω x) <
      3 / 8 * p * (∑ x ∈ C a, w r x) - p * (∑ x, w r x) / (8 * K) with hbad
  have pbad : ∀ r, Pr.prob (bad r) ≤ ((b * b + 2 : ℕ) : ℝ) *
      Real.exp (-(p * (∑ x, w r x) / (8 * (K : ℝ) * μ r))) := by
    intro r
    set s := ∑ x, w r x with hs
    have s0 : 0 ≤ s := sum_nonneg fun x _ => w0 r x
    set ex := Real.exp (-(p * s / (8 * (K : ℝ) * μ r))) with hex
    have u1 : Pr.prob (fun ω => 3 * p * s < ∑ x, w r x * one (ω x = true)) ≤ ex := by
      refine (upper_tail (w r) (μ r) (hμ r) (w0 r) (wμ r)).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
      refine div_le_div_of_nonneg_left (mul_nonneg p0 s0) (hμ r) ?_
      exact le_mul_of_one_le_left (hμ r).le (by linarith)
    have u2 : ∀ a ∈ (univ : Finset (Fin K)), Pr.prob (fun ω => ∑ x ∈ C a, w r x * one (Kept N ω x) <
        3 / 8 * p * (∑ x ∈ C a, w r x) - p * s / (8 * K)) ≤ ex := by
      intro a _
      refine (colour_tail self card hb (C a) (disj a) (w r) (μ r) _ (hμ r) (w0 r) (wμ r)).trans_eq ?_
      rw [hex, div_div]
    refine (ProbTools.prob_or_le Pr _ _).trans ?_
    refine (add_le_add u1 ((ProbTools.prob_exists_le Pr univ _).trans (sum_le_sum u2))).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
    push_cast; ring
  set G : Pr.Outcome → Prop := fun ω => ∀ r, ¬ bad r ω with hG
  have hGp : 1 / 2 ≤ Pr.prob G := by
    have cov : (1 : ℝ) ≤ Pr.prob G + ∑ r, Pr.prob (bad r) := by
      have u : (1 : ℝ) ≤ Pr.prob G + Pr.prob (fun ω => ∃ r ∈ univ, bad r ω) := by
        have one1 : (1 : ℝ) = Pr.expect (fun _ => 1) := (Pr.expect_const 1).symm
        rw [one1, Pr.prob_eq_expect, Pr.prob_eq_expect (fun ω => ∃ r ∈ univ, bad r ω), ← expect_add]
        refine expect_mono Pr fun ω => ?_
        by_cases g : G ω
        · rw [if_pos g]; split_ifs <;> norm_num
        · have : ∃ r ∈ univ, bad r ω := by
            simp only [hG, not_forall, not_not] at g
            obtain ⟨r, h⟩ := g
            exact ⟨r, mem_univ r, h⟩
          rw [if_neg g, if_pos this, zero_add]
      exact u.trans (add_le_add_right (ProbTools.prob_exists_le Pr univ bad) _)
    have := (sum_le_sum fun r (_ : r ∈ univ) => pbad r).trans small
    linarith
  have G0 : 0 < Pr.prob G := by linarith
  have w0' : ∀ ω, 0 ≤ Pr.weight ω := fun ω => Pr.weight_nonneg ω
  have mass : ∀ E : Pr.Outcome → Prop, Realization.prob (fun ω => if G ω then Pr.weight ω / Pr.prob G else 0) E =
      Pr.prob (fun ω => G ω ∧ E ω) / Pr.prob G := by
    intro E
    rw [Pr.prob_eq_expect (fun ω => G ω ∧ E ω)]
    unfold Realization.prob FinProd.expect
    rw [sum_div]
    refine sum_congr rfl fun ω _ => ?_
    by_cases c : E ω <;> by_cases t : G ω <;> simp [c, t]
  refine ⟨fun ω => if G ω then Pr.weight ω / Pr.prob G else 0, fun ω => ?_, ?_, fun x => ?_, fun ω h r => ?_⟩
  · change 0 ≤ if G ω then Pr.weight ω / Pr.prob G else 0
    split_ifs
    exacts [div_nonneg (w0' ω) G0.le, le_rfl]
  · have h := mass (fun _ => True)
    have e : (fun ω => G ω ∧ True) = G := by simp
    rw [e, div_self G0.ne'] at h
    rw [← h]
    exact sum_congr rfl fun ω _ => (if_pos trivial).symm
  · refine (mass fun ω => ω x = true).trans_le ?_
    rw [div_le_iff₀ G0]
    have m : Pr.prob (fun ω => G ω ∧ ω x = true) ≤ p := by
      refine le_trans ?_ (mean_cand (p0 := p0) (p1 := p1) x).le
      rw [Pr.prob_eq_expect]
      refine expect_mono Pr fun ω => ?_
      by_cases c : G ω ∧ ω x = true
      · rw [if_pos c]; exact (if_pos c.2).ge
      · rw [if_neg c]; unfold one; split_ifs <;> norm_num
    have h2 := mul_le_mul_of_nonneg_left hGp (mul_nonneg two_pos.le p0)
    exact m.trans (le_trans (le_of_eq (by ring)) h2)
  · have g : G ω := by
      change (if G ω then Pr.weight ω / Pr.prob G else 0) ≠ 0 at h
      split_ifs at h with g
      · exact g
      · exact absurd rfl h
    have nb := g r
    simp only [hbad, not_or] at nb
    refine ⟨?_, not_lt.1 nb.1⟩
    set s := ∑ x, w r x with hs
    have split : ∀ f : V → ℝ, ∑ a, ∑ x ∈ C a, f x = ∑ x, f x := fun f => sum_fiberwise univ col f
    have each : ∀ a ∈ (univ : Finset (Fin K)), 3 / 8 * p * (∑ x ∈ C a, w r x) - p * s / (8 * K) ≤
        ∑ x ∈ C a, w r x * one (Kept N ω x) := fun a ha => not_lt.1 fun c => nb.2 ⟨a, ha, c⟩
    have h1 := sum_le_sum each
    rw [sum_sub_distrib, ← mul_sum, split, split, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have e : (K : ℝ) * (p * s / (8 * K)) = p * s / 8 := by
      have : (K : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e] at h1
    linarith

end Realization.Routing
