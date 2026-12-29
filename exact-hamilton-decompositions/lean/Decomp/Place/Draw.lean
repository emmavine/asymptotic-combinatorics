module

public import Decomp.Mask.Family
public import Decomp.Prob.Indicators
public import ArcMarginals.Toolbox.Choice.SmallSums

@[expose] public section

/-!
# Independent proposals and isolation

Candidates `e` with vertex sets `verts e` and target weights `pi e`. Each candidate is proposed with probability `2 pi e`, and a proposal is
*open* with a probability chosen such that a candidate which is open and meets no other proposal has exactly the probability `pi e`.
(This avoids the fixed point equation of the article.) The other vertices get a label drawn in advance.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset ArcMarginals

noncomputable section

/-- Candidates, their labels, and the laws of the free labels. -/
structure Sys (V E C : Type) where
  verts : E → Finset V
  pi : E → ℝ
  ol : E → V → C
  fr : V → C → ℝ

namespace Sys

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]

/-- `b` vertices per candidate, `Δ` candidates per vertex, load `δ` per vertex, load `ε` per pair of vertices. -/
structure Good (X : Sys V E C) (b Δ : ℕ) (δ ε : ℝ) : Prop where
  pi0 : ∀ e, 0 ≤ X.pi e
  fr0 : ∀ v c, 0 ≤ X.fr v c
  fr1 : ∀ v, ∑ c, X.fr v c = 1
  card : ∀ e, #(X.verts e) ≤ b
  ne : ∀ e, (X.verts e).Nonempty
  deg : ∀ v, #(univ.filter fun e => v ∈ X.verts e) ≤ Δ
  load : ∀ v, ∑ e ∈ univ.filter (fun e => v ∈ X.verts e), X.pi e ≤ δ
  pair : ∀ v w, v ≠ w → ∑ e ∈ univ.filter (fun e => v ∈ X.verts e ∧ w ∈ X.verts e), X.pi e ≤ ε
  small : 4 * b * δ ≤ 1
  smallε : 4 * b ^ 2 * ε ≤ 1
  eps0 : 0 ≤ ε

variable (X : Sys V E C) {b Δ : ℕ} {δ ε : ℝ}

/-- The candidates in conflict with `e`. -/
def nb (e : E) : Finset E := univ.filter fun f => f ≠ e ∧ ¬ Disjoint (X.verts e) (X.verts f)

def lam (e : E) : ℝ := 2 * X.pi e

/-- The probability of an open proposal. -/
def op (e : E) : ℝ := X.pi e / ∏ f ∈ X.nb e, (1 - X.lam f)

variable {X}

lemma mem_nb {e f : E} : f ∈ X.nb e ↔ f ≠ e ∧ ∃ v, v ∈ X.verts e ∧ v ∈ X.verts f := by
  simp [nb, not_disjoint_iff]

lemma nb_comm {e f : E} : f ∈ X.nb e ↔ e ∈ X.nb f := by
  rw [mem_nb, mem_nb, ne_comm]; simp only [and_comm]

lemma self_notMem_nb (e : E) : e ∉ X.nb e := fun h => (mem_nb.1 h).1 rfl

lemma one_sub_sum_le_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h2 := ih (fun j hj => h0 j (mem_insert_of_mem hj)) fun j hj => h1 j (mem_insert_of_mem hj)
    have h3 : 0 ≤ ∑ j ∈ s, x j := sum_nonneg fun j hj => h0 j (mem_insert_of_mem hj)
    have h4 := h0 i (mem_insert_self i s)
    have h5 := h1 i (mem_insert_self i s)
    nlinarith

lemma sum_biUnion_le' {ι κ : Type} [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ) {g : κ → ℝ} (g0 : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h1 := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := g)
    have h2 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, g x := sum_nonneg fun x _ => g0 x
    linarith

namespace Good

variable (h : X.Good b Δ δ ε)
include h

lemma one_le_b [Nonempty E] : 1 ≤ b := by
  obtain ⟨e⟩ := ‹Nonempty E›
  exact (card_pos.2 (h.ne e)).trans_le (h.card e)

lemma pi_le (e : E) : X.pi e ≤ δ := by
  obtain ⟨v, hv⟩ := h.ne e
  exact (single_le_sum (f := X.pi) (fun f _ => h.pi0 f) (mem_filter.2 ⟨mem_univ e, hv⟩)).trans (h.load v)

lemma delta_le [Nonempty E] : 4 * δ ≤ 1 ∧ 0 ≤ δ := by
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast h.one_le_b
  have d0 : 0 ≤ δ := (h.pi0 (Classical.arbitrary E)).trans (h.pi_le _)
  exact ⟨by nlinarith [h.small], d0⟩

lemma lam0 (e : E) : 0 ≤ X.lam e := by unfold lam; linarith [h.pi0 e]

lemma lam_le (e : E) : X.lam e ≤ 1 / 2 := by
  have : Nonempty E := ⟨e⟩
  unfold lam; linarith [h.pi_le e, h.delta_le.1]

/-- The load of the candidates meeting a candidate. -/
lemma sum_meet (e : E) : ∑ f ∈ univ.filter (fun f => ∃ v, v ∈ X.verts e ∧ v ∈ X.verts f), X.lam f ≤ 1 / 2 := by
  have : Nonempty E := ⟨e⟩
  have sub : univ.filter (fun f => ∃ v, v ∈ X.verts e ∧ v ∈ X.verts f) ⊆ (X.verts e).biUnion fun v => univ.filter fun f => v ∈ X.verts f := by
    intro f hf
    obtain ⟨v, a, c⟩ := (mem_filter.1 hf).2
    exact mem_biUnion.2 ⟨v, a, mem_filter.2 ⟨mem_univ _, c⟩⟩
  calc _ ≤ ∑ f ∈ (X.verts e).biUnion fun v => univ.filter fun f => v ∈ X.verts f, X.lam f :=
        sum_le_sum_of_subset_of_nonneg sub fun f _ _ => h.lam0 f
    _ ≤ ∑ v ∈ X.verts e, ∑ f ∈ univ.filter (fun f => v ∈ X.verts f), X.lam f := sum_biUnion_le' _ _ h.lam0
    _ ≤ ∑ _v ∈ X.verts e, 2 * δ := sum_le_sum fun v _ => by
        simp only [lam, ← mul_sum]; linarith [h.load v]
    _ = #(X.verts e) * (2 * δ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ b * (2 * δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast h.card e) (by linarith [h.delta_le.2])
    _ ≤ _ := by linarith [h.small]

lemma sum_nb (e : E) : ∑ f ∈ X.nb e, X.lam f ≤ 1 / 2 :=
  (sum_le_sum_of_subset_of_nonneg (fun f hf => mem_filter.2 ⟨mem_univ _, (mem_nb.1 hf).2⟩) fun f _ _ => h.lam0 f).trans (h.sum_meet e)

lemma prod_pos (s : Finset E) : 0 < ∏ f ∈ s, (1 - X.lam f) := Finset.prod_pos fun f _ => by linarith [h.lam_le f]

lemma half_le_prod (e : E) : 1 / 2 ≤ ∏ f ∈ X.nb e, (1 - X.lam f) := by
  refine le_trans ?_ (one_sub_sum_le_prod _ _ (fun f _ => h.lam0 f) fun f _ => (h.lam_le f).trans (by norm_num))
  linarith [h.sum_nb e]

lemma op0 (e : E) : 0 ≤ X.op e := div_nonneg (h.pi0 e) (h.prod_pos _).le

lemma op_le (e : E) : X.op e ≤ X.lam e := by
  unfold op
  rw [div_le_iff₀ (h.prod_pos _), show X.lam e = 2 * X.pi e from rfl]
  nlinarith [h.half_le_prod e, h.pi0 e]

lemma op_mul (e : E) : X.op e * ∏ f ∈ X.nb e, (1 - X.lam f) = X.pi e := div_mul_cancel₀ _ (h.prod_pos _).ne'

end Good

/-! ## The probability space -/

/-- The law of the state of a candidate: absent, open or dead. -/
def stLaw (X : Sys V E C) (e : E) : Option Bool → ℝ
  | none => 1 - X.lam e
  | some true => X.op e
  | some false => X.lam e - X.op e

lemma sum_state (f : Option Bool → ℝ) : ∑ s, f s = f none + f (some true) + f (some false) := by
  rw [Fintype.sum_option, Fintype.sum_bool]; ring

/-- One variable for each candidate, one variable for each vertex. -/
def space (X : Sys V E C) (h : X.Good b Δ δ ε) : FinProd where
  ι := E ⊕ V
  Ω := Sum.elim (fun _ => Option Bool) fun _ => C
  instFΩ i := match i with
    | .inl _ => inferInstanceAs (Fintype (Option Bool))
    | .inr _ => inferInstanceAs (Fintype C)
  instDΩ i := match i with
    | .inl _ => inferInstanceAs (DecidableEq (Option Bool))
    | .inr _ => inferInstanceAs (DecidableEq C)
  p i := match i with
    | .inl e => X.stLaw e
    | .inr v => X.fr v
  p_nonneg i a := by
    rcases i with e | v
    · change 0 ≤ X.stLaw e a
      rcases (a : Option Bool) with _ | _ | _
      · change 0 ≤ 1 - X.lam e; linarith [h.lam_le e]
      · change 0 ≤ X.lam e - X.op e; linarith [h.op_le e]
      · exact h.op0 e
    · exact h.fr0 v a
  p_sum i := by
    rcases i with e | v
    · change ∑ s : Option Bool, X.stLaw e s = 1
      rw [sum_state]; simp only [stLaw]; ring
    · exact h.fr1 v

variable {h : X.Good b Δ δ ε}

/-- The variable of a candidate. -/
def iC (h : X.Good b Δ δ ε) (e : E) : (X.space h).ι := Sum.inl e

/-- The variable of a vertex. -/
def iV (h : X.Good b Δ δ ε) (v : V) : (X.space h).ι := Sum.inr v

lemma iC_inj {e f : E} : iC h e = iC h f ↔ e = f := Sum.inl_injective.eq_iff
lemma iV_inj {v w : V} : iV h v = iV h w ↔ v = w := Sum.inr_injective.eq_iff
lemma iC_ne_iV (e : E) (v : V) : iC h e ≠ iV h v := Sum.inl_ne_inr

lemma var_cases (i : (X.space h).ι) : (∃ e, i = iC h e) ∨ ∃ v, i = iV h v := by
  rcases i with e | v
  exacts [.inl ⟨e, rfl⟩, .inr ⟨v, rfl⟩]

/-- The state of a candidate. -/
def st (ω : (X.space h).Outcome) (e : E) : Option Bool := ω (iC h e)

/-- The label drawn in advance. -/
def fl (ω : (X.space h).Outcome) (v : V) : C := ω (iV h v)

/-- `e` is kept: it is open and no candidate in conflict is proposed. -/
def Kept (ω : (X.space h).Outcome) (e : E) : Prop := st ω e = some true ∧ ∀ f ∈ X.nb e, st ω f = none

instance (ω : (X.space h).Outcome) (e : E) : Decidable (Kept ω e) := by unfold Kept; infer_instance

/-- The indicator of a kept candidate. -/
def kp (ω : (X.space h).Outcome) (e : E) : ℝ := if Kept ω e then 1 else 0

/-- Kept candidates with a common vertex are equal. -/
lemma Kept.unique {ω : (X.space h).Outcome} {e f : E} (he : Kept ω e) (hf : Kept ω f) {v : V} (h1 : v ∈ X.verts e) (h2 : v ∈ X.verts f) :
    e = f := by
  by_contra c
  have := he.2 f (mem_nb.2 ⟨fun h => c h.symm, v, h1, h2⟩)
  rw [hf.1] at this
  exact absurd this (by simp)

open Classical in
/-- The label of a vertex. -/
def lab (ω : (X.space h).Outcome) (v : V) : C := if H : ∃ e, Kept ω e ∧ v ∈ X.verts e then X.ol H.choose v else fl ω v

lemma lab_kept {ω : (X.space h).Outcome} {e : E} (he : Kept ω e) {v : V} (hv : v ∈ X.verts e) : lab ω v = X.ol e v := by
  have H : ∃ e, Kept ω e ∧ v ∈ X.verts e := ⟨e, he, hv⟩
  unfold lab
  rw [dif_pos H, H.choose_spec.1.unique he H.choose_spec.2 hv]

lemma lab_free {ω : (X.space h).Outcome} {v : V} (H : ¬ ∃ e, Kept ω e ∧ v ∈ X.verts e) : lab ω v = fl ω v := dif_neg H

/-! ## Probabilities of states -/

/-- The expectation of a product of functions of single variables. -/
lemma _root_.Decomp.Place.expect_prod_univ (P : FinProd) (f : ∀ i, P.Ω i → ℝ) : P.expect (fun ω => ∏ i, f i (ω i)) = ∏ i, ∑ a, P.p i a * f i a := by
  rw [Toolbox.Proofs.expect_prod P univ (fun i ω => f i (ω i)) fun i _ ω η he => by simp only [he i rfl]]
  exact prod_congr rfl fun i _ => ExpectTools.expect_coord P i (f i)

lemma prod_idx (h : X.Good b Δ δ ε) (k : E ⊕ V → ℝ) : ∏ i : (X.space h).ι, k i = (∏ e, k (.inl e)) * ∏ v, k (.inr v) := Fintype.prod_sum_type k

lemma sum_idx (h : X.Good b Δ δ ε) (k : E ⊕ V → ℝ) : ∑ i : (X.space h).ι, k i = ∑ e, k (.inl e) + ∑ v, k (.inr v) := Fintype.sum_sum_type k

/-- All candidates of `O` are open, all those of `Z` are absent. -/
lemma expect_states (h : X.Good b Δ δ ε) (O Z : Finset E) (hOZ : Disjoint O Z) :
    (X.space h).expect (fun ω => if (∀ e ∈ O, st ω e = some true) ∧ ∀ f ∈ Z, st ω f = none then 1 else 0)
      = (∏ e ∈ O, X.op e) * ∏ f ∈ Z, (1 - X.lam f) := by
  set g : E → Option Bool → ℝ := fun e s => if e ∈ O then (if s = some true then 1 else 0) else if e ∈ Z then (if s = none then 1 else 0) else 1 with hg
  have e1 : ∀ ω : (X.space h).Outcome, (if (∀ e ∈ O, st ω e = some true) ∧ ∀ f ∈ Z, st ω f = none then (1 : ℝ) else 0) = ∏ e, g e (st ω e) := by
    intro ω
    split_ifs with c
    · refine (prod_eq_one fun e _ => ?_).symm
      rw [hg]
      by_cases a : e ∈ O
      · simp only [a, if_true, c.1 e a]
      · by_cases a' : e ∈ Z
        · simp only [a, a', if_true, if_false, c.2 e a']
        · simp only [a, a', if_false]
    · rw [not_and_or] at c
      push Not at c
      rcases c with ⟨e, he, hs⟩ | ⟨e, he, hs⟩
      · exact (prod_eq_zero (mem_univ e) (by rw [hg]; simp only [he, if_true, hs, if_false])).symm
      · have : e ∉ O := fun c => disjoint_left.1 hOZ c he
        exact (prod_eq_zero (mem_univ e) (by rw [hg]; simp only [this, he, if_true, if_false, hs])).symm
  rw [FinProd.expect_congr _ e1]
  set G : ∀ i, (X.space h).Ω i → ℝ := fun i => match i with
    | .inl e => g e
    | .inr _ => fun _ => 1 with hG
  have e2 : ∀ ω : (X.space h).Outcome, ∏ e, g e (st ω e) = ∏ i, G i (ω i) := by
    intro ω
    refine Eq.symm ((prod_idx h fun i => G i (ω i)).trans ?_)
    have : ∏ v : V, G (.inr v) (ω (.inr v)) = 1 := prod_eq_one fun v _ => rfl
    rw [this, mul_one]; rfl
  rw [FinProd.expect_congr _ e2, expect_prod_univ]
  have e4 : ∀ i, ∑ a, (X.space h).p i a * G i a = Sum.elim (fun e => if e ∈ O then X.op e else if e ∈ Z then 1 - X.lam e else 1) (fun _ => 1) i := by
    rintro (e | v)
    · change ∑ s : Option Bool, X.stLaw e s * g e s = if e ∈ O then X.op e else if e ∈ Z then 1 - X.lam e else 1
      rw [sum_state, hg]
      by_cases a : e ∈ O
      · simp [a, stLaw]
      · by_cases a' : e ∈ Z
        · simp [a, a', stLaw]
        · simp [a, a', stLaw]
    · change ∑ c : C, X.fr v c * 1 = 1
      simp only [mul_one]; exact h.fr1 v
  rw [prod_congr rfl fun i _ => e4 i]
  refine (prod_idx h _).trans ?_
  simp only [Sum.elim_inl, Sum.elim_inr, prod_const_one, mul_one]
  have e5 : ∀ e, (if e ∈ O then X.op e else if e ∈ Z then 1 - X.lam e else 1) = (if e ∈ O then X.op e else 1) * if e ∈ Z then 1 - X.lam e else 1 := by
    intro e
    by_cases a : e ∈ O
    · have : e ∉ Z := fun c => disjoint_left.1 hOZ a c
      simp [a, this]
    · simp [a]
  rw [prod_congr rfl fun e _ => e5 e, prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]

/-- **A candidate is kept with probability exactly `pi e`.** -/
theorem expect_kp (h : X.Good b Δ δ ε) (e : E) : (X.space h).expect (fun ω => kp ω e) = X.pi e := by
  rw [← h.op_mul e]
  have := expect_states h {e} (X.nb e) (disjoint_singleton_left.2 (self_notMem_nb e))
  rw [prod_singleton] at this
  rw [← this]
  refine FinProd.expect_congr _ fun ω => ?_
  unfold kp Kept
  simp only [mem_singleton, forall_eq]

lemma kp01 (ω : (X.space h).Outcome) (e : E) : kp ω e = 0 ∨ kp ω e = 1 := by unfold kp; split_ifs <;> simp

lemma kp0 (ω : (X.space h).Outcome) (e : E) : 0 ≤ kp ω e := by rcases kp01 ω e with c | c <;> rw [c]; norm_num

/-- Two disjoint candidates are almost independent. -/
theorem kp_disjoint (h : X.Good b Δ δ ε) {e f : E} (hd : Disjoint (X.verts e) (X.verts f)) :
    |(X.space h).expect (fun ω => kp ω e * kp ω f) - X.pi e * X.pi f| ≤ 4 * b ^ 2 * ε * (X.pi e * X.pi f) := by
  have hef : e ≠ f := by
    rintro rfl
    obtain ⟨v, hv⟩ := h.ne e
    exact disjoint_left.1 hd hv hv
  have n1 : e ∉ X.nb f := fun c => by obtain ⟨-, v, a, a'⟩ := mem_nb.1 c; exact disjoint_left.1 hd a' a
  have n2 : f ∉ X.nb e := fun c => n1 (nb_comm.1 c)
  have E1 : (X.space h).expect (fun ω => kp ω e * kp ω f) = X.op e * X.op f * ∏ g ∈ X.nb e ∪ X.nb f, (1 - X.lam g) := by
    have := expect_states h {e, f} (X.nb e ∪ X.nb f) (by
      rw [disjoint_left]
      intro g hg hg'
      rcases mem_insert.1 hg with rfl | hg
      · rcases mem_union.1 hg' with c | c; exacts [self_notMem_nb _ c, n1 c]
      · rw [mem_singleton] at hg; subst hg
        rcases mem_union.1 hg' with c | c; exacts [n2 c, self_notMem_nb _ c])
    rw [prod_pair hef] at this
    rw [← this]
    refine FinProd.expect_congr _ fun ω => ?_
    have iff : (Kept ω e ∧ Kept ω f) ↔ ((∀ e' ∈ ({e, f} : Finset E), st ω e' = some true) ∧ ∀ g ∈ X.nb e ∪ X.nb f, st ω g = none) := by
      unfold Kept
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_union, or_imp, forall_and]
      tauto
    rw [← if_congr iff rfl rfl]
    unfold kp
    by_cases a : Kept ω e <;> by_cases a' : Kept ω f <;> simp [a, a']
  set I := ∏ g ∈ X.nb e ∩ X.nb f, (1 - X.lam g) with hI
  set T := ∑ g ∈ X.nb e ∩ X.nb f, X.lam g with hT
  have key : (X.space h).expect (fun ω => kp ω e * kp ω f) * I = X.pi e * X.pi f := by
    rw [E1, ← h.op_mul e, ← h.op_mul f, hI, mul_assoc, prod_union_inter]; ring
  have T0 : 0 ≤ T := sum_nonneg fun g _ => h.lam0 g
  have T1 : T ≤ 2 * b ^ 2 * ε := by
    have sub : X.nb e ∩ X.nb f ⊆ (X.verts e ×ˢ X.verts f).biUnion fun z => univ.filter fun g => z.1 ∈ X.verts g ∧ z.2 ∈ X.verts g := by
      intro g hg
      obtain ⟨a, a'⟩ := mem_inter.1 hg
      obtain ⟨-, v, v1, v2⟩ := mem_nb.1 a
      obtain ⟨-, w, w1, w2⟩ := mem_nb.1 a'
      exact mem_biUnion.2 ⟨(v, w), mem_product.2 ⟨v1, w1⟩, mem_filter.2 ⟨mem_univ _, v2, w2⟩⟩
    calc T ≤ ∑ g ∈ (X.verts e ×ˢ X.verts f).biUnion fun z => univ.filter fun g => z.1 ∈ X.verts g ∧ z.2 ∈ X.verts g, X.lam g :=
          sum_le_sum_of_subset_of_nonneg sub fun g _ _ => h.lam0 g
      _ ≤ ∑ z ∈ X.verts e ×ˢ X.verts f, ∑ g ∈ univ.filter (fun g => z.1 ∈ X.verts g ∧ z.2 ∈ X.verts g), X.lam g :=
          sum_biUnion_le' _ _ h.lam0
      _ ≤ ∑ _z ∈ X.verts e ×ˢ X.verts f, 2 * ε := sum_le_sum fun z hz => by
          obtain ⟨z1, z2⟩ := mem_product.1 hz
          simp only [lam, ← mul_sum]
          linarith [h.pair z.1 z.2 fun c => disjoint_left.1 hd z1 (c ▸ z2)]
      _ = #(X.verts e) * #(X.verts f) * (2 * ε) := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring
      _ ≤ b * b * (2 * ε) := by
          have := h.eps0
          have a1 : (#(X.verts e) : ℝ) ≤ b := by exact_mod_cast h.card e
          have a2 : (#(X.verts f) : ℝ) ≤ b := by exact_mod_cast h.card f
          gcongr
      _ = _ := by ring
  have I1 : 1 - T ≤ I := one_sub_sum_le_prod _ _ (fun g _ => h.lam0 g) fun g _ => (h.lam_le g).trans (by norm_num)
  have I2 : I ≤ 1 := Finset.prod_le_one₀ (fun g _ => by linarith [h.lam_le g]) fun g _ => by linarith [h.lam0 g]
  have T2 : T ≤ 1 / 2 := by linarith [h.smallε]
  have p0 : 0 ≤ X.pi e * X.pi f := mul_nonneg (h.pi0 e) (h.pi0 f)
  set Q := (X.space h).expect (fun ω => kp ω e * kp ω f)
  have Q0 : 0 ≤ Q := Prob.expect_nonneg _ fun ω => mul_nonneg (kp0 ω e) (kp0 ω f)
  have Q1 : X.pi e * X.pi f ≤ Q := by rw [← key]; exact mul_le_of_le_one_right Q0 I2
  have Q2 : Q ≤ 2 * (X.pi e * X.pi f) := by nlinarith
  rw [abs_of_nonneg (by linarith)]
  have : Q - X.pi e * X.pi f = Q * (1 - I) := by rw [mul_sub, key, mul_one]
  rw [this]
  calc Q * (1 - I) ≤ (2 * (X.pi e * X.pi f)) * T := mul_le_mul Q2 (by linarith) (by linarith) (by linarith)
    _ ≤ (2 * (X.pi e * X.pi f)) * (2 * b ^ 2 * ε) := mul_le_mul_of_nonneg_left T1 (by linarith)
    _ = _ := by ring

end Sys

end

end Decomp.Place
