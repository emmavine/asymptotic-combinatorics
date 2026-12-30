module

public import Decomp.Place.Cov

@[expose] public section

/-!
# What changes if one variable is replaced

The replacement of one variable changes the labels of a bounded number of vertices. If every vertex is in few proposals, the sum of the
conditional probabilities that the label of a given vertex changes is small. Hence the deviation of the degrees.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place.Sys

open Finset Function ArcMarginals

noncomputable section

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
  {X : Sys V E C} {b Δ : ℕ} {δ ε : ℝ} {h : X.Good b Δ δ ε}

/-! ## Dependencies -/

lemma Good.nb_card (h : X.Good b Δ δ ε) (e : E) : #(X.nb e) ≤ b * Δ := by
  have sub : X.nb e ⊆ (X.verts e).biUnion X.cand := by
    intro f hf
    obtain ⟨-, v, a, c⟩ := mem_nb.1 hf
    exact mem_biUnion.2 ⟨v, a, mem_cand.2 c⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ fun v _ => h.deg v).trans (Nat.mul_le_mul_right _ (h.card e)))

/-- The candidates which may influence the label of a vertex. -/
def near (X : Sys V E C) (v : V) : Finset E := X.cand v ∪ (X.cand v).biUnion X.nb

/-- The variables read by the label of a vertex. -/
def rd (h : X.Good b Δ δ ε) (v : V) : Finset (X.space h).ι := insert (iV h v) ((X.near v).image (iC h))

lemma near_card (h : X.Good b Δ δ ε) (v : V) : #(X.near v) ≤ Δ + Δ * (b * Δ) :=
  (card_union_le _ _).trans (Nat.add_le_add (h.deg v) ((card_biUnion_le_card_mul _ _ _ fun e _ => h.nb_card e).trans (Nat.mul_le_mul_right _ (h.deg v))))

lemma rd_card (h : X.Good b Δ δ ε) (v : V) : #(rd h v) ≤ Δ + Δ * (b * Δ) + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (near_card h v)) 1)

lemma mem_near {v : V} {e : E} : e ∈ X.near v ↔ v ∈ X.verts e ∨ ∃ f, v ∈ X.verts f ∧ e ∈ X.nb f := by
  simp [near, mem_cand]

/-- A variable is read by few labels. -/
lemma rd_deg (h : X.Good b Δ δ ε) (i : (X.space h).ι) : #(univ.filter fun v => i ∈ rd h v) ≤ b + b * Δ * b + 1 := by
  rcases var_cases i with ⟨e, rfl⟩ | ⟨w, rfl⟩
  · have sub : (univ.filter fun v => iC h e ∈ rd h v) ⊆ X.verts e ∪ (X.nb e).biUnion X.verts := by
      intro v hv
      rcases mem_insert.1 (mem_filter.1 hv).2 with c | c
      · exact absurd c (iC_ne_iV e v)
      · obtain ⟨f, hf, hfe⟩ := mem_image.1 c
        rw [iC_inj] at hfe; subst hfe
        rcases mem_near.1 hf with c | ⟨g, g1, g2⟩
        · exact mem_union_left _ c
        · exact mem_union_right _ (mem_biUnion.2 ⟨g, nb_comm.1 g2, g1⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    have h1 := card_biUnion_le_card_mul (X.nb e) X.verts b fun f _ => h.card f
    have h2 := Nat.mul_le_mul_right b (h.nb_card e)
    have h3 := h.card e
    omega
  · have sub : (univ.filter fun v => iV h w ∈ rd h v) ⊆ {w} := by
      intro v hv
      rcases mem_insert.1 (mem_filter.1 hv).2 with c | c
      · exact mem_singleton.2 (iV_inj.1 c).symm
      · obtain ⟨f, hf, hfe⟩ := mem_image.1 c
        exact absurd hfe (iC_ne_iV f w)
    refine (card_le_card sub).trans ?_
    rw [card_singleton]; omega

/-- If the kept candidates at `v` are the same, the label is the same. -/
lemma lab_congr {ω η : (X.space h).Outcome} {v : V} (h1 : ∀ e, v ∈ X.verts e → (Kept ω e ↔ Kept η e)) (h2 : fl ω v = fl η v) : lab ω v = lab η v := by
  by_cases H : ∃ e, Kept ω e ∧ v ∈ X.verts e
  · obtain ⟨e, he, hv⟩ := H
    rw [lab_kept he hv, lab_kept ((h1 e hv).1 he) hv]
  · have H' : ¬ ∃ e, Kept η e ∧ v ∈ X.verts e := fun ⟨e, he, hv⟩ => H ⟨e, (h1 e hv).2 he, hv⟩
    rw [lab_free H, lab_free H', h2]

lemma kept_congr {ω η : (X.space h).Outcome} {e : E} (H : ∀ f ∈ insert e (X.nb e), st ω f = st η f) : Kept ω e ↔ Kept η e := by
  unfold Kept
  rw [H e (mem_insert_self _ _)]
  exact and_congr Iff.rfl (forall₂_congr fun f hf => by rw [H f (mem_insert_of_mem hf)])

lemma lab_dep (v : V) : (X.space h).DependsOn (fun ω => lab ω v) ↑(rd h v) := by
  intro ω η H
  refine lab_congr (fun e he => kept_congr fun f hf => H _ (mem_coe.2 (mem_insert_of_mem (mem_image_of_mem _ ?_)))) (H _ (mem_coe.2 (mem_insert_self _ _)))
  rcases mem_insert.1 hf with rfl | hf
  · exact mem_near.2 (.inl he)
  · exact mem_near.2 (.inr ⟨e, he, hf⟩)

/-! ## The labels that change -/

lemma st_update_ne (ω : (X.space h).Outcome) {e f : E} (hf : f ≠ e) (s) : st (update ω (iC h e) s) f = st ω f :=
  update_of_ne (fun c => hf (iC_inj.1 c)) _ _

lemma fl_update_iC (ω : (X.space h).Outcome) (e : E) (s) (v : V) : fl (update ω (iC h e) s) v = fl ω v :=
  update_of_ne (iC_ne_iV e v).symm _ _

lemma st_update_iV (ω : (X.space h).Outcome) (v : V) (s) (e : E) : st (update ω (iV h v) s) e = st ω e :=
  update_of_ne (iC_ne_iV e v) _ _

lemma fl_update_ne (ω : (X.space h).Outcome) {v w : V} (hw : w ≠ v) (s) : fl (update ω (iV h v) s) w = fl ω w :=
  update_of_ne (fun c => hw (iV_inj.1 c)) _ _

/-- A free variable changes at most one label. -/
lemma lab_update_iV (ω : (X.space h).Outcome) {v w : V} (hw : w ≠ v) (s) : lab (update ω (iV h v) s) w = lab ω w :=
  lab_congr (fun _ _ => kept_congr fun _ _ => st_update_iV _ _ _ _) (fl_update_ne _ hw _)

/-- The variable of a candidate changes only its own labels and those of the kept candidates in conflict with it. -/
lemma lab_update_iC (ω : (X.space h).Outcome) {e : E} {s} {v : V} (hne : lab (update ω (iC h e) s) v ≠ lab ω v) :
    v ∈ X.verts e ∨ ∃ f ∈ X.nb e, v ∈ X.verts f ∧ (Kept ω f ∨ Kept (update ω (iC h e) s) f) := by
  by_contra c
  push Not at c
  obtain ⟨c1, c2⟩ := c
  refine hne (lab_congr (fun f hf => ?_) (fl_update_iC _ _ _ _))
  by_cases hfe : f ∈ X.nb e
  · exact ⟨fun k => absurd k (c2 f hfe hf).2, fun k => absurd k (c2 f hfe hf).1⟩
  · refine kept_congr fun g hg => st_update_ne _ ?_ _
    rintro rfl
    rcases mem_insert.1 hg with rfl | hg
    · exact c1 hf
    · exact hfe (nb_comm.1 hg)

/-- Few kept candidates are in conflict with a given one. -/
lemma kept_nb_card (h : X.Good b Δ δ ε) (ω : (X.space h).Outcome) (e : E) : #((X.nb e).filter fun f => Kept ω f) ≤ b := by
  refine (card_le_card_of_forall_subsingleton (fun f v => v ∈ X.verts f) (fun f hf => (mem_nb.1 (mem_filter.1 hf).1).2) fun v _ f hf g hg => ?_).trans (h.card e)
  exact (mem_filter.1 hf.1).2.unique (mem_filter.1 hg.1).2 hf.2 hg.2

/-- **The replacement of one variable changes at most `b + 2 b² + 1` labels.** -/
theorem change_card (h : X.Good b Δ δ ε) (ω : (X.space h).Outcome) (i) (s) :
    #(univ.filter fun v => lab (update ω i s) v ≠ lab ω v) ≤ b + 2 * b ^ 2 + 1 := by
  rcases var_cases i with ⟨e, rfl⟩ | ⟨w, rfl⟩
  · set ω' := update ω (iC h e) s
    have sub : (univ.filter fun v => lab ω' v ≠ lab ω v) ⊆
        X.verts e ∪ (((X.nb e).filter fun f => Kept ω f).biUnion X.verts ∪ ((X.nb e).filter fun f => Kept ω' f).biUnion X.verts) := by
      intro v hv
      rcases lab_update_iC ω (mem_filter.1 hv).2 with c | ⟨f, f1, f2, c | c⟩
      · exact mem_union_left _ c
      · exact mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨f, mem_filter.2 ⟨f1, c⟩, f2⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨f, mem_filter.2 ⟨f1, c⟩, f2⟩))
    have one : ∀ η : (X.space h).Outcome, #(((X.nb e).filter fun f => Kept η f).biUnion X.verts) ≤ b * b := fun η =>
      (card_biUnion_le_card_mul _ _ _ fun f _ => h.card f).trans (Nat.mul_le_mul_right _ (kept_nb_card h η e))
    have h1 := card_union_le (X.verts e) (((X.nb e).filter fun f => Kept ω f).biUnion X.verts ∪ ((X.nb e).filter fun f => Kept ω' f).biUnion X.verts)
    have h2 := card_union_le (((X.nb e).filter fun f => Kept ω f).biUnion X.verts) (((X.nb e).filter fun f => Kept ω' f).biUnion X.verts)
    have h3 := one ω
    have h4 := one ω'
    have h5 := h.card e
    refine (card_le_card sub).trans ?_
    rw [sq]; omega
  · refine (card_le_card (t := {w}) fun v hv => ?_).trans (by rw [card_singleton]; omega)
    by_contra c
    exact (mem_filter.1 hv).2 (lab_update_iV ω (fun a => c (mem_singleton.2 a)) s)

/-! ## The conditional probabilities of a change -/

/-- The proposals at a vertex. -/
def props (ω : (X.space h).Outcome) (v : V) : Finset E := (X.cand v).filter fun e => st ω e ≠ none

/-- An upper bound for the probability that the state of `e` changes. -/
def rs (ω : (X.space h).Outcome) (e : E) : ℝ := X.lam e + if st ω e ≠ none then 1 else 0

lemma rs0 (ω : (X.space h).Outcome) (e : E) : 0 ≤ rs ω e := add_nonneg (h.lam0 e) (by split_ifs <;> norm_num)

lemma sum_rs (h : X.Good b Δ δ ε) [Nonempty E] (ω : (X.space h).Outcome) (v : V) : ∑ e ∈ X.cand v, rs ω e ≤ 1 + #(props ω v) := by
  unfold rs
  rw [sum_add_distrib]
  refine add_le_add ?_ (le_of_eq ?_)
  · have := h.load v
    simp only [lam, ← mul_sum]
    have h2 := h.delta_le.1
    have h3 : ∑ e ∈ X.cand v, X.pi e ≤ δ := this
    linarith
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl

/-- The probability that a new state is different. -/
lemma sum_change_le (h : X.Good b Δ δ ε) (ω : (X.space h).Outcome) (e : E) (f : (X.space h).Ω (iC h e) → ℝ)
    (hf : ∀ s, f s = 0 ∨ (update ω (iC h e) s ≠ ω ∧ f s = (X.space h).p (iC h e) s)) : ∑ s, f s ≤ rs ω e := by
  by_cases c : st ω e = none
  · have e1 : ∀ s : Option Bool, f s ≤ if s = none then 0 else X.stLaw e s := by
      intro s
      rcases hf s with a | ⟨a, a'⟩
      · rw [a]; split_ifs; exacts [le_rfl, (X.space h).p_nonneg (iC h e) s]
      · have : s ≠ none := fun a' => a (by
          have : s = ω (iC h e) := a'.trans c.symm
          rw [this, update_eq_self])
        rw [if_neg this]; exact le_of_eq a'
    refine (sum_le_sum fun s _ => e1 s).trans ((le_of_eq (sum_state fun s => if s = none then 0 else X.stLaw e s)).trans ?_)
    unfold rs
    simp [stLaw, c]
  · refine (sum_le_sum (g := fun s => (X.space h).p (iC h e) s) fun s _ => ?_).trans ?_
    · rcases hf s with a | ⟨-, a⟩ <;> rw [a]
      exact (X.space h).p_nonneg _ s
    · rw [(X.space h).p_sum]
      unfold rs
      rw [if_pos c]; linarith [h.lam0 e]

open Classical in
/-- The part of one variable. -/
def flipAt (ξ : (X.space h).Outcome → Prop) (ω : (X.space h).Outcome) (i : (X.space h).ι) : ℝ :=
  ∑ s, if ¬(ξ ω ↔ ξ (update ω i s)) then (X.space h).p i s else 0

lemma flips_split (ξ : (X.space h).Outcome → Prop) (ω : (X.space h).Outcome) :
    Prob.flips ξ ω = ∑ e, flipAt ξ ω (iC h e) + ∑ v, flipAt ξ ω (iV h v) := sum_idx h (flipAt ξ ω)

/-- **The conditional probabilities.** `g` bounds the number of proposals at `v` and at the vertices of the candidates containing `v`. -/
theorem flips_mark (h : X.Good b Δ δ ε) (U : Finset C) (v : V) (ω : (X.space h).Outcome) {g : ℝ} (g0 : 0 ≤ g) (h1 : (#(props ω v) : ℝ) ≤ g)
    (h2 : ∀ e ∈ X.cand v, ∀ w ∈ X.verts e, (#(props ω w) : ℝ) ≤ g) :
    Prob.flips (fun ω => lab ω v ∈ U) ω ≤ (1 + g) * (1 + b * g) + 1 := by
  classical
  rw [flips_split]
  refine add_le_add ?_ ?_
  · rcases isEmpty_or_nonempty E with hE | hE
    · simp only [univ_eq_empty, sum_empty]; positivity
    have rel : ∀ e, flipAt (fun ω => lab ω v ∈ U) ω (iC h e) ≤
        if e ∈ X.cand v ∪ (props ω v).biUnion X.nb then rs ω e else 0 := by
      intro e
      unfold flipAt
      split_ifs with c
      · refine sum_change_le h ω e _ fun s => ?_
        by_cases a : update ω (iC h e) s = ω
        · exact .inl (if_neg (not_not.2 (by rw [a])))
        · split_ifs
          exacts [.inl rfl, .inr ⟨a, rfl⟩]
      · refine le_of_eq (sum_eq_zero fun s _ => if_neg (not_not.2 ?_))
        have : lab (update ω (iC h e) s) v = lab ω v := by
          by_contra a
          refine c ?_
          rcases lab_update_iC ω a with a1 | ⟨f, f1, f2, a2⟩
          · exact mem_union_left _ (mem_cand.2 a1)
          · refine mem_union_right _ (mem_biUnion.2 ⟨f, mem_filter.2 ⟨mem_cand.2 f2, ?_⟩, nb_comm.1 f1⟩)
            rcases a2 with a2 | a2
            · rw [a2.1]; simp
            · have := a2.1
              rw [st_update_ne ω (mem_nb.1 f1).1] at this
              rw [this]; simp
        simp only [this]
    refine (sum_le_sum fun e _ => rel e).trans ?_
    rw [sum_ite_mem, univ_inter]
    have cover : X.cand v ∪ (props ω v).biUnion X.nb ⊆ (insert v ((props ω v).biUnion X.verts)).biUnion X.cand := by
      intro e he
      rcases mem_union.1 he with a | a
      · exact mem_biUnion.2 ⟨v, mem_insert_self _ _, a⟩
      · obtain ⟨f, f1, f2⟩ := mem_biUnion.1 a
        obtain ⟨-, w, w1, w2⟩ := mem_nb.1 f2
        exact mem_biUnion.2 ⟨w, mem_insert_of_mem (mem_biUnion.2 ⟨f, f1, w1⟩), mem_cand.2 w2⟩
    calc _ ≤ ∑ e ∈ (insert v ((props ω v).biUnion X.verts)).biUnion X.cand, rs ω e := sum_le_sum_of_subset_of_nonneg cover fun e _ _ => rs0 ω e
      _ ≤ ∑ w ∈ insert v ((props ω v).biUnion X.verts), ∑ e ∈ X.cand w, rs ω e := sum_biUnion_le' _ _ (rs0 ω)
      _ ≤ ∑ w ∈ insert v ((props ω v).biUnion X.verts), (1 + g) := sum_le_sum fun w hw => (sum_rs h ω w).trans (by
          rcases mem_insert.1 hw with rfl | hw
          · linarith
          · obtain ⟨f, f1, f2⟩ := mem_biUnion.1 hw
            linarith [h2 f (mem_filter.1 f1).1 w f2])
      _ = #(insert v ((props ω v).biUnion X.verts)) * (1 + g) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (1 + b * g) * (1 + g) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have c1 : #(insert v ((props ω v).biUnion X.verts)) ≤ #(props ω v) * b + 1 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right (card_biUnion_le_card_mul _ _ _ fun f _ => h.card f) 1)
          have c2 : (#(insert v ((props ω v).biUnion X.verts)) : ℝ) ≤ #(props ω v) * b + 1 := by exact_mod_cast c1
          have c3 : (#(props ω v) : ℝ) * b ≤ g * b := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          linarith
      _ = _ := mul_comm _ _
  · have one : ∀ w, flipAt (fun ω => lab ω v ∈ U) ω (iV h w) ≤ if w = v then 1 else 0 := by
      intro w
      unfold flipAt
      split_ifs with c
      · refine (sum_le_sum (g := fun s => (X.space h).p (iV h w) s) fun s _ => ?_).trans ((X.space h).p_sum _).le
        split_ifs; exacts [(X.space h).p_nonneg _ s, le_rfl]
      · refine le_of_eq (sum_eq_zero fun s _ => if_neg (not_not.2 ?_))
        simp only [lab_update_iV ω (fun a => c a.symm)]
    refine (sum_le_sum fun w _ => one w).trans ?_
    simp

/-! ## Few proposals at each vertex -/

theorem props_tail (h : X.Good b Δ δ ε) (v : V) (g : ℝ) : (X.space h).prob (fun ω => ¬ (#(props ω v) : ℝ) ≤ g) ≤ Real.exp (1 - g) := by
  classical
  rcases isEmpty_or_nonempty E with hE | hE
  · by_cases g0 : 0 ≤ g
    · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
      rw [← FinProd.prob_false (X.space h)]
      congr 1; funext ω
      have : props ω v = ∅ := eq_empty_of_isEmpty _
      simp [this, g0]
    · exact (Prob.prob_le_one _ _).trans (Real.one_le_exp (by linarith))
  set f : ∀ i, (X.space h).Ω i → ℝ := fun i => match i with
    | .inl e => fun s : Option Bool => if e ∈ X.cand v ∧ s ≠ none then Real.exp 1 else 1
    | .inr _ => fun _ => 1 with hf
  have e1 : ∀ ω : (X.space h).Outcome, ∏ i, f i (ω i) = Real.exp #(props ω v) := by
    intro ω
    refine (prod_idx h fun i => f i (ω i)).trans ?_
    have a1 : ∏ w : V, f (.inr w) (ω (.inr w)) = 1 := prod_eq_one fun w _ => rfl
    have a2 : ∀ e, f (.inl e) (ω (.inl e)) = if e ∈ props ω v then Real.exp 1 else 1 := fun e => by
      change (if e ∈ X.cand v ∧ st ω e ≠ none then Real.exp 1 else 1) = _
      exact if_congr (by unfold props; rw [mem_filter]) rfl rfl
    rw [a1, mul_one, prod_congr rfl fun e _ => a2 e, prod_ite_mem, univ_inter, prod_const, ← Real.exp_nat_mul, mul_one]
  have e2 : (X.space h).expect (fun ω => Real.exp #(props ω v)) ≤ Real.exp 1 := by
    rw [← FinProd.expect_congr _ e1, expect_prod_univ]
    have a : ∀ i, ∑ s, (X.space h).p i s * f i s = Sum.elim (fun e => if e ∈ X.cand v then 1 + X.lam e * (Real.exp 1 - 1) else 1) (fun _ => 1) i := by
      rintro (e | w)
      · change ∑ s : Option Bool, X.stLaw e s * (if e ∈ X.cand v ∧ s ≠ none then Real.exp 1 else 1) = if e ∈ X.cand v then 1 + X.lam e * (Real.exp 1 - 1) else 1
        rw [sum_state]
        by_cases c : e ∈ X.cand v
        · simp [c, stLaw]; ring
        · simp [c, stLaw]
      · change ∑ c : C, X.fr w c * 1 = 1
        simp only [mul_one]; exact h.fr1 w
    rw [prod_congr rfl fun i _ => a i]
    refine (le_of_eq (prod_idx h _)).trans ?_
    simp only [Sum.elim_inl, Sum.elim_inr, prod_const_one, mul_one]
    rw [prod_ite_mem, univ_inter]
    calc ∏ e ∈ X.cand v, (1 + X.lam e * (Real.exp 1 - 1)) ≤ ∏ e ∈ X.cand v, Real.exp (X.lam e * 2) := by
          have x1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
          have x0 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          refine prod_le_prod₀ (fun e _ => by have := mul_nonneg (h.lam0 e) x0; linarith) fun e _ => ?_
          have := mul_le_mul_of_nonneg_left x1 (h.lam0 e)
          linarith [Real.add_one_le_exp (X.lam e * 2)]
      _ = Real.exp ((∑ e ∈ X.cand v, X.pi e) * 4) := by
          rw [← Real.exp_sum, sum_mul]; congr 1; exact sum_congr rfl fun e _ => by unfold lam; ring
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by
          have h3 : ∑ e ∈ X.cand v, X.pi e ≤ δ := h.load v
          linarith [h.delta_le.1])
  have e3 : (X.space h).prob (fun ω => ¬ (#(props ω v) : ℝ) ≤ g) * Real.exp g ≤ (X.space h).expect fun ω => Real.exp #(props ω v) := by
    rw [FinProd.prob_eq_expect, mul_comm, ← ExpectTools.expect_const_mul'']
    refine ExpectTools.expect_mono'' _ fun ω => ?_
    by_cases c : (#(props ω v) : ℝ) ≤ g
    · rw [if_neg (not_not.2 c), mul_zero]; exact (Real.exp_pos _).le
    · rw [if_pos c, mul_one]; exact Real.exp_le_exp.2 (not_le.1 c).le
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  exact e3.trans e2

end

end Decomp.Place.Sys
