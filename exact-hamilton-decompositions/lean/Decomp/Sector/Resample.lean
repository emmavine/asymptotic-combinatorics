module

public import Decomp.Sector.Witness

@[expose] public section

/-!
# Tests and the final law

* `Resampled P s G J`: `J` is the law of (initial outcome, final outcome, redrawn variables) of a resampling whose tests read at
  most `s` variables, with risk per variable at most `G`.
* `tests_final`: the resampling procedure for a family of tests gives such a law, and the final outcome passes the tests.

Adapted from `ArcMarginals/Realization/Witness/Tests.lean`, with the local cost of `Decomp/Sector/Witness.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Decomp.Sector

open Finset Toolbox.Landmarks ArcMarginals Realization Realization.Witness

noncomputable section

/-- **The final law**: properties which do not depend on the tests. -/
structure Resampled (P : FinProd) (s : ℕ) (G : ℝ) (J : P.Outcome × P.Outcome × Finset P.ι → ℝ) : Prop where
  nonneg : ∀ o, 0 ≤ J o
  total : ∑ o, J o = 1
  initial : ∀ x, ∑ o, (if o.1 = x then J o else 0) = P.weight x
  weight : ∀ o, J o ≠ 0 → P.weight o.2.1 ≠ 0
  agree : ∀ o, J o ≠ 0 → ∀ i ∉ o.2.2, o.2.1 i = o.1 i
  touched : TouchBound J s G
  /-- The local cost: an event which reads the variables of `U`, whose number may be very large. -/
  cost : ∀ (U : Finset P.ι) (E : P.Outcome → Prop) [DecidablePred E], P.DependsOn E ↑U →
    ∑ o, (if E o.2.1 then J o else 0) ≤ P.prob E * Real.exp (2 * G * U.card)

open Classical in
/-- The probability of an event for the final outcome. -/
def finalProb {P : FinProd} (J : P.Outcome × P.Outcome × Finset P.ι → ℝ) (E : P.Outcome → Prop) : ℝ :=
  ∑ o, if E o.2.1 then J o else 0

/-- The final outcome passes the tests. -/
def Passes {P : FinProd} (J : P.Outcome × P.Outcome × Finset P.ι → ℝ) (Te : Tests P) : Prop :=
  ∀ o, J o ≠ 0 → ∀ t, ¬ Te.fails t o.2.1

set_option maxHeartbeats 1000000 in
/-- **Moser-Tardos** with a risk per variable. `s` bounds the number of variables of a test. -/
theorem tests_final (P : FinProd) (Te : Tests P) (s : ℕ) (G : ℝ) (G0 : 0 ≤ G)
    (hcard : ∀ t, (Te.vars t).card ≤ s) (hone : ∀ t, P.prob (Te.fails t) < 1)
    (hrisk : ∀ i, ∑ t ∈ univ.filter (fun t => i ∈ Te.vars t), P.prob (Te.fails t) ≤ G)
    (small : 16 * (s : ℝ) * G ≤ 1) :
    ∃ J, Resampled P s G J ∧ Passes J Te := by
  classical
  -- a base outcome of positive weight
  obtain ⟨base, hbase⟩ : ∃ ω : P.Outcome, P.weight ω ≠ 0 := by
    by_contra h
    push Not at h
    have := P.sum_weight
    rw [sum_eq_zero fun ω _ => h ω] at this
    exact zero_ne_one this
  have pbase : ∀ i, P.p i (base i) ≠ 0 := fun i c =>
    hbase (prod_eq_zero (mem_univ i) c)
  have wpos : ∀ ω : P.Outcome, P.weight ω ≠ 0 ↔ ∀ i, P.p i (ω i) ≠ 0 := by
    intro ω
    unfold FinProd.weight
    rw [prod_ne_zero_iff]
    exact ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩
  -- restrictions
  set rst : Te.T → P.Outcome → P.Outcome := fun t ω i => if i ∈ Te.vars t then ω i else base i
    with hrst
  set cn : Te.T → Finset P.Outcome := fun t => Fintype.piFinset fun i =>
    if i ∈ Te.vars t then univ.filter (fun x => P.p i x ≠ 0) else {base i} with hcn
  set pw : Te.T → P.Outcome → ℝ := fun t c => ∏ i ∈ Te.vars t, P.p i (c i) with hpw
  have pw0 : ∀ t c, 0 ≤ pw t c := fun t c => prod_nonneg fun i _ => P.p_nonneg i _
  have mem_cn : ∀ t c, c ∈ cn t ↔ (∀ i ∈ Te.vars t, P.p i (c i) ≠ 0) ∧
      ∀ i ∉ Te.vars t, c i = base i := by
    intro t c
    simp only [hcn, Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := h i
        rw [if_pos hi] at this
        exact (mem_filter.1 this).2
      · have := h i
        rw [if_neg hi] at this
        exact mem_singleton.1 this
    · rintro ⟨h1, h2⟩ i
      split_ifs with hi
      · exact mem_filter.2 ⟨mem_univ _, h1 i hi⟩
      · exact mem_singleton.2 (h2 i hi)
  have rst_cn : ∀ t ω, P.weight ω ≠ 0 → rst t ω ∈ cn t := by
    intro t ω h
    refine (mem_cn t _).2 ⟨fun i hi => ?_, fun i hi => if_neg hi⟩
    simp only [hrst, if_pos hi]
    exact (wpos ω).1 h i
  have fails_rst : ∀ t ω, Te.fails t (rst t ω) ↔ Te.fails t ω := fun t ω =>
    Te.local_ t _ _ fun i hi => if_pos hi
  -- sums of `p` over one variable
  have sum_supp : ∀ i, ∑ x ∈ univ.filter (fun x => P.p i x ≠ 0), P.p i x = 1 := fun i => by
    rw [sum_filter_ne_zero, P.p_sum]
  have sum_cn : ∀ t, ∑ c ∈ cn t, pw t c = 1 := by
    intro t
    have e : ∀ c ∈ cn t, pw t c = ∏ i, if i ∈ Te.vars t then P.p i (c i) else 1 := by
      intro c _
      rw [prod_ite_mem, univ_inter]
    rw [sum_congr rfl e, hcn]
    simp only
    rw [← prod_univ_sum (fun i => if i ∈ Te.vars t then univ.filter (fun x => P.p i x ≠ 0)
      else {base i}) (fun i x => if i ∈ Te.vars t then P.p i x else 1)]
    refine prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ Te.vars t
    · simp only [if_pos hi]; exact sum_supp i
    · simp only [if_neg hi, sum_singleton]
  -- the probability of failure, read on the restrictions
  have fiber : ∀ t, ∀ c ∈ cn t,
      ∑ ω ∈ univ.filter (fun ω => rst t ω = c), P.weight ω = pw t c := by
    intro t c hc
    obtain ⟨_, h2⟩ := (mem_cn t c).1 hc
    have e : univ.filter (fun ω => rst t ω = c)
        = Fintype.piFinset fun i => if i ∈ Te.vars t then {c i} else univ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i
        split_ifs with hi
        · rw [mem_singleton, ← h]; exact (if_pos hi).symm
        · exact mem_univ _
      · intro h
        funext i
        by_cases hi : i ∈ Te.vars t
        · have := h i
          rw [if_pos hi, mem_singleton] at this
          simp only [hrst, if_pos hi, this]
        · simp only [hrst, if_neg hi, h2 i hi]
    rw [e]
    unfold FinProd.weight
    rw [← prod_univ_sum (fun i => if i ∈ Te.vars t then {c i} else univ) (fun i x => P.p i x)]
    simp only [hpw]
    rw [← prod_subset (subset_univ (Te.vars t)) fun i _ hi => by rw [if_neg hi, P.p_sum]]
    exact prod_congr rfl fun i hi => by rw [if_pos hi, sum_singleton]
  have prob_cn : ∀ t, ∑ b ∈ (cn t).filter (Te.fails t), pw t b ≤ P.prob (Te.fails t) := by
    intro t
    have e : ∀ b ∈ (cn t).filter (Te.fails t), pw t b
        = ∑ ω ∈ univ.filter (fun ω => rst t ω = b), P.weight ω := fun b hb =>
      (fiber t b (mem_filter.1 hb).1).symm
    rw [sum_congr rfl e, sum_fiberwise_eq_sum_filter]
    unfold FinProd.prob
    rw [sum_filter]
    refine sum_le_sum fun ω _ => ?_
    by_cases h : rst t ω ∈ (cn t).filter (Te.fails t)
    · rw [if_pos h, if_pos ((fails_rst t ω).1 (mem_filter.1 h).2)]
    · rw [if_neg h]; split_ifs
      exacts [P.weight_nonneg ω, le_rfl]
  -- a failing test reads at least one variable
  have nonempty : ∀ t c, c ∈ cn t → Te.fails t c → (Te.vars t).Nonempty := by
    intro t c _ hf
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have all : ∀ ω, Te.fails t ω := fun ω =>
      (Te.local_ t c ω fun i hi => by rw [h] at hi; exact absurd hi (notMem_empty _)).1 hf
    have : P.prob (Te.fails t) = 1 := by
      unfold FinProd.prob
      rw [← P.sum_weight]
      exact sum_congr rfl fun ω _ => if_pos (all ω)
    linarith [hone t]
  rcases isEmpty_or_nonempty P.ι with hι | hι
  · have never : ∀ t ω, ¬ Te.fails t ω := by
      intro t ω hf
      have e : rst t ω = ω := funext fun i => (hι.false i).elim
      have c : rst t ω ∈ cn t := (mem_cn t _).2
        ⟨fun i _ => (hι.false i).elim, fun i _ => (hι.false i).elim⟩
      obtain ⟨i, _⟩ := nonempty t _ c (e.symm ▸ hf)
      exact hι.false i
    refine ⟨fun o => if o.2 = (o.1, ∅) then P.weight o.1 else 0, ?_⟩
    have pos : ∀ o : P.Outcome × P.Outcome × Finset P.ι,
        0 ≤ if o.2 = (o.1, ∅) then P.weight o.1 else 0 := fun o => by
      split_ifs
      exacts [P.weight_nonneg _, le_rfl]
    have one : ∀ x : P.Outcome, ∑ z : P.Outcome × Finset P.ι,
        (if z = (x, ∅) then P.weight x else 0) = P.weight x := fun x => by
      rw [sum_ite_eq' univ (x, ∅) (fun _ => P.weight x), if_pos (mem_univ _)]
    have tot : ∑ o : P.Outcome × P.Outcome × Finset P.ι,
        (if o.2 = (o.1, ∅) then P.weight o.1 else 0) = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [one]
      exact P.sum_weight
    have wpos1 : ∀ x : P.Outcome, P.weight x ≠ 0 := fun x => by
      unfold FinProd.weight
      rw [prod_eq_one fun i _ => (hι.false i).elim]
      exact one_ne_zero
    refine ⟨⟨pos, tot, fun x => ?_, fun o _ => wpos1 _, fun o _ i => (hι.false i).elim, fun w _ => ?_, fun U E _ _ => ?_⟩, fun o _ t => never t _⟩
    · rw [Fintype.sum_prod_type, sum_eq_single x (fun y _ ne => sum_eq_zero fun z _ => if_neg ne)
        (fun c => absurd (mem_univ _) c)]
      simp only [if_true]
      exact one x
    · have e1 : ∀ v : P.ι → ℝ, ∏ i, v i = 1 := fun v => prod_eq_one fun i _ => (hι.false i).elim
      have e2 : ∀ o : P.Outcome × P.Outcome × Finset P.ι, ∏ v ∈ o.2.2, (1 + w v) = 1 := fun o =>
        prod_eq_one fun i _ => (hι.false i).elim
      rw [e1]
      simp only [e2, mul_one]
      exact tot.le
    · have sub : ∀ x y : P.Outcome, x = y := fun x y => funext fun i => (hι.false i).elim
      have e : Real.exp (2 * G * U.card) = 1 := by
        rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun i _ => hι.false i)]; simp
      rw [e, mul_one]
      by_cases h : ∃ x, E x
      · obtain ⟨x, hx⟩ := h
        have all : ∀ y, E y := fun y => sub x y ▸ hx
        have h1 : P.prob E = 1 := by
          unfold FinProd.prob
          rw [← P.sum_weight]
          exact sum_congr rfl fun ω _ => if_pos (all ω)
        rw [h1, sum_congr rfl fun o _ => if_pos (all _), tot]
      · push Not at h
        rw [sum_eq_zero fun o _ => if_neg (h _)]
        exact FinProd.prob_nonneg P E
  -- encoding of the outcomes as configurations
  set enc : P.Outcome → (P.ι → Σ i, P.Ω i) := fun ω i => ⟨i, ω i⟩ with henc
  have enc_inj : Function.Injective enc := by
    intro x y h
    funext i
    exact eq_of_heq (Sigma.mk.inj (congrFun h i)).2
  set pr : (Σ i, P.Ω i) → ℝ := fun c => P.p c.1 c.2 with hpr
  set Om := (univ.filter fun ω => P.weight ω ≠ 0).image enc with hOm
  have memOm : ∀ w, w ∈ Om ↔ ∃ ω, P.weight ω ≠ 0 ∧ enc ω = w := by
    intro w; simp [hOm]
  set mu : (P.ι → Σ i, P.Ω i) → ℝ := fun w => ∏ i, pr (w i) with hmu
  have mu_enc : ∀ ω, mu (enc ω) = P.weight ω := fun ω => rfl
  set Acts : Finset (Te.T × P.Outcome × P.Outcome) :=
    univ.filter fun a => a.2.1 ∈ cn a.1 ∧ a.2.2 ∈ cn a.1 ∧ Te.fails a.1 a.2.1 with hActs
  have mem_Acts : ∀ a, a ∈ Acts ↔ a.2.1 ∈ cn a.1 ∧ a.2.2 ∈ cn a.1 ∧ Te.fails a.1 a.2.1 := by
    intro a; simp [hActs]
  have ne_act : ∀ a : Acts, (Te.vars a.1.1).Nonempty := fun a =>
    have h := (mem_Acts _).1 a.2
    nonempty _ _ h.1 h.2.2
  set ix : Acts → P.ι := fun a => (ne_act a).choose with hixd
  have hix : ∀ a : Acts, ix a ∈ Te.vars a.1.1 := fun a => (ne_act a).choose_spec
  set S : Sys P.ι (Σ i, P.Ω i) Acts :=
    { Om := Om
      supp := fun a => Te.vars a.1.1
      idx := ix
      bef := fun a v => ⟨v, a.1.2.1 v⟩
      aft := fun a v => ⟨v, a.1.2.2 v⟩ } with hS
  set good : (P.ι → Σ i, P.Ω i) → Prop := fun w => ∀ t ω, enc ω = w → ¬ Te.fails t ω with hgood
  set p : Acts → ℝ := fun a => pw a.1.1 a.1.2.2 with hp
  have bad : ∀ w, ¬ good w → ∃ q : Te.T × P.Outcome, enc q.2 = w ∧ Te.fails q.1 q.2 := by
    intro w h
    simp only [hgood, not_forall, not_not] at h
    obtain ⟨t, ω, e, f⟩ := h
    exact ⟨(t, ω), e, f⟩
  choose ch chenc chfail using bad
  set kap : (P.ι → Σ i, P.Ω i) → Acts → ℝ := fun w a =>
    if h : ¬ good w then
      (if a.1.1 = (ch w h).1 ∧ a.1.2.1 = rst (ch w h).1 (ch w h).2 then p a else 0) else 0 with hkap
  set ind : (P.ι → Σ i, P.Ω i) → P.ι := fun w =>
    if h : ∃ h' : ¬ good w, (Te.vars (ch w h').1).Nonempty then h.choose_spec.choose
    else Classical.choice hι with hind
  -- an action applies to `enc ω` iff its old values are those of `ω`
  have app_iff : ∀ (a : Acts) (ω : P.Outcome),
      app S a (enc ω) ↔ ∀ i ∈ Te.vars a.1.1, ω i = a.1.2.1 i := by
    intro a ω
    refine forall₂_congr fun i _ => ?_
    change (⟨i, ω i⟩ : Σ i, P.Ω i) = ⟨i, a.1.2.1 i⟩ ↔ _
    simp
  set upd : Te.T → P.Outcome → P.Outcome → P.Outcome :=
    fun t c ω i => if i ∈ Te.vars t then c i else ω i with hupd
  have act_enc : ∀ (a : Acts) (ω : P.Outcome),
      act S a (enc ω) = enc (upd a.1.1 a.1.2.2 ω) := by
    intro a ω
    funext i
    change (if i ∈ Te.vars a.1.1 then (⟨i, a.1.2.2 i⟩ : Σ i, P.Ω i) else ⟨i, ω i⟩)
      = ⟨i, if i ∈ Te.vars a.1.1 then a.1.2.2 i else ω i⟩
    split_ifs <;> rfl
  have undo_enc : ∀ (a : Acts) (ω : P.Outcome),
      undo S a (enc ω) = enc (upd a.1.1 a.1.2.1 ω) := by
    intro a ω
    funext i
    change (if i ∈ Te.vars a.1.1 then (⟨i, a.1.2.1 i⟩ : Σ i, P.Ω i) else ⟨i, ω i⟩)
      = ⟨i, if i ∈ Te.vars a.1.1 then a.1.2.1 i else ω i⟩
    split_ifs <;> rfl
  have clos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om := by
    intro a u hu _
    obtain ⟨ω, hω, rfl⟩ := (memOm u).1 hu
    rw [act_enc]
    refine (memOm _).2 ⟨_, (wpos _).2 fun i => ?_, rfl⟩
    simp only [hupd]
    split_ifs with hi
    · exact ((mem_cn _ _).1 ((mem_Acts _).1 a.2).2.1).1 i hi
    · exact (wpos ω).1 hω i
  -- the kernel resamples the variables of the chosen test
  have kapsum : ∀ w ∈ S.Om, ¬ good w → ∑ a, kap w a = 1 := by
    intro w hw hb
    set t := (ch w hb).1 with ht
    set ω := (ch w hb).2 with hω
    have eω : enc ω = w := chenc w hb
    have wω : P.weight ω ≠ 0 := by
      obtain ⟨ω', h', e⟩ := (memOm w).1 hw
      rw [enc_inj (eω.trans e.symm)]; exact h'
    have f : Te.fails t (rst t ω) := (fails_rst t ω).2 (chfail w hb)
    have e1 : ∑ a, kap w a = ∑ a ∈ Acts,
        if a.1 = t ∧ a.2.1 = rst t ω then pw a.1 a.2.2 else 0 := by
      rw [← sum_coe_sort Acts]
      refine sum_congr rfl fun a _ => ?_
      simp only [hkap, dif_pos hb, hp]
      exact if_congr (by rw [ht, hω]) rfl rfl
    have e2 : Acts.filter (fun a => a.1 = t ∧ a.2.1 = rst t ω)
        = (cn t).image fun c => (t, rst t ω, c) := by
      ext ⟨t', b, c⟩
      rw [mem_filter, mem_image, mem_Acts]
      constructor
      · rintro ⟨⟨_, h2, _⟩, h3, h4⟩
        dsimp only at h2 h3 h4
        subst h3 h4
        exact ⟨c, h2, rfl⟩
      · rintro ⟨c', hc', e⟩
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨⟨rst_cn _ _ wω, hc', f⟩, rfl, rfl⟩
    rw [e1, ← sum_filter, e2, sum_image]
    · exact sum_cn t
    · intro x _ y _ h
      simpa using h
  have gam : GammaLE S mu p (G) := by
    intro v z hz F hF
    obtain ⟨ω, hω, rfl⟩ := (memOm z).1 hz
    have after : ∀ a ∈ F, ∀ i ∈ Te.vars a.1.1, ω i = a.1.2.2 i := by
      intro a ha i hi
      have := (hF a ha).2.1 i hi
      change (⟨i, ω i⟩ : Σ i, P.Ω i) = ⟨i, a.1.2.2 i⟩ at this
      simpa using this
    have term : ∀ a ∈ F, p a * mu (undo S a (enc ω)) = mu (enc ω) * pw a.1.1 a.1.2.1 := by
      intro a ha
      rw [undo_enc, mu_enc, mu_enc]
      simp only [hp, hpw]
      have split : ∀ η : P.Outcome, P.weight η = (∏ i ∈ Te.vars a.1.1, P.p i (η i)) *
          ∏ i ∈ (Te.vars a.1.1)ᶜ, P.p i (η i) := fun η =>
        (prod_mul_prod_compl _ _).symm
      rw [split, split ω]
      have i1 : ∏ i ∈ Te.vars a.1.1, P.p i (upd a.1.1 a.1.2.1 ω i)
          = ∏ i ∈ Te.vars a.1.1, P.p i (a.1.2.1 i) :=
        prod_congr rfl fun i hi => by simp only [hupd, if_pos hi]
      have o1 : ∏ i ∈ (Te.vars a.1.1)ᶜ, P.p i (upd a.1.1 a.1.2.1 ω i)
          = ∏ i ∈ (Te.vars a.1.1)ᶜ, P.p i (ω i) :=
        prod_congr rfl fun i hi => by simp only [hupd, if_neg (mem_compl.1 hi)]
      have i2 : ∏ i ∈ Te.vars a.1.1, P.p i (ω i)
          = ∏ i ∈ Te.vars a.1.1, P.p i (a.1.2.2 i) :=
        prod_congr rfl fun i hi => by rw [after a ha i hi]
      rw [i1, o1, i2]
      ring
    rw [sum_congr rfl term, ← mul_sum, mul_comm (G)]
    refine mul_le_mul_of_nonneg_left ?_ (by rw [mu_enc]; exact P.weight_nonneg _)
    set D := (univ.filter fun t => v ∈ Te.vars t).sigma fun t => (cn t).filter (Te.fails t) with hD
    set φ : Acts → Σ _ : Te.T, P.Outcome := fun a => ⟨a.1.1, a.1.2.1⟩ with hφ
    have inj : Set.InjOn φ (F : Set Acts) := by
      intro a ha b hb e
      have e1 : a.1.1 = b.1.1 := congrArg Sigma.fst e
      have e2 : a.1.2.1 = b.1.2.1 := by
        have := (Sigma.mk.inj e).2
        exact eq_of_heq this
      have e3 : a.1.2.2 = b.1.2.2 := by
        funext i
        have ca := (mem_cn _ _).1 ((mem_Acts _).1 a.2).2.1
        have cb := (mem_cn _ _).1 ((mem_Acts _).1 b.2).2.1
        by_cases hi : i ∈ Te.vars a.1.1
        · rw [← after a ha i hi, ← after b hb i (e1 ▸ hi)]
        · rw [ca.2 i hi, cb.2 i (e1 ▸ hi)]
      exact Subtype.ext (Prod.ext e1 (Prod.ext e2 e3))
    have maps : F.image φ ⊆ D := by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
      have h := (mem_Acts _).1 a.2
      exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, (hF a ha).1⟩, mem_filter.2 ⟨h.1, h.2.2⟩⟩
    have s1 : ∑ a ∈ F, pw a.1.1 a.1.2.1 ≤ ∑ q ∈ D, pw q.1 q.2 := by
      have := sum_image (f := fun q : Σ _ : Te.T, P.Outcome => pw q.1 q.2) inj
      rw [show ∑ a ∈ F, pw a.1.1 a.1.2.1 = ∑ q ∈ F.image φ, pw q.1 q.2 from this.symm]
      exact sum_le_sum_of_subset_of_nonneg maps fun q _ _ => pw0 _ _
    refine s1.trans ?_
    rw [hD, sum_sigma]
    exact (sum_le_sum fun t _ => prob_cn t).trans (hrisk v)
  have hyp : Hyp S mu p kap ind good s (G) := by
    refine
      { ne := ⟨enc base, (memOm _).2 ⟨base, hbase, rfl⟩⟩
        mupos := fun w hw => ?_
        hidx := hix
        hcard := fun a => hcard _
        p0 := fun a => pw0 _ _
        hclos := clos
        kap0 := fun w _ hb a => ?_
        kap1 := kapsum
        kapS := fun w hw hb a hk => ?_
        kapp := fun w _ hb a => ?_
        G0 := G0
        hG := gam
        small := small }
    · obtain ⟨ω, hω, rfl⟩ := (memOm w).1 hw
      rw [mu_enc]
      exact lt_of_le_of_ne (P.weight_nonneg _) (Ne.symm hω)
    · simp only [hkap, dif_pos hb]
      split_ifs
      exacts [pw0 _ _, le_rfl]
    · simp only [hkap, dif_pos hb] at hk
      split_ifs at hk with h
      swap
      · exact absurd rfl hk
      obtain ⟨h1, h2⟩ := h
      have eω : enc (ch w hb).2 = w := chenc w hb
      refine ⟨?_, ?_⟩
      · rw [← eω, app_iff]
        intro i hi
        rw [h2, ← h1]
        simp only [hrst, if_pos hi]
      · have ne : (Te.vars (ch w hb).1).Nonempty := h1 ▸ ⟨_, hix a⟩
        have ex : ∃ h' : ¬ good w, (Te.vars (ch w h').1).Nonempty := ⟨hb, ne⟩
        have key : ∀ (t : Te.T) (h : (Te.vars t).Nonempty), a.1.1 = t → ix a = h.choose := by
          rintro t h rfl; rfl
        change ix a = ind w
        simp only [hind, dif_pos ex]
        exact key _ _ h1
    · simp only [hkap, dif_pos hb]
      split_ifs
      exacts [le_rfl, pw0 _ _]
  obtain ⟨J, W, Wl⟩ := witness_law_local hyp
  -- back to the outcomes
  have range : ∀ o, J o ≠ 0 → o.1 ∈ Set.range enc ∧ o.2.1 ∈ Set.range enc := by
    intro o ho
    obtain ⟨h1, h2, _⟩ := W.supp o ho
    obtain ⟨x, _, ex⟩ := (memOm _).1 h1
    obtain ⟨y, _, ey⟩ := (memOm _).1 h2
    exact ⟨⟨x, ex⟩, ⟨y, ey⟩⟩
  have pull := sum_pull enc enc_inj J range
  have massOm : ∑ z ∈ S.Om, mu z = 1 := by
    change ∑ z ∈ Om, mu z = 1
    rw [hOm, sum_image fun x _ y _ h => enc_inj h]
    simp only [mu_enc]
    rw [sum_filter_ne_zero, P.sum_weight]
  have muOm : ∀ x, (if enc x ∈ S.Om then mu (enc x) / ∑ z ∈ S.Om, mu z else 0) = P.weight x := by
    intro x
    rw [massOm, div_one, mu_enc]
    split_ifs with h
    · rfl
    by_contra c
    exact h ((memOm _).2 ⟨x, Ne.symm c, rfl⟩)
  refine ⟨fun a => J (enc a.1, enc a.2.1, a.2.2), ⟨fun a => W.nonneg _, ?_, fun x => ?_,
    fun a ha => ?_, fun a ha i hi => ?_, fun w hw => ?_, fun U E _ hE => ?_⟩, fun a ha t => ?_⟩
  · have := pull fun _ => 1
    simp only [mul_one] at this
    rw [this]; exact W.total
  · have h := pull fun o => if o.1 = enc x then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, enc_inj.eq_iff] at h
    rw [h, W.initial, muOm]
  · obtain ⟨_, h2, h3, h4, _⟩ := W.supp _ ha
    obtain ⟨y, hy, e⟩ := (memOm _).1 h2
    have e' : y = a.2.1 := enc_inj e
    exact e' ▸ hy
  · obtain ⟨_, h2, h3, h4, _⟩ := W.supp _ ha
    have := h4 i hi
    change (⟨i, a.2.1 i⟩ : Σ i, P.Ω i) = ⟨i, a.1 i⟩ at this
    simpa using this
  · have h := pull fun o => ∏ v ∈ o.2.2, (1 + w v)
    rw [h]
    exact W.touched w hw
  · set E' : (P.ι → Σ i, P.Ω i) → Prop := fun w => ∃ ω, E ω ∧ ∀ i ∈ U, w i = enc ω i with hE'
    have hEE : ∀ ω, E' (enc ω) ↔ E ω := by
      intro ω
      refine ⟨fun ⟨η, h1, h2⟩ => ?_, fun h => ⟨ω, h, fun _ _ => rfl⟩⟩
      have : E ω = E η := hE ω η fun i hi => by
        have := h2 i hi
        change (⟨i, ω i⟩ : Σ i, P.Ω i) = ⟨i, η i⟩ at this
        simpa using this
      rw [this]; exact h1
    have h := pull fun o => if E' o.2.1 then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, hEE] at h
    rw [h]
    refine (Wl U E' fun w w' hw => ?_).trans (le_of_eq ?_)
    · refine exists_congr fun ω => and_congr_right fun _ => forall₂_congr fun i hi => by rw [hw i hi]
    · rw [massOm, div_one]
      congr 1
      change ∑ z ∈ Om, _ = _
      rw [hOm, sum_image fun x _ y _ h => enc_inj h]
      simp only [mu_enc, hEE]
      rw [sum_filter, FinProd.prob_eq]
      refine sum_congr rfl fun ω _ => ?_
      by_cases c : P.weight ω = 0 <;> simp [c]
  · obtain ⟨_, _, h3, _⟩ := W.supp _ ha
    exact h3 t _ rfl

end

end Decomp.Sector
