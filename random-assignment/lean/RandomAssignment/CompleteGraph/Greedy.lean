module

public import RandomAssignment.CompleteGraph.Matching
public import RandomAssignment.CompleteGraph.Race

/-!
# The greedy sequence of optimal row sets and its law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal

namespace RandomAssignment.CompleteGraph

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]

/-- Extra cost of losing the column `b`. -/
noncomputable def δ (w : α → β → ℝ) (S : Finset α) (b : β) : ℝ :=
  c w S (univ.erase b) - c w S univ

/-- The event "the greedy sequence is `l`" (last chosen row first). -/
def H : List α → Set (α → β → ℝ)
  | [] => Set.univ
  | a :: l => H l ∩ {w | ∀ a', a' ∉ l → a' ≠ a → Y (δ w l.toFinset) (w a) < Y (δ w l.toFinset) (w a')}

/-- The conditions that a row `x` not yet chosen satisfies. -/
def R : List α → (α → β → ℝ) → (β → ℝ) → Prop
  | [], _, _ => True
  | a :: l, w, x => R l w x ∧ Y (δ w l.toFinset) (w a) < Y (δ w l.toFinset) x

/-- The conditions among the chosen rows. -/
def Inner : List α → (α → β → ℝ) → Prop
  | [], _ => True
  | a :: l, w => Inner l w ∧ R l w (w a)

/-- The box describing `R`. -/
noncomputable def θ : List α → (α → β → ℝ) → β → ℝ
  | [], _ => 0
  | a :: l, w => fun b => max (θ l w b) (Y (δ w l.toFinset) (w a) - δ w l.toFinset b)

lemma mem_H_iff {l : List α} (hl : l.Nodup) (w : α → β → ℝ) :
    w ∈ H l ↔ Inner l w ∧ ∀ a, a ∉ l → R l w (w a) := by
  induction l with
  | nil => simp [H, Inner, R]
  | cons c l ih =>
    obtain ⟨hc, hl⟩ := List.nodup_cons.1 hl
    simp only [H, Inner, R, Set.mem_inter_iff, Set.mem_ofPred_eq, ih hl, List.mem_cons, not_or]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2 c hc⟩, fun a ha => ⟨h2 a ha.2, h3 a ha.2 ha.1⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, fun a ha => ?_⟩, fun a ha hne => (h3 a ⟨hne, ha⟩).2⟩
      by_cases h : a = c
      · exact h ▸ h2
      · exact (h3 a ⟨h, ha⟩).1

lemma θ_nonneg (l : List α) (w : α → β → ℝ) (b : β) : 0 ≤ θ l w b := by
  induction l with
  | nil => simp [θ]
  | cons c l ih => exact le_max_of_le_left ih

lemma R_iff_θ (l : List α) (w : α → β → ℝ) {x : β → ℝ} (hx : ∀ b, 0 < x b) :
    R l w x ↔ ∀ b, θ l w b < x b := by
  induction l with
  | nil => simpa [R, θ] using hx
  | cons c l ih =>
    simp only [R, θ, ih, lt_Y_iff, max_lt_iff, sub_lt_iff_lt_add, forall_and]

/-! ## Dependence on the chosen rows only -/

lemma c_congr {w w' : α → β → ℝ} {S : Finset α} (h : ∀ a ∈ S, w a = w' a) (T : Finset β) :
    c w S T = c w' S T := by
  unfold c
  split_ifs with hne
  · refine inf'_congr _ rfl fun M hM => ?_
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ S
    · rw [h a ha]
    · have : M a = none := notMem_rows.1 ((mem_mset.1 hM).2.1 ▸ ha)
      rw [this]
      rfl
  · rfl

lemma δ_congr {w w' : α → β → ℝ} {S : Finset α} (h : ∀ a ∈ S, w a = w' a) : δ w S = δ w' S := by
  funext b
  rw [δ, δ, c_congr h, c_congr h]

lemma congr_all {l : List α} {w w' : α → β → ℝ} (h : ∀ a ∈ l, w a = w' a) :
    (∀ x, R l w x ↔ R l w' x) ∧ (Inner l w ↔ Inner l w') ∧ θ l w = θ l w' := by
  induction l with
  | nil => simp [R, Inner, θ]
  | cons c l ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hd : δ w l.toFinset = δ w' l.toFinset :=
      δ_congr fun a ha => h a (List.mem_cons_of_mem _ (List.mem_toFinset.1 ha))
    have hc : w c = w' c := h c List.mem_cons_self
    refine ⟨fun x => ?_, ?_, ?_⟩
    · simp only [R, h1, hd, hc]
    · simp only [Inner, h2, h1, hc]
    · simp only [θ, h3, hd, hc]

/-! ## Measurability -/

omit [Nonempty β] in
lemma measurable_c (S : Finset α) (T : Finset β) : Measurable fun w : α → β → ℝ => c w S T := by
  unfold c
  split_ifs with h
  · refine measurable_finset_inf h (fun M w => cost w M) fun M _ => ?_
    unfold cost
    refine Finset.measurable_sum _ fun a _ => ?_
    cases M a with
    | none => exact measurable_const
    | some b => exact (measurable_pi_apply b).comp (measurable_pi_apply a)
  · exact measurable_const

omit [Nonempty β] in
lemma measurable_cmin (r : ℕ) (T : Finset β) : Measurable fun w : α → β → ℝ => cmin w r T := by
  unfold cmin
  split_ifs with h
  · exact measurable_finset_inf h (fun S w => c w S T) fun S _ => measurable_c S T
  · exact measurable_const

lemma measurable_Yδ (S : Finset α) (a : α) :
    Measurable fun w : α → β → ℝ => Y (δ w S) (w a) := by
  unfold Y
  refine measurable_finset_inf _ (fun b w => w a b + δ w S b) fun b _ => ?_
  unfold δ
  exact Measurable.add (by fun_prop) ((measurable_c S (univ.erase b)).sub (measurable_c S univ))

lemma measurableSet_H (l : List α) : MeasurableSet (H l : Set (α → β → ℝ)) := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons c l ih =>
    refine ih.inter ?_
    have : {w : α → β → ℝ | ∀ a', a' ∉ l → a' ≠ c →
          Y (δ w l.toFinset) (w c) < Y (δ w l.toFinset) (w a')}
        = ⋂ a', ⋂ (_ : a' ∉ l), ⋂ (_ : a' ≠ c),
          {w | Y (δ w l.toFinset) (w c) < Y (δ w l.toFinset) (w a')} := by
      ext w; simp
    rw [this]
    exact MeasurableSet.iInter fun a' => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_Yδ _ _) (measurable_Yδ _ _)

/-! ## The law -/

/-- Independent rows, the row `a` having rate `ρ a`. -/
noncomputable def law (β : Type*) [Fintype β] (ρ : α → ℝ) : Measure (α → β → ℝ) :=
  Measure.pi fun a => rowLaw β (ρ a)

omit [DecidableEq β] [Nonempty β] in
lemma law_prob {ρ : α → ℝ} (hρ : ∀ a, 0 < ρ a) : IsProbabilityMeasure (law β ρ) := by
  have : ∀ a, IsProbabilityMeasure (rowLaw β (ρ a)) := fun a => rowLaw_prob β (hρ a)
  unfold law
  infer_instance

omit [DecidableEq β] [Nonempty β] in
lemma ae_pos_rows {ι : Type*} [Fintype ι] {ρ : ι → ℝ} (hρ : ∀ a, 0 < ρ a) :
    ∀ᵐ v ∂Measure.pi (fun a => rowLaw β (ρ a)), ∀ a b, 0 < v a b := by
  have : ∀ a, IsProbabilityMeasure (rowLaw β (ρ a)) := fun a => rowLaw_prob β (hρ a)
  have : ∀ a, IsProbabilityMeasure (expMeasure (ρ a)) := fun a =>
    isProbabilityMeasure_expMeasure (hρ a)
  rw [ae_all_iff]
  intro a
  rw [ae_all_iff]
  intro b
  have h0 : ∀ᵐ x ∂expMeasure (ρ a), 0 < x := by
    rw [ae_iff]
    refine measure_mono_null (t := (Set.Ioi (0:ℝ))ᶜ) (fun x hx h => hx h) ?_
    rw [prob_compl_eq_zero_iff measurableSet_Ioi, expMeasure_Ioi (hρ a)]
    simp
  have h1 := measurePreserving_eval (fun a => rowLaw β (ρ a)) a
  have h2 := measurePreserving_eval (fun _ : β => expMeasure (ρ a)) b
  exact (h2.comp h1).quasiMeasurePreserving.ae h0

/-- One greedy step: the next row is chosen proportionally to the rates. -/
lemma law_H_cons {ρ : α → ℝ} (hρ : ∀ a, 0 < ρ a) {l : List α} (hl : l.Nodup) {a : α}
    (ha : a ∉ l) (hcard : l.toFinset.card < Fintype.card β) :
    law β ρ (H (a :: l))
      = ENNReal.ofReal (ρ a / ∑ x ∈ univ \ l.toFinset, ρ x) * law β ρ (H l) := by
  have : ∀ a, IsProbabilityMeasure (rowLaw β (ρ a)) := fun a => rowLaw_prob β (hρ a)
  let p : α → Prop := fun x => x ∈ l
  let X : α → Type _ := fun _ => β → ℝ
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun x => rowLaw β (ρ x)) p
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => β → ℝ) p with he
  set μin := Measure.pi (fun x : {x // p x} => rowLaw β (ρ x)) with hμin
  set μout := Measure.pi (fun x : {x // ¬p x} => rowLaw β (ρ x)) with hμout
  have key : ∀ s : Set (α → β → ℝ), MeasurableSet s →
      law β ρ s = ∫⁻ u, μout (Prod.mk u ⁻¹' (e.symm ⁻¹' s)) ∂μin := by
    intro s hs
    have h := hmp.measure_preimage (s := e.symm ⁻¹' s) (e.symm.measurable hs).nullMeasurableSet
    have hcancel : e ⁻¹' (e.symm ⁻¹' s) = s := by
      ext w
      simp
    rw [hcancel] at h
    rw [law, h, Measure.prod_apply (e.symm.measurable hs)]
    convert rfl
  -- the two fibres
  set w0 : ({x // p x} → β → ℝ) → α → β → ℝ := fun u => e.symm (u, fun _ _ => 0) with hw0
  have hin : ∀ u v (x : α) (hx : p x), e.symm (u, v) x = u ⟨x, hx⟩ := by
    intro u v x hx
    exact dif_pos hx
  have hout : ∀ u v (x : α) (hx : ¬ p x), e.symm (u, v) x = v ⟨x, hx⟩ := by
    intro u v x hx
    exact dif_neg hx
  have hagree : ∀ u v, ∀ x ∈ l, e.symm (u, v) x = w0 u x := by
    intro u v x hx
    change e.symm (u, v) x = e.symm (u, fun _ _ => 0) x
    rw [hin u v x hx, hin u _ x hx]
  have hS : ∀ u v, δ (e.symm (u, v)) l.toFinset = δ (w0 u) l.toFinset := fun u v =>
    δ_congr fun x hx => hagree u v x (List.mem_toFinset.1 hx)
  set box : ({x // p x} → β → ℝ) → Set ({x // ¬p x} → β → ℝ) :=
    fun u => {v | ∀ x b, θ l (w0 u) b < v x b} with hbox
  have hposv : ∀ᵐ v ∂μout, ∀ x b, 0 < v x b := ae_pos_rows fun x : {x // ¬p x} => hρ x
  have hH : ∀ u v, (∀ x b, 0 < v x b) →
      (e.symm (u, v) ∈ H l ↔ Inner l (w0 u) ∧ v ∈ box u) := by
    intro u v hv
    obtain ⟨h1, h2, _⟩ := congr_all (hagree u v)
    rw [mem_H_iff hl, h2]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h x b
      have hx := h x.1 x.2
      rw [h1, hout u v x.1 x.2, R_iff_θ l _ (hv _)] at hx
      exact hx b
    · intro h x hx
      rw [h1, hout u v x hx, R_iff_θ l _ (hv _)]
      exact h ⟨x, hx⟩
  set i : {x // ¬p x} := ⟨a, ha⟩ with hi
  have hHc : ∀ u v, (∀ x b, 0 < v x b) →
      (e.symm (u, v) ∈ H (a :: l) ↔ Inner l (w0 u) ∧ v ∈ box u ∩
        {v | ∀ x, x ≠ i → Y (δ (w0 u) l.toFinset) (v i) < Y (δ (w0 u) l.toFinset) (v x)}) := by
    intro u v hv
    have hva : e.symm (u, v) a = v i := hout u v a ha
    change (e.symm (u, v) ∈ H l ∧ ∀ a', a' ∉ l → a' ≠ a → _) ↔ _
    rw [hH u v hv, hS, hva, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h x hx
      have := h x.1 x.2 (fun hc => hx (Subtype.ext hc))
      rwa [hout u v x.1 x.2] at this
    · intro h x hx hne
      rw [hout u v x hx]
      exact h ⟨x, hx⟩ (fun hc => hne (congrArg Subtype.val hc))
  have hδ : ∀ u b, 0 ≤ δ (w0 u) l.toFinset b := by
    intro u b
    refine sub_nonneg.2 (c_mono_cols _ ?_ (erase_subset _ _))
    rw [card_erase_of_mem (mem_univ b), card_univ]
    omega
  have hsum : ∑ x : {x // ¬p x}, ρ x = ∑ x ∈ univ \ l.toFinset, ρ x :=
    (Finset.sum_subtype (univ \ l.toFinset) (fun x => by simp [p]) ρ).symm
  rw [key _ (measurableSet_H _), key _ (measurableSet_H _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  by_cases hI : Inner l (w0 u)
  · have h1 : μout (Prod.mk u ⁻¹' (e.symm ⁻¹' H l)) = μout (box u) :=
      measure_congr <| Filter.eventuallyEq_set.2 <| hposv.mono fun v hv =>
        (hH u v hv).trans (and_iff_right hI)
    have h2 : μout (Prod.mk u ⁻¹' (e.symm ⁻¹' H (a :: l))) = μout (box u ∩
        {v | ∀ x, x ≠ i → Y (δ (w0 u) l.toFinset) (v i) < Y (δ (w0 u) l.toFinset) (v x)}) :=
      measure_congr <| Filter.eventuallyEq_set.2 <| hposv.mono fun v hv =>
        (hHc u v hv).trans (and_iff_right hI)
    rw [h1, h2, hμout, hbox,
      argmin_box (fun x : {x // ¬p x} => hρ x) (θ_nonneg l (w0 u)) (hδ u) i, hsum]
  · have h1 : μout (Prod.mk u ⁻¹' (e.symm ⁻¹' H l)) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (hposv.mono fun v hv h => hI ?_)
      exact ((hH u v hv).1 h).1
    have h2 : μout (Prod.mk u ⁻¹' (e.symm ⁻¹' H (a :: l))) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (hposv.mono fun v hv h => hI ?_)
      exact ((hHc u v hv).1 h).1
    rw [h1, h2, mul_zero]

/-! ## The family of all greedy sequences -/

/-- All duplicate free lists of length `k`. -/
def lists (α : Type*) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => (lists α k).biUnion fun l => (univ \ l.toFinset).image (· :: l)

lemma lists_spec {k : ℕ} {l : List α} (h : l ∈ lists α k) : l.Nodup ∧ l.length = k := by
  induction k generalizing l with
  | zero => simp_all [lists]
  | succ k ih =>
    obtain ⟨l', hl', h'⟩ := mem_biUnion.1 h
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h'
    obtain ⟨h1, h2⟩ := ih hl'
    have : a ∉ l' := fun hc => (mem_sdiff.1 ha).2 (List.mem_toFinset.2 hc)
    exact ⟨List.nodup_cons.2 ⟨this, h1⟩, by simp [h2]⟩

lemma sum_lists_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (f : List α → M) :
    ∑ l ∈ lists α (k + 1), f l = ∑ l ∈ lists α k, ∑ a ∈ univ \ l.toFinset, f (a :: l) := by
  rw [lists, sum_biUnion]
  · exact sum_congr rfl fun l _ => sum_image fun a _ b _ h => (List.cons.inj h).1
  · intro l _ l' _ hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨a, _, rfl⟩ := mem_image.1 hx
    obtain ⟨b, _, h⟩ := mem_image.1 hx'
    exact ((List.cons.inj h).2).symm

lemma card_toFinset_lists {k : ℕ} {l : List α} (h : l ∈ lists α k) : l.toFinset.card = k := by
  obtain ⟨h1, h2⟩ := lists_spec h
  rw [List.toFinset_card_of_nodup h1, h2]

omit [DecidableEq β] in
lemma sum_rest_pos {ρ : α → ℝ} (hρ : ∀ a, 0 < ρ a) {S : Finset α} (h : S.card < Fintype.card α) :
    0 < ∑ x ∈ univ \ S, ρ x := by
  refine sum_pos (fun x _ => hρ x) (card_pos.1 ?_)
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  omega

lemma sum_law_H {ρ : α → ℝ} (hρ : ∀ a, 0 < ρ a) {k : ℕ} (hkα : k ≤ Fintype.card α)
    (hkβ : k ≤ Fintype.card β) : ∑ l ∈ lists α k, law β ρ (H l) = 1 := by
  have := law_prob (β := β) hρ
  induction k with
  | zero => simp [lists, H]
  | succ k ih =>
    rw [sum_lists_succ, ← ih (by omega) (by omega)]
    refine sum_congr rfl fun l hl => ?_
    have hc := card_toFinset_lists hl
    have hpos := sum_rest_pos hρ (S := l.toFinset) (by omega)
    have h1 : ∀ a ∈ univ \ l.toFinset, law β ρ (H (a :: l))
        = ENNReal.ofReal (ρ a / ∑ x ∈ univ \ l.toFinset, ρ x) * law β ρ (H l) := fun a ha =>
      law_H_cons hρ (lists_spec hl).1 (fun h => (mem_sdiff.1 ha).2 (List.mem_toFinset.2 h))
        (by omega)
    rw [sum_congr rfl h1, ← sum_mul, ← ENNReal.ofReal_sum_of_nonneg
      (fun a _ => (div_pos (hρ a) hpos).le), ← sum_div, div_self hpos.ne', ENNReal.ofReal_one,
      one_mul]

lemma H_disjoint {k : ℕ} {l l' : List α} (hl : l ∈ lists α k) (hl' : l' ∈ lists α k)
    (hne : l ≠ l') : Disjoint (H l : Set (α → β → ℝ)) (H l') := by
  induction k generalizing l l' with
  | zero => simp_all [lists]
  | succ k ih =>
    obtain ⟨m, hm, h⟩ := mem_biUnion.1 hl
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    obtain ⟨m', hm', h'⟩ := mem_biUnion.1 hl'
    obtain ⟨a', ha', rfl⟩ := mem_image.1 h'
    by_cases hmm : m = m'
    · subst hmm
      have haa : a ≠ a' := fun h => hne (h ▸ rfl)
      refine Set.disjoint_left.2 fun w hw hw' => ?_
      have h1 := hw.2 a' (fun h => (mem_sdiff.1 ha').2 (List.mem_toFinset.2 h)) haa.symm
      have h2 := hw'.2 a (fun h => (mem_sdiff.1 ha).2 (List.mem_toFinset.2 h)) haa
      exact lt_asymm h1 h2
    · exact (ih hm hm' hmm).mono Set.inter_subset_left Set.inter_subset_left

/-- Almost surely there is a greedy sequence without ties. -/
lemma ae_mem_H {ρ : α → ℝ} (hρ : ∀ a, 0 < ρ a) {k : ℕ} (hkα : k ≤ Fintype.card α)
    (hkβ : k ≤ Fintype.card β) : ∀ᵐ w ∂law β ρ, ∃ l ∈ lists α k, w ∈ H l := by
  have := law_prob (β := β) hρ
  have h : law β ρ (⋃ l ∈ lists α k, H l) = 1 := by
    rw [measure_biUnion_finset (fun l hl l' hl' hne => H_disjoint hl hl' hne)
      (fun l _ => measurableSet_H l), sum_law_H hρ hkα hkβ]
  rw [← prob_compl_eq_zero_iff
    (Finset.measurableSet_biUnion _ fun l _ => measurableSet_H l)] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with w hw
  simpa only [Set.mem_compl_iff, not_not, Set.mem_iUnion, exists_prop] using hw

/-- The greedy row sets are optimal. -/
lemma c_eq_cmin_of_mem_H {w : α → β → ℝ} {l : List α} (hl : l.Nodup) (hw : w ∈ H l)
    (hα : l.length ≤ Fintype.card α) (hβ : l.length ≤ Fintype.card β) :
    c w l.toFinset univ = cmin w l.length univ := by
  induction l with
  | nil =>
    have h := cmin_le (w := w) (r := 0) (S := ∅) (T := univ) rfl
    obtain ⟨S, hS, hSc⟩ := exists_cmin w (r := 0) (Nat.zero_le _) (univ : Finset β)
    rw [card_eq_zero.1 hS] at hSc
    simpa using hSc
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    simp only [List.length_cons] at hα hβ
    have hopt := ih hl' hw.1 (by omega) (by omega)
    have hS : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl'
    have hu : (univ : Finset β).card = Fintype.card β := card_univ
    obtain ⟨a', ha', h'⟩ := nesting w hS hα (by omega) hopt
    have haS : a ∉ l.toFinset := fun h => ha (List.mem_toFinset.1 h)
    have hins : ∀ x ∉ l.toFinset, c w (insert x l.toFinset) univ
        = c w l.toFinset univ + Y (δ w l.toFinset) (w x) := by
      intro x hx
      rw [c_insert w hx (by omega) univ_nonempty, Y, add_comm (c w l.toFinset univ)]
      rw [show univ.inf' univ_nonempty (fun b => w x b + δ w l.toFinset b) + c w l.toFinset univ
        = univ.inf' univ_nonempty (fun b => w x b + δ w l.toFinset b + c w l.toFinset univ) from
        (apply_inf'_eq_inf'_comp _ (fun t => t + c w l.toFinset univ)
          fun s t => (min_add_add_right s t _).symm).trans rfl]
      refine inf'_congr _ rfl fun b _ => ?_
      simp only [δ]
      ring
    simp only [List.toFinset_cons, List.length_cons]
    refine le_antisymm ?_ (cmin_le (by rw [card_insert_of_notMem haS, hS]))
    rw [← h']
    by_cases h : a' = a
    · rw [h]
    · rw [hins a haS, hins a' ha']
      have := hw.2 a' (fun hc => ha' (List.mem_toFinset.2 hc)) h
      linarith

end RandomAssignment.CompleteGraph
