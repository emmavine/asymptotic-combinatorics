module

public import HyperTours.Join.ContactsAux
public import HyperTours.Join.TourJoinMain

/-!
# `Contacts` (article, Lemma 7.1, one level)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace HyperTours
namespace Join

variable {d b : ℕ}

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance (d : ℕ) : IsProbabilityMeasure (marks d) := by
  unfold marks; infer_instance

lemma marks_le (e : Sym2 (Cube d)) {t : ℝ} (ht : 0 ≤ t) :
    (marks d).real {Y | Y e ≤ t} = 1 - Real.exp (-t) := by
  have h := (measurePreserving_eval (fun _ : Sym2 (Cube d) => expMeasure 1) e).measure_preimage
    (measurableSet_Iic (a := t)).nullMeasurableSet
  have h' : (marks d).real {Y | Y e ≤ t} = (expMeasure 1).real (Set.Iic t) := by
    unfold marks
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal h
  rw [h', ← cdf_eq_real, cdf_expMeasure_eq one_pos, if_pos ht, one_mul]

/-- The vertical marks used by a trial are at most `t`. -/
def succ (t : ℝ) (c : Contact d b) : Set (Sym2 (Cube (d + b)) → ℝ) :=
  {Y | ∀ e ∈ verts c, Y e ≤ t}

noncomputable instance (t : ℝ) (c : Contact d b) (Y : Sym2 (Cube (d + b)) → ℝ) :
    Decidable (Y ∈ succ t c) := Classical.dec _

lemma measurableSet_succ (t : ℝ) (c : Contact d b) : MeasurableSet (succ t c) := by
  have : succ t c = ⋂ e ∈ verts c, {Y | Y e ≤ t} := by ext; simp [succ]
  rw [this]
  exact (verts c).measurableSet_biInter fun e _ =>
    measurableSet_le (measurable_pi_apply e) measurable_const

lemma succ_dep (t : ℝ) (c : Contact d b) {Y Y' : Sym2 (Cube (d + b)) → ℝ}
    (h : ∀ e ∈ verts c, Y e = Y' e) : Y ∈ succ t c ↔ Y' ∈ succ t c := by
  unfold succ
  exact forall₂_congr fun e he => by rw [h e he]

lemma succ_iff (t : ℝ) (c : Contact d b) (Y : Sym2 (Cube (d + b)) → ℝ) :
    Y ∈ succ t c ↔ ∀ u ∈ c.2.1, Y (vert u c.1 c.2.2) ≤ t := by
  change (∀ e ∈ verts c, Y e ≤ t) ↔ _
  simp [verts]

lemma union_bound_lower {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) {x y : ℝ}
    (hy : 0 ≤ y) (h1 : ∀ i ∈ s, x ≤ μ.real (A i))
    (h2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ.real (A i ∩ A j) ≤ y) :
    #s * x - (#s : ℝ) ^ 2 * y ≤ μ.real (⋃ i ∈ s, A i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    have ih' := ih (fun i h => h1 i (mem_insert_of_mem h))
      (fun i hi j hj => h2 i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have hU : MeasurableSet (⋃ i ∈ s, A i) := s.measurableSet_biUnion fun i _ => hA i
    have e := measureReal_union_add_inter (μ := μ) (s := A k) hU (measure_ne_top _ _)
      (measure_ne_top _ _)
    have hi : μ.real (A k ∩ ⋃ i ∈ s, A i) ≤ #s * y := by
      rw [Set.inter_iUnion₂]
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (sum_le_card_nsmul s _ y fun j hj => ?_).trans_eq (nsmul_eq_mul _ _)
      exact h2 k (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun h => hk (h ▸ hj))
    have hk1 := h1 k (mem_insert_self _ _)
    rw [set_biUnion_insert, card_insert_of_notMem hk]
    push_cast
    nlinarith [hy, (Nat.cast_nonneg #s : (0:ℝ) ≤ #s)]

set_option maxHeartbeats 1000000 in
/-- Bound on the expected number of unserved cycles for fixed data. -/
lemma contacts_fixed (ℓ h J : ℕ) (t k1 q : ℝ) (ν : ℝ) (R E M : Cube b → Finset (Sym2 (Cube d)))
    (p B1 : ℝ) (ht : 0 ≤ t) (hp : p = (1 - Real.exp (-t)) ^ 2) (hℓ : 4 ≤ ℓ) (hhb : h ≤ b)
    (hbp : 2 * b * p ≤ 1 / 2) (hmp : ((ℓ / 13 : ℕ) : ℝ) * p ≤ 1 / 4)
    (hk1 : 2 * k1 ≤ (d : ℝ) ^ ν) (hq : (b : ℝ) * q * p ≤ B1)
    (hM : ∀ y, level y = h → IsTwoFactor (Q d) (M y))
    (hR : ∀ y, level y = h → R y ⊆ M y ∧ ∀ v, #{e ∈ R y | v ∈ e} ≤ 1)
    (hE : ∀ y, level y = h → E y ⊆ M y \ R y)
    (hEpar : ∀ y, level y = h → ∀ f ∈ (Q d).edgeSet, (#(parNb f ∩ E y) : ℝ) ≤ q)
    (ig : ℝ) (hshort : ∀ y, level y = h → (numShort (M y) ℓ : ℝ) ≤ ig)
    (hbad : ∀ y, level y = h → (#((M y \ R y) \ E y) : ℝ) ≤ ig) :
    ∃ sel : (Sym2 (Cube (d + b)) → ℝ) → Finset (Contact d b),
      (∀ c, MeasurableSet {Y | c ∈ sel Y}) ∧
      (∀ Y Y', (∀ (u : Cube d) (y z : Cube b), level y = h → level z + 1 = h →
        Y (vert u y z) = Y' (vert u y z)) → sel Y = sel Y') ∧
      (∀ Y, (∀ c ∈ sel Y, level c.1 = h ∧ (Q b).Adj c.1 c.2.2 ∧ level c.2.2 + 1 = h ∧
          c.2.1 ∈ E c.1 ∧ (∀ u ∈ c.2.1, Y (vert u c.1 c.2.2) ≤ t) ∧
          (∀ u ∈ c.2.1, ℓ < ((gr (M c.1)).connectedComponentMk u).supp.ncard)) ∧
        (∀ c ∈ sel Y, ∀ c' ∈ sel Y, c.2.2 = c'.2.2 → ∀ u, u ∈ c.2.1 → u ∈ c'.2.1 → c = c') ∧
        (∀ c ∈ sel Y, ∀ c' ∈ sel Y, c.1 = c'.1 → ∀ u u', u ∈ c.2.1 → u' ∈ c'.2.1 →
          (gr (M c.1)).Reachable u u' → c = c') ∧
        (∀ z, (∀ e ∈ reservedBy (sel Y) z, e ∈ (Q d).edgeSet) ∧
          (∀ v, #{e ∈ reservedBy (sel Y) z | v ∈ e} ≤ 1) ∧
          (∀ v, (#((Q d).neighborFinset v ∩ vertsOf (reservedBy (sel Y) z)) : ℝ) ≤ (d : ℝ) ^ ν) ∧
          (∀ e ∈ (Q d).edgeSet, #(parNb e ∩ reservedBy (sel Y) z) ≤ J))) ∧
      ∫ Y, ∑ y ∈ univ.filter (fun y => level y = h), (unserved M (sel Y) y : ℝ) ∂marks (d + b)
        ≤ #(univ.filter fun y : Cube b => level y = h) * (2 ^ d * (2 * ig / 2 ^ d
          + (1 - ((ℓ / 13 : ℕ) : ℝ) * p / 4) ^ h
          + h * (2 * d) * Real.exp ((b : ℝ) * d * p - Real.log 2 * k1)
          + h * d * (B1) ^ (J + 1))) := by
  classical
  set m := ℓ / 13 with hm
  set Src := univ.filter fun y : Cube b => level y = h with hSrc
  have mSrc : ∀ y, y ∈ Src ↔ level y = h := fun y => by simp [hSrc]
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-t)
    rw [hp]; nlinarith
  -- the chosen edges
  set Ec : (y : Cube b) → (gr (M y)).ConnectedComponent → Finset (Sym2 (Cube d)) :=
    fun y K => (E y).filter fun e => ∀ u ∈ e, u ∈ K.supp with hEc
  set good : (y : Cube b) → (gr (M y)).ConnectedComponent → Prop :=
    fun y K => ℓ < K.supp.ncard ∧ K.supp.ncard ≤ 4 * #(Ec y K) with hgood
  have choose_ex : ∀ (y : Cube b) (K : (gr (M y)).ConnectedComponent), ∃ C : Finset (Sym2 (Cube d)),
      C ⊆ Ec y K ∧ (level y = h → (∀ e ∈ C, ∀ e' ∈ C, ∀ u, u ∈ e → u ∈ e' → e = e') ∧
        (good y K → #C = m) ∧ (¬ good y K → C = ∅)) := by
    intro y K
    by_cases hy : level y = h
    swap
    · exact ⟨∅, empty_subset _, fun h => absurd h hy⟩
    by_cases hg : good y K
    swap
    · exact ⟨∅, empty_subset _, fun _ => ⟨by simp, fun h => absurd h hg, fun _ => rfl⟩⟩
    have hsub : Ec y K ⊆ M y := fun e he => (mem_sdiff.1 (hE y hy (mem_filter.1 he).1)).1
    obtain ⟨C, hC, hd, hc⟩ := exists_disjoint_edges (hM y hy) (Ec y K) hsub
    have hmC : m ≤ #C := by
      have h1 := hg.1
      have h2 := hg.2
      omega
    obtain ⟨C', hC', hcard⟩ := exists_subset_card_eq hmC
    exact ⟨C', hC'.trans hC, fun _ => ⟨fun e he e' he' => hd e (hC' he) e' (hC' he'),
      fun _ => hcard, fun h => absurd hg h⟩⟩
  choose Ch hChsub hCh using choose_ex
  set Chs : Cube b → Finset (Sym2 (Cube d)) := fun y => univ.biUnion fun K => Ch y K with hChs
  have mChs : ∀ y e, e ∈ Chs y ↔ ∃ K, e ∈ Ch y K := fun y e => by simp [hChs]
  have ChE : ∀ y e, e ∈ Chs y → e ∈ E y := by
    intro y e he
    obtain ⟨K, hK⟩ := (mChs y e).1 he
    exact (mem_filter.1 (hChsub y K hK)).1
  have ChK : ∀ y K e, e ∈ Ch y K → ∀ u ∈ e, u ∈ K.supp := fun y K e he =>
    (mem_filter.1 (hChsub y K he)).2
  have Chdisj : ∀ y, level y = h → ∀ e ∈ Chs y, ∀ e' ∈ Chs y, ∀ u, u ∈ e → u ∈ e' → e = e' := by
    intro y hy e he e' he' u hu hu'
    obtain ⟨K, hK⟩ := (mChs y e).1 he
    obtain ⟨K', hK'⟩ := (mChs y e').1 he'
    have : K = K' := by
      have h1 := ChK y K e hK u hu
      have h2 := ChK y K' e' hK' u hu'
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h1 h2
      exact h1.symm.trans h2
    subst this
    exact (hCh y K hy).1 e hK e' hK' u hu hu'
  have ChM : ∀ y, level y = h → ∀ e ∈ Chs y, e ∈ M y := fun y hy e he =>
    (mem_sdiff.1 (hE y hy (ChE y e he))).1
  have ChQ : ∀ y, level y = h → ∀ e ∈ Chs y, e ∈ (Q d).edgeSet := fun y hy e he =>
    (hM y hy).1 e (ChM y hy e he)
  -- the trials
  set T : Finset (Contact d b) := univ.filter fun c => level c.1 = h ∧ c.2.1 ∈ Chs c.1 ∧
    (Q b).Adj c.1 c.2.2 ∧ level c.2.2 + 1 = h with hT
  have mT : ∀ c, c ∈ T ↔ level c.1 = h ∧ c.2.1 ∈ Chs c.1 ∧ (Q b).Adj c.1 c.2.2 ∧
      level c.2.2 + 1 = h := fun c => by simp [hT]
  have vdisj : ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → Disjoint (verts c) (verts c') := by
    intro c hc c' hc' hne
    rw [disjoint_left]
    intro f hf hf'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hf
    obtain ⟨u', hu', he⟩ := mem_image.1 hf'
    have h1 := (mT c).1 hc
    have h2 := (mT c').1 hc'
    unfold vert at he
    rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, -⟩
    · obtain ⟨rfl, hy⟩ := append_inj.1 e1
      obtain ⟨-, hz⟩ := append_inj.1 e2
      apply hne
      have he : c.2.1 = c'.2.1 := Chdisj c.1 h1.1 _ h1.2.1 _ (hy ▸ h2.2.1) u'
        (mem_filter.1 hu).2 (mem_filter.1 hu').2
      exact Prod.ext hy.symm (Prod.ext he hz.symm)
    · have hy := (append_inj.1 e1).2
      have h3 := h2.1
      rw [hy] at h3
      have := h1.2.2.2
      omega
  have two : ∀ c ∈ T, #(verts c) = 2 := by
    intro c hc
    have h1 := (mT c).1 hc
    have hq' := ChQ c.1 h1.1 _ h1.2.1
    obtain ⟨y, e, z⟩ := c
    induction e using Sym2.ind with
    | _ a a' =>
      have haa : (Q d).Adj a a' := hq'
      have : (univ.filter fun u => u ∈ s(a, a')) = {a, a'} := by ext; simp
      unfold verts
      dsimp only
      rw [this, card_image_of_injective, card_pair haa.ne]
      intro u u' h
      unfold vert at h
      rcases Sym2.eq_iff.1 h with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact (append_inj.1 e1).1
      · exact absurd (append_inj.1 e1).2 h1.2.2.1.ne
  have Psucc : ∀ c ∈ T, (marks (d + b)).real (succ t c) = p := by
    intro c hc
    have : succ t c = ⋂ e ∈ verts c, {Y : Sym2 (Cube (d + b)) → ℝ | Y e ≤ t} := by
      ext; simp [succ]
    have hi := pi_real_biInter (μ := fun _ : Sym2 (Cube (d + b)) => expMeasure 1) (verts c)
      (fun e => {e}) (fun e => {Y | Y e ≤ t})
      (fun e _ e' _ h => by simpa using h)
      (fun e _ => measurableSet_le (measurable_pi_apply e) measurable_const)
      (fun e _ x y hxy => by
        change x e ≤ t ↔ y e ≤ t
        rw [hxy e (mem_singleton_self e)])
    rw [this]
    refine hi.trans ?_
    refine (prod_congr rfl fun e _ => marks_le e ht).trans ?_
    rw [prod_const, two c hc, hp]
  -- intersections of successes and failures
  have Pmix : ∀ A B : Finset (Contact d b), A ⊆ T → B ⊆ T → Disjoint A B →
      (marks (d + b)).real ((⋂ c ∈ A, succ t c) ∩ ⋂ c ∈ B, (succ t c)ᶜ)
        = p ^ #A * (1 - p) ^ #B := by
    intro A B hA hB hAB
    set F : Contact d b → Set (Sym2 (Cube (d + b)) → ℝ) :=
      fun c => if c ∈ A then succ t c else (succ t c)ᶜ with hF
    have hFA : ∀ c ∈ A, F c = succ t c := fun c hc => if_pos hc
    have hFB : ∀ c ∈ B, F c = (succ t c)ᶜ := fun c hc => if_neg (disjoint_right.1 hAB hc)
    have hset : (⋂ c ∈ A, succ t c) ∩ (⋂ c ∈ B, (succ t c)ᶜ) = ⋂ c ∈ A ∪ B, F c := by
      have hu : (⋂ c ∈ A ∪ B, F c) = (⋂ c ∈ A, F c) ∩ ⋂ c ∈ B, F c := by
        ext Y
        simp only [Set.mem_inter_iff, Set.mem_iInter, mem_union, or_imp, forall_and]
      rw [hu]
      congr 1
      · exact Set.iInter₂_congr fun c hc => (hFA c hc).symm
      · exact Set.iInter₂_congr fun c hc => (hFB c hc).symm
    have hAB' : A ∪ B ⊆ T := union_subset hA hB
    have hi := pi_real_biInter (μ := fun _ : Sym2 (Cube (d + b)) => expMeasure 1) (A ∪ B)
      verts F
      (fun c hc c' hc' h => vdisj c (hAB' hc) c' (hAB' hc') h)
      (fun c _ => by
        simp only [hF]; split_ifs
        exacts [measurableSet_succ _ _, (measurableSet_succ _ _).compl])
      (fun c _ x y hxy => by
        simp only [hF]; split_ifs
        exacts [succ_dep _ _ hxy, not_congr (succ_dep _ _ hxy)])
    rw [hset]
    refine hi.trans ?_
    change ∏ c ∈ A ∪ B, (marks (d + b)).real (F c) = _
    rw [prod_union hAB,
      prod_congr (s₁ := A) (g := fun _ => p) rfl (fun c hc => by rw [hFA c hc, Psucc c (hA hc)]),
      prod_congr (s₁ := B) (g := fun _ => 1 - p) rfl (fun c hc => by
        rw [hFB c hc, probReal_compl_eq_one_sub (measurableSet_succ _ _), Psucc c (hB hc)]),
      prod_const, prod_const]
  have Pall : ∀ A : Finset (Contact d b), A ⊆ T →
      (marks (d + b)).real (⋂ c ∈ A, succ t c) = p ^ #A := by
    intro A hA
    have := Pmix A ∅ hA (empty_subset _) (disjoint_empty_right _)
    simpa using this
  have mAll : ∀ A : Finset (Contact d b), MeasurableSet (⋂ c ∈ A, succ t c) := fun A =>
    A.measurableSet_biInter fun c _ => measurableSet_succ _ _
  -- competitors, candidates, discards
  set comp : Contact d b → Finset (Contact d b) := fun c => T.filter fun c' =>
    c' ≠ c ∧ c'.2.2 = c.2.2 ∧ ∃ u, u ∈ c.2.1 ∧ u ∈ c'.2.1 with hcomp
  set W : (Sym2 (Cube (d + b)) → ℝ) → Finset (Contact d b) :=
    fun Y => T.filter fun c => Y ∈ succ t c with hW
  have mW : ∀ Y c, c ∈ W Y ↔ c ∈ T ∧ Y ∈ succ t c := fun Y c => by
    simp only [hW, mem_filter]
  set N1 : Cube b → Cube d → Finset (Contact d b) := fun z v => T.filter fun c =>
    c.2.2 = z ∧ ∃ u ∈ c.2.1, u ∈ (Q d).neighborFinset v with hN1
  set N2 : Cube b → Sym2 (Cube d) → Finset (Contact d b) := fun z f => T.filter fun c =>
    c.2.2 = z ∧ c.2.1 ∈ parNb f with hN2
  set bad : Finset (Contact d b) → Contact d b → Prop := fun w c =>
    (∃ v, c ∈ N1 c.2.2 v ∧ k1 < (#(N1 c.2.2 v ∩ w) : ℝ)) ∨
    (∃ f ∈ (Q d).edgeSet, c ∈ N2 c.2.2 f ∧ J < #(N2 c.2.2 f ∩ w)) with hbaddef
  set S : Finset (Contact d b) → Finset (Contact d b) := fun w =>
    w.filter fun c => (∀ c' ∈ comp c, c' ∉ w) ∧ ¬ bad w c with hS
  -- one contact for each cycle
  set pick : Finset (Contact d b) → Finset (Contact d b) := fun X =>
    if h : X.Nonempty then {h.choose} else ∅ with hpick
  have pick_sub : ∀ X, pick X ⊆ X := by
    intro X c hc
    simp only [hpick] at hc
    split_ifs at hc with h
    · rw [mem_singleton.1 hc]; exact h.choose_spec
    · simp at hc
  set key : Finset (Contact d b) → (y : Cube b) → (gr (M y)).ConnectedComponent →
      Finset (Contact d b) := fun w y K =>
    (S w).filter fun c => c.1 = y ∧ c.2.1 ∈ Ch y K with hkey
  set F : Finset (Contact d b) → Finset (Contact d b) := fun w =>
    univ.biUnion fun y => univ.biUnion fun K => pick (key w y K) with hFdef
  have mF : ∀ w c, c ∈ F w → ∃ y K, c ∈ pick (key w y K) := by
    intro w c hc
    simpa [hFdef] using hc
  have FS : ∀ w, F w ⊆ S w := by
    intro w c hc
    obtain ⟨y, K, h⟩ := mF w c hc
    exact (mem_filter.1 (pick_sub _ h)).1
  have selT : ∀ Y c, c ∈ F (W Y) → c ∈ T ∧ Y ∈ succ t c := fun Y c hc =>
    (mW Y c).1 (mem_filter.1 (FS _ hc)).1
  refine ⟨fun Y => F (W Y), ?_, ?_, ?_, ?_⟩
  · intro c
    have hWm : ∀ A : Finset (Contact d b), MeasurableSet {Y | W Y = A} := by
      intro A
      have : {Y | W Y = A} = ⋂ c, {Y | c ∈ W Y ↔ c ∈ A} := by
        ext Y
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff]
      rw [this]
      refine MeasurableSet.iInter fun c => ?_
      have hc : MeasurableSet {Y | c ∈ W Y} := by
        by_cases hcT : c ∈ T
        · have : {Y | c ∈ W Y} = succ t c := by
            ext Y; simp only [Set.mem_ofPred_eq, mW, hcT, true_and]
          rw [this]; exact measurableSet_succ _ _
        · have : {Y | c ∈ W Y} = ∅ := by
            ext Y; simp only [Set.mem_ofPred_eq, mW, hcT, false_and, Set.mem_empty_iff_false]
          rw [this]; exact .empty
      by_cases hA : c ∈ A
      · simpa only [hA, iff_true] using hc
      · simp only [hA, iff_false]
        exact hc.compl
    have : {Y | c ∈ F (W Y)} = ⋃ A ∈ univ.filter (fun A => c ∈ F A), {Y | W Y = A} := by
      ext Y; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun A _ => hWm A
  · intro Y Y' hY
    have : W Y = W Y' := by
      refine filter_congr fun c hc => succ_dep _ _ fun e he => ?_
      obtain ⟨u, -, rfl⟩ := mem_image.1 he
      have h1 := (mT c).1 hc
      exact hY u _ _ h1.1 h1.2.2.2
    change F (W Y) = F (W Y')
    rw [this]
  · intro Y
    have nb : ∀ c ∈ F (W Y), ¬ bad (W Y) c ∧ ∀ c' ∈ comp c, c' ∉ W Y := fun c hc =>
      ⟨(mem_filter.1 (FS _ hc)).2.2, (mem_filter.1 (FS _ hc)).2.1⟩
    have disj : ∀ c ∈ F (W Y), ∀ c' ∈ F (W Y), c.2.2 = c'.2.2 → ∀ u, u ∈ c.2.1 → u ∈ c'.2.1 →
        c = c' := by
      intro c hc c' hc' hz u hu hu'
      by_contra hne
      refine (nb c hc).2 c' (mem_filter.2 ⟨(selT Y c' hc').1, Ne.symm hne, hz.symm, u, hu, hu'⟩) ?_
      exact (mem_filter.1 (FS _ hc')).1
    refine ⟨fun c hc => ?_, disj, ?_, fun z => ?_⟩
    · obtain ⟨hcT, hs⟩ := selT Y c hc
      have h1 := (mT c).1 hcT
      refine ⟨h1.1, h1.2.2.1, h1.2.2.2, ChE _ _ h1.2.1, (succ_iff _ _ _).1 hs, fun u hu => ?_⟩
      obtain ⟨K, hK⟩ := (mChs _ _).1 h1.2.1
      have huK := ChK _ _ _ hK u hu
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huK
      rw [huK]
      by_contra hn
      have := (hCh c.1 K h1.1).2.2 (fun hg => hn hg.1)
      rw [this] at hK
      simp at hK
    · intro c hc c' hc' hy u u' hu hu' hr
      obtain ⟨y1, K1, h1⟩ := mF _ _ hc
      obtain ⟨y2, K2, h2⟩ := mF _ _ hc'
      have k1' := mem_filter.1 (pick_sub _ h1)
      have k2' := mem_filter.1 (pick_sub _ h2)
      obtain ⟨y, e, z⟩ := c
      obtain ⟨y', e', z'⟩ := c'
      dsimp only at hy hu hu' hr k1' k2'
      obtain ⟨-, rfl, hK1⟩ := k1'
      obtain ⟨-, rfl, hK2⟩ := k2'
      subst hy
      have : K1 = K2 := by
        have a1 := ChK _ _ _ hK1 u hu
        have a2 := ChK _ _ _ hK2 u' hu'
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at a1 a2
        rw [← a1, ← a2]
        exact SimpleGraph.ConnectedComponent.sound hr
      subst this
      have one : ∀ X : Finset (Contact d b), ∀ a ∈ pick X, ∀ a' ∈ pick X, a = a' := by
        intro X a ha a' ha'
        simp only [hpick] at ha ha'
        split_ifs at ha ha' with h
        · rw [mem_singleton.1 ha, mem_singleton.1 ha']
        · simp at ha
      exact one _ _ h1 _ h2
    · have mres : ∀ e, e ∈ reservedBy (F (W Y)) z →
          ∃ c ∈ F (W Y), c.2.2 = z ∧ c.2.1 = e := by
        intro e he
        obtain ⟨c, hc, rfl⟩ := mem_image.1 he
        obtain ⟨h1, h2⟩ := mem_filter.1 hc
        exact ⟨c, h1, h2, rfl⟩
      have selW : ∀ c ∈ F (W Y), c ∈ W Y := fun c hc => (mem_filter.1 (FS _ hc)).1
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨c, hc, -, rfl⟩ := mres e he
        have h1 := (mT c).1 (selT Y c hc).1
        exact ChQ _ h1.1 _ h1.2.1
      · intro v
        refine card_le_one.2 fun e he e' he' => ?_
        obtain ⟨he1, hv⟩ := mem_filter.1 he
        obtain ⟨he2, hv'⟩ := mem_filter.1 he'
        obtain ⟨c, hc, hz, rfl⟩ := mres e he1
        obtain ⟨c', hc', hz', rfl⟩ := mres e' he2
        rw [disj c hc c' hc' (hz.trans hz'.symm) v hv hv']
      · intro v
        have hsub : ∀ c ∈ F (W Y), c.2.2 = z → (∃ u ∈ c.2.1, u ∈ (Q d).neighborFinset v) →
            c ∈ N1 z v ∩ W Y := fun c hc hz hu =>
          mem_inter.2 ⟨mem_filter.2 ⟨(selT Y c hc).1, hz, hu⟩, selW c hc⟩
        by_cases hbig : k1 < (#(N1 z v ∩ W Y) : ℝ)
        · have : (Q d).neighborFinset v ∩ vertsOf (reservedBy (F (W Y)) z) = ∅ := by
            refine eq_empty_of_forall_notMem fun u hu => ?_
            obtain ⟨h1, h2⟩ := mem_inter.1 hu
            obtain ⟨e, he, hue⟩ := (mem_filter.1 h2).2
            obtain ⟨c, hc, hz, rfl⟩ := mres e he
            have hcN := (mem_inter.1 (hsub c hc hz ⟨u, hue, h1⟩)).1
            refine (nb c hc).1 (Or.inl ⟨v, ?_, ?_⟩)
            · rw [hz]; exact hcN
            · rw [hz]; exact hbig
          rw [this, card_empty, Nat.cast_zero]
          exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        · have h1 : (Q d).neighborFinset v ∩ vertsOf (reservedBy (F (W Y)) z)
              ⊆ (N1 z v ∩ W Y).biUnion fun c => univ.filter fun u => u ∈ c.2.1 := by
            intro u hu
            obtain ⟨h1, h2⟩ := mem_inter.1 hu
            obtain ⟨e, he, hue⟩ := (mem_filter.1 h2).2
            obtain ⟨c, hc, hz, rfl⟩ := mres e he
            exact mem_biUnion.2 ⟨c, hsub c hc hz ⟨u, hue, h1⟩, mem_filter.2 ⟨mem_univ _, hue⟩⟩
          have h2 : #((N1 z v ∩ W Y).biUnion fun c => univ.filter fun u => u ∈ c.2.1)
              ≤ #(N1 z v ∩ W Y) * 2 := by
            refine card_biUnion_le_card_mul _ _ _ fun c _ => ?_
            obtain ⟨y, e, z'⟩ := c
            induction e using Sym2.ind with
            | _ a a' =>
              have : (univ.filter fun u => u ∈ s(a, a')) = {a, a'} := by ext; simp
              dsimp only
              rw [this]; exact card_le_two
          have h3 : (#((Q d).neighborFinset v ∩ vertsOf (reservedBy (F (W Y)) z)) : ℝ)
              ≤ #(N1 z v ∩ W Y) * 2 := by exact_mod_cast (card_le_card h1).trans h2
          linarith [not_lt.1 hbig]
      · intro f hf
        by_cases hbig : J < #(N2 z f ∩ W Y)
        · have : parNb f ∩ reservedBy (F (W Y)) z = ∅ := by
            refine eq_empty_of_forall_notMem fun e he => ?_
            obtain ⟨h1, h2⟩ := mem_inter.1 he
            obtain ⟨c, hc, hz, rfl⟩ := mres e h2
            refine (nb c hc).1 (Or.inr ⟨f, hf, ?_, ?_⟩)
            · rw [hz]; exact mem_filter.2 ⟨(selT Y c hc).1, hz, h1⟩
            · rw [hz]; exact hbig
          rw [this, card_empty]; omega
        · have h1 : parNb f ∩ reservedBy (F (W Y)) z ⊆ (N2 z f ∩ W Y).image fun c => c.2.1 := by
            intro e he
            obtain ⟨h1, h2⟩ := mem_inter.1 he
            obtain ⟨c, hc, hz, rfl⟩ := mres e h2
            exact mem_image.2 ⟨c, mem_inter.2 ⟨mem_filter.2 ⟨(selT Y c hc).1, hz, h1⟩,
              selW c hc⟩, rfl⟩
          exact (card_le_card h1).trans (card_image_le.trans (not_lt.1 hbig))
  · -- the expectation
    set μ := marks (d + b) with hμ
    set Aev : Contact d b → Set (Sym2 (Cube (d + b)) → ℝ) := fun c =>
      succ t c ∩ ⋂ c' ∈ comp c, (succ t c')ᶜ with hAev
    set Dn : Cube b → Finset (Cube b) := fun y =>
      univ.filter fun z => (Q b).Adj y z ∧ level z + 1 = level y with hDn
    set No : (y : Cube b) → (gr (M y)).ConnectedComponent → Set (Sym2 (Cube (d + b)) → ℝ) :=
      fun y K => ⋂ z ∈ Dn y, (⋃ e ∈ Ch y K, Aev (y, e, z))ᶜ with hNo
    set X1 : Contact d b → Cube d → Set (Sym2 (Cube (d + b)) → ℝ) := fun c v =>
      {Y | k1 < (#(N1 c.2.2 v ∩ W Y) : ℝ)} with hX1
    set X2 : Contact d b → Sym2 (Cube d) → Set (Sym2 (Cube (d + b)) → ℝ) := fun c f =>
      {Y | J < #(N2 c.2.2 f ∩ W Y)} with hX2
    set V1 : Contact d b → Finset (Cube d) := fun c =>
      univ.filter fun v => ∃ u ∈ c.2.1, u ∈ (Q d).neighborFinset v with hV1
    set F2 : Contact d b → Finset (Sym2 (Cube d)) := fun c =>
      univ.filter fun f => f ∈ (Q d).edgeSet ∧ c.2.1 ∈ parNb f with hF2
    set goods : (y : Cube b) → Finset (gr (M y)).ConnectedComponent := fun y =>
      univ.filter fun K => good y K with hgoods
    set ign : Cube b → ℝ := fun y => (#(univ.filter fun K => ¬ good y K) : ℝ) with hign
    have mAev : ∀ c, MeasurableSet (Aev c) := fun c =>
      (measurableSet_succ _ _).inter
        ((comp c).measurableSet_biInter fun _ _ => (measurableSet_succ _ _).compl)
    have mNo : ∀ y K, MeasurableSet (No y K) := fun y K =>
      (Dn y).measurableSet_biInter fun z _ =>
        ((Ch y K).measurableSet_biUnion fun _ _ => mAev _).compl
    have Wcard : ∀ (N : Finset (Contact d b)), N ⊆ T → ∀ Y, N ∩ W Y = N.filter
        fun c => Y ∈ succ t c := by
      intro N hN Y
      ext c
      simp only [mem_inter, mem_filter, mW]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hN h.1, h.2⟩⟩
    have N1T : ∀ z v, N1 z v ⊆ T := fun z v => filter_subset _ _
    have N2T : ∀ z f, N2 z f ⊆ T := fun z f => filter_subset _ _
    have mcount : ∀ N : Finset (Contact d b), N ⊆ T →
        Measurable fun Y => #(N ∩ W Y) := by
      intro N hN
      have : (fun Y => #(N ∩ W Y))
          = fun Y => ∑ c ∈ N, (succ t c).indicator (fun _ => (1:ℕ)) Y := by
        funext Y
        rw [Wcard N hN, card_filter]
        exact sum_congr rfl fun c _ => by simp [Set.indicator_apply]
      rw [this]
      exact Finset.measurable_sum _ fun c _ => measurable_const.indicator (measurableSet_succ _ _)
    have mX1 : ∀ c v, MeasurableSet (X1 c v) := fun c v =>
      (measurable_from_top.comp (mcount _ (N1T _ _)) : Measurable fun Y =>
        (#(N1 c.2.2 v ∩ W Y) : ℝ)) measurableSet_Ioi
    have mX2 : ∀ c f, MeasurableSet (X2 c f) := fun c f =>
      mcount _ (N2T _ _) (MeasurableSet.of_discrete (s := Set.Ioi J))
    set Gf : (Sym2 (Cube (d + b)) → ℝ) → ℝ := fun Y =>
      (∑ y ∈ Src, ign y) + (∑ y ∈ Src, ∑ K ∈ goods y, (No y K).indicator (fun _ => (1:ℝ)) Y)
      + ∑ c ∈ T, ((∑ v ∈ V1 c, (X1 c v).indicator (fun _ => (1:ℝ)) Y)
        + ∑ f ∈ F2 c, (X2 c f).indicator (fun _ => (1:ℝ)) Y) with hGf
    have intI : ∀ A : Set (Sym2 (Cube (d + b)) → ℝ), MeasurableSet A →
        Integrable (A.indicator fun _ => (1:ℝ)) μ := fun A hA =>
      (integrable_const _).indicator hA
    have valI : ∀ A : Set (Sym2 (Cube (d + b)) → ℝ), MeasurableSet A →
        ∫ Y, A.indicator (fun _ => (1:ℝ)) Y ∂μ = μ.real A := fun A hA =>
      integral_indicator_one hA
    have i2 : Integrable (fun Y => ∑ y ∈ Src, ∑ K ∈ goods y,
        (No y K).indicator (fun _ => (1:ℝ)) Y) μ :=
      integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun K _ => intI _ (mNo y K)
    have i3a : ∀ c, Integrable (fun Y => ∑ v ∈ V1 c, (X1 c v).indicator (fun _ => (1:ℝ)) Y) μ :=
      fun c => integrable_finsetSum _ fun v _ => intI _ (mX1 c v)
    have i3b : ∀ c, Integrable (fun Y => ∑ f ∈ F2 c, (X2 c f).indicator (fun _ => (1:ℝ)) Y) μ :=
      fun c => integrable_finsetSum _ fun f _ => intI _ (mX2 c f)
    have i3 : Integrable (fun Y => ∑ c ∈ T,
        ((∑ v ∈ V1 c, (X1 c v).indicator (fun _ => (1:ℝ)) Y)
          + ∑ f ∈ F2 c, (X2 c f).indicator (fun _ => (1:ℝ)) Y)) μ :=
      integrable_finsetSum _ fun c _ => (i3a c).add (i3b c)
    have iG : Integrable Gf μ := ((integrable_const _).add i2).add i3
    -- the pointwise bound
    have pointwise : ∀ Y, ∑ y ∈ Src, (unserved M (F (W Y)) y : ℝ) ≤ Gf Y := by
      intro Y
      set Bad : Cube b → Finset (Contact d b) := fun y =>
        (W Y).filter fun c => c.1 = y ∧ bad (W Y) c with hBad
      have per : ∀ y ∈ Src, (unserved M (F (W Y)) y : ℝ) ≤ ign y
          + (∑ K ∈ goods y, (No y K).indicator (fun _ => (1:ℝ)) Y) + #(Bad y) := by
        intro y hy
        have hyh := (mSrc y).1 hy
        set U := univ.filter fun K : (gr (M y)).ConnectedComponent =>
          ∀ c ∈ F (W Y), c.1 = y → ∀ u, u ∈ c.2.1 → u ∉ K.supp with hU
        have hun : unserved M (F (W Y)) y = #U := by
          unfold unserved
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        set U1 := (goods y).filter fun K => Y ∈ No y K with hU1
        set U2 := (goods y).filter fun K => ∃ c ∈ Bad y, c.2.1 ∈ Ch y K with hU2
        have hsub : U ⊆ (univ.filter fun K => ¬ good y K) ∪ U1 ∪ U2 := by
          intro K hK
          have hKu := (mem_filter.1 hK).2
          by_cases hg : good y K
          swap
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hg⟩))
          have hKg : K ∈ goods y := mem_filter.2 ⟨mem_univ _, hg⟩
          by_cases hno : Y ∈ No y K
          · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hKg, hno⟩))
          refine mem_union_right _ (mem_filter.2 ⟨hKg, ?_⟩)
          have : ∃ z ∈ Dn y, ∃ e ∈ Ch y K, Y ∈ Aev (y, e, z) := by
            by_contra hc
            apply hno
            simp only [hNo, Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion]
            rintro z hz ⟨e, he, h⟩
            exact hc ⟨z, hz, e, he, h⟩
          obtain ⟨z, hz, e, he, hA⟩ := this
          have hzz := (mem_filter.1 hz).2
          have hcT : (y, e, z) ∈ T := (mT _).2 ⟨hyh, (mChs _ _).2 ⟨K, he⟩, hzz.1, by
            rw [← hyh]; exact hzz.2⟩
          have hcW : (y, e, z) ∈ W Y := (mW _ _).2 ⟨hcT, hA.1⟩
          have hcomp' : ∀ c' ∈ comp (y, e, z), c' ∉ W Y := by
            intro c' hc' h
            have := hA.2
            simp only [Set.mem_iInter, Set.mem_compl_iff] at this
            exact this c' hc' ((mW _ _).1 h).2
          by_cases hb : bad (W Y) (y, e, z)
          · exact ⟨_, mem_filter.2 ⟨hcW, rfl, hb⟩, he⟩
          exfalso
          have hkne : (key (W Y) y K).Nonempty :=
            ⟨(y, e, z), mem_filter.2 ⟨mem_filter.2 ⟨hcW, hcomp', hb⟩, rfl, he⟩⟩
          have hpk : hkne.choose ∈ pick (key (W Y) y K) := by
            simp only [hpick, dif_pos hkne, mem_singleton]
          have hsel : hkne.choose ∈ F (W Y) :=
            mem_biUnion.2 ⟨y, mem_univ _, mem_biUnion.2 ⟨K, mem_univ _, hpk⟩⟩
          have hk := (mem_filter.1 hkne.choose_spec).2
          have hu := hkne.choose.2.1.out_fst_mem
          exact hKu _ hsel hk.1 _ hu (ChK _ _ _ hk.2 _ hu)
        have h2 : #U2 ≤ #(Bad y) := by
          have hex : ∀ K ∈ U2, ∃ c ∈ Bad y, c.2.1 ∈ Ch y K := fun K hK => (mem_filter.1 hK).2
          choose f hfB hfC using hex
          refine card_le_card_of_injOn (fun K => if h : K ∈ U2 then f K h else
            (y, s(fun _ => false, fun _ => false), y)) (fun K hK => ?_) (fun K hK K' hK' he => ?_)
          · change dite (K ∈ U2) _ _ ∈ Bad y
            rw [dif_pos (mem_coe.1 hK)]; exact hfB K _
          · change dite (K ∈ U2) _ _ = dite (K' ∈ U2) _ _ at he
            rw [dif_pos (mem_coe.1 hK), dif_pos (mem_coe.1 hK')] at he
            have a1 := hfC K hK
            have a2 := hfC K' hK'
            rw [← he] at a2
            have hu := (f K hK).2.1.out_fst_mem
            have b1 := ChK _ _ _ a1 _ hu
            have b2 := ChK _ _ _ a2 _ hu
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at b1 b2
            exact b1.symm.trans b2
        have h1 : (#U1 : ℝ) = ∑ K ∈ goods y, (No y K).indicator (fun _ => (1:ℝ)) Y := by
          rw [hU1, card_filter]
          push_cast
          exact sum_congr rfl fun K _ => by simp [Set.indicator_apply]
        have h3 : #U ≤ #(univ.filter fun K => ¬ good y K) + #U1 + #U2 :=
          (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add_right (card_union_le _ _) _))
        rw [hun, ← h1]
        have : #U ≤ #(univ.filter fun K => ¬ good y K) + #U1 + #(Bad y) := by omega
        simp only [hign]
        exact_mod_cast this
      have hBadsum : (∑ y ∈ Src, (#(Bad y) : ℝ)) ≤ ∑ c ∈ T,
          ((∑ v ∈ V1 c, (X1 c v).indicator (fun _ => (1:ℝ)) Y)
            + ∑ f ∈ F2 c, (X2 c f).indicator (fun _ => (1:ℝ)) Y) := by
        set BT := T.filter fun c => Y ∈ succ t c ∧ bad (W Y) c with hBT
        have h1 : ∑ y ∈ Src, #(Bad y) ≤ #BT := by
          rw [← card_biUnion]
          · refine card_le_card fun c hc => ?_
            obtain ⟨y, -, h⟩ := mem_biUnion.1 hc
            obtain ⟨h1, -, h2⟩ := mem_filter.1 h
            obtain ⟨h3, h4⟩ := (mW _ _).1 h1
            exact mem_filter.2 ⟨h3, h4, h2⟩
          · intro y _ y' _ hne
            refine disjoint_left.2 fun c hc hc' => hne ?_
            exact (mem_filter.1 hc).2.1.symm.trans (mem_filter.1 hc').2.1
        have h2 : (#BT : ℝ) ≤ ∑ c ∈ T,
            ((∑ v ∈ V1 c, (X1 c v).indicator (fun _ => (1:ℝ)) Y)
              + ∑ f ∈ F2 c, (X2 c f).indicator (fun _ => (1:ℝ)) Y) := by
          rw [hBT, card_filter]
          push_cast
          refine sum_le_sum fun c hc => ?_
          have n1 : ∀ v ∈ V1 c, 0 ≤ (X1 c v).indicator (fun _ => (1:ℝ)) Y := fun v _ =>
            Set.indicator_nonneg (fun _ _ => zero_le_one) _
          have n2 : ∀ f ∈ F2 c, 0 ≤ (X2 c f).indicator (fun _ => (1:ℝ)) Y := fun f _ =>
            Set.indicator_nonneg (fun _ _ => zero_le_one) _
          have s1 := sum_nonneg n1
          have s2 := sum_nonneg n2
          split_ifs with h
          swap
          · linarith
          rcases h.2 with ⟨v, hv, hb⟩ | ⟨f, hf, hfN, hb⟩
          · have hv1 : v ∈ V1 c := mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.2⟩
            have := single_le_sum n1 hv1
            have hx : Y ∈ X1 c v := hb
            rw [Set.indicator_of_mem hx] at this
            linarith
          · have hf2 : f ∈ F2 c := mem_filter.2 ⟨mem_univ _, hf, (mem_filter.1 hfN).2.2⟩
            have := single_le_sum n2 hf2
            have hx : Y ∈ X2 c f := hb
            rw [Set.indicator_of_mem hx] at this
            linarith
        exact le_trans (by exact_mod_cast h1) h2
      refine (sum_le_sum per).trans ?_
      rw [sum_add_distrib, sum_add_distrib]
      simp only [hGf]
      linarith
    refine (integral_mono_of_nonneg (ae_of_all _ fun Y =>
      sum_nonneg fun y _ => Nat.cast_nonneg _) iG (ae_of_all _ pointwise)).trans ?_
    -- the three expectations
    have hC0 : 0 ≤ (1 - (m : ℝ) * p / 4) := by linarith
    have EI : ∫ Y, Gf Y ∂μ = (∑ y ∈ Src, ign y) + (∑ y ∈ Src, ∑ K ∈ goods y, μ.real (No y K))
        + ∑ c ∈ T, ((∑ v ∈ V1 c, μ.real (X1 c v)) + ∑ f ∈ F2 c, μ.real (X2 c f)) := by
      have e2 : ∫ Y, ∑ y ∈ Src, ∑ K ∈ goods y, (No y K).indicator (fun _ => (1:ℝ)) Y ∂μ
          = ∑ y ∈ Src, ∑ K ∈ goods y, μ.real (No y K) := by
        rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun K _ => intI _ (mNo y K)]
        refine sum_congr rfl fun y _ => ?_
        rw [integral_finsetSum _ fun K _ => intI _ (mNo y K)]
        exact sum_congr rfl fun K _ => valI _ (mNo y K)
      have e3 : ∫ Y, ∑ c ∈ T, ((∑ v ∈ V1 c, (X1 c v).indicator (fun _ => (1:ℝ)) Y)
            + ∑ f ∈ F2 c, (X2 c f).indicator (fun _ => (1:ℝ)) Y) ∂μ
          = ∑ c ∈ T, ((∑ v ∈ V1 c, μ.real (X1 c v)) + ∑ f ∈ F2 c, μ.real (X2 c f)) := by
        rw [integral_finsetSum _ fun c _ => ?hi]
        case hi => exact (i3a c).add (i3b c)
        refine sum_congr rfl fun c _ => ?_
        rw [integral_add (i3a c) (i3b c), integral_finsetSum _ fun v _ => intI _ (mX1 c v),
          integral_finsetSum _ fun f _ => intI _ (mX2 c f)]
        exact congrArg₂ _ (sum_congr rfl fun v _ => valI _ (mX1 c v))
          (sum_congr rfl fun f _ => valI _ (mX2 c f))
      simp only [hGf]
      have h12 : Integrable (fun Y => (∑ y ∈ Src, ign y)
          + ∑ y ∈ Src, ∑ K ∈ goods y, (No y K).indicator (fun _ => (1:ℝ)) Y) μ :=
        (integrable_const _).add i2
      rw [integral_add h12 i3, integral_add (integrable_const _) i2, e2, e3, integral_const,
        probReal_univ, one_smul]
    rw [EI]
    -- ignored cycles
    have Eign : ∀ y ∈ Src, ign y ≤ 2 * ig := by
      intro y hy
      have hyh := (mSrc y).1 hy
      have hM' := hM y hyh
      set short := univ.filter fun K : (gr (M y)).ConnectedComponent => K.supp.ncard ≤ ℓ with hsh
      set thin := univ.filter fun K : (gr (M y)).ConnectedComponent =>
        ℓ < K.supp.ncard ∧ 4 * #(Ec y K) < K.supp.ncard with hth
      have h1 : #(univ.filter fun K => ¬ good y K) ≤ #short + #thin := by
        refine (card_le_card fun K hK => ?_).trans (card_union_le _ _)
        have := (mem_filter.1 hK).2
        rw [mem_union, mem_filter, mem_filter]
        by_cases h : K.supp.ncard ≤ ℓ
        · exact Or.inl ⟨mem_univ _, h⟩
        · refine Or.inr ⟨mem_univ _, not_le.1 h, not_le.1 fun h' => this ⟨not_le.1 h, h'⟩⟩
      have h2 : (#short : ℝ) ≤ ig := by
        have : numShort (M y) ℓ = #short := by
          unfold numShort
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [← this]; exact hshort y hyh
      have h3 : #thin ≤ #((M y \ R y) \ E y) := by
        set bd := (M y \ R y) \ E y with hbd
        set inK : (gr (M y)).ConnectedComponent → Finset (Sym2 (Cube d)) → Finset (Sym2 (Cube d)) :=
          fun K X => X.filter fun e => ∀ u ∈ e, u ∈ K.supp with hinK
        have key1 : ∀ K ∈ thin, 1 ≤ #(inK K bd) := by
          intro K hK
          obtain ⟨-, hlen, hthin⟩ := mem_filter.1 hK
          -- the edges of the cycle
          set sK := univ.filter fun v => v ∈ K.supp with hsK
          have hsc : #sK = K.supp.ncard := by
            rw [Set.ncard_eq_toFinset_card']
            congr 1; ext v; simp [hsK]
          have ends : ∀ e ∈ M y, ∀ u ∈ e, u ∈ K.supp → ∀ w ∈ e, w ∈ K.supp := by
            intro e he u hu huK w hw
            by_cases h : u = w
            · exact h ▸ huK
            have hee : e = s(u, w) := (Sym2.mem_and_mem_iff h).1 ⟨hu, hw⟩
            exact K.mem_supp_of_adj_mem_supp huK (gE_adj.2 ⟨hee ▸ he, h⟩)
          have dc : ∀ X ⊆ M y, ∑ v ∈ sK, #{e ∈ X | v ∈ e} = 2 * #(inK K X) := by
            intro X hX
            have h1 : ∑ v ∈ sK, #{e ∈ inK K X | v ∈ e} = ∑ e ∈ inK K X, #{v ∈ sK | v ∈ e} :=
              sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
                (fun (v : Cube d) (e : Sym2 (Cube d)) => v ∈ e)
            have h2 : ∀ v ∈ sK, #{e ∈ X | v ∈ e} = #{e ∈ inK K X | v ∈ e} := by
              intro v hv
              refine congrArg card ?_
              ext e
              simp only [hinK, mem_filter]
              refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
              exact ends e (hX h.1) v h.2 (mem_filter.1 hv).2
            have h3 : ∀ e ∈ inK K X, #{v ∈ sK | v ∈ e} = 2 := by
              intro e he
              obtain ⟨heX, hall⟩ := mem_filter.1 he
              have hq' := hM'.1 e (hX heX)
              induction e using Sym2.ind with
              | _ a a' =>
                have haa : (Q d).Adj a a' := hq'
                have : ({v ∈ sK | v ∈ s(a, a')} : Finset (Cube d)) = {a, a'} := by
                  ext v
                  simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton, hsK, mem_univ,
                    true_and, and_iff_right_iff_imp]
                  rintro (rfl | rfl)
                  exacts [hall _ (Sym2.mem_mk_left _ _), hall _ (Sym2.mem_mk_right _ _)]
                rw [this, card_pair haa.ne]
            rw [sum_congr rfl h2, h1, sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]
          have hMK : #(inK K (M y)) = #sK := by
            have h1 := dc _ subset_rfl
            rw [sum_congr rfl fun v _ => hM'.2 v, sum_const, smul_eq_mul] at h1
            omega
          have hRK : 2 * #(inK K (R y)) ≤ #sK := by
            rw [← dc _ (hR y hyh).1]
            refine (sum_le_card_nsmul _ _ 1 fun v _ => (hR y hyh).2 v).trans ?_
            simp
          have hsplit : #(inK K (M y)) ≤ #(inK K (R y)) + #(inK K (E y)) + #(inK K bd) := by
            refine (card_le_card fun e he => ?_).trans
              ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
            obtain ⟨heM, hall⟩ := mem_filter.1 he
            simp only [hinK, mem_union, mem_filter]
            by_cases h1 : e ∈ R y
            · exact Or.inl (Or.inl ⟨h1, hall⟩)
            by_cases h2 : e ∈ E y
            · exact Or.inl (Or.inr ⟨h2, hall⟩)
            exact Or.inr ⟨by simp [hbd, heM, h1, h2], hall⟩
          have hEc' : #(inK K (E y)) = #(Ec y K) := rfl
          omega
        have h4 : ∑ K ∈ thin, #(inK K bd) ≤ #bd := by
          rw [← card_biUnion]
          · refine card_le_card fun e he => ?_
            obtain ⟨K, -, h⟩ := mem_biUnion.1 he
            exact (mem_filter.1 h).1
          · intro K _ K' _ hne
            refine disjoint_left.2 fun e he he' => hne ?_
            have a1 := (mem_filter.1 he).2 _ e.out_fst_mem
            have a2 := (mem_filter.1 he').2 _ e.out_fst_mem
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at a1 a2
            exact a1.symm.trans a2
        have h5 := card_nsmul_le_sum thin _ 1 key1
        rw [smul_eq_mul, mul_one] at h5
        exact h5.trans h4
      have h4 : (#thin : ℝ) ≤ ig := le_trans (by exact_mod_cast h3) (hbad y hyh)
      have h5 : (#(univ.filter fun K => ¬ good y K) : ℝ) ≤ #short + #thin := by exact_mod_cast h1
      simp only [hign]; linarith
    -- no candidate
    have compT : ∀ c, comp c ⊆ T := fun c => filter_subset _ _
    have compcard : ∀ c ∈ T, (#(comp c) : ℝ) ≤ 2 * b := by
      intro c hc
      have h1 := (mT c).1 hc
      have hq' := ChQ c.1 h1.1 _ h1.2.1
      have hsub : #(comp c) ≤ #((univ.filter fun y : Cube b => (Q b).Adj y c.2.2) ×ˢ
          (univ.filter fun u => u ∈ c.2.1)) := by
        have hex : ∀ c' ∈ comp c, ∃ u, u ∈ c.2.1 ∧ u ∈ c'.2.1 := fun c' hc' =>
          (mem_filter.1 hc').2.2.2
        choose f hf1 hf2 using hex
        refine card_le_card_of_injOn (fun c' => if h : c' ∈ comp c then (c'.1, f c' h) else
          (c.1, fun _ => false)) (fun c' hc' => ?_) (fun c' hc' c'' hc'' he => ?_)
        · change dite (c' ∈ comp c) _ _ ∈ _
          rw [dif_pos (mem_coe.1 hc')]
          have h2 := (mT c').1 (compT c hc')
          have h3 := (mem_filter.1 hc').2.2.1
          exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h3 ▸ h2.2.2.1⟩,
            mem_filter.2 ⟨mem_univ _, hf1 c' _⟩⟩
        · change dite (c' ∈ comp c) _ _ = dite (c'' ∈ comp c) _ _ at he
          rw [dif_pos (mem_coe.1 hc'), dif_pos (mem_coe.1 hc''), Prod.mk.injEq] at he
          have h2 := (mT c').1 (compT c hc')
          have h3 := (mT c'').1 (compT c hc'')
          have he2 : c'.2.1 = c''.2.1 := Chdisj c'.1 h2.1 _ h2.2.1 _ (he.1 ▸ h3.2.1) (f c' hc')
            (hf2 c' _) (he.2 ▸ hf2 c'' _)
          have hz : c'.2.2 = c''.2.2 :=
            (mem_filter.1 hc').2.2.1.trans (mem_filter.1 hc'').2.2.1.symm
          exact Prod.ext he.1 (Prod.ext he2 hz)
      have h2 : #(univ.filter fun u => u ∈ c.2.1) ≤ 2 := by
        obtain ⟨y, e, z⟩ := c
        induction e using Sym2.ind with
        | _ a a' =>
          have : (univ.filter fun u => u ∈ s(a, a')) = {a, a'} := by ext; simp
          dsimp only
          rw [this]; exact card_le_two
      rw [card_product, card_adj'] at hsub
      have := hsub.trans (Nat.mul_le_mul_left _ h2)
      rw [mul_comm] at this
      exact_mod_cast this
    have EAev : ∀ c ∈ T, p / 2 ≤ μ.real (Aev c) := by
      intro c hc
      have h1 := Pmix {c} (comp c) (singleton_subset_iff.2 hc) (compT c)
        (disjoint_singleton_left.2 fun h => (mem_filter.1 h).2.1 rfl)
      rw [set_biInter_singleton, card_singleton, pow_one] at h1
      rw [hAev]
      change p / 2 ≤ μ.real (succ t c ∩ ⋂ c' ∈ comp c, (succ t c')ᶜ)
      rw [hμ, h1]
      have h2 : 1 - (#(comp c) : ℝ) * p ≤ (1 - p) ^ #(comp c) := by
        have := one_add_mul_le_pow (a := -p) (by linarith) #(comp c)
        simpa only [mul_neg, ← sub_eq_add_neg] using this
      have h3 : (#(comp c) : ℝ) * p ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right (compcard c hc) hp0).trans hbp
      have h4 : 1 / 2 ≤ (1 - p) ^ #(comp c) := by linarith
      have := mul_le_mul_of_nonneg_left h4 hp0
      linarith
    have ENo : ∀ y ∈ Src, ∀ K ∈ goods y, μ.real (No y K) ≤ (1 - (m : ℝ) * p / 4) ^ h := by
      intro y hy K hK
      have hyh := (mSrc y).1 hy
      have hg := (mem_filter.1 hK).2
      have hCm : #(Ch y K) = m := (hCh y K hyh).2.1 hg
      have trial : ∀ e ∈ Ch y K, ∀ z ∈ Dn y, (y, e, z) ∈ T := by
        intro e he z hz
        have hzz := (mem_filter.1 hz).2
        exact (mT _).2 ⟨hyh, (mChs _ _).2 ⟨K, he⟩, hzz.1, by rw [← hyh]; exact hzz.2⟩
      set Sz : Cube b → Finset (Sym2 (Cube (d + b))) := fun z =>
        (T.filter fun c => c.2.2 = z).biUnion verts with hSz
      have hi := pi_real_biInter (μ := fun _ : Sym2 (Cube (d + b)) => expMeasure 1) (Dn y) Sz
        (fun z => (⋃ e ∈ Ch y K, Aev (y, e, z))ᶜ) (by
          intro z _ z' _ hne
          refine disjoint_left.2 fun f hf hf' => ?_
          obtain ⟨c, hc, hfc⟩ := mem_biUnion.1 hf
          obtain ⟨c', hc', hfc'⟩ := mem_biUnion.1 hf'
          obtain ⟨hcT, hcz⟩ := mem_filter.1 hc
          obtain ⟨hcT', hcz'⟩ := mem_filter.1 hc'
          have : c ≠ c' := fun h => hne (hcz.symm.trans ((congrArg (·.2.2) h).trans hcz'))
          exact disjoint_left.1 (vdisj c hcT c' hcT' this) hfc hfc')
        (fun z _ => ((Ch y K).measurableSet_biUnion fun _ _ => mAev _).compl)
        (fun z hz x x' hxx => by
          refine not_congr ?_
          simp only [Set.mem_iUnion]
          refine exists₂_congr fun e he => ?_
          have hc := trial e he z hz
          have one : ∀ c ∈ T, c.2.2 = z → (x ∈ succ t c ↔ x' ∈ succ t c) := fun c hc hcz =>
            succ_dep _ _ fun f hf => hxx f (mem_biUnion.2 ⟨c, mem_filter.2 ⟨hc, hcz⟩, hf⟩)
          refine and_congr (one _ hc rfl) ?_
          simp only [Set.mem_iInter, Set.mem_compl_iff]
          refine forall₂_congr fun c' hc' => not_congr (one c' (compT _ hc') ?_)
          exact (mem_filter.1 hc').2.2.1)
      have each : ∀ z ∈ Dn y, μ.real (⋃ e ∈ Ch y K, Aev (y, e, z))ᶜ ≤ 1 - (m : ℝ) * p / 4 := by
        intro z hz
        have hU : MeasurableSet (⋃ e ∈ Ch y K, Aev (y, e, z)) :=
          (Ch y K).measurableSet_biUnion fun _ _ => mAev _
        have low := union_bound_lower μ (Ch y K) (fun e => Aev (y, e, z)) (fun _ => mAev _)
          (x := p / 2) (y := p ^ 2) (by positivity) (fun e he => EAev _ (trial e he z hz))
          (fun e he e' he' hne => by
            have hne' : ((y, e, z) : Contact d b) ≠ (y, e', z) := fun h =>
              hne (congrArg (·.2.1) h)
            have h1 := Pall {(y, e, z), (y, e', z)} (by
              intro c hc
              rcases mem_insert.1 hc with rfl | hc
              · exact trial e he z hz
              · rw [mem_singleton.1 hc]; exact trial e' he' z hz)
            rw [card_pair hne'] at h1
            rw [← h1]
            refine measureReal_mono ?_
            intro Y hY
            simp only [set_biInter_insert, set_biInter_singleton]
            exact ⟨hY.1.1, hY.2.1⟩)
        rw [hCm] at low
        rw [probReal_compl_eq_one_sub hU]
        have h1 : (m : ℝ) ^ 2 * p ^ 2 ≤ (m : ℝ) * p / 4 := by
          have h0 : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp0
          have := mul_le_mul_of_nonneg_left hmp h0
          nlinarith
        linarith
      have h1 : μ.real (No y K) = ∏ z ∈ Dn y, μ.real (⋃ e ∈ Ch y K, Aev (y, e, z))ᶜ := hi
      rw [h1]
      refine (Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) each).trans ?_
      rw [prod_const]
      refine pow_le_pow_of_le_one hC0 (by
        have : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp0
        linarith) ?_
      exact hyh.symm.le.trans (level_le_card_down y)
    -- the two local tests
    have N1card : ∀ z v, (#(N1 z v) : ℝ) ≤ b * d := by
      intro z v
      have hsub : #(N1 z v) ≤ #((univ.filter fun y : Cube b => (Q b).Adj y z) ×ˢ
          (Q d).neighborFinset v) := by
        have hex : ∀ c ∈ N1 z v, ∃ u, u ∈ c.2.1 ∧ u ∈ (Q d).neighborFinset v := fun c hc => by
          obtain ⟨u, h1, h2⟩ := (mem_filter.1 hc).2.2
          exact ⟨u, h1, h2⟩
        choose f hf1 hf2 using hex
        refine card_le_card_of_injOn (fun c => if h : c ∈ N1 z v then (c.1, f c h) else
          (z, fun _ => false)) (fun c hc => ?_) (fun c hc c' hc' he => ?_)
        · change dite (c ∈ N1 z v) _ _ ∈ _
          rw [dif_pos (mem_coe.1 hc)]
          have h2 := (mT c).1 (N1T _ _ hc)
          have h3 := (mem_filter.1 hc).2.1
          exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h3 ▸ h2.2.2.1⟩, hf2 c _⟩
        · change dite (c ∈ N1 z v) _ _ = dite (c' ∈ N1 z v) _ _ at he
          rw [dif_pos (mem_coe.1 hc), dif_pos (mem_coe.1 hc'), Prod.mk.injEq] at he
          have h2 := (mT c).1 (N1T _ _ hc)
          have h3 := (mT c').1 (N1T _ _ hc')
          have he2 : c.2.1 = c'.2.1 := Chdisj c.1 h2.1 _ h2.2.1 _ (he.1 ▸ h3.2.1) (f c hc)
            (hf1 c _) (he.2 ▸ hf1 c' _)
          have hz : c.2.2 = c'.2.2 := (mem_filter.1 hc).2.1.trans (mem_filter.1 hc').2.1.symm
          exact Prod.ext he.1 (Prod.ext he2 hz)
      rw [card_product, card_adj', SimpleGraph.card_neighborFinset_eq_degree,
        regular_cube d v] at hsub
      exact_mod_cast hsub
    have N2card : ∀ z, ∀ f ∈ (Q d).edgeSet, (#(N2 z f) : ℝ) ≤ b * q := by
      intro z f hf
      set up := univ.filter fun y : Cube b => (Q b).Adj y z ∧ level y = h with hup
      have hsub : #(N2 z f) ≤ #(up.sigma fun y => parNb f ∩ Chs y) := by
        refine card_le_card_of_injOn (fun c => ⟨c.1, c.2.1⟩) (fun c hc => ?_)
          (fun c hc c' hc' he => ?_)
        · have h2 := (mT c).1 (N2T _ _ hc)
          have h3 := (mem_filter.1 hc).2
          exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, h3.1 ▸ h2.2.2.1, h2.1⟩,
            mem_inter.2 ⟨h3.2, h2.2.1⟩⟩
        · simp only [Sigma.mk.injEq, heq_eq_eq] at he
          have hz : c.2.2 = c'.2.2 := (mem_filter.1 hc).2.1.trans (mem_filter.1 hc').2.1.symm
          exact Prod.ext he.1 (Prod.ext he.2 hz)
      rw [card_sigma] at hsub
      have h1 : ∀ y ∈ up, (#(parNb f ∩ Chs y) : ℝ) ≤ q := by
        intro y hy
        have hyh := (mem_filter.1 hy).2.2
        refine le_trans ?_ (hEpar y hyh f hf)
        exact_mod_cast card_le_card (inter_subset_inter_left fun e he => ChE y e he)
      have h2 : (#(N2 z f) : ℝ) ≤ ∑ y ∈ up, (#(parNb f ∩ Chs y) : ℝ) := by exact_mod_cast hsub
      refine h2.trans ((sum_le_sum h1).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      rcases up.eq_empty_or_nonempty with h0 | ⟨y, hy⟩
      · -- no upper layer
        rw [h0, card_empty, Nat.cast_zero, zero_mul]
        rcases Nat.eq_zero_or_pos b with hb | hb
        · rw [hb]; simp
        have hq0 : 0 ≤ q := by
          have : h ≤ b := hhb
          obtain ⟨y, hy⟩ : ∃ y : Cube b, level y = h := by
            refine ⟨fun i => decide (i.val < h), ?_⟩
            unfold level
            have : ({i : Fin b | decide (i.val < h) = true} : Finset (Fin b)).card = h := by
              have e : ({i : Fin b | decide (i.val < h) = true} : Finset (Fin b))
                  = (univ : Finset (Fin h)).image (Fin.castLE this) := by
                ext i
                simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_image]
                exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
              rw [e, card_image_of_injective _ (Fin.castLE_injective _), card_univ,
                Fintype.card_fin]
            exact this
          exact le_trans (Nat.cast_nonneg _) (hEpar y hy f hf)
        positivity
      have hq0 : 0 ≤ q := le_trans (Nat.cast_nonneg _) (h1 y hy)
      refine mul_le_mul_of_nonneg_right ?_ hq0
      have : #up ≤ b :=
        (card_le_card (t := univ.filter fun y : Cube b => (Q b).Adj y z) fun y hy =>
          mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2.1⟩).trans_eq (card_adj' z)
      exact_mod_cast this
    have indAll : ∀ (A : Finset (Contact d b)) (Y : Sym2 (Cube (d + b)) → ℝ),
        (⋂ c ∈ A, succ t c).indicator (fun _ => (1:ℝ)) Y
          = if ∀ c ∈ A, Y ∈ succ t c then 1 else 0 := by
      intro A Y
      rw [Set.indicator_apply]
      exact if_congr (by simp only [Set.mem_iInter]) rfl rfl
    have tail : ∀ (N : Finset (Contact d b)) (Ps : Finset (Finset (Contact d b)))
        (A : Set (Sym2 (Cube (d + b)) → ℝ)) (w : ℝ), MeasurableSet A → 0 ≤ w →
        (∀ X ∈ Ps, X ⊆ T) →
        (∀ Y ∈ A, 1 ≤ w * ∑ X ∈ Ps, (⋂ c ∈ X, succ t c).indicator (fun _ => (1:ℝ)) Y) →
        μ.real A ≤ w * ∑ X ∈ Ps, p ^ #X := by
      intro N Ps A w hA hw hPs h
      have hint : Integrable (fun Y => w * ∑ X ∈ Ps,
          (⋂ c ∈ X, succ t c).indicator (fun _ => (1:ℝ)) Y) μ :=
        (integrable_finsetSum _ fun X _ => intI _ (mAll X)).const_mul w
      have h1 : μ.real A ≤ ∫ Y, w * ∑ X ∈ Ps,
          (⋂ c ∈ X, succ t c).indicator (fun _ => (1:ℝ)) Y ∂μ := by
        rw [← valI A hA]
        refine integral_mono (intI A hA) hint fun Y => ?_
        by_cases hY : Y ∈ A
        · rw [Set.indicator_of_mem hY]; exact h Y hY
        · rw [Set.indicator_of_notMem hY]
          exact mul_nonneg hw (sum_nonneg fun _ _ =>
            Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      refine h1.trans (le_of_eq ?_)
      rw [integral_const_mul, integral_finsetSum _ fun X _ => intI _ (mAll X)]
      exact congrArg _ (sum_congr rfl fun X hX => (valI _ (mAll X)).trans (Pall X (hPs X hX)))
    have EX1 : ∀ c v, μ.real (X1 c v) ≤ Real.exp ((b : ℝ) * d * p - Real.log 2 * k1) := by
      intro c v
      set N := N1 c.2.2 v with hN
      have h1 := tail N N.powerset (X1 c v) (Real.exp (-(Real.log 2 * k1))) (mX1 c v)
        (Real.exp_pos _).le (fun X hX => (mem_powerset.1 hX).trans (N1T _ _)) (by
          intro Y hY
          have hsum : ∑ X ∈ N.powerset, (⋂ c ∈ X, succ t c).indicator (fun _ => (1:ℝ)) Y
              = (2:ℝ) ^ #(N ∩ W Y) := by
            simp only [indAll]
            rw [sum_boole]
            refine (congrArg (fun X : Finset (Finset (Contact d b)) => (#X : ℝ))
              (?_ : _ = (N ∩ W Y).powerset)).trans (by rw [card_powerset]; push_cast; rfl)
            · ext X
              rw [Wcard N (N1T _ _)]
              simp only [mem_filter, mem_powerset, subset_iff]
              exact ⟨fun h x hx => ⟨h.1 hx, h.2 x hx⟩,
                fun h => ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩⟩
          have h2 : Real.exp (Real.log 2 * k1) ≤ (2:ℝ) ^ #(N ∩ W Y) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
            exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hY)
              (Real.log_nonneg one_le_two))
          rw [hsum, Real.exp_neg, inv_mul_eq_div, one_le_div (Real.exp_pos _)]
          exact h2)
      have h2 : ∑ X ∈ N.powerset, p ^ #X = (p + 1) ^ #N := by
        have := sum_pow_mul_eq_add_pow p (1:ℝ) N
        simpa using this
      rw [h2] at h1
      refine h1.trans ?_
      have h3 : (p + 1) ^ #N ≤ Real.exp ((b : ℝ) * d * p) := by
        refine (pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp p) _).trans ?_
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (N1card _ _) hp0)
      refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]; ring_nf
    have EX2 : ∀ c, ∀ f ∈ (Q d).edgeSet, μ.real (X2 c f) ≤ B1 ^ (J + 1) := by
      intro c f hf
      set N := N2 c.2.2 f with hN
      have h1 := tail N (N.powersetCard (J+1)) (X2 c f) 1 (mX2 c f) zero_le_one
        (fun X hX => (mem_powersetCard.1 hX).1.trans (N2T _ _)) (by
          intro Y hY
          have hY' : J + 1 ≤ #(N ∩ W Y) := hY
          obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq hY'
          have hXN : X ∈ N.powersetCard (J+1) :=
            mem_powersetCard.2 ⟨hX.trans inter_subset_left, hXc⟩
          have hall : ∀ c ∈ X, Y ∈ succ t c := fun c hc =>
            ((mW _ _).1 (mem_inter.1 (hX hc)).2).2
          rw [one_mul]
          refine le_trans ?_ (single_le_sum (fun X _ =>
            Set.indicator_nonneg (fun _ _ => zero_le_one) Y) hXN)
          rw [indAll, if_pos hall])
      have h2 : ∑ X ∈ N.powersetCard (J+1), p ^ #X = (#N).choose (J+1) * p ^ (J+1) := by
        rw [sum_congr rfl fun X hX => by rw [(mem_powersetCard.1 hX).2], sum_const,
          card_powersetCard, nsmul_eq_mul]
      rw [h2, one_mul] at h1
      refine h1.trans ?_
      have h3 : ((#N).choose (J+1) : ℝ) ≤ (#N : ℝ) ^ (J+1) := by
        exact_mod_cast Nat.choose_le_pow _ _
      refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg hp0 _)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp0)
        ((mul_le_mul_of_nonneg_right (N2card _ f hf) hp0).trans hq) _
    -- assembling
    have hVd : ∀ y ∈ Src, (#(Chs y) : ℝ) ≤ 2 ^ d := by
      intro y hy
      have h1 : #(Chs y) ≤ #(M y) := card_le_card (ChM y ((mSrc y).1 hy))
      rw [card_twoFactor (hM y ((mSrc y).1 hy)), Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at h1
      exact_mod_cast h1
    have Ttot : (#T : ℝ) ≤ #Src * (2 ^ d * h) := by
      have hsub : #T ≤ #(Src.sigma fun y => Chs y ×ˢ
          (univ.filter fun z : Cube b => (Q b).Adj y z ∧ level z + 1 = level y)) := by
        refine card_le_card_of_injOn (fun c => ⟨c.1, (c.2.1, c.2.2)⟩) (fun c hc => ?_)
          (fun c _ c' _ he => ?_)
        · have h2 := (mT c).1 hc
          exact mem_sigma.2 ⟨(mSrc _).2 h2.1, mem_product.2 ⟨h2.2.1,
            mem_filter.2 ⟨mem_univ _, h2.2.2.1, by rw [h2.1]; exact h2.2.2.2⟩⟩⟩
        · simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at he
          exact Prod.ext he.1 (Prod.ext he.2.1 he.2.2)
      rw [card_sigma] at hsub
      have down : ∀ y ∈ Src,
          #(univ.filter fun z : Cube b => (Q b).Adj y z ∧ level z + 1 = level y) ≤ h := by
        intro y hy
        have hyh := (mSrc y).1 hy
        have h1 : (univ.filter fun z : Cube b => (Q b).Adj y z ∧ level z + 1 = level y)
            ⊆ (univ.filter fun i => y i = true).image fun i => Function.update y i false := by
          intro z hz
          obtain ⟨hadj, hl⟩ := (mem_filter.1 hz).2
          obtain ⟨i, rfl⟩ := (adj_iff_update _ _).1 hadj
          have hi : y i = true := by
            by_contra hc
            have hf : y i = false := by simpa using hc
            have h3 := level_update (Function.update y i (!y i)) i (by simp [hf])
            rw [Function.update_idem, ← hf, Function.update_eq_self] at h3
            omega
          exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, by rw [hi]; rfl⟩
        refine (card_le_card h1).trans (card_image_le.trans (le_of_eq ?_))
        exact hyh
      have h1 : (#T : ℝ) ≤ ∑ y ∈ Src, ((2:ℝ) ^ d * h) := by
        refine le_trans (Nat.cast_le.2 hsub) ?_
        rw [Nat.cast_sum]
        refine sum_le_sum fun y hy => ?_
        rw [card_product, Nat.cast_mul]
        exact mul_le_mul (hVd y hy) (Nat.cast_le.2 (down y hy)) (Nat.cast_nonneg _)
          (by positivity)
      rwa [sum_const, nsmul_eq_mul] at h1
    have goodsum : ∀ y ∈ Src, (#(goods y) : ℝ) ≤ 2 ^ d := by
      intro y _
      have h1 : #(goods y) ≤ Fintype.card (Cube d) := by
        refine (card_le_univ _).trans ?_
        exact Fintype.card_le_of_surjective (gr (M y)).connectedComponentMk Quot.mk_surjective
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
      exact_mod_cast h1
    set q1 := Real.exp ((b : ℝ) * d * p - Real.log 2 * k1) with hq1
    have part1 : ∑ y ∈ Src, ign y ≤ #Src * (2 * ig) := by
      have := sum_le_sum Eign
      rwa [sum_const, nsmul_eq_mul] at this
    have part2 : ∑ y ∈ Src, ∑ K ∈ goods y, μ.real (No y K)
        ≤ #Src * (2 ^ d * (1 - (m : ℝ) * p / 4) ^ h) := by
      have : ∀ y ∈ Src, ∑ K ∈ goods y, μ.real (No y K) ≤ 2 ^ d * (1 - (m : ℝ) * p / 4) ^ h := by
        intro y hy
        refine (sum_le_sum (ENo y hy)).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (goodsum y hy) (pow_nonneg hC0 _)
      have := sum_le_sum this
      rwa [sum_const, nsmul_eq_mul] at this
    have part3 : ∑ c ∈ T, ((∑ v ∈ V1 c, μ.real (X1 c v)) + ∑ f ∈ F2 c, μ.real (X2 c f))
        ≤ #Src * (2 ^ d * h * (2 * d * q1 + d * B1 ^ (J + 1))) := by
      have each : ∀ c ∈ T, (∑ v ∈ V1 c, μ.real (X1 c v)) + ∑ f ∈ F2 c, μ.real (X2 c f)
          ≤ 2 * d * q1 + d * B1 ^ (J + 1) := by
        intro c hc
        have hB10 : 0 ≤ B1 := by
          refine le_trans ?_ hq
          have h1 := (mT c).1 hc
          have hq0 : 0 ≤ q := le_trans (Nat.cast_nonneg _)
            (hEpar c.1 h1.1 _ (ChQ _ h1.1 _ h1.2.1))
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq0) hp0
        have a1 : ∑ v ∈ V1 c, μ.real (X1 c v) ≤ 2 * d * q1 := by
          refine (sum_le_sum fun v _ => EX1 c v).trans ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact_mod_cast card_filter_meetsNb c.2.1
        have a2 : ∑ f ∈ F2 c, μ.real (X2 c f) ≤ d * B1 ^ (J + 1) := by
          refine (sum_le_sum fun f hf => EX2 c f (mem_filter.1 hf).2.1).trans ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB10 _)
          have : #(F2 c) ≤ d := by
            refine le_trans (card_le_card fun f hf => ?_) (card_filter_parNb c.2.1)
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hf).2.2⟩
          exact_mod_cast this
        exact add_le_add a1 a2
      refine (sum_le_sum each).trans ?_
      rw [sum_const, nsmul_eq_mul]
      rcases T.eq_empty_or_nonempty with h0 | ⟨c, hc⟩
      swap
      · have h0 : 0 ≤ 2 * d * q1 + d * B1 ^ (J + 1) := by
          refine le_trans ?_ (each c hc)
          exact add_nonneg (sum_nonneg fun _ _ => measureReal_nonneg)
            (sum_nonneg fun _ _ => measureReal_nonneg)
        have := mul_le_mul_of_nonneg_right Ttot h0
        refine this.trans_eq ?_
        ring
      rw [h0, card_empty, Nat.cast_zero, zero_mul]
      rcases Src.eq_empty_or_nonempty with h1 | ⟨y, hy⟩
      · rw [h1]; simp
      have hyh := (mSrc y).1 hy
      have hq0 : 0 ≤ q := by
        have hM' := hM y hyh
        have hd0 : d = 0 ∨ (Q d).edgeSet.Nonempty := by
          rcases Nat.eq_zero_or_pos d with h | h
          · exact Or.inl h
          refine Or.inr ⟨s(fun _ => false, Function.update (fun _ => false) ⟨0, h⟩ true), ?_⟩
          exact (adj_iff_update _ _).2 ⟨⟨0, h⟩, rfl⟩
        rcases hd0 with h | ⟨f, hf⟩
        · exfalso
          have := hM'.2 (fun _ => false)
          have h2 : M y = ∅ := by
            refine eq_empty_of_forall_notMem fun e he => ?_
            have h3 := hM'.1 e he
            subst h
            induction e using Sym2.ind with
            | _ a a' => exact (show (Q 0).Adj a a' from h3).ne (Subsingleton.elim _ _)
          rw [h2] at this
          simp at this
        exact le_trans (Nat.cast_nonneg _) (hEpar y hyh f hf)
      have hB10 : 0 ≤ B1 := le_trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq0) hp0) hq
      have hq10 : 0 ≤ q1 := (Real.exp_pos _).le
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
        (mul_nonneg (pow_nonneg zero_le_two _) (Nat.cast_nonneg _))
        (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hq10)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB10 _))))
    refine (add_le_add (add_le_add part1 part2) part3).trans_eq ?_
    have alg : ∀ N V G z H D w : ℝ, V ≠ 0 →
        N * G + N * (V * z) + N * (V * H * (D + w))
          = N * (V * (G / V + z + H * D + H * w)) := by
      intro N V G z H D w hV
      field_simp
      ring
    have h2 : (2:ℝ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
    refine (alg _ _ _ _ _ _ _ h2).trans ?_
    congr 2
    ring

/-- **Lemma 7.1**, one level. -/
theorem contacts : Contacts := by
  intro s P hs hP
  have hρ0 := hP.ρ0
  have hρ1 := hP.ρ1
  have hτ := hP.τ1
  have hθ0 : 0 ≤ P.θ := by unfold Params.θ; positivity
  have hθ1 : P.θ ≤ P.ρ := by
    unfold Params.θ
    nlinarith
  have hJ : 4 * (P.τ + 6) < P.J := hP.J4
  have key : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 52 ≤ x ^ (1 - P.ρ) ∧ 8 * x ^ (-1 + 3 * P.ρ) ≤ 1 ∧
      1 * x ^ (P.τ + 3) * Real.exp (-(1/4992) * x ^ (2 * P.ρ)) ≤ 1 ∧
      16 ≤ x ^ (2 * P.ρ) ∧ 8 * x ^ (P.τ + 5) * Real.exp (-(1/8) * x ^ (5 * P.ρ)) ≤ 1 ∧
      2 * x ^ (-(1/2) + 3 * P.ρ + 2 * P.θ) ≤ 1 ∧ 2 * x ^ (P.τ + 5 - ((P.J:ℝ) + 1) / 2) ≤ 1 ∧
      6 ≤ x ∧ x ^ (-1 + 2 * P.ρ) ≤ 1 := by
    have h1 : ∀ᶠ x : ℝ in atTop, x ^ (-1 + 2 * P.ρ) ≤ 1 := by
      have := ev_neg (e := -1 + 2 * P.ρ) (C := 1) (by linarith)
      simpa using this
    filter_upwards [eventually_ge_atTop (1:ℝ), ev_pos (e := 1 - P.ρ) (C := 52) (by linarith),
      ev_neg (e := -1 + 3 * P.ρ) (C := 8) (by linarith),
      ev_exp (k := P.τ + 3) (c := 1/4992) (e := 2 * P.ρ) (C := 1) (by norm_num) (by linarith),
      ev_pos (e := 2 * P.ρ) (C := 16) (by linarith),
      ev_exp (k := P.τ + 5) (c := 1/8) (e := 5 * P.ρ) (C := 8) (by norm_num) (by linarith),
      ev_neg (e := -(1/2) + 3 * P.ρ + 2 * P.θ) (C := 2) (by linarith),
      ev_neg (e := P.τ + 5 - ((P.J:ℝ) + 1) / 2) (C := 2) (by linarith),
      eventually_ge_atTop (6:ℝ), h1] with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually key] with d hd
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hd
  intro b hb1 hb2 h hh1 hh2 M R E hyp
  set x : ℝ := (d : ℝ) with hx
  have x0 : 0 < x := by linarith
  set L := x ^ (1 - P.ρ) with hL
  set t := P.h1 d with htd
  have ht : t = x ^ (-1 + 2 * P.ρ) := rfl
  have t0 : 0 ≤ t := by rw [ht]; positivity
  set p := (1 - Real.exp (-t)) ^ 2 with hp
  have p0 : 0 ≤ p := by positivity
  have ep : 0 ≤ 1 - Real.exp (-t) := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have pup : p ≤ x ^ (-2 + 4 * P.ρ) := by
    have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have h2 : p ≤ t ^ 2 := pow_le_pow_left₀ ep h1 2
    refine h2.trans_eq ?_
    rw [ht, ← Real.rpow_mul_natCast x0.le]; ring_nf
  have plo : x ^ (-2 + 4 * P.ρ) / 4 ≤ p := by
    have t1 : t ≤ 1 := by rw [ht]; exact a10
    have h1 : t / 2 ≤ 1 - Real.exp (-t) := by
      have h2 := Real.add_one_le_exp t
      have h3 : Real.exp (-t) ≤ 1 / (t + 1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by linarith) h2
      have h4 : 1 / (t + 1) ≤ 1 - t / 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have h2 : (t / 2) ^ 2 ≤ p := pow_le_pow_left₀ (by positivity) h1 2
    refine le_trans (le_of_eq ?_) h2
    rw [div_pow, ht, ← Real.rpow_mul_natCast x0.le]; ring_nf
  set ℓ := P.ℓ d with hℓd
  have hℓ1 : (ℓ : ℝ) ≤ L := Nat.floor_le (by positivity)
  have hℓ2 : L < ℓ + 1 := Nat.lt_floor_add_one _
  have hℓ4 : 4 ≤ ℓ := by
    have : (4 : ℝ) < ℓ := by linarith
    exact_mod_cast this.le
  set m := ℓ / 13 with hm
  have mup : (m : ℝ) ≤ L := le_trans (by exact_mod_cast Nat.div_le_self ℓ 13) hℓ1
  have mlo : L / 52 ≤ m := by
    have h1 : ℓ ≤ 13 * m + 12 := by omega
    have h2 : (ℓ : ℝ) ≤ 13 * m + 12 := by exact_mod_cast h1
    linarith
  have hbL : (b : ℝ) ≤ 2 * L := hb2
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have Lp : L * x ^ (-2 + 4 * P.ρ) = x ^ (-1 + 3 * P.ρ) := by
    rw [hL, ← Real.rpow_add x0]; ring_nf
  have hbp : 2 * b * p ≤ 1 / 2 := by
    have h1 : (b:ℝ) * p ≤ 2 * L * x ^ (-2 + 4 * P.ρ) := mul_le_mul hbL pup p0 (by positivity)
    rw [mul_assoc 2 L, Lp] at h1
    nlinarith
  have hmp : (m : ℝ) * p ≤ 1 / 4 := by
    have h1 : (m:ℝ) * p ≤ L * x ^ (-2 + 4 * P.ρ) := mul_le_mul mup pup p0 (by positivity)
    rw [Lp] at h1
    have : 0 ≤ x ^ (-1 + 3 * P.ρ) := by positivity
    linarith
  have hhb : h ≤ b := hh2
  set q := x ^ (2 * P.θ) with hq
  set B1 := x ^ (-(1/2 : ℝ)) with hB1
  have hqB : (b : ℝ) * q * p ≤ B1 := by
    have h1 : (b:ℝ) * q * p ≤ 2 * L * q * x ^ (-2 + 4 * P.ρ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hbL (by positivity)) pup p0 (by positivity)
    have h2 : 2 * L * q * x ^ (-2 + 4 * P.ρ)
        = (2 * x ^ (-(1/2) + 3 * P.ρ + 2 * P.θ)) * x ^ (-(1/2 : ℝ)) := by
      have : L * q * x ^ (-2 + 4 * P.ρ)
          = x ^ (-(1/2) + 3 * P.ρ + 2 * P.θ) * x ^ (-(1/2 : ℝ)) := by
        rw [hL, hq, ← Real.rpow_add x0, ← Real.rpow_add x0, ← Real.rpow_add x0]; ring_nf
      linear_combination 2 * this
    refine (h1.trans_eq h2).trans ?_
    have := mul_le_mul_of_nonneg_right a7 (show 0 ≤ x ^ (-(1/2 : ℝ)) by positivity)
    rwa [one_mul] at this
  set ig := (2:ℝ) ^ d * x ^ (-P.τ - 3) with hig
  set k1 := x ^ P.ν / 2 with hk1
  have main := contacts_fixed (d := d) (b := b) ℓ h P.J t k1 q P.ν R E M p B1 t0 hp hℓ4 hhb
    hbp hmp (by rw [hk1]; linarith) hqB
    (fun y hy => (hyp y hy).2.1) (fun y hy => ⟨(hyp y hy).2.2.1, (hyp y hy).1.matching⟩)
    (fun y hy => (hyp y hy).2.2.2.1) (fun y hy => (hyp y hy).2.2.2.2.1) ig
    (fun y hy => (hyp y hy).2.2.2.2.2.1) (fun y hy => (hyp y hy).2.2.2.2.2.2)
  obtain ⟨sel, s1, s2, s3, s4⟩ := main
  refine ⟨sel, s1, s2, fun Y => ?_, s4.trans ?_⟩
  · obtain ⟨t1, t2, t3, t4⟩ := s3 Y
    exact ⟨t1, t2, t3, fun z => ⟨(t4 z).1, (t4 z).2.1, (t4 z).2.2.1, (t4 z).2.2.2⟩⟩
  -- the numerical bound
  set w := x ^ (-P.τ - 3) with hw
  have w0 : 0 ≤ w := by positivity
  have wx : ∀ y : ℝ, y * x ^ (P.τ + 3) ≤ 1 → y ≤ w := by
    intro y hy
    have h1 : x ^ (P.τ + 3) * w = 1 := by
      rw [hw, ← Real.rpow_add x0]; ring_nf; exact Real.rpow_zero _
    have := mul_le_mul_of_nonneg_right hy w0
    rwa [mul_assoc, h1, mul_one, one_mul] at this
  have e1 : (1 - (m : ℝ) * p / 4) ^ h ≤ w := by
    have h0 : 0 ≤ 1 - (m : ℝ) * p / 4 := by linarith
    have h1 : (1 - (m : ℝ) * p / 4) ^ h ≤ Real.exp (-((m:ℝ) * p / 4)) ^ h :=
      pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-((m:ℝ) * p / 4))]) h
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans (le_trans ?_ (wx (Real.exp (-(1/4992) * x ^ (2 * P.ρ))) (by
      rw [mul_comm]; rw [one_mul] at a4; exact a4)))
    refine Real.exp_le_exp.2 ?_
    have hh : L / 6 ≤ h := by linarith
    have h2 : L / 52 * (x ^ (-2 + 4 * P.ρ) / 4) ≤ (m:ℝ) * p :=
      mul_le_mul mlo plo (by positivity) (Nat.cast_nonneg _)
    have h3 : L / 6 * (L / 52 * (x ^ (-2 + 4 * P.ρ) / 4)) ≤ (h:ℝ) * ((m:ℝ) * p) :=
      mul_le_mul hh h2 (by positivity) (Nat.cast_nonneg _)
    have h4 : L * L * x ^ (-2 + 4 * P.ρ) = x ^ (2 * P.ρ) := by
      rw [mul_assoc, Lp, hL, ← Real.rpow_add x0]; ring_nf
    have h5 : x ^ (2 * P.ρ) / 4992 = L / 6 * (L / 52 * (x ^ (-2 + 4 * P.ρ) / 4)) * (1/4) := by
      rw [← h4]; ring
    linarith
  have hhx : (h : ℝ) ≤ 2 * x := by
    have h1 : (h:ℝ) ≤ b := by exact_mod_cast hhb
    have h2 : L ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le a1 (show 1 - P.ρ ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    linarith
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have e2 : (h:ℝ) * (2 * x) * Real.exp ((b : ℝ) * x * p - Real.log 2 * k1) ≤ w := by
    have hex : (b : ℝ) * x * p - Real.log 2 * k1 ≤ -(1/8) * x ^ (5 * P.ρ) := by
      have h1 : (b:ℝ) * x * p ≤ 2 * L * x * x ^ (-2 + 4 * P.ρ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hbL x0.le) pup p0 (by positivity)
      have h2 : L * x * x ^ (-2 + 4 * P.ρ) = x ^ (3 * P.ρ) := by
        have e : L * x = x ^ (1 - P.ρ + 1) := by rw [hL, Real.rpow_add x0, Real.rpow_one]
        rw [e, ← Real.rpow_add x0]; ring_nf
      have h3 : x ^ (5 * P.ρ) = x ^ (3 * P.ρ) * x ^ (2 * P.ρ) := by
        rw [← Real.rpow_add x0]; ring_nf
      have h4 : 16 * x ^ (3 * P.ρ) ≤ x ^ (5 * P.ρ) := by
        rw [h3, mul_comm]
        exact mul_le_mul_of_nonneg_left a5 (by positivity)
      have h5 : k1 = x ^ (5 * P.ρ) / 2 := rfl
      have h6 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have h7 : 0 ≤ x ^ (5 * P.ρ) := by positivity
      have h8 := mul_le_mul_of_nonneg_right h6.le h7
      have h9 : (b:ℝ) * x * p ≤ 2 * x ^ (3 * P.ρ) :=
        h1.trans_eq (by rw [← h2]; ring)
      rw [h5]
      have lin : ∀ A B C l : ℝ, A ≤ 2 * B → 16 * B ≤ C → 0 ≤ C → 0.6931471803 * C ≤ l * C →
          A - l * (C / 2) ≤ -(1/8) * C := by
        intro A B C l u1 u2 u3 u4
        have e : l * (C / 2) = l * C / 2 := by ring
        rw [e]; norm_num at u4 ⊢; linarith
      exact lin _ _ _ _ h9 h4 h7 h8
    refine wx _ ?_
    have h1 : (h:ℝ) * (2 * x) ≤ 8 * x ^ 2 := by
      have u := mul_le_mul_of_nonneg_right hhx (show (0:ℝ) ≤ 2 * x by positivity)
      have v : (0:ℝ) ≤ x ^ 2 := sq_nonneg x
      have e : (2 * x) * (2 * x) = 4 * x ^ 2 := by ring
      linarith only [u, v, e]
    have h2 : (h:ℝ) * (2 * x) * Real.exp ((b : ℝ) * x * p - Real.log 2 * k1)
        ≤ 8 * x ^ 2 * Real.exp (-(1/8) * x ^ (5 * P.ρ)) :=
      mul_le_mul h1 (Real.exp_le_exp.2 hex) (Real.exp_pos _).le (by positivity)
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_trans (le_of_eq ?_) a6)
    have h3 : x ^ 2 * x ^ (P.τ + 3) = x ^ (P.τ + 5) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add x0]; push_cast; ring_nf
    rw [← h3]; ring
  have e3 : (h:ℝ) * x * B1 ^ (P.J + 1) ≤ w := by
    refine wx _ ?_
    have h1 : (h:ℝ) * x ≤ 2 * x ^ 2 := by
      have u := mul_le_mul_of_nonneg_right hhx x0.le
      have e : (2 * x) * x = 2 * x ^ 2 := by ring
      linarith only [u, e]
    have h2 : B1 ^ (P.J + 1) = x ^ (-(((P.J:ℝ) + 1) / 2)) := by
      rw [hB1, ← Real.rpow_mul_natCast x0.le]; push_cast; ring_nf
    have h3 : x ^ 2 * x ^ (-(((P.J:ℝ) + 1) / 2)) * x ^ (P.τ + 3)
        = x ^ (P.τ + 5 - ((P.J:ℝ) + 1) / 2) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add x0, ← Real.rpow_add x0]; push_cast; ring_nf
    rw [h2]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
      (by positivity)).trans (le_trans (le_of_eq ?_) a8)
    rw [← h3]; ring
  have hig2 : 2 * ig / 2 ^ d = 2 * w := by
    rw [hig]; field_simp
  have hτ2 : x ^ (-P.τ - 2) = x * w := by
    have : x ^ (-P.τ - 2) = x ^ (1:ℝ) * w := by rw [hw, ← Real.rpow_add x0]; ring_nf
    rwa [Real.rpow_one] at this
  have total : 2 * ig / 2 ^ d + (1 - (m : ℝ) * p / 4) ^ h
      + h * (2 * x) * Real.exp ((b : ℝ) * x * p - Real.log 2 * k1) + h * x * B1 ^ (P.J + 1)
      ≤ 4 * x ^ (-P.τ - 2) := by
    rw [hig2, hτ2]
    have : 6 * w ≤ x * w := mul_le_mul_of_nonneg_right a9 w0
    linarith
  have h2d : (0:ℝ) ≤ 2 ^ d := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left total h2d)
    (Nat.cast_nonneg _)).trans_eq ?_
  ring

end Join
end HyperTours
