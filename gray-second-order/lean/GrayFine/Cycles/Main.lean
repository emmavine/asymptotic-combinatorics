module

public import GrayFine.Cycles.Long
public import GrayFine.Cycles.Marks
public import GrayFine.Skeleton

/-!
# Section 8: few cycles close, and their openings are not concentrated

This file proves the step `CycleStep` of the skeleton.
-/

@[expose] public section

open SimpleGraph Finset Filter
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Cycles

variable {d : ℕ} {J : Finset (V d)} {P X R' : SimpleGraph (V d)}

lemma flip_swap (i j : Fin d) (v : V d) : bitFlip i (bitFlip j v) = bitFlip j (bitFlip i v) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  funext k
  by_cases hi : k = i
  · subst hi
    rw [RuskeySavage.flip_apply_self, RuskeySavage.flip_apply_ne h, RuskeySavage.flip_apply_ne h,
      RuskeySavage.flip_apply_self]
  · by_cases hj : k = j
    · subst hj
      rw [RuskeySavage.flip_apply_self, RuskeySavage.flip_apply_ne hi, RuskeySavage.flip_apply_ne hi,
        RuskeySavage.flip_apply_self]
    · rw [RuskeySavage.flip_apply_ne hi, RuskeySavage.flip_apply_ne hj, RuskeySavage.flip_apply_ne hj,
        RuskeySavage.flip_apply_ne hi]

/-- The flags of a graph. -/
def flagsG (R : SimpleGraph (V d)) : Finset (Flag d) := univ.filter fun f => edgeOf f ∈ R.edgeSet

lemma phi_eq (R : SimpleGraph (V d)) : Phi R = phiF (flagsG R) / (2 * d * Real.log d) := by
  have h (v : V d) (i : Fin d) : nu R v i = cnt (flagsG R) (v, i) := by
    unfold nu cnt
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, flagsG, edgeOf, shift, mem_edgeSet]
    rw [flip_swap]
  unfold Phi phiF
  rw [Fintype.sum_prod_type]
  simp_rw [h]

/-! ### The marks of an opening -/

/-- The marks of the cycles in a class. -/
def marks (P X R' : SimpleGraph (V d)) (𝒮 : Finset (SimpleGraph (V d))) : Finset (Marked d) :=
  univ.filter fun a => a.1 ∈ cyc P X ∩ 𝒮 ∧ a.2 ∈ a.1.edgeSet ∧ a.2 ∈ R'.edgeSet

/-- Every cycle has exactly one mark. -/
lemma mark_unique (hO : Opens (X ⊔ P) X R') {κ : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) {e e' : Sym2 (V d)}
    (he : e ∈ κ.edgeSet) (heR : e ∈ R'.edgeSet) (he' : e' ∈ κ.edgeSet) (heR' : e' ∈ R'.edgeSet) : e = e' := by
  obtain ⟨c, hc, rfl⟩ := (mem_filter.mp hκ).2
  have hin (e : Sym2 (V d)) (he : e ∈ (inside X c.supp).edgeSet) : ∀ v ∈ e, v ∈ c.supp := by
    induction e with | _ a b
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact he.2.1
    · exact he.2.2
  exact (hO.one c hc).unique ⟨heR, hin e he⟩ ⟨heR', hin e' he'⟩

lemma edge_disjoint (h : Legal J P X) {κ κ' : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) (hκ' : κ' ∈ cyc P X)
    {e : Sym2 (V d)} (he : e ∈ κ.edgeSet) (he' : e ∈ κ'.edgeSet) : κ = κ' := by
  by_contra hne
  have hd := h.disjoint hκ hκ' hne
  induction e with | _ a b
  exact Finset.disjoint_left.mp hd (mem_ends.mpr ⟨b, he⟩) (mem_ends.mpr ⟨b, he'⟩)

lemma marks_fst (hO : Opens (X ⊔ P) X R') (𝒮 : Finset (SimpleGraph (V d))) :
    Set.InjOn Prod.fst ((marks P X R' 𝒮 : Finset (Marked d)) : Set (Marked d)) := by
  intro a ha b hb hab
  obtain ⟨h1, h2, h3⟩ := (mem_filter.mp ha).2
  obtain ⟨h1', h2', h3'⟩ := (mem_filter.mp hb).2
  have hab' : a.1 = b.1 := hab
  rw [← hab'] at h2'
  exact Prod.ext hab (mark_unique hO (mem_inter.mp h1).1 h2 h3 h2' h3')

lemma marks_snd (h : Legal J P X) (𝒮 : Finset (SimpleGraph (V d))) :
    Set.InjOn Prod.snd ((marks P X R' 𝒮 : Finset (Marked d)) : Set (Marked d)) := by
  intro a ha b hb hab
  obtain ⟨h1, h2, h3⟩ := (mem_filter.mp ha).2
  obtain ⟨h1', h2', h3'⟩ := (mem_filter.mp hb).2
  have hab' : a.2 = b.2 := hab
  rw [← hab'] at h2'
  exact Prod.ext (edge_disjoint h (mem_inter.mp h1).1 (mem_inter.mp h1').1 h2 h2') hab

lemma marks_card (hO : Opens (X ⊔ P) X R') (𝒮 : Finset (SimpleGraph (V d))) :
    (marks P X R' 𝒮).card ≤ (cyc P X ∩ 𝒮).card := by
  rw [← card_image_of_injOn (marks_fst hO 𝒮)]
  refine card_le_card fun κ hκ => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hκ
  exact (mem_filter.mp ha).2.1

/-- The flags of an opening: those of the marks of the class, and few others. -/
lemma opening_flags (h : Legal J P X) (hO : Opens (X ⊔ P) X R') (𝒮 : Finset (SimpleGraph (V d))) :
    ∃ G : Finset (Flag d), flagsG R' = fl (marks P X R' 𝒮) ∪ G ∧ G.card ≤ 2 * (cyc P X \ 𝒮).card := by
  have hsub : fl (marks P X R' 𝒮) ⊆ flagsG R' := by
    intro f hf
    obtain ⟨a, ha, he⟩ := mem_image.mp (mem_filter.mp hf).2
    exact mem_filter.mpr ⟨mem_univ _, he ▸ (mem_filter.mp ha).2.2.2⟩
  refine ⟨flagsG R' \ fl (marks P X R' 𝒮), (union_sdiff_of_subset hsub).symm, ?_⟩
  refine (card_le_two_mul_image _).trans (Nat.mul_le_mul_left _ ?_)
  have hex (e : Sym2 (V d)) : e ∈ (flagsG R' \ fl (marks P X R' 𝒮)).image edgeOf →
      ∃ κ ∈ cyc P X \ 𝒮, e ∈ κ.edgeSet ∧ e ∈ R'.edgeSet := by
    intro he
    obtain ⟨⟨u, i⟩, hf, rfl⟩ := mem_image.mp he
    obtain ⟨hf1, hf2⟩ := mem_sdiff.mp hf
    have hR : R'.Adj u (bitFlip i u) := (mem_filter.mp hf1).2
    have hX := hO.le hR
    set c := (X ⊔ P).connectedComponentMk u
    have hu : u ∈ c.supp := rfl
    have hκ : inside X c.supp ∈ cyc P X := mem_filter.mpr ⟨mem_univ _, c, hO.closed _ _ hR, rfl⟩
    have heκ : edgeOf (u, i) ∈ (inside X c.supp).edgeSet := ⟨hX, hu, (supp_adj (Or.inl hX)).mp hu⟩
    refine ⟨_, mem_sdiff.mpr ⟨hκ, fun hS => hf2 ?_⟩, heκ, hR⟩
    exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨(inside X c.supp, edgeOf (u, i)),
      mem_filter.mpr ⟨mem_univ _, mem_inter.mpr ⟨hκ, hS⟩, heκ, hR⟩, rfl⟩⟩
  choose! g hg hg' hg'' using hex
  refine card_le_card_of_injOn g (fun e he => hg e he) fun e he e' he' hee => ?_
  refine mark_unique hO (mem_sdiff.mp (hg e he)).1 (hg' e he) (hg'' e he) ?_ (hg'' e' he')
  rw [hee]
  exact hg' e' he'

set_option maxHeartbeats 1000000 in
/-- A concentrated opening gives a triple. -/
theorem conc_of_opening (k : ℕ) : ∀ᶠ d : ℕ in atTop, ∀ (J : Finset (V d)) (P X R' : SimpleGraph (V d)),
    Legal J P X → Opens (X ⊔ P) X R' →
    ((cyc P X ∩ cls J P (Ishort k)).card : ℝ) ≤ 119 / 100 * T d →
    ((cyc P X \ cls J P (Ishort k)).card : ℝ) ≤ 4 / 1000 * T d → T d < Phi R' →
    ∃ A₀ A₁ A₂, Triple k J P A₀ A₁ A₂ ∧ (A₀ ∪ A₁ ∪ A₂).image Prod.fst ⊆ cyc P X := by
  filter_upwards [eventually_ge_atTop 2, predict, ev_log_large 200, T_large, ev_large 100000 (b := 1) (by norm_num),
    ev_large 1000 (b := 3 / 5) (by norm_num)] with d hd2 hpred e1 eT e2 e3
  intro J P X R' h hO hS hN hΦ
  have hd : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT := T_pos (d := d) hd
  rw [Real.rpow_one] at e2
  set L := Real.log d
  set 𝒮 := cls J P (Ishort k)
  set A := marks P X R' 𝒮 with hA
  obtain ⟨G, hG, hGc⟩ := opening_flags h hO 𝒮
  have hAc : (A.card : ℝ) ≤ 119 / 100 * T d := le_trans (by exact_mod_cast marks_card hO 𝒮) hS
  have hGc' : (G.card : ℝ) ≤ 8 / 1000 * T d := by
    have : (G.card : ℝ) ≤ 2 * (cyc P X \ 𝒮).card := by exact_mod_cast hGc
    linarith
  have hflA : ((fl A).card : ℝ) ≤ 238 / 100 * T d := by
    have : ((fl A).card : ℝ) ≤ 2 * A.card := by exact_mod_cast fl_card A
    linarith
  have hl1 : Real.log (1 + d) ≤ L + 1 := by
    have h1 : 1 + (d : ℝ) ≤ d * Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    refine (Real.log_le_log (by linarith) h1).trans_eq ?_
    rw [Real.log_mul hdr.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hphi : 198 / 100 * (d * L * T d) ≤ phiF (fl A) := by
    rw [phi_eq, lt_div_iff₀ (by positivity), hG, ← hA] at hΦ
    change T d * (2 * d * L) < _ at hΦ
    have h1 : phiF (fl A ∪ G) ≤ phiF (fl A) + d * G.card * (Real.log (1 + d) + 1) := phiF_union (fl A) G
    have h1' : T d * (2 * d * L) < phiF (fl A) + d * G.card * (Real.log (1 + d) + 1) :=
      hΦ.trans_le (by convert h1)
    have h2 : d * G.card * (Real.log (1 + d) + 1) ≤ d * (8 / 1000 * T d) * (L + 2) := by
      have : Real.log (1 + d) + 1 ≤ L + 2 := by linarith
      have h0 : 0 ≤ Real.log (1 + d) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + d by linarith)
        linarith
      gcongr
    have h4 : 0 < d * T d := by positivity
    have h3 : 200 * (d * T d) ≤ L * (d * T d) := mul_le_mul_of_nonneg_right e1 h4.le
    linarith
  obtain ⟨hsize, F₀, hF₀, hF₀c, hF₀p⟩ := hpred (fl A) hflA hphi
  have hA98 : 98 / 100 * T d ≤ A.card := by
    have : ((fl A).card : ℝ) ≤ 2 * A.card := by exact_mod_cast fl_card A
    linarith
  -- the three groups
  set A₀ := A.filter fun a => a.2 ∈ F₀.image edgeOf
  have hA₀c : A₀.card ≤ sampleSize d := by
    refine le_trans ?_ hF₀c
    refine le_trans ?_ (card_image_le (f := edgeOf))
    refine card_le_card_of_injOn Prod.snd (fun a ha => (mem_filter.mp ha).2) ?_
    exact (marks_snd h 𝒮).mono (by exact_mod_cast filter_subset _ _)
  have hF₀' : F₀ ⊆ fl A₀ := by
    intro f hf
    obtain ⟨a, ha, he⟩ := mem_image.mp (mem_filter.mp (hF₀ hf)).2
    exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, he ▸ mem_image_of_mem _ hf⟩, he⟩⟩
  set B₁ := A.filter fun a => a.2 ∈ (pred (fl A₀)).image edgeOf
  have hB₁ : 87 / 100 * T d ≤ 2 * (B₁.card : ℝ) := by
    refine hF₀p.trans ?_
    have h1 : fl A ∩ pred F₀ ⊆ fl B₁ := by
      intro f hf
      obtain ⟨h1, h2⟩ := mem_inter.mp hf
      obtain ⟨a, ha, he⟩ := mem_image.mp (mem_filter.mp h1).2
      exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,
        he ▸ mem_image_of_mem _ (pred_mono hF₀' h2)⟩, he⟩⟩
    exact_mod_cast (card_le_card h1).trans (fl_card B₁)
  have hT5 : 100000 ≤ T d := e2.trans eT
  have hm : (sampleSize d : ℝ) ≤ 2 / 1000 * T d := by
    have h1 : (d : ℝ) ^ (-(3 / 5) : ℝ) ≤ 1 / 1000 := by
      rw [Real.rpow_neg hdr.le, one_div]
      exact inv_anti₀ (by norm_num) e3
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ T d * (d : ℝ) ^ (-(3 / 5) : ℝ) by positivity)
    have h3 : T d * (d : ℝ) ^ (-(3 / 5) : ℝ) ≤ T d * (1 / 1000) := by gcongr
    unfold sampleSize
    linarith
  have hs₁ : (size₁ d : ℝ) ≤ 43 / 100 * T d + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hs₂ : (size₂ d : ℝ) ≤ 54 / 100 * T d + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hA₀c' : (A₀.card : ℝ) ≤ sampleSize d := by exact_mod_cast hA₀c
  obtain ⟨A₁, hA₁, hA₁c⟩ : ∃ A₁ ⊆ B₁ \ A₀, A₁.card = size₁ d := by
    refine exists_subset_card_eq ?_
    have h1 : B₁.card ≤ (B₁ \ A₀).card + A₀.card := by
      have := card_le_card (subset_union_left : B₁ ⊆ B₁ ∪ A₀)
      rw [← sdiff_union_self_eq_union] at this
      exact this.trans (card_union_le _ _)
    have h2 : (B₁.card : ℝ) ≤ (B₁ \ A₀).card + A₀.card := by exact_mod_cast h1
    have h3 : (size₁ d : ℝ) ≤ (B₁ \ A₀).card := by linarith
    exact_mod_cast h3
  obtain ⟨A₂, hA₂, hA₂c⟩ : ∃ A₂ ⊆ A \ (A₀ ∪ A₁), A₂.card = size₂ d := by
    refine exists_subset_card_eq ?_
    have h1 : A.card ≤ (A \ (A₀ ∪ A₁)).card + (A₀.card + A₁.card) := by
      have := card_le_card (subset_union_left : A ⊆ A ∪ (A₀ ∪ A₁))
      rw [← sdiff_union_self_eq_union] at this
      exact this.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have h2 : (A.card : ℝ) ≤ (A \ (A₀ ∪ A₁)).card + (A₀.card + A₁.card) := by exact_mod_cast h1
    have h3 : (size₂ d : ℝ) ≤ (A \ (A₀ ∪ A₁)).card := by rw [hA₁c] at h2; linarith
    exact_mod_cast h3
  have s0 : A₀ ⊆ A := filter_subset _ _
  have s1 : A₁ ⊆ A := hA₁.trans (sdiff_subset.trans (filter_subset _ _))
  have s2 : A₂ ⊆ A := hA₂.trans sdiff_subset
  have sall : A₀ ∪ A₁ ∪ A₂ ⊆ A := union_subset (union_subset s0 s1) s2
  have hcls (a : Marked d) (ha : a ∈ A) (F : Finset (Flag d)) (hF : a.2 ∈ F.image edgeOf) : a ∈ markedCls k J P F := by
    obtain ⟨h1, h2, h3⟩ := (mem_filter.mp ha).2
    obtain ⟨q, hq, hκ⟩ := mem_biUnion.mp (mem_inter.mp h1).2
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨mem_univ _, hκ, h2, hF⟩⟩
  have huniv (a : Marked d) (ha : a ∈ A) : a.2 ∈ (univ : Finset (Flag d)).image edgeOf := by
    obtain ⟨_, _, h3⟩ := (mem_filter.mp ha).2
    have h4 : a.2 ∈ (Q d).edgeSet := edgeSet_mono (hO.le.trans h.le) h3
    generalize a.2 = e at h4
    induction e with | _ u v
    obtain ⟨i, hi⟩ := RuskeySavage.adj_iff_flip.mp h4
    have hi' : v = bitFlip i u := hi
    exact mem_image.mpr ⟨(u, i), mem_univ _, by rw [hi']; rfl⟩
  refine ⟨A₀, A₁, A₂, ⟨fun a ha => hcls a (s0 ha) _ (huniv a (s0 ha)), hA₀c, fun a ha => ?_, hA₁c,
    fun a ha => hcls a (s2 ha) _ (huniv a (s2 ha)), hA₂c, ?_, ?_, ?_⟩, ?_⟩
  · have h1 : a ∈ B₁ := (mem_sdiff.mp (hA₁ ha)).1
    exact hcls a (s1 ha) (pred (fl A₀)) (mem_filter.mp h1).2
  · exact Finset.disjoint_right.mpr fun a ha => (mem_sdiff.mp (hA₁ ha)).2
  · exact Finset.disjoint_right.mpr fun a ha => (mem_sdiff.mp (hA₂ ha)).2
  · exact (marks_fst hO 𝒮).mono (by exact_mod_cast sall)
  · intro κ hκ
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hκ
    exact (mem_inter.mp (mem_filter.mp (sall ha)).2.1).1

/-! ### Very long cycles and cycles with many jumps -/

lemma mem_Ishort {k l j : ℕ} (h1 : 2 ≤ l) (h2 : l ≤ k) (h3 : j ≤ l) : (l, j) ∈ Ishort k :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, mem_range.mpr (Nat.lt_succ_of_le (h3.trans h2))⟩, h3⟩

lemma mem_Iinter {k l j d : ℕ} {γ : ℝ} (h1 : k < l) (h2 : l ≤ d) (h3 : j ≤ l) (h4 : (l : ℝ) ≤ γ * d) :
    (l, j) ∈ Iinter k γ d :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h2),
    mem_range.mpr (Nat.lt_succ_of_le (h3.trans h2))⟩, h3, h1, h4⟩

lemma rest_card (k : ℕ) (C : ℝ) {γ : ℝ} (hγ1 : γ ≤ 1) : ∀ᶠ d : ℕ in atTop,
    ∀ (B H : Finset (V d)) (R π : SimpleGraph (V d)) (𝒳 : Finset (SimpleGraph (V d))), Fam C B H R π 𝒳 →
    ∀ X ∈ 𝒳, (((((cyc (R ⊔ π) X \ cls (JJ H R) (R ⊔ π) (Ishort k)) \ cls (JJ H R) (R ⊔ π) (Iinter k γ d)) \
      cls (JJ H R) (R ⊔ π) (Ilong γ d))).card : ℝ) ≤ 1 / 1000 * T d := by
  filter_upwards [eventually_ge_atTop 1, J_card C, ev_const (a := -(23 / 20)) (b := -(28 / 25)) 2000 (by norm_num),
    ev_const (a := -(1249 / 1000)) (b := -(28 / 25)) 2000 (by norm_num)] with d hd hJ e1 e2
  intro B H R π 𝒳 hF X hX
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hV : (0 : ℝ) < 2 ^ d := by positivity
  have h := hF.legal X hX
  set S₁ := (cyc (R ⊔ π) X).filter fun κ => (d : ℝ) ^ (23 / 20 : ℝ) < len κ
  set S₂ := (cyc (R ⊔ π) X).filter fun κ => (d : ℝ) ^ (1 / 4 : ℝ) < jumps (JJ H R) κ
  have hsub : ((cyc (R ⊔ π) X \ cls (JJ H R) (R ⊔ π) (Ishort k)) \ cls (JJ H R) (R ⊔ π) (Iinter k γ d)) \
      cls (JJ H R) (R ⊔ π) (Ilong γ d) ⊆ S₁ ∪ S₂ := by
    intro κ hκ
    obtain ⟨hκ, h3⟩ := mem_sdiff.mp hκ
    obtain ⟨hκ, h2⟩ := mem_sdiff.mp hκ
    obtain ⟨hκ, h1⟩ := mem_sdiff.mp hκ
    have hp := h.mem_pieces hκ
    have hl2 := h.two_le_len hF.jumps hκ
    have hjl := jumps_le h hκ
    by_contra hn
    rw [mem_union, not_or] at hn
    have hn1 : (len κ : ℝ) ≤ (d : ℝ) ^ (23 / 20 : ℝ) := by
      by_contra hlt
      exact hn.1 (mem_filter.mpr ⟨hκ, not_le.mp hlt⟩)
    have hn2 : (jumps (JJ H R) κ : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
      by_contra hlt
      exact hn.2 (mem_filter.mpr ⟨hκ, not_le.mp hlt⟩)
    rcases Nat.lt_or_ge k (len κ) with hl | hl
    swap
    · exact h1 (mem_biUnion.mpr ⟨(len κ, jumps (JJ H R) κ), mem_Ishort hl2 hl hjl, hp⟩)
    rcases le_or_gt (len κ : ℝ) (γ * d) with hlγ | hlγ
    · have hld : len κ ≤ d := by
        have : (len κ : ℝ) ≤ d := hlγ.trans (mul_le_of_le_one_left hdr.le hγ1)
        exact_mod_cast this
      exact h2 (mem_biUnion.mpr ⟨(len κ, jumps (JJ H R) κ), mem_Iinter hl hld hjl hlγ, hp⟩)
    · refine h3 (mem_biUnion.mpr ⟨(len κ, jumps (JJ H R) κ), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, hlγ, hn1, hn2⟩, hp⟩)
      · have : (len κ : ℝ) ≤ d ^ 2 := by
          refine hn1.trans ?_
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
        have : len κ ≤ d ^ 2 := by exact_mod_cast this
        simp only
        omega
      · have : (jumps (JJ H R) κ : ℝ) ≤ d := by
          refine hn2.trans ?_
          nth_rw 2 [← Real.rpow_one (d : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
        have : jumps (JJ H R) κ ≤ d := by exact_mod_cast this
        simp only
        omega
  have c1 : (S₁.card : ℝ) ≤ 1 / 2000 * T d := by
    have h1 : (S₁.card : ℝ) * (d : ℝ) ^ (23 / 20 : ℝ) ≤ 2 ^ d := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun κ hκ => (mem_filter.mp hκ).2.le).trans ?_
      have h2 : ∑ κ ∈ S₁, len κ ≤ 2 ^ d := by
        calc ∑ κ ∈ S₁, len κ ≤ ∑ κ ∈ cyc (R ⊔ π) X, len κ := sum_le_sum_of_subset (filter_subset _ _)
          _ ≤ ∑ κ ∈ cyc (R ⊔ π) X, (univ ∩ ends κ).card := sum_le_sum fun κ hκ => by
              rw [univ_inter]; exact h.len_le hκ
          _ ≤ (univ : Finset (V d)).card := h.sum_ends univ
          _ = 2 ^ d := by simp [Fintype.card_bool]
      exact_mod_cast h2
    rw [← le_div_iff₀ (by positivity)] at h1
    refine h1.trans ?_
    have h3 : (2 : ℝ) ^ d / (d : ℝ) ^ (23 / 20 : ℝ) = 1 / 2000 * (2 ^ d * (2000 * (d : ℝ) ^ (-(23 / 20) : ℝ))) := by
      rw [Real.rpow_neg hdr.le]; field_simp
    rw [h3, T]
    gcongr
  have c2 : (S₂.card : ℝ) ≤ 1 / 2000 * T d := by
    have h1 : (S₂.card : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-(999 / 1000) : ℝ) := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun κ hκ => (mem_filter.mp hκ).2.le).trans ?_
      have h2 : 2 * ∑ κ ∈ S₂, jumps (JJ H R) κ ≤ (JJ H R).card := by
        calc 2 * ∑ κ ∈ S₂, jumps (JJ H R) κ ≤ 2 * ∑ κ ∈ cyc (R ⊔ π) X, jumps (JJ H R) κ :=
              Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
          _ ≤ ∑ κ ∈ cyc (R ⊔ π) X, (JJ H R ∩ ends κ).card := by
              rw [mul_sum]
              exact sum_le_sum fun κ _ => Nat.mul_div_le _ _
          _ ≤ _ := h.sum_ends _
      have h3 : (2 : ℝ) * ∑ κ ∈ S₂, (jumps (JJ H R) κ : ℝ) ≤ (JJ H R).card := by exact_mod_cast h2
      have h4 := hJ B H R π 𝒳 hF
      linarith
    rw [← le_div_iff₀ (by positivity)] at h1
    refine h1.trans ?_
    have h3 : 2 ^ d * (d : ℝ) ^ (-(999 / 1000) : ℝ) / (d : ℝ) ^ (1 / 4 : ℝ) =
        1 / 2000 * (2 ^ d * (2000 * (d : ℝ) ^ (-(1249 / 1000) : ℝ))) := by
      rw [mul_div_assoc, ← Real.rpow_sub hdr]
      norm_num
      ring
    rw [h3, T]
    gcongr
  have h5 : ((((cyc (R ⊔ π) X \ cls (JJ H R) (R ⊔ π) (Ishort k)) \ cls (JJ H R) (R ⊔ π) (Iinter k γ d)) \
      cls (JJ H R) (R ⊔ π) (Ilong γ d)).card : ℝ) ≤ S₁.card + S₂.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith

lemma mem_many {𝒳 𝒦 : Finset (SimpleGraph (V d))} {t : ℕ} {p : Finset (SimpleGraph (V d)) → Prop} :
    X ∈ many P 𝒳 𝒦 t p ↔ X ∈ 𝒳 ∧ ∃ D ⊆ 𝒦, D.card = t ∧ p D ∧ D ⊆ cyc P X := by
  unfold many
  exact mem_filter

lemma not_many {𝒳 𝒦 : Finset (SimpleGraph (V d))} {t : ℕ} (hX : X ∈ 𝒳) (h : X ∉ many P 𝒳 𝒦 t fun _ => True) :
    (cyc P X ∩ 𝒦).card < t := by
  by_contra hlt
  obtain ⟨D, hD, hDt⟩ := exists_subset_card_eq (not_lt.mp hlt)
  exact h (mem_many.mpr ⟨hX, D, hD.trans inter_subset_right, hDt, trivial, hD.trans inter_subset_left⟩)

lemma card_split (S K : Finset (SimpleGraph (V d))) : S.card = (S ∩ K).card + (S \ K).card :=
  (card_inter_add_card_sdiff S K).symm

/-- **Section 8.** Lemma 3.3 implies that few cycles close, and that their openings are not concentrated. -/
theorem cycleStep : CycleStep := by
  intro hU C
  obtain ⟨γ, hγ, hγ1, hinter⟩ := few_inter hU C
  refine eventually_atTop.mp ?_
  filter_upwards [few_short hU C 4000, hinter, few_long hU C hγ, few_conc hU C 4000, rest_card 4000 C hγ1,
    conc_of_opening 4000, T_large, eventually_ge_atTop 1000] with d hs hi hl hc hr ho eT hd
  intro B H gB gH R hR π hπ 𝒳 hne hlay hbig
  have hF : Fam C B H R π 𝒳 := ⟨gB, gH, hR, hπ, hne, hlay, hbig⟩
  have hd0 : 0 < d := by omega
  have hT := T_pos (d := d) hd0
  have hT1 : 1000 ≤ T d := le_trans (by exact_mod_cast hd) eT
  set J := JJ H R
  set P := R ⊔ π with hP
  set 𝒮 := cls J P (Ishort 4000)
  set ℐ := cls J P (Iinter 4000 γ d)
  set ℒ := cls J P (Ilong γ d)
  set t₁ := ⌈118 / 100 * T d⌉₊
  set t₂ := ⌈1 / 1000 * T d⌉₊
  have b1 := hs B H R π 𝒳 hF t₁ (Nat.le_ceil _)
  have b2 := hi B H R π 𝒳 hF t₂ (Nat.le_ceil _)
  have b3 := hl B H R π 𝒳 hF
  have b4 := hc B H R π 𝒳 hF
  set bad₁ := many P 𝒳 𝒮 t₁ fun _ => True
  set bad₂ := many P 𝒳 ℐ t₂ fun _ => True
  set bad₃ := 𝒳.filter fun X => 1 / 1000 * T d ≤ (cyc P X ∩ ℒ).card
  set bad₄ := conc 4000 J P 𝒳
  set good := 𝒳.filter fun X => (numClosed (X ⊔ R ⊔ π) : ℝ) ≤ 5 / 4 * T d ∧ ∀ R', Opens (X ⊔ R ⊔ π) X R' → Phi R' ≤ T d
  have hcov : 𝒳 ⊆ good ∪ (bad₁ ∪ bad₂ ∪ (bad₃ ∪ bad₄)) := by
    intro X hX
    by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨hg, ⟨n1, n2⟩, n3, n4⟩ := hn
    have hleg := hF.legal X hX
    have m1 : ((cyc P X ∩ 𝒮).card : ℝ) < 118 / 100 * T d := Nat.lt_ceil.mp (not_many hX n1)
    have m2 : ((cyc P X ∩ ℐ).card : ℝ) < 1 / 1000 * T d := Nat.lt_ceil.mp (not_many hX n2)
    have m3 : ((cyc P X ∩ ℒ).card : ℝ) < 1 / 1000 * T d := by
      by_contra hlt
      exact n3 (mem_filter.mpr ⟨hX, not_lt.mp hlt⟩)
    have m4 := hr B H R π 𝒳 hF X hX
    have m5 : ((cyc P X \ 𝒮).card : ℝ) ≤ 4 / 1000 * T d := by
      have h1 := card_split (cyc P X \ 𝒮) ℐ
      have h2 := card_split ((cyc P X \ 𝒮) \ ℐ) ℒ
      have h3 : ((cyc P X \ 𝒮) ∩ ℐ).card ≤ (cyc P X ∩ ℐ).card :=
        card_le_card (inter_subset_inter_right sdiff_subset)
      have h4 : (((cyc P X \ 𝒮) \ ℐ) ∩ ℒ).card ≤ (cyc P X ∩ ℒ).card :=
        card_le_card (inter_subset_inter_right (sdiff_subset.trans sdiff_subset))
      have h5 : ((cyc P X \ 𝒮).card : ℝ) ≤ (cyc P X ∩ ℐ).card + ((cyc P X ∩ ℒ).card + (((cyc P X \ 𝒮) \ ℐ) \ ℒ).card) := by
        exact_mod_cast (by omega : (cyc P X \ 𝒮).card ≤ (cyc P X ∩ ℐ).card + ((cyc P X ∩ ℒ).card +
          (((cyc P X \ 𝒮) \ ℐ) \ ℒ).card))
      linarith
    refine hg (mem_filter.mpr ⟨hX, ?_, fun R' hO => ?_⟩)
    · rw [sup_assoc, ← hP, hleg.numClosed, card_split (cyc P X) 𝒮]
      push_cast
      linarith
    · rw [sup_assoc, ← hP] at hO
      by_contra hlt
      exact n4 (mem_filter.mpr ⟨hX, ho J P X R' hleg hO (by linarith) m5 (not_le.mp hlt)⟩)
  have h1 : (𝒳.card : ℝ) ≤ good.card + ((bad₁.card + bad₂.card) + (bad₃.card + bad₄.card)) := by
    exact_mod_cast (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))) _))
  have h2 : (𝒳.card : ℝ) ≤ 2 * good.card := by linarith
  exact_mod_cast h2

end GrayFine.Cycles
