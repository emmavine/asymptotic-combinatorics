module

public import HamiltonDecompositions.HamZeroIdentity

/-!
# The linear forests as partial injections, and the determinants

* `sum_det_PI`: `∑_R det (-Ω_R) PI(V ∖ R) = ∑_{S linear forest} 2^{P(S)} ∏_S Ω`, where `PI(T)` is the sum over the
  partial injections of `T`. The cycles cancel.
* `sum_det_above`: `∑_{S ⊇ R} det K_S = det Ω_R / det (1 - Ω)` for `K = Ω (1 - Ω)⁻¹`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Equiv Matrix
open TwoFactorizations (edgePairs)
open scoped Classical

noncomputable section

variable {N : ℕ}

/-! ## Partial injections -/

/-- A set of arcs without loop, with at most one arc out of and into each vertex. -/
def PInj (E : Finset (Fin N × Fin N)) : Prop :=
  (∀ q ∈ E, q.1 ≠ q.2) ∧ Set.InjOn Prod.fst (E : Set (Fin N × Fin N)) ∧
    Set.InjOn Prod.snd (E : Set (Fin N × Fin N))

/-- Every vertex of `R` has an arc into `R`. -/
def Closed (E : Finset (Fin N × Fin N)) (R : Finset (Fin N)) : Prop := ∀ v ∈ R, ∃ w ∈ R, (v, w) ∈ E

/-- The arcs inside `T`. -/
def arcsIn (T : Finset (Fin N)) : Finset (Finset (Fin N × Fin N)) :=
  (T ×ˢ T).powerset.filter PInj

lemma mem_arcsIn {T : Finset (Fin N)} {E : Finset (Fin N × Fin N)} :
    E ∈ arcsIn T ↔ (∀ q ∈ E, q.1 ∈ T ∧ q.2 ∈ T) ∧ PInj E := by
  unfold arcsIn
  rw [mem_filter, mem_powerset]
  simp only [subset_iff, mem_product]

lemma PInj.mono {E E' : Finset (Fin N × Fin N)} (h : PInj E) (hs : E' ⊆ E) : PInj E' :=
  ⟨fun q hq => h.1 q (hs hq), h.2.1.mono (coe_subset.2 hs), h.2.2.mono (coe_subset.2 hs)⟩

/-- The sum over the partial injections of `T`. -/
def PI (Ω : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) : ℂ := ∑ D ∈ arcsIn T, ∏ q ∈ D, Ω q.1 q.2

/-! ## The determinant of a principal block -/

/-- The permutations which are the identity outside `R`. -/
def permsOn (R : Finset (Fin N)) : Finset (Perm (Fin N)) := univ.filter fun σ => ∀ v ∉ R, σ v = v

lemma det_block (M : Matrix (Fin N) (Fin N) ℂ) (R : Finset (Fin N)) :
    (Matrix.of fun i j : R => M i.1 j.1).det =
      ∑ σ ∈ permsOn R, (Perm.sign σ : ℂ) * ∏ v ∈ R, M v (σ v) := by
  have hT : (Matrix.of fun i j : R => M i.1 j.1).det = (Matrix.of fun i j : R => M j.1 i.1).det := by
    rw [← det_transpose]
    rfl
  rw [hT, det_apply']
  refine sum_bij (fun σ _ => Perm.ofSubtype σ) (fun σ _ => ?_) (fun a _ b _ h => Perm.ofSubtype_injective h)
    (fun τ hτ => ?_) fun σ _ => ?_
  · refine mem_filter.2 ⟨mem_univ _, fun v hv => ?_⟩
    exact Perm.ofSubtype_apply_of_not_mem σ hv
  · have h := (mem_filter.1 hτ).2
    have h1 : ∀ x, x ∈ R ↔ τ x ∈ R := by
      intro x
      constructor
      · intro hx
        by_contra hc
        have h2 := h (τ x) hc
        rw [τ.injective h2] at hc
        exact hc hx
      · intro hx
        by_contra hc
        rw [h x hc] at hx
        exact hc hx
    refine ⟨τ.subtypePerm fun x => (h1 x).symm, mem_univ _, ?_⟩
    refine Perm.ofSubtype_subtypePerm _ fun x hx => ?_
    by_contra hc
    exact hx (h x hc)
  · rw [Perm.sign_ofSubtype]
    congr 1
    rw [← prod_coe_sort R]
    refine prod_congr rfl fun i _ => ?_
    rw [Perm.ofSubtype_apply_coe]
    rfl

/-! ## The cycles cancel -/

/-- The permutation of `R` given by the arcs. -/
def cyc (E : Finset (Fin N × Fin N)) (R : Finset (Fin N)) : Perm (Fin N) :=
  if h : ∃ σ ∈ permsOn R, ∀ v ∈ R, (v, σ v) ∈ E then h.choose else 1

lemma cyc_spec {E : Finset (Fin N × Fin N)} (hE : PInj E) {R : Finset (Fin N)} (hR : Closed E R) :
    cyc E R ∈ permsOn R ∧ (∀ v ∈ R, (v, cyc E R v) ∈ E) ∧ ∀ v ∈ R, cyc E R v ∈ R := by
  have hex : ∃ σ ∈ permsOn R, ∀ v ∈ R, (v, σ v) ∈ E := by
    choose! f hf using hR
    set g : Fin N → Fin N := fun v => if v ∈ R then f v else v with hg
    have hgR : ∀ v ∈ R, g v = f v := fun v hv => by rw [hg]; exact if_pos hv
    have hgn : ∀ v ∉ R, g v = v := fun v hv => by rw [hg]; exact if_neg hv
    have hinj : Function.Injective g := by
      intro a b hab
      by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
      · rw [hgR a ha, hgR b hb] at hab
        have h1 := hE.2.2 (mem_coe.2 (hf a ha).2) (mem_coe.2 (hf b hb).2) hab
        exact congrArg Prod.fst h1
      · rw [hgR a ha, hgn b hb] at hab
        exact absurd (hab ▸ (hf a ha).1) hb
      · rw [hgn a ha, hgR b hb] at hab
        exact absurd (hab ▸ (hf b hb).1) ha
      · rwa [hgn a ha, hgn b hb] at hab
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), ?_, fun v hv => ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, fun v hv => hgn v hv⟩
    · change (v, g v) ∈ E
      rw [hgR v hv]
      exact (hf v hv).2
  unfold cyc
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  refine ⟨h1, h2, fun v hv => ?_⟩
  by_contra hc
  have h3 := (mem_filter.1 h1).2 _ hc
  rw [hex.choose.injective h3] at hc
  exact hc hv

lemma cyc_unique {E : Finset (Fin N × Fin N)} (hE : PInj E) {R : Finset (Fin N)} (hR : Closed E R)
    {σ : Perm (Fin N)} (hσ : σ ∈ permsOn R) (h : ∀ v ∈ R, (v, σ v) ∈ E) : σ = cyc E R := by
  obtain ⟨h1, h2, -⟩ := cyc_spec hE hR
  refine Equiv.ext fun v => ?_
  by_cases hv : v ∈ R
  · have := hE.2.1 (mem_coe.2 (h v hv)) (mem_coe.2 (h2 v hv)) rfl
    exact congrArg Prod.snd this
  · rw [(mem_filter.1 hσ).2 v hv, (mem_filter.1 h1).2 v hv]

lemma closed_empty (E : Finset (Fin N × Fin N)) : Closed E ∅ := by intro v hv; simp at hv

lemma Closed.union {E : Finset (Fin N × Fin N)} {R C : Finset (Fin N)} (hR : Closed E R) (hC : Closed E C) :
    Closed E (R ∪ C) := by
  intro v hv
  rcases mem_union.1 hv with h | h
  · obtain ⟨w, hw, he⟩ := hR v h; exact ⟨w, mem_union_left _ hw, he⟩
  · obtain ⟨w, hw, he⟩ := hC v h; exact ⟨w, mem_union_right _ hw, he⟩

lemma Closed.inter {E : Finset (Fin N × Fin N)} (hE : PInj E) {R C : Finset (Fin N)} (hR : Closed E R)
    (hC : Closed E C) : Closed E (R ∩ C) := by
  intro v hv
  obtain ⟨h1, h2⟩ := mem_inter.1 hv
  obtain ⟨w, hw, he⟩ := hR v h1
  obtain ⟨w', hw', he'⟩ := hC v h2
  have : w = w' := congrArg Prod.snd (hE.2.1 (mem_coe.2 he) (mem_coe.2 he') rfl)
  exact ⟨w, mem_inter.2 ⟨hw, this ▸ hw'⟩, he⟩

/-- The images of a closed set cover it. -/
lemma cyc_surj {E : Finset (Fin N × Fin N)} (hE : PInj E) {R : Finset (Fin N)} (hR : Closed E R) {w : Fin N}
    (hw : w ∈ R) : ∃ v ∈ R, cyc E R v = w := by
  obtain ⟨h1, -, -⟩ := cyc_spec hE hR
  refine ⟨(cyc E R).symm w, ?_, apply_symm_apply _ _⟩
  by_contra hc
  have h2 := (mem_filter.1 h1).2 _ hc
  rw [apply_symm_apply] at h2
  exact hc (h2 ▸ hw)

lemma Closed.sdiff {E : Finset (Fin N × Fin N)} (hE : PInj E) {R C : Finset (Fin N)} (hR : Closed E R)
    (hC : Closed E C) : Closed E (R \ C) := by
  intro v hv
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
  obtain ⟨w, hw, he⟩ := hR v h1
  refine ⟨w, mem_sdiff.2 ⟨hw, fun hwC => h2 ?_⟩, he⟩
  obtain ⟨u, hu, hc⟩ := cyc_surj hE hC hwC
  have he' := (cyc_spec hE hC).2.1 u hu
  rw [hc] at he'
  have : v = u := congrArg Prod.fst (hE.2.2 (mem_coe.2 he) (mem_coe.2 he') rfl)
  rwa [this]

lemma cyc_union {E : Finset (Fin N × Fin N)} (hE : PInj E) {R C : Finset (Fin N)} (hR : Closed E R)
    (hC : Closed E C) (hd : Disjoint R C) : cyc E (R ∪ C) = cyc E R * cyc E C := by
  symm
  obtain ⟨r1, r2, r3⟩ := cyc_spec hE hR
  obtain ⟨c1, c2, c3⟩ := cyc_spec hE hC
  have hr := (mem_filter.1 r1).2
  have hc := (mem_filter.1 c1).2
  have key : ∀ v ∈ C, (cyc E R * cyc E C) v = cyc E C v := fun v hv => by
    rw [Perm.mul_apply, hr _ (disjoint_right.1 hd (c3 v hv))]
  have key' : ∀ v ∉ C, (cyc E R * cyc E C) v = cyc E R v := fun v hv => by
    rw [Perm.mul_apply, hc v hv]
  refine cyc_unique hE (hR.union hC) (mem_filter.2 ⟨mem_univ _, fun v hv => ?_⟩) fun v hv => ?_
  · rw [mem_union, not_or] at hv
    rw [key' v hv.2, hr v hv.1]
  · rcases mem_union.1 hv with h | h
    · rw [key' v (disjoint_left.1 hd h)]; exact r2 v h
    · rw [key v h]; exact c2 v h

/-- The sign of a minimal closed set. -/
lemma sign_min {E : Finset (Fin N × Fin N)} (hE : PInj E) {C : Finset (Fin N)} (hC : Closed E C)
    (hne : C.Nonempty) (hmin : ∀ D ⊆ C, Closed E D → D.Nonempty → D = C) :
    (-1 : ℂ) ^ C.card * (Perm.sign (cyc E C) : ℂ) = -1 := by
  obtain ⟨c1, c2, c3⟩ := cyc_spec hE hC
  set σ := cyc E C with hσ
  have hc := (mem_filter.1 c1).2
  have hmv : ∀ v ∈ C, σ v ≠ v := fun v hv h => by
    have := c2 v hv
    exact hE.1 _ this h.symm
  have hsupp : σ.support = C := by
    ext v
    rw [Perm.mem_support]
    exact ⟨fun h => by_contra fun hv => h (hc v hv), hmv v⟩
  have hcyc : σ.IsCycle := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hmv x hx, fun y hy => ?_⟩
    have hy' : y ∈ C := by
      by_contra h
      exact hy (hc y h)
    set D := C.filter fun z => σ.SameCycle x z with hD
    have hDc : Closed E D := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact ⟨σ v, mem_filter.2 ⟨c3 v h1, Perm.sameCycle_apply_right.2 h2⟩, c2 v h1⟩
    have hDC := hmin D (filter_subset _ _) hDc ⟨x, mem_filter.2 ⟨hx, Perm.SameCycle.refl _ _⟩⟩
    rw [← hDC] at hy'
    exact (mem_filter.1 hy').2
  rw [hcyc.sign, hsupp]
  push_cast
  rw [mul_neg, ← mul_pow]
  norm_num

/-- The signed sum over the closed sets of a partial injection. -/
lemma sum_closed_sets {E : Finset (Fin N × Fin N)} (hE : PInj E) :
    ∑ R ∈ univ.filter (Closed E), (-1 : ℂ) ^ R.card * (Perm.sign (cyc E R) : ℂ) =
      if ∀ R, Closed E R → R = ∅ then 1 else 0 := by
  split_ifs with h
  · have : univ.filter (Closed E) = {∅} := by
      ext R
      rw [mem_filter, mem_singleton]
      exact ⟨fun hR => h R hR.2, fun hR => ⟨mem_univ _, hR ▸ closed_empty E⟩⟩
    rw [this, sum_singleton, card_empty, pow_zero, one_mul]
    have h1 : cyc E ∅ = 1 := (cyc_unique hE (closed_empty E)
      (mem_filter.2 ⟨mem_univ _, fun v _ => rfl⟩) fun v hv => by simp at hv).symm
    rw [h1, map_one, Units.val_one, Int.cast_one]
  · simp only [not_forall] at h
    obtain ⟨R0, hR0, hR0ne⟩ := h
    set F := univ.filter fun C : Finset (Fin N) => Closed E C ∧ C.Nonempty with hF
    have hFne : F.Nonempty := ⟨R0, mem_filter.2 ⟨mem_univ _, hR0, nonempty_iff_ne_empty.2 hR0ne⟩⟩
    obtain ⟨C, hCF, hCmin⟩ := F.exists_min_image card hFne
    obtain ⟨-, hC, hCne⟩ := mem_filter.1 hCF
    have hmin : ∀ D ⊆ C, Closed E D → D.Nonempty → D = C := fun D hD hDc hDne =>
      eq_of_subset_of_card_le hD (hCmin D (mem_filter.2 ⟨mem_univ _, hDc, hDne⟩))
    have hsplit : ∀ R, Closed E R → C ⊆ R ∨ Disjoint C R := by
      intro R hR
      rcases (R ∩ C).eq_empty_or_nonempty with h | h
      · right
        rw [disjoint_comm, disjoint_iff_inter_eq_empty]
        exact h
      · left
        have := hmin _ inter_subset_right (hR.inter hE hC) h
        rw [← this]
        exact inter_subset_left
    set f : Finset (Fin N) → ℂ := fun R => (-1 : ℂ) ^ R.card * (Perm.sign (cyc E R) : ℂ) with hf
    have hmul : ∀ R, Closed E R → Disjoint R C → f (R ∪ C) = -f R := by
      intro R hR hd
      simp only [hf]
      rw [card_union_of_disjoint hd, cyc_union hE hR hC hd, map_mul, Units.val_mul, Int.cast_mul, pow_add]
      linear_combination ((-1 : ℂ) ^ R.card * (Perm.sign (cyc E R) : ℂ)) * sign_min hE hC hCne hmin
    set A := (univ.filter (Closed E)).filter fun R => Disjoint R C with hA
    have hB : (univ.filter (Closed E)).filter (fun R => ¬Disjoint R C) = A.image fun R => R ∪ C := by
      ext R
      rw [mem_filter, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨-, hR⟩, hnd⟩
        have hCR : C ⊆ R := (hsplit R hR).resolve_right fun h => hnd h.symm
        refine ⟨R \ C, ?_, sdiff_union_of_subset hCR⟩
        rw [hA, mem_filter, mem_filter]
        exact ⟨⟨mem_univ _, hR.sdiff hE hC⟩, sdiff_disjoint⟩
      · rintro ⟨R', hR', rfl⟩
        rw [hA, mem_filter, mem_filter] at hR'
        refine ⟨⟨mem_univ _, hR'.1.2.union hC⟩, fun h => ?_⟩
        obtain ⟨x, hx⟩ := hCne
        exact disjoint_left.1 h (mem_union_right _ hx) hx
    have hinj : Set.InjOn (fun R => R ∪ C) (A : Set (Finset (Fin N))) := by
      intro a ha b hb hab
      have ha' := (mem_filter.1 (mem_coe.1 ha)).2
      have hb' := (mem_filter.1 (mem_coe.1 hb)).2
      have := congrArg (fun X => X \ C) hab
      simpa only [union_sdiff_right, sdiff_eq_self_of_disjoint ha', sdiff_eq_self_of_disjoint hb'] using this
    have h1 : ∑ R ∈ A, f (R ∪ C) = -∑ R ∈ A, f R := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun R hR => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hR
      exact hmul R (mem_filter.1 h1).2 h2
    rw [← sum_filter_add_sum_filter_not (univ.filter (Closed E)) fun R => Disjoint R C, hB, sum_image hinj,
      ← hA, h1, add_neg_cancel]

/-- `∑_R det (-Ω_R) PI(V ∖ R)` is the sum over the partial injections without cycle. -/
lemma sum_det_PI_arcs (Ω : Matrix (Fin N) (Fin N) ℂ) (hd : ∀ v, Ω v v = 0) :
    ∑ R : Finset (Fin N), (Matrix.of fun i j : R => -Ω i.1 j.1).det * PI Ω Rᶜ =
      ∑ E ∈ (arcsIn univ).filter (fun E => ∀ R, Closed E R → R = ∅), ∏ q ∈ E, Ω q.1 q.2 := by
  -- the triples `(R, σ, D)`
  set A : Finset (Σ _ : Finset (Fin N), Perm (Fin N) × Finset (Fin N × Fin N)) :=
    univ.sigma fun R => ((permsOn R).filter fun σ => ∀ v ∈ R, σ v ≠ v) ×ˢ arcsIn Rᶜ with hA
  set B : Finset (Σ _ : Finset (Fin N × Fin N), Finset (Fin N)) :=
    (arcsIn univ).sigma fun E => univ.filter (Closed E) with hB
  have h1 : ∑ R : Finset (Fin N), (Matrix.of fun i j : R => -Ω i.1 j.1).det * PI Ω Rᶜ =
      ∑ x ∈ A, ((-1 : ℂ) ^ x.1.card * (Perm.sign x.2.1 : ℂ) * ∏ v ∈ x.1, Ω v (x.2.1 v)) *
        ∏ q ∈ x.2.2, Ω q.1 q.2 := by
    rw [hA, sum_sigma]
    refine sum_congr rfl fun R _ => ?_
    have e : (Matrix.of fun i j : R => -Ω i.1 j.1).det =
        ∑ σ ∈ (permsOn R).filter (fun σ => ∀ v ∈ R, σ v ≠ v),
          (-1 : ℂ) ^ R.card * (Perm.sign σ : ℂ) * ∏ v ∈ R, Ω v (σ v) := by
      have h := det_block (-Ω) R
      simp only [Matrix.neg_apply] at h
      rw [h]
      symm
      rw [sum_filter_of_ne]
      · refine sum_congr rfl fun σ _ => ?_
        rw [prod_neg]
        ring
      · intro σ _ hne v hv hσ
        apply hne
        rw [prod_eq_zero hv (by rw [hσ, hd]), mul_zero]
    rw [e, PI, sum_mul_sum, sum_product]
  have h2 : ∑ x ∈ A, ((-1 : ℂ) ^ x.1.card * (Perm.sign x.2.1 : ℂ) * ∏ v ∈ x.1, Ω v (x.2.1 v)) *
        ∏ q ∈ x.2.2, Ω q.1 q.2 =
      ∑ y ∈ B, (∏ q ∈ y.1, Ω q.1 q.2) * ((-1 : ℂ) ^ y.2.card * (Perm.sign (cyc y.1 y.2) : ℂ)) := by
    set gr : Finset (Fin N) → Perm (Fin N) → Finset (Fin N × Fin N) :=
      fun R σ => R.image fun v => (v, σ v) with hgr
    have hinjgr : ∀ (R : Finset (Fin N)) (σ : Perm (Fin N)), Set.InjOn (fun v => (v, σ v)) (R : Set (Fin N)) :=
      fun R σ a _ b _ h => (Prod.mk.inj h).1
    have facts : ∀ x ∈ A, x.2.1 ∈ permsOn x.1 ∧ (∀ v ∈ x.1, x.2.1 v ≠ v) ∧ (∀ v ∈ x.1, x.2.1 v ∈ x.1) ∧
        (∀ q ∈ x.2.2, q.1 ∉ x.1 ∧ q.2 ∉ x.1) ∧ PInj x.2.2 ∧ Disjoint (gr x.1 x.2.1) x.2.2 ∧
        PInj (gr x.1 x.2.1 ∪ x.2.2) ∧ Closed (gr x.1 x.2.1 ∪ x.2.2) x.1 ∧
        cyc (gr x.1 x.2.1 ∪ x.2.2) x.1 = x.2.1 := by
      rintro ⟨R, σ, D⟩ hx
      rw [hA, mem_sigma, mem_product, mem_filter, mem_arcsIn] at hx
      obtain ⟨-, ⟨hσ, hne⟩, hD, hDP⟩ := hx
      dsimp only at hσ hne hD hDP ⊢
      have hfix := (mem_filter.1 hσ).2
      have hmem : ∀ v ∈ R, σ v ∈ R := fun v hv => by
        by_contra hc
        have := σ.injective (hfix _ hc)
        rw [this] at hc
        exact hc hv
      have hD' : ∀ q ∈ D, q.1 ∉ R ∧ q.2 ∉ R := fun q hq =>
        ⟨mem_compl.1 (hD q hq).1, mem_compl.1 (hD q hq).2⟩
      have hg : ∀ q ∈ gr R σ, q.1 ∈ R ∧ q.2 = σ q.1 := by
        intro q hq
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hq
        exact ⟨hv, rfl⟩
      have hdisj : Disjoint (gr R σ) D := disjoint_left.2 fun q hq hq' => (hD' q hq').1 (hg q hq).1
      have hP : PInj (gr R σ ∪ D) := by
        refine ⟨fun q hq => ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
        · rcases mem_union.1 hq with h | h
          · rw [(hg q h).2]; exact (hne _ (hg q h).1).symm
          · exact hDP.1 q h
        · rcases mem_union.1 (mem_coe.1 ha) with h | h <;> rcases mem_union.1 (mem_coe.1 hb) with h' | h'
          · exact Prod.ext hab (by rw [(hg a h).2, (hg b h').2, hab])
          · exact absurd (hab ▸ (hg a h).1) (hD' b h').1
          · exact absurd (hab ▸ (hg b h').1) (hD' a h).1
          · exact hDP.2.1 (mem_coe.2 h) (mem_coe.2 h') hab
        · rcases mem_union.1 (mem_coe.1 ha) with h | h <;> rcases mem_union.1 (mem_coe.1 hb) with h' | h'
          · refine Prod.ext (σ.injective ?_) hab
            rw [← (hg a h).2, ← (hg b h').2, hab]
          · exact absurd (hab ▸ (hg a h).2 ▸ hmem _ (hg a h).1) (hD' b h').2
          · exact absurd (hab ▸ (hg b h').2 ▸ hmem _ (hg b h').1) (hD' a h).2
          · exact hDP.2.2 (mem_coe.2 h) (mem_coe.2 h') hab
      have hC : Closed (gr R σ ∪ D) R := fun v hv =>
        ⟨σ v, hmem v hv, mem_union_left _ (mem_image.2 ⟨v, hv, rfl⟩)⟩
      refine ⟨hσ, hne, hmem, hD', hDP, hdisj, hP, hC, ?_⟩
      exact (cyc_unique hP hC hσ fun v hv => mem_union_left _ (mem_image.2 ⟨v, hv, rfl⟩)).symm
    refine sum_bij (fun x _ => (⟨gr x.1 x.2.1 ∪ x.2.2, x.1⟩ : Σ _ : Finset (Fin N × Fin N), Finset (Fin N)))
      (fun x hx => ?_) (fun x hx y hy h => ?_) (fun y hy => ?_) fun x hx => ?_
    · obtain ⟨-, -, -, -, -, -, hP, hC, -⟩ := facts x hx
      rw [hB, mem_sigma, mem_arcsIn, mem_filter]
      exact ⟨⟨fun q _ => ⟨mem_univ _, mem_univ _⟩, hP⟩, mem_univ _, hC⟩
    · obtain ⟨-, -, -, -, -, dx, -, -, cx⟩ := facts x hx
      obtain ⟨-, -, -, -, -, dy, -, -, cy⟩ := facts y hy
      obtain ⟨R, σ, D⟩ := x
      obtain ⟨R', σ', D'⟩ := y
      rw [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨hE, hR⟩ := h
      dsimp only at hE hR cx cy dx dy
      subst hR
      have hσ : σ = σ' := by rw [← cx, ← cy, hE]
      subst hσ
      have hD : D = D' := by
        have := congrArg (fun X => X \ gr R σ) hE
        simpa only [union_sdiff_cancel_left dx, union_sdiff_cancel_left dy] using this
      rw [hD]
    · obtain ⟨E, R⟩ := y
      rw [hB, mem_sigma, mem_arcsIn, mem_filter] at hy
      obtain ⟨⟨-, hE⟩, -, hR⟩ := hy
      dsimp only at hE hR
      obtain ⟨c1, c2, c3⟩ := cyc_spec hE hR
      set σ := cyc E R with hσ
      have hsub : gr R σ ⊆ E := fun q hq => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hq
        exact c2 v hv
      have hD : E \ gr R σ ∈ arcsIn Rᶜ := by
        rw [mem_arcsIn]
        refine ⟨fun q hq => ?_, hE.mono sdiff_subset⟩
        obtain ⟨hqE, hqn⟩ := mem_sdiff.1 hq
        have h1 : q.1 ∉ R := by
          intro h1
          refine hqn (mem_image.2 ⟨q.1, h1, ?_⟩)
          exact hE.2.1 (mem_coe.2 (c2 _ h1)) (mem_coe.2 hqE) rfl
        refine ⟨mem_compl.2 h1, mem_compl.2 fun h2 => h1 ?_⟩
        obtain ⟨u, hu, hu'⟩ := cyc_surj hE hR h2
        have he := c2 u hu
        rw [← hσ] at hu'
        rw [hu'] at he
        have : q = (u, q.2) := hE.2.2 (mem_coe.2 hqE) (mem_coe.2 he) rfl
        rw [congrArg Prod.fst this]
        exact hu
      refine ⟨⟨R, σ, E \ gr R σ⟩, ?_, ?_⟩
      · rw [hA, mem_sigma, mem_product, mem_filter]
        refine ⟨mem_univ _, ⟨c1, fun v hv h => ?_⟩, hD⟩
        exact hE.1 _ (c2 v hv) h.symm
      · rw [Sigma.mk.injEq, heq_eq_eq]
        exact ⟨union_sdiff_of_subset hsub, rfl⟩
    · obtain ⟨-, -, -, -, -, dx, -, -, cx⟩ := facts x hx
      dsimp only
      rw [prod_union dx, cx, hgr]
      dsimp only
      rw [prod_image (hinjgr _ _)]
      ring
  rw [h1, h2, hB, sum_sigma, sum_filter]
  refine sum_congr rfl fun E hE => ?_
  dsimp only
  rw [← mul_sum, sum_closed_sets (mem_arcsIn.1 hE).2, mul_ite, mul_one, mul_zero]

/-! ## The orientations of a linear forest -/

/-- The edge of an arc. -/
def und (q : Fin N × Fin N) : Fin N × Fin N := if q.1 < q.2 then q else q.swap

lemma und_swap {q : Fin N × Fin N} (h : q.1 ≠ q.2) : und q.swap = und q := by
  unfold und
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [if_neg (show ¬q.swap.1 < q.swap.2 from lt_asymm h'), if_pos h', Prod.swap_swap]
  · rw [if_pos (show q.swap.1 < q.swap.2 from h'), if_neg (lt_asymm h')]

lemma und_eq_iff {q r : Fin N × Fin N} : und q = und r ↔ q = r ∨ q = r.swap := by
  obtain ⟨a, b⟩ := q
  obtain ⟨c, d⟩ := r
  unfold und
  dsimp only [Prod.swap_prod_mk]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- The partial injections without cycle. -/
def acArcs : Finset (Finset (Fin N × Fin N)) := (arcsIn univ).filter fun E => ∀ R, Closed E R → R = ∅

lemma mem_acArcs {E : Finset (Fin N × Fin N)} : E ∈ acArcs ↔ PInj E ∧ ∀ R, Closed E R → R = ∅ := by
  unfold acArcs
  rw [mem_filter, mem_arcsIn]
  simp

/-- The orientations without cycle of the edges `S`. -/
def orient (S : Finset (Fin N × Fin N)) : Finset (Finset (Fin N × Fin N)) :=
  acArcs.filter fun E => E.image und = S

lemma und_injOn {E : Finset (Fin N × Fin N)} (h : E ∈ acArcs) : Set.InjOn und (E : Set (Fin N × Fin N)) := by
  obtain ⟨hP, hac⟩ := mem_acArcs.1 h
  intro a ha b hb hab
  rcases und_eq_iff.1 hab with h | h
  · exact h
  exfalso
  have hne : b.1 ≠ b.2 := hP.1 b (mem_coe.1 hb)
  have h1 : Closed E {b.1, b.2} := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · refine ⟨b.2, mem_insert_of_mem (mem_singleton_self _), mem_coe.1 hb⟩
    · rw [mem_singleton] at hv
      subst hv
      refine ⟨b.1, mem_insert_self _ _, ?_⟩
      rw [h] at ha
      exact mem_coe.1 ha
  have := hac _ h1
  exact (insert_ne_empty _ _) this

/-- The underlying edges of an arc set without cycle form a linear forest. -/
lemma und_image_LF {E : Finset (Fin N × Fin N)} (h : E ∈ acArcs) : E.image und ∈ LF N := by
  obtain ⟨hP, hac⟩ := mem_acArcs.1 h
  set S := E.image und with hS
  have hsub : S ⊆ edgePairs (⊤ : SimpleGraph (Fin N)) := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
    rw [mem_top]
    unfold und
    split_ifs with h'
    · exact h'
    · exact lt_of_le_of_ne (not_lt.1 h') (hP.1 a ha).symm
  have hadj : ∀ u v, (grS S).Adj u v ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
    intro u v
    rw [grS_adj hsub]
    constructor
    · intro h
      have key : ∀ a b : Fin N, (a, b) ∈ S → (a, b) ∈ E ∨ (b, a) ∈ E := by
        intro a b hab
        obtain ⟨c, hc, hcu⟩ := mem_image.1 hab
        unfold und at hcu
        split_ifs at hcu
        · exact Or.inl (hcu ▸ hc)
        · right
          have : c = (b, a) := by rw [← Prod.swap_swap c, hcu]; rfl
          exact this ▸ hc
      rcases h with h | h
      · exact key u v h
      · exact (key v u h).symm
    · intro h
      have key : ∀ a b : Fin N, (a, b) ∈ E → (a, b) ∈ S ∨ (b, a) ∈ S := by
        intro a b hab
        have h1 : und (a, b) ∈ S := mem_image_of_mem _ hab
        unfold und at h1
        split_ifs at h1
        exacts [Or.inl h1, Or.inr h1]
      rcases h with h | h
      · exact key u v h
      · exact (key v u h).symm
  refine mem_LF.2 ⟨hsub, ?_, fun v => ?_⟩
  · intro u c hcyc
    set T : Finset (Fin N) := c.support.toFinset with hT
    have hTne : T.Nonempty := ⟨u, List.mem_toFinset.2 c.start_mem_support⟩
    have htwo : ∀ v ∈ T, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ (grS S).Adj v a ∧ (grS S).Adj v b := by
      intro v hv
      have hv' := List.mem_toFinset.1 hv
      have h3 := hcyc.ncard_neighborSet_toSubgraph_eq_two hv'
      obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.1 h3
      have ha : c.toSubgraph.Adj v a := by
        change a ∈ c.toSubgraph.neighborSet v
        rw [he]; exact Set.mem_insert _ _
      have hb : c.toSubgraph.Adj v b := by
        change b ∈ c.toSubgraph.neighborSet v
        rw [he]; exact Set.mem_insert_of_mem _ rfl
      refine ⟨a, ?_, b, ?_, hab, c.toSubgraph.adj_sub ha, c.toSubgraph.adj_sub hb⟩
      · exact List.mem_toFinset.2 (c.mem_verts_toSubgraph.1 (c.toSubgraph.edge_vert ha.symm))
      · exact List.mem_toFinset.2 (c.mem_verts_toSubgraph.1 (c.toSubgraph.edge_vert hb.symm))
    -- every vertex of the cycle has an outgoing arc in the cycle
    set X := E.filter fun q => q.1 ∈ T ∧ q.2 ∈ T with hX
    have hXE : X ⊆ E := filter_subset _ _
    have hfst : (X.image Prod.fst).card = X.card := card_image_of_injOn (hP.2.1.mono (coe_subset.2 hXE))
    have hsnd : (X.image Prod.snd).card = X.card := card_image_of_injOn (hP.2.2.mono (coe_subset.2 hXE))
    have hfT : X.image Prod.fst ⊆ T := fun v hv => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
      exact (mem_filter.1 hq).2.1
    have hsT : X.image Prod.snd ⊆ T := fun v hv => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
      exact (mem_filter.1 hq).2.2
    have hsum : 2 * T.card ≤ (X.image Prod.fst).card + (X.image Prod.snd).card := by
      have e : ∀ v ∈ T, 2 ≤ (if v ∈ X.image Prod.fst then 1 else 0) +
          (if v ∈ X.image Prod.snd then 1 else 0) := by
        intro v hv
        obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := htwo v hv
        have out : ∀ a ∈ T, (v, a) ∈ E → v ∈ X.image Prod.fst := fun a ha h =>
          mem_image.2 ⟨(v, a), mem_filter.2 ⟨h, hv, ha⟩, rfl⟩
        have inn : ∀ a ∈ T, (a, v) ∈ E → v ∈ X.image Prod.snd := fun a ha h =>
          mem_image.2 ⟨(a, v), mem_filter.2 ⟨h, ha, hv⟩, rfl⟩
        have : v ∈ X.image Prod.fst ∧ v ∈ X.image Prod.snd := by
          rcases (hadj v a).1 h1 with h1 | h1 <;> rcases (hadj v b).1 h2 with h2 | h2
          · exact absurd (congrArg Prod.snd (hP.2.1 (mem_coe.2 h1) (mem_coe.2 h2) rfl)) hab
          · exact ⟨out a ha h1, inn b hb h2⟩
          · exact ⟨out b hb h2, inn a ha h1⟩
          · exact absurd (congrArg Prod.fst (hP.2.2 (mem_coe.2 h1) (mem_coe.2 h2) rfl)) hab
        rw [if_pos this.1, if_pos this.2]
      have h := sum_le_sum e
      rw [sum_const, smul_eq_mul, sum_add_distrib, sum_boole, sum_boole, filter_mem_eq_inter,
        filter_mem_eq_inter, inter_eq_right.2 hfT, inter_eq_right.2 hsT] at h
      simpa [mul_comm] using h
    have hfeq : X.image Prod.fst = T := eq_of_subset_of_card_le hfT (by
      have := card_le_card hsT
      omega)
    have hcl : Closed E T := by
      intro v hv
      rw [← hfeq] at hv
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
      exact ⟨q.2, h3, h1⟩
    exact hTne.ne_empty (hac _ hcl)
  · unfold Forest.dg
    have h1 : univ.filter ((grS S).Adj v) ⊆
        (E.filter fun q => q.1 = v).image Prod.snd ∪ (E.filter fun q => q.2 = v).image Prod.fst := by
      intro w hw
      rcases (hadj v w).1 (mem_filter.1 hw).2 with h | h
      · exact mem_union_left _ (mem_image.2 ⟨(v, w), mem_filter.2 ⟨h, rfl⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.2 ⟨(w, v), mem_filter.2 ⟨h, rfl⟩, rfl⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    have a1 : (E.filter fun q => q.1 = v).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
      exact hP.2.1 (mem_coe.2 ha1) (mem_coe.2 hb1) (ha2.trans hb2.symm)
    have a2 : (E.filter fun q => q.2 = v).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
      exact hP.2.2 (mem_coe.2 ha1) (mem_coe.2 hb1) (ha2.trans hb2.symm)
    exact add_le_add (card_image_le.trans a1) (card_image_le.trans a2)

/-- A nonempty linear forest has a vertex of degree one. -/
lemma exists_leaf {S : Finset (Fin N × Fin N)} (hS : S ∈ LF N) (hne : S.Nonempty) :
    ∃ u, Forest.dg (grS S) u = 1 := by
  obtain ⟨hsub, hac, h2⟩ := mem_LF.1 hS
  by_contra h
  simp only [not_exists] at h
  set T := univ.filter fun v => 0 < Forest.dg (grS S) v with hT
  obtain ⟨q, hq⟩ := hne
  have hqa : (grS S).Adj q.1 q.2 := (grS_adj hsub _ _).2 (Or.inl hq)
  have hpos : ∀ a b, (grS S).Adj a b → 0 < Forest.dg (grS S) a := fun a b hab => Forest.dg_pos.2 ⟨b, hab⟩
  refine Forest.no_core hac T ⟨q.1, mem_filter.2 ⟨mem_univ _, hpos _ _ hqa⟩⟩ fun v hv => ?_
  have hv' := (mem_filter.1 hv).2
  have h3 : (univ.filter ((grS S).Adj v)).card = 2 := by
    have := h v
    have := h2 v
    unfold Forest.dg at *
    omega
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 h3
  have ha : (grS S).Adj v a := by
    have : a ∈ univ.filter ((grS S).Adj v) := by rw [he]; exact mem_insert_self _ _
    exact (mem_filter.1 this).2
  have hb : (grS S).Adj v b := by
    have : b ∈ univ.filter ((grS S).Adj v) := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact (mem_filter.1 this).2
  exact ⟨a, mem_filter.2 ⟨mem_univ _, hpos _ _ ha.symm⟩, b, mem_filter.2 ⟨mem_univ _, hpos _ _ hb.symm⟩,
    hab, ha, hb⟩

/-- Adding a pendant arc keeps a partial injection without cycle. -/
lemma insert_acArcs {E : Finset (Fin N × Fin N)} (hE : E ∈ acArcs) {a b : Fin N} (hab : a ≠ b)
    (h1 : ∀ q ∈ E, q.1 ≠ a) (h2 : ∀ q ∈ E, q.2 ≠ b)
    (h3 : (∀ q ∈ E, q.1 ≠ b) ∨ ∀ q ∈ E, q.2 ≠ a) : insert (a, b) E ∈ acArcs := by
  obtain ⟨hP, hac⟩ := mem_acArcs.1 hE
  refine mem_acArcs.2 ⟨⟨fun q hq => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩, fun R hR => ?_⟩
  · rcases mem_insert.1 hq with rfl | h
    exacts [hab, hP.1 q h]
  · rcases mem_insert.1 (mem_coe.1 hx) with rfl | hx' <;> rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy'
    · rfl
    · exact absurd hxy.symm (h1 y hy')
    · exact absurd hxy (h1 x hx')
    · exact hP.2.1 (mem_coe.2 hx') (mem_coe.2 hy') hxy
  · rcases mem_insert.1 (mem_coe.1 hx) with rfl | hx' <;> rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy'
    · rfl
    · exact absurd hxy.symm (h2 y hy')
    · exact absurd hxy (h2 x hx')
    · exact hP.2.2 (mem_coe.2 hx') (mem_coe.2 hy') hxy
  · have haR : a ∉ R := by
      intro ha
      have hP' : PInj (insert (a, b) E) := by
        refine ⟨fun q hq => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
        · rcases mem_insert.1 hq with rfl | h
          exacts [hab, hP.1 q h]
        · rcases mem_insert.1 (mem_coe.1 hx) with rfl | hx' <;>
            rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy'
          · rfl
          · exact absurd hxy.symm (h1 y hy')
          · exact absurd hxy (h1 x hx')
          · exact hP.2.1 (mem_coe.2 hx') (mem_coe.2 hy') hxy
        · rcases mem_insert.1 (mem_coe.1 hx) with rfl | hx' <;>
            rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy'
          · rfl
          · exact absurd hxy.symm (h2 y hy')
          · exact absurd hxy (h2 x hx')
          · exact hP.2.2 (mem_coe.2 hx') (mem_coe.2 hy') hxy
      -- `a` has an incoming arc inside `R`, and `b` an outgoing one
      obtain ⟨v, hv, hva⟩ := cyc_surj hP' hR ha
      have hin := (cyc_spec hP' hR).2.1 v hv
      rw [hva] at hin
      have hinE : (v, a) ∈ E := by
        rcases mem_insert.1 hin with h | h
        · exact absurd (Prod.mk.inj h).2 hab
        · exact h
      have hbR : b ∈ R := by
        obtain ⟨w, hw, he⟩ := hR a ha
        rcases mem_insert.1 he with h | h
        · exact (Prod.mk.inj h).2 ▸ hw
        · exact absurd rfl (h1 _ h)
      obtain ⟨w, hw, he⟩ := hR b hbR
      have houtE : (b, w) ∈ E := by
        rcases mem_insert.1 he with h | h
        · exact absurd (Prod.mk.inj h).1 hab.symm
        · exact h
      rcases h3 with h3 | h3
      · exact h3 _ houtE rfl
      · exact h3 _ hinE rfl
    refine hac R fun v hv => ?_
    obtain ⟨w, hw, he⟩ := hR v hv
    rcases mem_insert.1 he with h | h
    · exact absurd ((Prod.mk.inj h).1 ▸ hv) haR
    · exact ⟨w, hw, h⟩

/-- A linear forest has `2^P` orientations. -/
lemma card_orient {S : Finset (Fin N × Fin N)} (hS : S ∈ LF N) : (orient S).card = 2 ^ pathsS S := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have h1 : orient (∅ : Finset (Fin N × Fin N)) = {∅} := by
        ext E
        unfold orient
        rw [mem_filter, mem_singleton, image_eq_empty]
        refine ⟨fun h => h.2, fun h => ⟨mem_acArcs.2 ?_, h⟩⟩
        subst h
        refine ⟨⟨by simp, by simp, by simp⟩, fun R hR => ?_⟩
        refine eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨w, -, hw⟩ := hR v hv
        simp at hw
      have h2 : pathsS (∅ : Finset (Fin N × Fin N)) = 0 := by
        have : Forest.V (grS (∅ : Finset (Fin N × Fin N))) 1 = ∅ := by
          refine eq_empty_of_forall_notMem fun v hv => ?_
          rw [Forest.mem_V] at hv
          have : univ.filter ((grS (∅ : Finset (Fin N × Fin N))).Adj v) = ∅ := by
            refine filter_eq_empty_iff.2 fun w _ => ?_
            rw [grS_adj (empty_subset _)]
            simp
          unfold Forest.dg at hv
          rw [this, card_empty] at hv
          exact zero_ne_one hv
        unfold pathsS
        rw [this, card_empty]
      rw [h1, h2, card_singleton, pow_zero]
    obtain ⟨hsub, hac, hdeg⟩ := mem_LF.1 hS
    obtain ⟨u, hu⟩ := exists_leaf hS hne
    obtain ⟨w, hw⟩ := card_eq_one.1 hu
    have huw : (grS S).Adj u w := by
      have : w ∈ univ.filter ((grS S).Adj u) := by rw [hw]; exact mem_singleton_self _
      exact (mem_filter.1 this).2
    have hnuw : u ≠ w := huw.ne
    set e := und (u, w) with he
    have heS : e ∈ S := by
      rcases (grS_adj hsub _ _).1 huw with h | h
      · have : und (u, w) = (u, w) := by
          unfold und; rw [if_pos (mem_top.1 (hsub h))]
        rw [he, this]; exact h
      · have : und (u, w) = (w, u) := by
          unfold und; rw [if_neg (lt_asymm (mem_top.1 (hsub h)))]; rfl
        rw [he, this]; exact h
    set S' := S.erase e with hS'
    have hss : S' ⊂ S := erase_ssubset heS
    have hsub' : S' ⊆ edgePairs (⊤ : SimpleGraph (Fin N)) := hss.subset.trans hsub
    have hS'S : S = insert e S' := (insert_erase heS).symm
    have hle : grS S' ≤ grS S := fun a b hab => by
      rw [grS_adj hsub] ; rw [grS_adj hsub'] at hab
      exact hab.imp (fun h => hss.subset h) fun h => hss.subset h
    have hS'LF : S' ∈ LF N := mem_LF.2 ⟨hsub', hac.anti hle, fun v => (Forest.dg_mono hle v).trans (hdeg v)⟩
    -- adjacency of `S'`
    have hadj' : ∀ a b, (grS S').Adj a b → und (a, b) ∈ S' := by
      intro a b h
      rcases (grS_adj hsub' _ _).1 h with h | h
      · have : und (a, b) = (a, b) := by unfold und; rw [if_pos (mem_top.1 (hsub' h))]
        rw [this]; exact h
      · have : und (a, b) = (b, a) := by
          unfold und; rw [if_neg (lt_asymm (mem_top.1 (hsub' h)))]; rfl
        rw [this]; exact h
    have huS' : ∀ q ∈ S', q.1 ≠ u ∧ q.2 ≠ u := by
      intro q hq
      have hqa : (grS S).Adj q.1 q.2 := (grS_adj hsub _ _).2 (Or.inl (hss.subset hq))
      have hlt := mem_top.1 (hsub' hq)
      have key : ∀ x, (grS S).Adj u x → x = w := fun x hx => by
        have : x ∈ univ.filter ((grS S).Adj u) := mem_filter.2 ⟨mem_univ _, hx⟩
        rw [hw] at this
        exact mem_singleton.1 this
      constructor
      · intro h
        rw [h] at hqa hlt
        have := key _ hqa
        refine (mem_erase.1 hq).1 ?_
        have e2 : und (u, w) = q := by
          rw [← this, ← h]
          unfold und
          rw [if_pos (h ▸ hlt)]
        exact e2.symm
      · intro h
        rw [h] at hqa hlt
        have := key _ hqa.symm
        refine (mem_erase.1 hq).1 ?_
        have e2 : und (u, w) = q := by
          rw [← this, ← h]
          unfold und
          rw [if_neg (lt_asymm (h ▸ hlt))]
          rfl
        exact e2.symm
    have hgr : grS S = grS S' ⊔ SimpleGraph.edge u w := by
      ext a b
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj, grS_adj hsub, grS_adj hsub']
      have hmem : ∀ a b, (a, b) ∈ S ↔ (a, b) = e ∨ (a, b) ∈ S' := fun a b => by
        conv_lhs => rw [hS'S]
        rw [mem_insert]
      have hcase : ((a, b) = e ∨ (b, a) = e) ↔ ((a = u ∧ b = w ∨ a = w ∧ b = u) ∧ a ≠ b) := by
        rw [he]
        unfold und
        dsimp only [Prod.swap_prod_mk]
        split_ifs <;> simp only [Prod.mk.injEq] <;> omega
      rw [hmem, hmem, ← hcase]
      tauto
    have hn' : ¬(grS S').Adj u w := by
      intro h
      have := hadj' _ _ h
      rw [← he] at this
      exact (mem_erase.1 this).1 rfl
    have hdg : ∀ v, Forest.dg (grS S) v = Forest.dg (grS S') v + if v = u ∨ v = w then 1 else 0 := by
      intro v
      rw [hgr]
      exact Forest.dg_edge hnuw hn' v
    have hdu : Forest.dg (grS S') u = 0 := by
      have := hdg u
      rw [hu, if_pos (Or.inl rfl)] at this
      omega
    have hdw : Forest.dg (grS S') w ≤ 1 := by
      have := hdg w
      rw [if_pos (Or.inr rfl)] at this
      have := hdeg w
      omega
    -- the number of paths
    have hV : ∀ (H : SimpleGraph (Fin N)), (Forest.V H 1).card = ∑ v, if Forest.dg H v = 1 then 1 else 0 := by
      intro H
      unfold Forest.V
      rw [card_filter]
    have hP : pathsS S = pathsS S' + if Forest.dg (grS S') w = 0 then 1 else 0 := by
      have hpar : ∀ X ∈ LF N, (Forest.V (grS X) 1).card = 2 * pathsS X := by
        intro X hX
        obtain ⟨hXs, -, h2⟩ := mem_LF.1 hX
        have h1 := (Forest.counts h2).2
        rw [sum_dg] at h1
        unfold pathsS
        omega
      have key : (Forest.V (grS S) 1).card =
          (Forest.V (grS S') 1).card + if Forest.dg (grS S') w = 0 then 2 else 0 := by
        have e1 : ∀ v, (if Forest.dg (grS S) v = 1 then 1 else 0) +
              (if v = w then (if Forest.dg (grS S') w = 1 then 1 else 0) else 0) =
            (if Forest.dg (grS S') v = 1 then 1 else 0) +
              ((if v = u then 1 else 0) + (if v = w then (if Forest.dg (grS S') w = 0 then 1 else 0) else 0)) := by
          intro v
          rw [hdg v]
          by_cases hvu : v = u
          · subst hvu
            simp [hdu, hnuw]
          by_cases hvw : v = w
          · subst hvw
            rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdw with h | h <;> simp [h, hvu]
          · simp [hvu, hvw]
        have h := sum_congr rfl fun v (_ : v ∈ univ) => e1 v
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ w, sum_ite_eq' univ u,
          sum_ite_eq' univ w] at h
        simp only [mem_univ, if_true] at h
        rw [hV, hV]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdw with h0 | h0 <;> rw [h0] at h ⊢ <;>
          simp only [zero_ne_one, one_ne_zero, if_true, if_false] at h ⊢ <;> omega
      rw [hpar S hS, hpar S' hS'LF] at key
      split_ifs at key ⊢ <;> omega
    -- the orientations
    have hsw : und (w, u) = e := by
      rw [he, show ((w, u) : Fin N × Fin N) = (u, w).swap from rfl]
      exact und_swap hnuw
    have hE' : ∀ E ∈ orient S', (∀ q ∈ E, q.1 ≠ u ∧ q.2 ≠ u) := by
      intro E hE q hq
      obtain ⟨-, himg⟩ := mem_filter.1 hE
      have h1 : und q ∈ S' := himg ▸ mem_image_of_mem _ hq
      have h2 := huS' _ h1
      unfold und at h2
      split_ifs at h2
      exacts [h2, ⟨h2.2, h2.1⟩]
    have hwfree : ∀ E ∈ orient S', (∀ q ∈ E, q.1 ≠ w) ∨ (∀ q ∈ E, q.2 ≠ w) := by
      intro E hE
      obtain ⟨hEa, himg⟩ := mem_filter.1 hE
      obtain ⟨hPE, hacE⟩ := mem_acArcs.1 hEa
      by_contra h
      rw [not_or] at h
      obtain ⟨h1, h2⟩ := h
      simp only [not_forall, not_not] at h1 h2
      obtain ⟨a, ha, haw⟩ := h1
      obtain ⟨b, hb, hbw⟩ := h2
      have adjE : ∀ q ∈ E, (grS S').Adj q.1 q.2 := by
        intro q hq
        have h3 : und q ∈ S' := himg ▸ mem_image_of_mem _ hq
        rw [grS_adj hsub']
        unfold und at h3
        split_ifs at h3
        exacts [Or.inl h3, Or.inr h3]
      have x1 : (grS S').Adj w a.2 := haw ▸ adjE a ha
      have x2 : (grS S').Adj w b.1 := hbw ▸ (adjE b hb).symm
      have hne : a.2 ≠ b.1 := by
        intro h
        have h3 : Closed E {w, a.2} := by
          intro v hv
          rcases mem_insert.1 hv with rfl | hv
          · refine ⟨a.2, mem_insert_of_mem (mem_singleton_self _), ?_⟩
            rw [← haw]; exact ha
          · rw [mem_singleton] at hv
            refine ⟨w, mem_insert_self _ _, ?_⟩
            have : b = (v, w) := Prod.ext (by rw [hv, h]) hbw
            exact this ▸ hb
        exact (insert_ne_empty _ _) (hacE _ h3)
      have : 2 ≤ Forest.dg (grS S') w := by
        unfold Forest.dg
        rw [← card_pair hne]
        refine card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases mem_insert.1 hx with rfl | hx
        · exact x1
        · rw [mem_singleton] at hx; rw [hx]; exact x2
      omega
    -- the extensions of an orientation of `S'`
    set ext : Finset (Fin N × Fin N) → Finset (Finset (Fin N × Fin N)) := fun E =>
      ({(u, w), (w, u)} : Finset (Fin N × Fin N)).filter (fun a => insert a E ∈ acArcs)
        |>.image (fun a => insert a E) with hext
    have hundE : ∀ a ∈ ({(u, w), (w, u)} : Finset (Fin N × Fin N)), und a = e := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact he.symm
      · rw [mem_singleton] at ha; rw [ha]; exact hsw
    have hnotin : ∀ E ∈ orient S', ∀ a ∈ ({(u, w), (w, u)} : Finset (Fin N × Fin N)), a ∉ E := by
      intro E hE a ha haE
      have h1 : und a ∈ S' := (mem_filter.1 hE).2 ▸ mem_image_of_mem _ haE
      rw [hundE a ha] at h1
      exact (mem_erase.1 h1).1 rfl
    have hunion : orient S = (orient S').biUnion ext := by
      ext F
      rw [mem_biUnion]
      constructor
      · intro hF
        obtain ⟨hFa, himg⟩ := mem_filter.1 hF
        have h1 : e ∈ F.image und := himg.symm ▸ heS
        obtain ⟨a, ha, hau⟩ := mem_image.1 h1
        have hamem : a ∈ ({(u, w), (w, u)} : Finset (Fin N × Fin N)) := by
          rcases und_eq_iff.1 (hau.trans he) with h | h
          · rw [h]; exact mem_insert_self _ _
          · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
        have hE : F.erase a ∈ orient S' := by
          refine mem_filter.2 ⟨mem_acArcs.2 ⟨(mem_acArcs.1 hFa).1.mono (erase_subset _ _), fun R hR => ?_⟩, ?_⟩
          · refine (mem_acArcs.1 hFa).2 R fun v hv => ?_
            obtain ⟨x, hx, hxe⟩ := hR v hv
            exact ⟨x, hx, erase_subset _ _ hxe⟩
          · ext y
            rw [mem_image, hS', mem_erase, ← himg, mem_image]
            constructor
            · rintro ⟨x, hx, rfl⟩
              obtain ⟨hxa, hxF⟩ := mem_erase.1 hx
              refine ⟨fun h => hxa ?_, x, hxF, rfl⟩
              exact und_injOn hFa (mem_coe.2 hxF) (mem_coe.2 ha) (h.trans hau.symm)
            · rintro ⟨hne, x, hxF, rfl⟩
              refine ⟨x, mem_erase.2 ⟨fun h => hne (h ▸ hau), hxF⟩, rfl⟩
        refine ⟨F.erase a, hE, ?_⟩
        rw [hext]
        refine mem_image.2 ⟨a, mem_filter.2 ⟨hamem, ?_⟩, insert_erase ha⟩
        rwa [insert_erase ha]
      · rintro ⟨E, hE, hF⟩
        rw [hext] at hF
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hF
        obtain ⟨hau, hac'⟩ := mem_filter.1 ha
        refine mem_filter.2 ⟨hac', ?_⟩
        rw [image_insert, hundE a hau, (mem_filter.1 hE).2, ← hS'S]
    have hdisj : (orient S' : Set (Finset (Fin N × Fin N))).PairwiseDisjoint ext := by
      intro E1 h1 E2 h2 hne
      refine disjoint_left.2 fun F hF1 hF2 => hne ?_
      rw [hext] at hF1 hF2
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hF1
      obtain ⟨b, hb, hab⟩ := mem_image.1 hF2
      have ha' := (mem_filter.1 ha).1
      have hb' := (mem_filter.1 hb).1
      have n1 := hnotin E1 (mem_coe.1 h1) a ha'
      have n2 := hnotin E2 (mem_coe.1 h2) b hb'
      have hab' : a = b := by
        have hb2 : b ∈ insert a E1 := hab ▸ mem_insert_self _ _
        rcases mem_insert.1 hb2 with h | h
        · exact h.symm
        · exact absurd h (hnotin E1 (mem_coe.1 h1) b hb')
      subst hab'
      have := congrArg (fun X => Finset.erase X a) hab
      simpa only [erase_insert n1, erase_insert n2] using this.symm
    have hcard : ∀ E ∈ orient S', (ext E).card = if Forest.dg (grS S') w = 0 then 2 else 1 := by
      intro E hE
      have hEa := (mem_filter.1 hE).1
      have hfree := hE' E hE
      have hinj : Set.InjOn (fun a => insert a E)
          ((({(u, w), (w, u)} : Finset (Fin N × Fin N)).filter fun a => insert a E ∈ acArcs) :
            Set (Fin N × Fin N)) := by
        intro a ha b hb hab
        have ha' := (mem_filter.1 (mem_coe.1 ha)).1
        have hb' := (mem_filter.1 (mem_coe.1 hb)).1
        have hb2 : b ∈ insert a E := by
          have : insert a E = insert b E := hab
          rw [this]; exact mem_insert_self _ _
        rcases mem_insert.1 hb2 with h | h
        · exact h.symm
        · exact absurd h (hnotin E hE b hb')
      rw [hext]
      dsimp only
      rw [card_image_of_injOn hinj]
      have huw1 : (u, w) ≠ (w, u) := fun h => hnuw (Prod.mk.inj h).1
      -- which arcs can be added
      have A1 : (∀ q ∈ E, q.2 ≠ w) → insert (u, w) E ∈ acArcs := fun h =>
        insert_acArcs hEa hnuw (fun q hq => (hfree q hq).1) h (Or.inr fun q hq => (hfree q hq).2)
      have A2 : (∀ q ∈ E, q.1 ≠ w) → insert (w, u) E ∈ acArcs := fun h =>
        insert_acArcs hEa hnuw.symm h (fun q hq => (hfree q hq).2) (Or.inl fun q hq => (hfree q hq).1)
      have B1 : insert (u, w) E ∈ acArcs → ∀ q ∈ E, q.2 ≠ w := by
        intro h q hq hqw
        have := (mem_acArcs.1 h).1.2.2 (mem_coe.2 (mem_insert_of_mem hq))
          (mem_coe.2 (mem_insert_self _ _)) hqw
        exact hnotin E hE (u, w) (mem_insert_self _ _) (this ▸ hq)
      have B2 : insert (w, u) E ∈ acArcs → ∀ q ∈ E, q.1 ≠ w := by
        intro h q hq hqw
        have := (mem_acArcs.1 h).1.2.1 (mem_coe.2 (mem_insert_of_mem hq))
          (mem_coe.2 (mem_insert_self _ _)) hqw
        exact hnotin E hE (w, u) (mem_insert_of_mem (mem_singleton_self _)) (this ▸ hq)
      split_ifs with h0
      · have hiso : ∀ q ∈ E, q.1 ≠ w ∧ q.2 ≠ w := by
          intro q hq
          have h3 : und q ∈ S' := (mem_filter.1 hE).2 ▸ mem_image_of_mem _ hq
          have h4 : ∀ x, ¬(grS S').Adj w x := fun x hx => by
            have := Forest.dg_pos.2 ⟨x, hx⟩
            omega
          have key : ∀ y ∈ S', y.1 ≠ w ∧ y.2 ≠ w := fun y hy => by
            have hya : (grS S').Adj y.1 y.2 := (grS_adj hsub' _ _).2 (Or.inl hy)
            exact ⟨fun h => h4 _ (h ▸ hya), fun h => h4 _ (h ▸ hya.symm)⟩
          have h5 := key _ h3
          unfold und at h5
          split_ifs at h5
          exacts [h5, ⟨h5.2, h5.1⟩]
        rw [filter_true_of_mem, card_pair huw1]
        intro a ha
        rcases mem_insert.1 ha with rfl | ha
        · exact A1 fun q hq => (hiso q hq).2
        · rw [mem_singleton] at ha; rw [ha]; exact A2 fun q hq => (hiso q hq).1
      · -- exactly one direction
        have h1 : Forest.dg (grS S') w = 1 := by omega
        obtain ⟨x, hx⟩ := card_eq_one.1 h1
        have hwx : (grS S').Adj w x := by
          have : x ∈ univ.filter ((grS S').Adj w) := by rw [hx]; exact mem_singleton_self _
          exact (mem_filter.1 this).2
        have harc : (∃ q ∈ E, q.1 = w) ∨ ∃ q ∈ E, q.2 = w := by
          have h3 := hadj' _ _ hwx
          rw [← (mem_filter.1 hE).2, mem_image] at h3
          obtain ⟨q, hq, hqu⟩ := h3
          rcases und_eq_iff.1 hqu with h | h
          · exact Or.inl ⟨q, hq, by rw [h]⟩
          · exact Or.inr ⟨q, hq, by rw [h]; rfl⟩
        rcases harc with ⟨q, hq, hqw⟩ | ⟨q, hq, hqw⟩
        · have h2 : ∀ q ∈ E, q.2 ≠ w := (hwfree E hE).resolve_left fun h => h q hq hqw
          have : ({(u, w), (w, u)} : Finset (Fin N × Fin N)).filter (fun a => insert a E ∈ acArcs) =
              {(u, w)} := by
            ext a
            simp only [mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · rfl
              · exact absurd hqw (B2 h q hq)
            · rintro rfl
              exact ⟨Or.inl rfl, A1 h2⟩
          rw [this, card_singleton]
        · have h2 : ∀ q ∈ E, q.1 ≠ w := (hwfree E hE).resolve_right fun h => h q hq hqw
          have : ({(u, w), (w, u)} : Finset (Fin N × Fin N)).filter (fun a => insert a E ∈ acArcs) =
              {(w, u)} := by
            ext a
            simp only [mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · exact absurd hqw (B1 h q hq)
              · rfl
            · rintro rfl
              exact ⟨Or.inr rfl, A2 h2⟩
          rw [this, card_singleton]
    rw [hunion, card_biUnion hdisj, sum_congr rfl hcard, sum_const, smul_eq_mul, ih S' hss hS'LF, hP]
    split_ifs
    · rw [pow_succ]
    · rw [mul_one, add_zero]

/-- **The expansion over the linear forests.** -/
theorem sum_det_PI (Ω : Matrix (Fin N) (Fin N) ℂ) (hs : ∀ a b, Ω a b = Ω b a) (hd : ∀ v, Ω v v = 0) :
    ∑ R : Finset (Fin N), (Matrix.of fun i j : R => -Ω i.1 j.1).det * PI Ω Rᶜ =
      ∑ S ∈ LF N, 2 ^ pathsS S * ∏ q ∈ S, Ω q.1 q.2 := by
  rw [sum_det_PI_arcs Ω hd]
  change ∑ E ∈ acArcs, ∏ q ∈ E, Ω q.1 q.2 = _
  rw [← sum_fiberwise_of_maps_to (g := fun E => E.image und) (t := LF N) fun E hE => und_image_LF hE]
  refine sum_congr rfl fun S hS => ?_
  have h : ∀ E ∈ orient S, ∏ q ∈ E, Ω q.1 q.2 = ∏ q ∈ S, Ω q.1 q.2 := by
    intro E hE
    obtain ⟨hEa, himg⟩ := mem_filter.1 hE
    rw [← himg, prod_image (und_injOn hEa)]
    refine prod_congr rfl fun q _ => ?_
    unfold und
    split_ifs
    · rfl
    · exact hs _ _
  change ∑ E ∈ orient S, ∏ q ∈ E, Ω q.1 q.2 = _
  rw [sum_congr rfl h, sum_const, card_orient hS, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ## The minors above a set -/

/-- The determinant of a matrix whose rows outside `S` are those of the identity. -/
lemma det_rows (M : Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N)) :
    (Matrix.of fun i j => if i ∈ S then M i j else (1 : Matrix (Fin N) (Fin N) ℂ) i j).det =
      (Matrix.of fun i j : S => M i.1 j.1).det := by
  set A := Matrix.of fun i j => if i ∈ S then M i j else (1 : Matrix (Fin N) (Fin N) ℂ) i j with hA
  rw [← det_submatrix_equiv_self (Equiv.sumCompl fun a => a ∈ S) A]
  have e : A.submatrix (Equiv.sumCompl fun a => a ∈ S) (Equiv.sumCompl fun a => a ∈ S) =
      fromBlocks (Matrix.of fun i j : S => M i.1 j.1)
        (Matrix.of fun (i : S) (j : {a // a ∉ S}) => M i.1 j.1) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [hA, i.2]
    · simp [hA, i.2]
    · have hne : i.1 ≠ j.1 := fun h => i.2 (h ▸ j.2)
      simp [hA, i.2, one_apply_ne hne]
    · have h : A i.1 j.1 = (1 : Matrix (Fin N) (Fin N) ℂ) i.1 j.1 := by rw [hA, of_apply, if_neg i.2]
      rw [submatrix_apply, fromBlocks_apply₂₂]
      refine h.trans ?_
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne fun h' => hij (Subtype.ext h')]
  rw [e, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- `det (M + diag 1_T) = ∑_{S ⊇ Tᶜ} det M_S`. -/
lemma det_add_ind (M : Matrix (Fin N) (Fin N) ℂ) (R : Finset (Fin N)) :
    (M + diagonal fun i => if i ∈ R then 0 else 1).det =
      ∑ S ∈ univ.filter (fun S => R ⊆ S), (Matrix.of fun i j : S => M i.1 j.1).det := by
  set D : Matrix (Fin N) (Fin N) ℂ := diagonal fun i => if i ∈ R then 0 else 1 with hD
  have h := (detRowAlternating : (Fin N → ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ).toMultilinearMap.map_add_univ M D
  change (M + D).det = _ at h
  rw [h, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  change (Matrix.of (S.piecewise M D)).det = _
  split_ifs with hR
  · rw [← det_rows M S]
    congr 1
    ext i j
    by_cases hi : i ∈ S
    · simp only [of_apply, Finset.piecewise, if_pos hi]
    · have : i ∉ R := fun h => hi (hR h)
      simp only [of_apply, Finset.piecewise, if_neg hi, hD, diagonal_apply, if_neg this]
      by_cases hij : i = j
      · rw [if_pos hij, hij, Matrix.one_apply_eq]
      · rw [if_neg hij, Matrix.one_apply_ne hij]
  · obtain ⟨i, hiR, hiS⟩ := not_subset.1 hR
    refine det_eq_zero_of_row_eq_zero i fun j => ?_
    simp [Finset.piecewise, hiS, hD, hiR, diagonal_apply]

/-- **The minors above `R`**, for `K = Ω (1 - Ω)⁻¹`. -/
theorem sum_det_above (Ω K : Matrix (Fin N) (Fin N) ℂ) (hK : (1 - Ω) * (1 + K) = 1) (R : Finset (Fin N)) :
    (1 - Ω).det * ∑ S ∈ univ.filter (fun S => R ⊆ S), (Matrix.of fun i j : S => K i.1 j.1).det =
      (Matrix.of fun i j : R => Ω i.1 j.1).det := by
  set D : Matrix (Fin N) (Fin N) ℂ := diagonal fun i => if i ∈ R then 1 else 0 with hD
  have e1 : K + diagonal (fun i => if i ∈ R then (0 : ℂ) else 1) = (1 + K) - D := by
    have : diagonal (fun i => if i ∈ R then (0 : ℂ) else 1) = 1 - D := by
      rw [hD, ← diagonal_one, diagonal_sub]
      congr 1
      funext i
      split_ifs <;> simp
    rw [this]
    abel
  have e2 : (1 - Ω) * ((1 + K) - D) = (Matrix.of fun i j => if i ∈ R then Ω.transpose i j
      else (1 : Matrix (Fin N) (Fin N) ℂ) i j).transpose := by
    rw [mul_sub, hK]
    ext i j
    rw [Matrix.sub_apply, hD, mul_diagonal, transpose_apply, of_apply]
    by_cases hj : j ∈ R
    · rw [if_pos hj, if_pos hj, mul_one, Matrix.sub_apply, sub_sub_cancel, transpose_apply]
    · rw [if_neg hj, if_neg hj, mul_zero, sub_zero]
      exact (congrFun (congrFun (Matrix.transpose_one (n := Fin N) (α := ℂ)) j) i)
  rw [← det_add_ind, ← det_mul, e1, e2, det_transpose, det_rows, ← det_transpose]
  rfl

end

end HamiltonDecompositions
