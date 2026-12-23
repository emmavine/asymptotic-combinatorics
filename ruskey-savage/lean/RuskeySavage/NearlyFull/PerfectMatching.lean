module

public import RuskeySavage.NearlyFull.Sparse

@[expose] public section

/-!
# Few free edges in one direction, step 4: a perfect matching in a connected union of subcubes

`X` is a connected union of at most `g` subcubes with free directions `J`, and `T` is a small set of special
vertices. A vertex of `X` outside `T` has one copy, a special vertex has at most two. `Al` is the relation
"may be matched": it contains all the edges between two vertices of `X \ T`, and every copy has at least `k`
allowed neighbours in the directions of `J`. If there are as many even copies as odd ones, the copies have a
perfect matching.

Proof by Hall's theorem. A violating set `A` cannot be small, since a small set of vertices contains few
edges. In every subcube the special vertices are few, so `A` occupies almost nothing or almost one half; the
same holds in all subcubes since `X` is connected. If `A` occupies almost one half everywhere, the odd copies
that are not neighbours of `A` form a small violating set, which is impossible.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Combined.FewHoles

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

open Classical in
/-- The hypotheses of the matching theorem. -/
structure Layer (J : Finset (Fin n)) (X T : Finset (V n)) (C : Finset (V n × Bool))
    (Al : V n × Bool → V n × Bool → Prop) (k g τ : ℕ) : Prop where
  flX : ∀ i ∈ J, ∀ v ∈ X, fl i v ∈ X
  conn : ∀ S ⊆ X, S.Nonempty → (∀ v ∈ S, ∀ i, fl i v ∈ X → fl i v ∈ S) → S = X
  reps : ∃ Rep : Finset (V n), Rep.card ≤ g ∧ ∀ v ∈ X, ∃ r ∈ Rep, v ∈ Fink.region J r
  cardT : T.card ≤ τ
  cX : ∀ c ∈ C, c.1 ∈ X
  ext : ∀ v ∈ X, v ∉ T → (v, true) ∈ C ∧ (v, false) ∉ C
  symm : ∀ c c', Al c c' → Al c' c
  adj : ∀ c c', Al c c' → (Q n).Adj c.1 c'.1
  alext : ∀ v ∈ X, ∀ w ∈ X, v ∉ T → w ∉ T → (Q n).Adj v w → Al (v, true) (w, true)
  deg : ∀ c ∈ C, k ≤ (J.filter fun i => ∃ b, (fl i c.1, b) ∈ C ∧ Al c (fl i c.1, b)).card

section Hall

variable {J : Finset (Fin n)} {X T : Finset (V n)} {C : Finset (V n × Bool)}
  {Al : V n × Bool → V n × Bool → Prop} {k g τ : ℕ}

open Classical in
/-- The copies that may be matched with a member of `A`. -/
noncomputable def Nb (C : Finset (V n × Bool)) (Al : V n × Bool → V n × Bool → Prop)
    (A : Finset (V n × Bool)) : Finset (V n × Bool) := C.filter fun c' => ∃ c ∈ A, Al c c'

open Classical in
/-- The non-special vertices of `A`. -/
noncomputable def core (X T : Finset (V n)) (A : Finset (V n × Bool)) : Finset (V n) :=
  X.filter fun v => v ∉ T ∧ (v, true) ∈ A

lemma mem_Nb {A : Finset (V n × Bool)} {c' : V n × Bool} :
    c' ∈ Nb C Al A ↔ c' ∈ C ∧ ∃ c ∈ A, Al c c' := by simp [Nb]

lemma mem_core {A : Finset (V n × Bool)} {v : V n} : v ∈ core X T A ↔ v ∈ X ∧ v ∉ T ∧ (v, true) ∈ A := by
  simp [core]

lemma card_le_two_image (A : Finset (V n × Bool)) : A.card ≤ 2 * (A.image Prod.fst).card := by
  have h : A ⊆ (A.image Prod.fst) ×ˢ (univ : Finset Bool) := fun c hc =>
    mem_product.2 ⟨mem_image_of_mem _ hc, mem_univ _⟩
  refine (card_le_card h).trans_eq ?_
  rw [card_product, card_univ, Fintype.card_bool, mul_comm]

/-- **Small sets**: a violating set is large. -/
lemma small_set (L : Layer J X T C Al k g τ) {A : Finset (V n × Bool)} (hA : A ⊆ C) (hne : A.Nonempty)
    (hv : (Nb C Al A).card ≤ A.card) : (k : ℝ) ≤ 3 * Real.logb 2 (3 * A.card) := by
  classical
  set Ab := A.image Prod.fst with hAb
  set Nbar := (Nb C Al A).image Prod.fst with hNb
  set S := Ab ∪ Nbar with hS
  have h1 : ∀ v ∈ Ab, k ≤ (univ.filter fun i : Fin n => fl i v ∈ S).card := by
    intro v hv
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hv
    refine (L.deg c (hA hc)).trans (card_le_card fun i hi => ?_)
    obtain ⟨-, b, h2, h3⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨mem_univ _, mem_union_right _
      (mem_image.2 ⟨_, mem_Nb.2 ⟨h2, c, hc, h3⟩, rfl⟩)⟩
  have h2 := sparse (subset_union_left : Ab ⊆ S) h1
  have hA2 : A.card ≤ 2 * Ab.card := card_le_two_image A
  have hAb1 : Ab.card ≤ A.card := card_image_le
  have hN1 : Nbar.card ≤ (Nb C Al A).card := card_image_le
  have hS1 : S.card ≤ Ab.card + Nbar.card := card_union_le _ _
  have hS3 : S.card ≤ 3 * Ab.card := by omega
  have hS4 : S.card ≤ 3 * A.card := by omega
  have hpos : 0 < Ab.card := (hne.image _).card_pos
  have hSpos : 0 < S.card := hpos.trans_le (card_le_card subset_union_left)
  have h3 : Real.logb 2 S.card ≤ Real.logb 2 (3 * A.card) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hSpos) (by exact_mod_cast hS4)
  have h4 : 0 ≤ Real.logb 2 (S.card : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hSpos)
  have h5 : (0 : ℝ) < Ab.card := by exact_mod_cast hpos
  have h6 : (S.card : ℝ) ≤ 3 * Ab.card := by exact_mod_cast hS3
  have h7 : (k : ℝ) * Ab.card ≤ (3 * Real.logb 2 (3 * A.card)) * Ab.card := by nlinarith
  exact le_of_mul_le_mul_right h7 h5

lemma region_subset (L : Layer J X T C Al k g τ) {v : V n} (hv : v ∈ X) : Fink.region J v ⊆ X := by
  classical
  suffices h : ∀ (I : Finset (Fin n)), I ⊆ J → ∀ w, w ∈ Fink.region I v → w ∈ X from
    fun w hw => h J (Subset.refl _) w hw
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ w hw
    rw [Fink.mem_region] at hw
    rwa [funext fun i => hw i (notMem_empty i)]
  | insert i I hi ih =>
    intro hI w hw
    rw [Fink.mem_region] at hw
    have hIJ := (subset_insert _ _).trans hI
    by_cases h : w i = v i
    · refine ih hIJ w (Fink.mem_region.2 fun k hk => ?_)
      by_cases hki : k = i
      · rw [hki, h]
      · exact hw k fun h' => (mem_insert.1 h').elim hki hk
    · have h1 : fl i w ∈ X := by
        refine ih hIJ _ (Fink.mem_region.2 fun k hk => ?_)
        by_cases hki : k = i
        · rw [hki, fl_self]; cases h2 : w i <;> cases h3 : v i <;> simp_all
        · rw [fl_ne hki]; exact hw k fun h' => (mem_insert.1 h').elim hki hk
      simpa [fl_fl] using L.flX i (hI (mem_insert_self _ _)) _ h1

/-- The side of a copy: `true` for even vertices. -/
def side (C : Finset (V n × Bool)) (p : Bool) : Finset (V n × Bool) :=
  C.filter fun c => decide (IsEvenV c.1) = p

lemma even_of_adj {v w : V n} (h : (Q n).Adj v w) : decide (IsEvenV w) = !decide (IsEvenV v) := by
  obtain ⟨i, rfl⟩ := adj_iff_flip.1 h
  have := CubeParity.even_flip i v
  by_cases hv : IsEvenV v <;> simp [hv, this]

lemma Nb_side (L : Layer J X T C Al k g τ) {A : Finset (V n × Bool)} {p : Bool} (hA : A ⊆ side C p) :
    Nb C Al A ⊆ side C (!p) := by
  intro c' hc'
  obtain ⟨h1, c, h2, h3⟩ := mem_Nb.1 hc'
  exact mem_filter.2 ⟨h1, by rw [even_of_adj (L.adj _ _ h3), (mem_filter.1 (hA h2)).2]⟩

/-- **No violating set.** -/
theorem no_violation (L : Layer J X T C Al k g τ) (hJ : 1 ≤ J.card)
    (hbal : (side C true).card = (side C false).card)
    (hsmall : 3 * Real.logb 2 (3 * ((8 * J.card * τ) * g + 2 * τ : ℕ)) < k)
    (hbig : 6 * (4 * J.card * τ) < 2 ^ J.card) (p : Bool) {A : Finset (V n × Bool)}
    (hA : A ⊆ side C p) : A.card ≤ (Nb C Al A).card := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  set σ := 4 * J.card * τ with hσ
  have hτσ : 4 * τ ≤ σ := by rw [hσ]; nlinarith
  obtain ⟨i₀, hi₀⟩ : J.Nonempty := card_pos.1 (by omega)
  have hAC : A ⊆ C := hA.trans (filter_subset _ _)
  have hneA : A.Nonempty := card_pos.1 (by omega)
  -- small violating sets do not exist
  have hsm : ∀ B ⊆ C, B.Nonempty → (Nb C Al B).card ≤ B.card → 2 * σ * g + 2 * τ < B.card := by
    intro B hB hne hv
    by_contra hle
    have h1 := small_set L hB hne hv
    have h2 : (0 : ℝ) < B.card := by exact_mod_cast hne.card_pos
    have h3 : (B.card : ℝ) ≤ ((8 * J.card * τ) * g + 2 * τ : ℕ) := by
      have : 2 * σ * g + 2 * τ = 8 * J.card * τ * g + 2 * τ := by rw [hσ]; ring
      exact_mod_cast (not_lt.1 hle).trans this.le
    have h4 : Real.logb 2 (3 * B.card) ≤ Real.logb 2 (3 * ((8 * J.card * τ) * g + 2 * τ : ℕ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    linarith
  -- the number of copies is controlled by the number of non-special vertices
  have hcore : ∀ B ⊆ C, B.card ≤ (core X T B).card + 2 * τ := by
    intro B hB
    have h1 : B ⊆ (core X T B).image (fun v => (v, true)) ∪ T ×ˢ (univ : Finset Bool) := by
      rintro ⟨v, b⟩ hc
      have hvX := L.cX _ (hB hc)
      by_cases hvT : v ∈ T
      · exact mem_union_right _ (mem_product.2 ⟨hvT, mem_univ _⟩)
      · have : b = true := by
          cases b with
          | true => rfl
          | false => exact absurd (hB hc) (L.ext v hvX hvT).2
        subst this
        exact mem_union_left _ (mem_image.2 ⟨v, mem_core.2 ⟨hvX, hvT, hc⟩, rfl⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add card_image_le ?_))
    rw [card_product, card_univ, Fintype.card_bool]
    have := L.cardT
    omega
  -- vertices covered by few representatives
  have hcover : ∀ (U : Finset (V n)) (m : ℕ), U ⊆ X → (∀ v ∈ X, (U ∩ Fink.region J v).card ≤ m) →
      U.card ≤ m * g := by
    intro U m hUX hm
    obtain ⟨Rep, hR, hRc⟩ := L.reps
    have h1 : U ⊆ Rep.biUnion fun r => U ∩ Fink.region J r := by
      intro v hv
      obtain ⟨r, hr, hvr⟩ := hRc v (hUX hv)
      exact mem_biUnion.2 ⟨r, hr, mem_inter.2 ⟨hv, hvr⟩⟩
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ m fun r _ => ?_).trans ?_)
    · rcases (U ∩ Fink.region J r).eq_empty_or_nonempty with h2 | ⟨v, hv⟩
      · rw [h2]; simp
      · obtain ⟨hvU, hvr⟩ := mem_inter.1 hv
        have h3 : Fink.region J r = Fink.region J v := by
          ext w
          rw [Fink.mem_region] at hvr
          rw [Fink.mem_region, Fink.mem_region]
          exact forall₂_congr fun i hi => by rw [hvr i hi]
        rw [h3]; exact hm v (hUX hvU)
    · rw [mul_comm]; exact Nat.mul_le_mul_left _ hR
  set N := Nb C Al A with hN
  set Ao := core X T A with hAo
  set No := core X T N with hNo
  have hAoX : Ao ⊆ X := filter_subset _ _
  have hpA : ∀ v ∈ Ao, decide (IsEvenV v) = p := fun v hv =>
    (mem_filter.1 (hA (mem_core.1 hv).2.2)).2
  -- a translate of a vertex of `Ao` is special or belongs to `No`
  have h1 : ∀ w ∈ Ao, ∀ i, fl i w ∈ X → fl i w ∉ T → fl i w ∈ No := by
    intro w hw i hX hT
    obtain ⟨hwX, hwT, hwA⟩ := mem_core.1 hw
    refine mem_core.2 ⟨hX, hT, mem_Nb.2 ⟨(L.ext _ hX hT).1, _, hwA, ?_⟩⟩
    exact L.alext _ hwX _ hX hwT hT (adj_flip i w)
  have hNoN : No.card ≤ N.card :=
    card_le_card_of_injOn (fun v => (v, true)) (fun v hv => (mem_core.1 (mem_coe.1 hv)).2.2)
      fun a _ b _ h => (Prod.mk.inj h).1
  -- in every subcube, `No` is not much larger than `Ao`
  have h2 : ∀ v, (No ∩ Fink.region J v).card ≤ (Ao ∩ Fink.region J v).card + 3 * τ := by
    intro v
    have h3 : (Ao \ Fink.region J v).card ≤ (No \ Fink.region J v).card + τ := by
      have h4 : (Ao \ Fink.region J v).card ≤ ((No \ Fink.region J v) ∪ T).card := by
        refine card_le_card_of_injOn (fl i₀) (fun w hw => ?_) (fun a _ c _ h => ?_)
        · obtain ⟨hw1, hw2⟩ := mem_sdiff.1 (mem_coe.1 hw)
          by_cases hT : fl i₀ w ∈ T
          · exact mem_coe.2 (mem_union_right _ hT)
          · exact mem_coe.2 (mem_union_left _ (mem_sdiff.2
              ⟨h1 w hw1 i₀ (L.flX i₀ hi₀ w (hAoX hw1)) hT, fun h => hw2 ((fl_mem_region_iff hi₀ v w).1 h)⟩))
        · simpa [fl_fl] using congrArg (fl i₀) h
      have := card_union_le (No \ Fink.region J v) T
      have := L.cardT
      omega
    have h5 := card_sdiff_add_card_inter No (Fink.region J v)
    have h6 := card_sdiff_add_card_inter Ao (Fink.region J v)
    have h7 := hcore A hAC
    rw [← hAo] at h7
    omega
  -- in every subcube, `Ao` occupies almost nothing or almost one half
  have h3 : ∀ v ∈ X, (Ao ∩ Fink.region J v).card ≤ σ ∨
      2 ^ J.card ≤ 2 * (Ao ∩ Fink.region J v).card + 2 * σ := by
    intro v hv
    set F := Fink.region J v with hF
    set AF := Ao ∩ F with hAF
    set N' := F.filter fun y => ∃ i ∈ J, fl i y ∈ AF with hN'
    have h4 : N'.card ≤ AF.card + 4 * τ := by
      have h5 : N' ⊆ (No ∩ F) ∪ T := by
        intro y hy
        obtain ⟨hyF, i, hi, hyA⟩ := mem_filter.1 hy
        by_cases hT : y ∈ T
        · exact mem_union_right _ hT
        · refine mem_union_left _ (mem_inter.2 ⟨?_, hyF⟩)
          have := h1 _ (mem_inter.1 hyA).1 i
          rw [fl_fl] at this
          exact this (region_subset L hv hyF) hT
      have h6 := (card_le_card h5).trans (card_union_le _ _)
      have h7 := h2 v
      rw [← hF, ← hAF] at h7
      have := L.cardT
      omega
    have h5 : ∑ i ∈ J, ((AF ∪ N').filter fun y => fl i y ∉ AF ∪ N').card ≤ σ := by
      have h6 : ∀ i ∈ J, ((AF ∪ N').filter fun y => fl i y ∉ AF ∪ N').card ≤ 4 * τ := by
        intro i hi
        have h7 : (AF ∪ N').filter (fun y => fl i y ∉ AF ∪ N') ⊆ N'.filter fun y => fl i y ∉ AF := by
          intro y hy
          obtain ⟨hy, hyn⟩ := mem_filter.1 hy
          rw [mem_union, not_or] at hyn
          rcases mem_union.1 hy with h | h
          · refine absurd (mem_filter.2 ⟨(fl_mem_region_iff hi v y).2 (mem_inter.1 h).2, i, hi, ?_⟩) hyn.2
            rwa [fl_fl]
          · exact mem_filter.2 ⟨h, hyn.1⟩
        have h8 : AF.card ≤ (N'.filter fun y => fl i y ∈ AF).card := by
          refine card_le_card_of_injOn (fl i) (fun w hw => ?_) (fun a _ c _ h => ?_)
          · have hw := mem_coe.1 hw
            exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨(fl_mem_region_iff hi v w).2 (mem_inter.1 hw).2,
              i, hi, by rwa [fl_fl]⟩, by rwa [fl_fl]⟩)
          · simpa [fl_fl] using congrArg (fl i) h
        have h9 := card_filter_add_card_filter_not (s := N') (fun y => fl i y ∈ AF)
        have := card_le_card h7
        omega
      refine (sum_le_card_nsmul _ _ _ h6).trans_eq ?_
      rw [smul_eq_mul, hσ]; ring
    have hSF : AF ∪ N' ⊆ F := union_subset inter_subset_right (filter_subset _ _)
    have h10 : (AF ∪ N').card ≤ AF.card + N'.card := card_union_le _ _
    rcases half_small hSF h5 with h | h
    · exact Or.inl ((card_le_card subset_union_left).trans h)
    · refine Or.inr ?_
      rw [← hF] at h
      have h11 := card_sdiff_add_card_eq_card hSF
      rw [hF, Fink.card_region, ← hF] at h11
      omega
  -- not all subcubes are almost empty
  have h4 : ∃ v ∈ X, σ < (Ao ∩ Fink.region J v).card := by
    by_contra! hall
    have h5 := hcover Ao σ hAoX hall
    have h6 := hsm A hAC hneA hlt.le
    have h7 := hcore A hAC
    rw [← hAo] at h7
    have h8 : 2 * σ * g = σ * g + σ * g := by ring
    omega
  -- hence none is
  have h5 : ∀ v ∈ X, σ < (Ao ∩ Fink.region J v).card := by
    have h6 : (X.filter fun v => σ < (Ao ∩ Fink.region J v).card) = X := by
      refine L.conn _ (filter_subset _ _) ?_ ?_
      · obtain ⟨v, hv, h⟩ := h4; exact ⟨v, mem_filter.2 ⟨hv, h⟩⟩
      · intro v hv i hX
        obtain ⟨hvX, hvh⟩ := mem_filter.1 hv
        refine mem_filter.2 ⟨hX, ?_⟩
        by_contra hle
        rw [not_lt] at hle
        have h7 : (Ao ∩ Fink.region J v).card ≤ ((No ∩ Fink.region J (fl i v)) ∪ T).card := by
          refine card_le_card_of_injOn (fl i) (fun w hw => ?_) (fun a _ c _ h => ?_)
          · obtain ⟨hw1, hw2⟩ := mem_inter.1 (mem_coe.1 hw)
            have h8 : fl i w ∈ Fink.region J (fl i v) := by
              rw [Fink.mem_region] at hw2 ⊢
              intro m hm
              by_cases hmi : m = i
              · subst hmi; rw [fl_self, fl_self, hw2 m hm]
              · rw [fl_ne hmi, fl_ne hmi, hw2 m hm]
            by_cases hT : fl i w ∈ T
            · exact mem_coe.2 (mem_union_right _ hT)
            · exact mem_coe.2 (mem_union_left _ (mem_inter.2
                ⟨h1 w hw1 i (region_subset L hX h8) hT, h8⟩))
          · simpa [fl_fl] using congrArg (fl i) h
        have h8 := card_union_le (No ∩ Fink.region J (fl i v)) T
        have h9 := h2 (fl i v)
        have h10 := L.cardT
        rcases h3 v hvX with h | h
        · omega
        · omega
    intro v hv
    rw [← h6] at hv
    exact (mem_filter.1 hv).2
  -- the copies that are not neighbours of `A` form a small violating set
  set B := side C (!p) \ N with hB
  have hBC : B ⊆ C := sdiff_subset.trans (filter_subset _ _)
  have hNs : N ⊆ side C (!p) := Nb_side L hA
  have hNB : Nb C Al B ⊆ side C p \ A := by
    intro c hc
    have h6 := Nb_side L (sdiff_subset : B ⊆ side C (!p)) hc
    rw [Bool.not_not] at h6
    refine mem_sdiff.2 ⟨h6, fun hcA => ?_⟩
    obtain ⟨-, c', hc', h7⟩ := mem_Nb.1 hc
    exact (mem_sdiff.1 hc').2 (mem_Nb.2 ⟨hBC hc', c, hcA, L.symm _ _ h7⟩)
  have hcs : (side C (!p)).card = (side C p).card := by cases p <;> simp [hbal]
  have hB1 := card_sdiff_add_card_eq_card hNs
  have hB2 := card_sdiff_add_card_eq_card hA
  have hB3 := card_le_card hNB
  rw [← hB] at hB1
  have hBne : B.Nonempty := card_pos.1 (by omega)
  have h6 := hsm B hBC hBne (by omega)
  have h7 := hcover (core X T B) (2 * σ) (filter_subset _ _) fun v hv => ?_
  · have := hcore B hBC
    omega
  -- in a subcube, `Ao`, its translate and the non-special part of `B` are disjoint
  rcases h3 v hv with h | h
  · exact absurd (h5 v hv) (not_lt.2 h)
  set F := Fink.region J v with hF
  have h8 : ((Ao ∩ F) ∪ (Ao ∩ F).image (fl i₀) ∪ (core X T B ∩ F)).card ≤ 2 ^ J.card := by
    rw [← Fink.card_region J v, ← hF]
    refine card_le_card (union_subset (union_subset inter_subset_right ?_) inter_subset_right)
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
    exact (fl_mem_region_iff hi₀ v w).2 (mem_inter.1 hw).2
  have hpar : ∀ w ∈ Ao, decide (IsEvenV (fl i₀ w)) = !p := fun w hw => by
    rw [even_of_adj (adj_flip i₀ w), hpA w hw]
  rw [card_union_of_disjoint, card_union_of_disjoint, card_image_of_injective _ (fun a c h => by
    simpa [fl_fl] using congrArg (fl i₀) h)] at h8
  · omega
  · rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hw'
    have e1 := hpA _ (mem_inter.1 hw).1
    rw [hpar u (mem_inter.1 hu).1] at e1
    cases p <;> simp at e1
  · rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨hwX, hwT, hwB⟩ := mem_core.1 (mem_inter.1 hw').1
    obtain ⟨hwB, hwN⟩ := mem_sdiff.1 hwB
    rcases mem_union.1 hw with h9 | h9
    · have e1 := hpA _ (mem_inter.1 h9).1
      have e2 := (mem_filter.1 hwB).2
      dsimp only at e2
      rw [e1] at e2
      cases p <;> simp at e2
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 h9
      exact hwN (mem_core.1 (h1 u (mem_inter.1 hu).1 i₀ hwX hwT)).2.2

/-- **Perfect matching of the copies.** -/
theorem perfect (L : Layer J X T C Al k g τ) (hJ : 1 ≤ J.card)
    (hbal : (side C true).card = (side C false).card)
    (hsmall : 3 * Real.logb 2 (3 * ((8 * J.card * τ) * g + 2 * τ : ℕ)) < k)
    (hbig : 6 * (4 * J.card * τ) < 2 ^ J.card) :
    ∃ f : V n × Bool → V n × Bool, ∀ c ∈ C, f c ∈ C ∧ Al c (f c) ∧ f (f c) = c := by
  classical
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun c : {c // c ∈ side C true} => C.filter fun c' => Al c.1 c')).1 (by
      intro S
      have h1 := no_violation L hJ hbal hsmall hbig true (A := S.map (Function.Embedding.subtype _))
        (fun c hc => by
          obtain ⟨c', -, rfl⟩ := mem_map.1 hc
          exact c'.2)
      rw [card_map] at h1
      refine h1.trans (card_le_card fun c' hc' => ?_)
      obtain ⟨h2, c, h3, h4⟩ := mem_Nb.1 hc'
      obtain ⟨d, hd, rfl⟩ := mem_map.1 h3
      exact mem_biUnion.2 ⟨d, hd, mem_filter.2 ⟨h2, h4⟩⟩)
  have hf1 : ∀ c, f c ∈ side C false := fun c => by
    obtain ⟨h1, h2⟩ := mem_filter.1 (hf c)
    refine mem_filter.2 ⟨h1, ?_⟩
    rw [even_of_adj (L.adj _ _ h2), (mem_filter.1 c.2).2]; rfl
  have himg : (univ : Finset {c // c ∈ side C true}).image f = side C false := by
    refine eq_of_subset_of_card_le (fun c hc => ?_) ?_
    · obtain ⟨d, -, rfl⟩ := mem_image.1 hc; exact hf1 d
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hbal]
  have hsurj : ∀ c ∈ side C false, ∃ d, ∃ hd : d ∈ side C true, f ⟨d, hd⟩ = c := fun c hc => by
    rw [← himg] at hc
    obtain ⟨d, -, h⟩ := mem_image.1 hc
    exact ⟨d.1, d.2, h⟩
  choose! e he hfe using hsurj
  have hdisj : ∀ c, c ∈ side C false → c ∉ side C true := fun c h1 h2 => by
    have := (mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2
    exact absurd this (by decide)
  refine ⟨fun c => if h : c ∈ side C true then f ⟨c, h⟩ else e c, fun c hc => ?_⟩
  by_cases h : c ∈ side C true
  · have h1 := hf1 ⟨c, h⟩
    simp only [h, dite_eq_left, hdisj _ h1, dite_eq_right, not_false_eq_true]
    refine ⟨(mem_filter.1 (hf ⟨c, h⟩)).1, (mem_filter.1 (hf ⟨c, h⟩)).2, ?_⟩
    exact congrArg Subtype.val (hinj (hfe _ h1))
  · have h1 : c ∈ side C false := by
      refine mem_filter.2 ⟨hc, ?_⟩
      cases h2 : decide (IsEvenV c.1) with
      | false => rfl
      | true => exact absurd (mem_filter.2 ⟨hc, h2⟩) h
    have h2 := hfe c h1
    have h4 := he c h1
    simp only [h, dite_eq_right, not_false_eq_true, h4, dite_eq_left]
    refine ⟨(mem_filter.1 h4).1, ?_, h2⟩
    have h3 := (mem_filter.1 (hf ⟨e c, h4⟩)).2
    rw [h2] at h3
    exact L.symm _ _ h3

end Hall

end Combined.FewHoles
