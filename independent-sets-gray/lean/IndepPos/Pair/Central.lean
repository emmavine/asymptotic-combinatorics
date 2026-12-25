module

public import IndepPos.Pair.Matrix
public import IndepPos.Pair.Reinsert
public import IndepPos.Central

/-!
# Signed sums, and lists of the truncated family with vertical edges (general case)
-/

@[expose] public section

namespace IndepPos

open Finset Realization

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Signed sums of blocks -/

section Signed

variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- Signed sum of the independent subsets of `U`. -/
noncomputable def sgs (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : ℝ := ∑ Y ∈ sub H U, chi Y

lemma chi_union {X Y : Finset V} (h : Disjoint X Y) : chi (X ∪ Y) = chi X * chi Y := by
  unfold chi; rw [card_union_of_disjoint h, pow_add]

lemma sgs_single {K : Finset V} {d : V} (hd : d ∈ K) (hs : ∀ r ∈ K, ¬ H.Adj d r) : sgs H K = 0 := by
  refine sum_involution (fun Y _ => tog d Y) (fun Y _ => by rw [chi_tog, add_neg_cancel]) (fun Y _ _ => tog_ne d Y)
    (fun Y hY => ?_) fun Y _ => tog_tog d Y
  obtain ⟨h1, h2⟩ := mem_sub.1 hY
  refine mem_sub.2 ⟨fun a ha => ?_, fun a ha b hb hadj => ?_⟩
  · rcases mem_tog.1 ha with ⟨rfl, -⟩ | ⟨-, h⟩
    exacts [hd, h1 h]
  · rcases mem_tog.1 ha with ⟨ha', -⟩ | ⟨-, ha'⟩ <;> rcases mem_tog.1 hb with ⟨hb', -⟩ | ⟨-, hb'⟩
    · rw [ha', hb'] at hadj; exact H.irrefl hadj
    · rw [ha'] at hadj; exact hs b (h1 hb') hadj
    · rw [hb'] at hadj; exact hs a (h1 ha') hadj.symm
    · exact h2 a ha' b hb' hadj

lemma sgs_product {F K₀ : Finset V} (hd : Disjoint F K₀) (h : ∀ a ∈ F, ∀ b ∈ K₀, ¬ H.Adj a b) :
    sgs H (F ∪ K₀) = sgs H F * sgs H K₀ := by
  unfold sgs
  rw [sum_mul_sum, ← sum_product']
  symm
  have hsd : ∀ u z : Finset V, u ⊆ F → z ⊆ K₀ → Disjoint u z := fun u z hu hz =>
    disjoint_of_subset_left hu (disjoint_of_subset_right hz hd)
  refine sum_bij (fun p _ => symmDiff p.1 p.2) (fun p hp => ?_) (fun p hp q hq e => ?_) (fun Y hY => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    exact (sub_product hd h _).2 ⟨p.1, h1, p.2, h2, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨k1, k2⟩ := mem_product.1 hq
    have e2 := symmDiff_inj_right hd (mem_sub.1 h1).1 (mem_sub.1 k1).1 (mem_sub.1 h2).1 (mem_sub.1 k2).1 e
    have e' : symmDiff p.1 p.2 = symmDiff q.1 q.2 := e
    rw [e2] at e'
    exact Prod.ext (shift_injective _ e') e2
  · obtain ⟨u, hu, z, hz, e⟩ := (sub_product hd h Y).1 hY
    exact ⟨(u, z), mem_product.2 ⟨hu, hz⟩, e.symm⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    have := hsd _ _ (mem_sub.1 h1).1 (mem_sub.1 h2).1
    rw [this.symmDiff_eq_sup, sup_eq_union, chi_union this]

lemma sgs_double (k : ℕ) : ∀ T : Finset V, T.card ≤ k → (∀ r ∈ T, (T.filter fun x => H.Adj r x).card ≤ 1) →
    (∀ r ∈ T, ∃ r' ∈ T, H.Adj r r') → ∃ h, T.card = 2 * h ∧ sgs H T = (-1) ^ h := by
  have h0 : ∃ h, (∅ : Finset V).card = 2 * h ∧ sgs H ∅ = (-1) ^ h := by
    refine ⟨0, by simp, ?_⟩
    have : sub H (∅ : Finset V) = {∅} := by
      ext Y; rw [mem_sub, subset_empty, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, fun a ha => by rw [h] at ha; simp at ha⟩⟩
    unfold sgs; rw [this, sum_singleton]; simp [chi]
  induction k with
  | zero => intro T hT _ _; rw [card_eq_zero.1 (Nat.le_zero.1 hT)]; exact h0
  | succ k ih =>
    intro T hT hp hall
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact h0
    obtain ⟨b, hb, hab⟩ := hall a ha
    have hcp : cp H T a = {a, b} := by
      unfold cp; congr 1
      exact eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hb, hab⟩, fun x hx =>
        card_le_one.1 (hp a ha) x hx b (mem_filter.2 ⟨hb, hab⟩)⟩
    have hsubT := cp_subset (H := H) ha
    have hne := cp_no_edge hp ha
    have hcard : (T \ cp H T a).card + 2 = T.card := by
      have := card_sdiff_add_card_eq_card hsubT
      rw [hcp, card_pair hab.ne] at this
      rw [hcp]; exact this
    obtain ⟨h, h1, h2⟩ := ih (T \ cp H T a) (by omega)
      (fun r hr => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hp r (mem_sdiff.1 hr).1)) fun r hr => by
        obtain ⟨r', hr', hadj⟩ := hall r (mem_sdiff.1 hr).1
        refine ⟨r', mem_sdiff.2 ⟨hr', fun hc => ?_⟩, hadj⟩
        exact hne r' hc r hr hadj.symm
    refine ⟨h + 1, by omega, ?_⟩
    have e : sgs H (cp H T a) = -1 := by
      have e1 : sub H (cp H T a) = {∅, {a}, {b}} := by
        ext Y
        rw [mem_sub_cp hp ha, hcp]
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro (h | ⟨x, rfl | rfl, h⟩) <;> simp [h]
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr ⟨a, Or.inl rfl, h⟩
          · exact Or.inr ⟨b, Or.inr rfl, h⟩
      have n1 : (∅ : Finset V) ∉ ({{a}, {b}} : Finset (Finset V)) := by
        rw [mem_insert, mem_singleton, not_or]
        exact ⟨(singleton_ne_empty a).symm, (singleton_ne_empty b).symm⟩
      have n2 : ({a} : Finset V) ≠ {b} := fun h => hab.ne (singleton_injective h)
      unfold sgs
      rw [e1, sum_insert n1, sum_pair n2]
      simp [chi]
    have := sgs_product (H := H) disjoint_sdiff hne
    rw [union_sdiff_of_subset hsubT, e, h2] at this
    rw [this, pow_succ]; ring

end Signed

namespace Pack

variable {s : Pack V}

/-- `d` is kept, designated, and has no available neighbour. -/
def CaseA (s : Pack V) (Z : Finset V) (d : V) : Prop := d ∈ s.kept Z ∧ d ∈ s.dd Z ∧ ∀ r ∈ s.av Z, ¬ s.H.Adj d r

/-- All available elements have an available neighbour, and the number of omitted ones is a multiple of four. -/
def CaseB (s : Pack V) (Z : Finset V) (d : V) : Prop := (∀ r ∈ s.av Z, ∃ r' ∈ s.av Z, s.H.Adj r r') ∧
  (∃ q, (s.av Z \ s.kept Z).card = 4 * q) ∧ d ∈ s.kept Z ∧ d ∈ s.dd Z

/-- One of the two cases holds in every large block. -/
def Split (s : Pack V) : Prop := ∀ Z, 2 ^ s.θ ≤ s.sz Z → ∃ d, s.CaseA Z d ∨ s.CaseB Z d

lemma kept_Closed (hs : s.Good) (Z : Finset V) : Closed s.H (s.av Z) (s.kept Z) := ⟨hs.kept_sub Z, hs.kept_closed Z⟩

lemma split_det (hs : s.Good) (hsp : s.Split) {Z : Finset V} (h : 2 ^ s.θ ≤ s.sz Z) :
    ∃ d ∈ s.kept Z, d ∈ s.dd Z ∧ ∃ D, s.HasDet Z D ∧ D ⊆ {d} := by
  have hp := pair_sub (av_subset (s := s) Z)
  obtain ⟨d, ⟨h1, h2, h3⟩ | ⟨h1, ⟨q, h2⟩, h3, h4⟩⟩ := hsp Z h
  · exact ⟨d, h1, h2, {d}, fun y y' hy => detours_single hp h3 _ _ le_rfl (kept_Closed hs Z) h1 y y' hy, subset_rfl⟩
  · exact ⟨d, h3, h4, ∅, fun y y' hy => detours_double hp h1 q _ h2 (kept_Closed hs Z) y y' hy, empty_subset _⟩

/-- The truncation does not change the signed sum. -/
theorem signed_sum (hs : s.Good) (hsp : s.Split) : ∑ S ∈ s.all, chi S = ∑ S ∈ s.Γ, chi S := by
  rw [sum_all, sum_Γ hs]
  refine sum_congr rfl fun X hX => ?_
  have hXR := (mem_base.1 hX).2
  have key : ∀ U ⊆ s.av X, ∑ Y ∈ sub s.H U, chi (X ∪ Y) = chi X * sgs s.H U := by
    intro U hU
    unfold sgs; rw [mul_sum]
    exact sum_congr rfl fun Y hY => chi_union
      (disjoint_of_subset_right ((mem_sub.1 hY).1.trans (hU.trans (av_subset X))) hXR)
  rw [key _ subset_rfl, key _ (hs.kept_sub X)]
  congr 1
  rcases lt_or_ge (s.sz X) (2 ^ s.θ) with h | h
  · rw [hs.kept_small X h]
  have hp := pair_sub (av_subset (s := s) X)
  have hks := hs.kept_sub X
  obtain ⟨d, ⟨h1, h2, h3⟩ | ⟨h1, ⟨q, h2⟩, h3, h4⟩⟩ := hsp X h
  · rw [sgs_single (hks h1) h3, sgs_single h1 fun r hr => h3 r (hks hr)]
  · obtain ⟨a, a1, a2⟩ := sgs_double _ (s.av X) le_rfl hp h1
    obtain ⟨b, b1, b2⟩ := sgs_double _ (s.kept X) le_rfl
      (fun r hr => (card_le_card (filter_subset_filter _ hks)).trans (hp r (hks hr))) fun r hr => by
        obtain ⟨r', hr', hadj⟩ := h1 r (hks hr)
        exact ⟨r', hs.kept_closed X r hr r' hr' hadj, hadj⟩
    have h5 := card_sdiff_add_card_eq_card hks
    have h6 : a = b + 2 * q := by omega
    rw [a2, b2, h6, pow_add, pow_mul]; simp

/-! ## Lists -/

/-- Listing of the truncated family along moves of positive weight. -/
structure Listing (s : Pack V) (W : Finset V → V → ℝ) (l : List (Finset V)) : Prop where
  nodup : l.Nodup
  mem : ∀ S, S ∈ l ↔ S ∈ s.Γ
  chain : l.IsChain fun S T => ∃ x, T = tog x S ∧ W S x ≠ 0

lemma Listing.step {W : Finset V → V → ℝ} {l : List (Finset V)} (h : s.Listing W l) : l.IsChain Step :=
  h.chain.imp fun _ _ ⟨x, hx, _⟩ => ⟨x, hx⟩

/-- Each large block contains four suitable vertical edges of the list. -/
lemma Listing.vertical (hs : s.Good) (hsp : s.Split) (hθ : 6 ≤ s.θ) {W : Finset V → V → ℝ} {l : List (Finset V)}
    (h : s.Listing W l) {μ τ : ℝ} {ζ : Finset V → ℝ} (hW : s.Weights μ τ ζ W) {X : Finset V} (hX : X ∈ s.base)
    (hw : s.kept X ≠ s.av X) : ∃ D, s.HasDet X D ∧ ∃ idx : Fin 4 → ℕ, Function.Injective idx ∧
      ∀ k, ∃ h : idx k + 1 < l.length, l[idx k] \ s.R = X ∧ ∃ r ∈ s.kept X, r ∉ D ∧ l[idx k + 1] = tog r l[idx k] := by
  classical
  have hbig : 2 ^ s.θ ≤ s.sz X := by
    by_contra hc; exact hw (hs.kept_small X (not_le.1 hc))
  obtain ⟨d, hdk, hdd, D, hdet, hDd⟩ := split_det hs hsp hbig
  refine ⟨D, hdet, ?_⟩
  have hkR : s.kept X ⊆ s.R := (hs.kept_sub X).trans (av_subset X)
  have hdR := hkR hdk
  have hch := List.isChain_iff_getElem.1 h.chain
  -- reserved sets
  have hres : ∀ S, S \ s.R = X → d ∈ S → ∀ x, W S x ≠ 0 → x ∈ s.kept X := by
    intro S hSX hdS x hx
    have e := eqv_sdiff (s := s) S
    rw [hSX] at e
    have := hW.reserved S x d (by rw [← sz_congr e]; exact hbig) (by rw [← hs.dd_congr _ _ e]; exact hdd) hdR hdS hx
    rwa [← hs.kept_congr _ _ e] at this
  have htr : ∀ S x, x ∈ s.kept X → S \ s.R = X → tog x S \ s.R = X := by
    intro S x hx hSX
    rw [← hSX]; ext a
    rw [mem_sdiff, mem_sdiff]
    refine and_congr_left fun ha => mem_tog_of_ne ?_
    rintro rfl; exact ha (hkR hx)
  set 𝒴 := (sub s.H (s.kept X)).filter fun Y => d ∈ Y with h𝒴
  have hcard𝒴 : 16 ≤ 𝒴.card := by
    have hpk : ∀ r ∈ s.kept X, ((s.kept X).filter fun x => s.H.Adj r x).card ≤ 1 := pair_sub hkR
    set F := cp s.H (s.kept X) d with hF
    have h1 := card_sub_le (H := s.H) (s.kept X \ F) (s.kept X)
    have h2 : (s.kept X \ (s.kept X \ F)).card ≤ 2 := by
      rw [Finset.sdiff_sdiff_eq_self (cp_subset hdk)]; exact cp_card hpk hdk
    have h3 : (sub s.H (s.kept X \ F)).card ≤ 𝒴.card := by
      have hdn : ∀ Y ∈ sub s.H (s.kept X \ F), d ∉ Y := fun Y hY hc =>
        (mem_sdiff.1 ((mem_sub.1 hY).1 hc)).2 (mem_insert_self _ _)
      refine card_le_card_of_injOn (fun Y => insert d Y) (fun Y hY => ?_) fun Y hY Y' hY' e => ?_
      · have hY := mem_coe.1 hY
        obtain ⟨k1, k2⟩ := mem_sub.1 hY
        refine mem_coe.2 (mem_filter.2 ⟨mem_sub.2 ⟨insert_subset hdk (k1.trans sdiff_subset), fun a ha b hb hadj => ?_⟩,
          mem_insert_self _ _⟩)
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · rw [ha', hb'] at hadj; exact s.H.irrefl hadj
        · rw [ha'] at hadj; exact cp_no_edge hpk hdk d (mem_insert_self _ _) b (k1 hb') hadj
        · rw [hb'] at hadj; exact cp_no_edge hpk hdk d (mem_insert_self _ _) a (k1 ha') hadj.symm
        · exact k2 a ha' b hb' hadj
      · have e' : insert d Y = insert d Y' := e
        rw [← erase_insert (hdn Y (mem_coe.1 hY)), e', erase_insert (hdn Y' (mem_coe.1 hY'))]
    have h4 : 2 ^ s.θ ≤ 2 ^ 2 * 𝒴.card := (hs.kept_ge X hbig).trans (h1.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h2) h3))
    have h5 : 2 ^ 6 ≤ 2 ^ s.θ := Nat.pow_le_pow_right two_pos hθ
    omega
  -- positions of the reserved sets
  set 𝒥 := (range l.length).filter fun j => ∃ hj : j < l.length, l[j] \ s.R = X ∧ d ∈ l[j] with h𝒥
  have hcard𝒥 : 𝒴.card ≤ 𝒥.card := by
    have hex : ∀ Y ∈ 𝒴, ∃ j ∈ 𝒥, ∃ hj : j < l.length, l[j] = X ∪ Y := by
      intro Y hY
      obtain ⟨hY1, hY2⟩ := mem_filter.1 hY
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem ((h.mem _).2 (union_mem_Γ hs hX hY1))
      exact ⟨j, mem_filter.2 ⟨mem_range.2 hj, hj, by rw [e]; exact union_sdiff_R hX ((mem_sub.1 hY1).1.trans hkR),
        by rw [e]; exact mem_union_right _ hY2⟩, hj, e⟩
    choose! f hf hf' using hex
    refine card_le_card_of_injOn f (fun Y hY => hf Y hY) fun Y hY Y' hY' e => ?_
    obtain ⟨a1, a2⟩ := hf' Y (mem_coe.1 hY)
    obtain ⟨b1, b2⟩ := hf' Y' (mem_coe.1 hY')
    have k1 := (mem_sub.1 (mem_filter.1 (mem_coe.1 hY)).1).1.trans hkR
    have k2 := (mem_sub.1 (mem_filter.1 (mem_coe.1 hY')).1).1.trans hkR
    have : X ∪ Y = X ∪ Y' := by
      rw [← a2, ← b2]; congr 1
    rw [← union_inter_R hX k1, this, union_inter_R hX k2]
  -- usable positions
  set 𝒰 := (range l.length).filter fun i => ∃ hi : i + 1 < l.length, l[i] \ s.R = X ∧
    ∃ r ∈ s.kept X, r ∉ D ∧ l[i + 1] = tog r l[i] with h𝒰
  have hcover : 𝒥 ⊆ 𝒰 ∪ 𝒰.image (· + 1) ∪ {0, l.length - 1} := by
    intro j hj
    obtain ⟨-, hj, h1, h2⟩ := mem_filter.1 hj
    by_cases hj0 : j = 0
    · exact mem_union_right _ (by simp [hj0])
    by_cases hjl : j + 1 < l.length
    swap
    · exact mem_union_right _ (by rw [show j = l.length - 1 by omega]; simp)
    refine mem_union_left _ ?_
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨x, hx, hx'⟩ := hch i hj
    obtain ⟨x', hy, hy'⟩ := hch (i + 1) hjl
    have hxk : x ∈ s.kept X := hres _ h1 h2 x (by rw [hx, hW.symm]; exact hx')
    have hxk' : x' ∈ s.kept X := hres _ h1 h2 x' hy'
    have hne : x ≠ x' := by
      rintro rfl
      rw [hx, tog_tog] at hy
      have := (h.nodup.getElem_inj_iff).1 hy
      omega
    by_cases hx'd : x' ∈ D
    · have e1 := mem_singleton.1 (hDd hx'd)
      have hxD : x ∉ D := fun hc => hne ((mem_singleton.1 (hDd hc)).trans e1.symm)
      refine mem_union_right _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), hj, ?_, x, hxk, hxD, hx⟩, rfl⟩)
      have := htr _ x hxk h1
      rwa [hx, tog_tog] at this
    · exact mem_union_left _ (mem_filter.2 ⟨mem_range.2 hj, hjl, h1, x', hxk', hx'd, hy⟩)
  have h𝒰4 : 4 ≤ 𝒰.card := by
    have k1 := (card_le_card hcover).trans (card_union_le _ _)
    have k2 := card_union_le 𝒰 (𝒰.image (· + 1))
    have k3 : (𝒰.image (· + 1)).card ≤ 𝒰.card := card_image_le
    have k4 : ({0, l.length - 1} : Finset ℕ).card ≤ 2 := card_le_two
    omega
  obtain ⟨𝒰', h𝒰', hc4⟩ := exists_subset_card_eq h𝒰4
  refine ⟨𝒰'.orderEmbOfFin hc4, (𝒰'.orderEmbOfFin hc4).injective, fun k => ?_⟩
  exact (mem_filter.1 (h𝒰' (orderEmbOfFin_mem 𝒰' hc4 k))).2

/-- Graph of the moves of positive weight. -/
def Gr (s : Pack V) {μ τ : ℝ} {ζ : Finset V → ℝ} {W : Finset V → V → ℝ} (hW : s.Weights μ τ ζ W) :
    SimpleGraph s.Om where
  Adj S T := s.mat W S T ≠ 0
  symm := ⟨fun S T h => by rw [hW.mat_symm]; exact h⟩
  loopless := ⟨fun S h => by obtain ⟨x, hx, -⟩ := mat_ne h; exact tog_ne x _ hx⟩

lemma listing_of_chain {μ τ : ℝ} {ζ : Finset V → ℝ} {W : Finset V → V → ℝ} (hW : s.Weights μ τ ζ W) {l : List s.Om}
    (h1 : ∀ S, l.count S = 1) (h2 : l.IsChain (s.Gr hW).Adj) : s.Listing W (l.map Subtype.val) where
  nodup := (List.nodup_iff_count_le_one.2 fun S => (h1 S).le).map Subtype.val_injective
  mem S := by
    rw [List.mem_map]
    constructor
    · rintro ⟨T, -, rfl⟩; exact T.2
    · exact fun hS => ⟨⟨S, hS⟩, List.count_pos_iff.1 (by rw [h1]; exact one_pos), rfl⟩
  chain := List.isChain_map_of_isChain _ (fun S T h => by
    obtain ⟨x, hx, hx'⟩ := mat_ne h
    exact ⟨x, hx.symm, hx'⟩) h2

theorem listing_balanced {μ τ : ℝ} {ζ : Finset V → ℝ} {W : Finset V → V → ℝ} (hW : s.Weights μ τ ζ W)
    (h3 : 3 ≤ s.Γ.card) {σ : Equiv.Perm s.Om} (hσ : IsCircuit σ) (hσ' : ∀ S, s.mat W S (σ S) ≠ 0) :
    ∃ l, s.Listing W l ∧ ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, Step a b := by
  classical
  have hcard : 3 ≤ Fintype.card s.Om := by rw [Fintype.card_coe]; exact h3
  obtain ⟨x0⟩ : Nonempty s.Om := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p, hp, -⟩ := Applications.Counting.exists_isHamiltonianCycle (G := s.Gr hW) hσ hσ' hcard x0
  have h0 := (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.1 hp).2
  cases p with
  | nil => exact absurd rfl hp.isCycle.ne_nil
  | @cons _ y _ hadj q =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at h0
    refine ⟨q.support.map Subtype.val, listing_of_chain hW (fun S => by convert h0 S) q.isChain_adj_support, ?_⟩
    intro a ha b hb
    have e1 : q.support.getLast? = some x0 := by
      rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
    have e2 : q.support.head? = some y := by
      rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
    rw [List.getLast?_map, e1] at ha
    rw [List.head?_map, e2] at hb
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at ha hb
    obtain ⟨x, hx, -⟩ := mat_ne hadj
    exact ⟨x, by rw [← ha, ← hb, hx]⟩

theorem listing_gapOne {μ τ : ℝ} {ζ : Finset V → ℝ} {W : Finset V → V → ℝ} (hW : s.Weights μ τ ζ W)
    (h3 : 3 ≤ s.Γ.card) {σ : Equiv.Perm (Option s.Om)} (hσ : IsCircuit σ)
    (hσ' : ∀ S T, σ (some S) = some T → s.mat W S T ≠ 0) : ∃ l, s.Listing W l := by
  classical
  obtain ⟨x, y, p, hp⟩ := Ruskey.path_of_circuit (G := s.Gr hW) (by rw [Fintype.card_coe]; omega) hσ hσ'
  exact ⟨_, listing_of_chain hW (fun S => by convert hp S) p.isChain_adj_support⟩

end Pack

end IndepPos
