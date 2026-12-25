module

public import IndepPos.Pair.Central

/-!
# The choice of the kept and designated vertices

The components of `R` are ordered by `cl`. In a large block we keep the first components, until the block has at least
`2 ^ θ` elements, and the designated components: the first available element without available neighbour if there is one;
otherwise the first component, and the last one if this is needed to omit an even number of components.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

section Choice

variable (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) (e : V → ℕ) (θ : ℕ)

/-- Available elements. -/
def avl (Z : Finset V) : Finset V := R.filter fun r => ∀ a ∈ Z, a ∉ R → ¬ H.Adj r a

/-- Label of the component of `r` in `R`. -/
def cl (r : V) : ℕ := (cp H R r).inf' ⟨r, mem_insert_self _ _⟩ e

/-- Elements with small label. -/
def cut (U : Finset V) (t : ℕ) : Finset V := U.filter fun r => cl H R e r < t

/-- Number of independent subsets. -/
def num (U : Finset V) : ℕ := (sub H U).card

open Classical in
/-- First label for which the first components are enough. -/
noncomputable def tc (U : Finset V) : ℕ := if h : ∃ t, 2 ^ θ ≤ num H (cut H R e U t) then Nat.find h else 0

/-- First part of the kept set. -/
noncomputable def kb (U : Finset V) : Finset V := if 2 ^ θ ≤ num H U then cut H R e U (tc H R e θ U) else U

/-- Elements without neighbour in `U`. -/
def sg (U : Finset V) : Finset V := U.filter fun r => ∀ x ∈ U, ¬ H.Adj r x

/-- First component. -/
def lo (U : Finset V) : Finset V := U.filter fun r => ∀ u ∈ U, cl H R e r ≤ cl H R e u

/-- Last component. -/
def hi (U : Finset V) : Finset V := U.filter fun r => ∀ u ∈ U, cl H R e u ≤ cl H R e r

/-- Designated elements of a large block. -/
noncomputable def dg (U : Finset V) : Finset V :=
  if (sg H U).Nonempty then lo H R e (sg H U)
  else if (U \ (cut H R e U (tc H R e θ U) ∪ lo H R e U)).card % 4 = 0 then lo H R e U else lo H R e U ∪ hi H R e U

/-- Designated elements. -/
noncomputable def dsg (U : Finset V) : Finset V := if 2 ^ θ ≤ num H U then dg H R e θ U else ∅

/-- Kept elements. -/
noncomputable def kpt (U : Finset V) : Finset V := kb H R e θ U ∪ dsg H R e θ U

/-- Common core. -/
noncomputable def cor (U U' : Finset V) : Finset V :=
  ((kb H R e θ U ∩ kb H R e θ U').filter fun r => ∀ x ∈ R, H.Adj r x → (x ∈ U ↔ x ∈ U')) \
    (dsg H R e θ U ∪ dsg H R e θ U')

variable {H R e θ}

section Label

variable (hp : ∀ r ∈ R, (R.filter fun x => H.Adj r x).card ≤ 1) (he : Function.Injective e)
include hp

lemma cl_adj {r r' : V} (hr : r ∈ R) (hr' : r' ∈ R) (h : H.Adj r r') : cl H R e r = cl H R e r' := by
  have key : ∀ {r r' : V}, r ∈ R → r' ∈ R → H.Adj r r' → cp H R r = {r, r'} := by
    intro r r' hr hr' h
    unfold cp; congr 1
    exact eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hr', h⟩, fun x hx =>
      card_le_one.1 (hp r hr) x hx r' (mem_filter.2 ⟨hr', h⟩)⟩
  have e1 : cp H R r = cp H R r' := by rw [key hr hr' h, key hr' hr h.symm, pair_comm]
  unfold cl
  simp only [e1]

include he in
lemma cl_inj {r u : V} (hr : r ∈ R) (hu : u ∈ R) (h : cl H R e r = cl H R e u) : r = u ∨ H.Adj r u := by
  obtain ⟨a, ha, ha'⟩ := exists_mem_eq_inf' (s := cp H R r) ⟨r, mem_insert_self _ _⟩ e
  obtain ⟨b, hb, hb'⟩ := exists_mem_eq_inf' (s := cp H R u) ⟨u, mem_insert_self _ _⟩ e
  have hab : a = b := he (ha'.symm.trans (h.trans hb'))
  subst hab
  rcases mem_insert.1 ha with h1 | h1 <;> rcases mem_insert.1 hb with h2 | h2
  · exact Or.inl (h1.symm.trans h2)
  · right; rw [← h1]; exact (mem_filter.1 h2).2.symm
  · right; rw [← h2]; exact (mem_filter.1 h1).2
  · obtain ⟨h3, h4⟩ := mem_filter.1 h1
    obtain ⟨-, h5⟩ := mem_filter.1 h2
    left
    exact card_le_one.1 (hp a h3) r (mem_filter.2 ⟨hr, h4.symm⟩) u (mem_filter.2 ⟨hu, h5.symm⟩)

include he in
/-- Elements with the same label. -/
lemma card_same {T : Finset V} (hT : T ⊆ R) (h : ∀ a ∈ T, ∀ b ∈ T, cl H R e a = cl H R e b) : T.card ≤ 2 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · refine (card_le_card (t := cp H R a) fun b hb => ?_).trans (cp_card hp (hT ha))
    rcases cl_inj hp he (hT ha) (hT hb) (h a ha b hb) with h1 | h1
    · rw [← h1]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.2 ⟨hT hb, h1⟩)

omit hp in
lemma lo_same (U : Finset V) : ∀ a ∈ lo H R e U, ∀ b ∈ lo H R e U, cl H R e a = cl H R e b := fun a ha b hb => by
  rw [lo, mem_filter] at ha hb; exact le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

omit hp in
lemma hi_same (U : Finset V) : ∀ a ∈ hi H R e U, ∀ b ∈ hi H R e U, cl H R e a = cl H R e b := fun a ha b hb => by
  rw [hi, mem_filter] at ha hb; exact le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

omit hp in
lemma dg_subset (U : Finset V) : dg H R e θ U ⊆ U := by
  unfold dg; split_ifs
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · exact filter_subset _ _
  · exact union_subset (filter_subset _ _) (filter_subset _ _)

omit hp in
lemma dsg_subset (U : Finset V) : dsg H R e θ U ⊆ U := by
  unfold dsg; split_ifs
  · exact dg_subset U
  · exact empty_subset _

omit hp in
lemma kb_subset (U : Finset V) : kb H R e θ U ⊆ U := by
  unfold kb; split_ifs
  · exact filter_subset _ _
  · exact subset_rfl

omit hp in
lemma kpt_subset (U : Finset V) : kpt H R e θ U ⊆ U := union_subset (kb_subset U) (dsg_subset U)

include he in
lemma card_dsg {U : Finset V} (hU : U ⊆ R) : (dsg H R e θ U).card ≤ 4 := by
  have h1 : ∀ W ⊆ R, (lo H R e W).card ≤ 2 := fun W hW => card_same hp he ((filter_subset _ _).trans hW) (lo_same W)
  have h2 : (hi H R e U).card ≤ 2 := card_same hp he ((filter_subset _ _).trans hU) (hi_same U)
  unfold dsg dg; split_ifs
  · exact (h1 _ ((filter_subset _ _).trans hU)).trans (by norm_num)
  · exact (h1 U hU).trans (by norm_num)
  · refine (card_union_le _ _).trans ?_; have := h1 U hU; omega
  · simp

lemma kb_closed {U : Finset V} (hU : U ⊆ R) : ∀ r ∈ kb H R e θ U, ∀ r' ∈ U, H.Adj r r' → r' ∈ kb H R e θ U := by
  intro r hr r' hr' hadj
  have hrU := kb_subset U hr
  unfold kb at hr ⊢
  split_ifs at hr ⊢
  · rw [cut, mem_filter] at hr ⊢
    exact ⟨hr', by rw [← cl_adj hp (hU hrU) (hU hr') hadj]; exact hr.2⟩
  · exact hr'

lemma dsg_closed {U : Finset V} (hU : U ⊆ R) : ∀ r ∈ dsg H R e θ U, ∀ r' ∈ U, H.Adj r r' → r' ∈ dsg H R e θ U := by
  intro r hr r' hr' hadj
  have hrU := dsg_subset U hr
  have hcl := cl_adj (e := e) hp (hU hrU) (hU hr') hadj
  have h1 : r ∈ lo H R e U → r' ∈ lo H R e U := fun h => by
    rw [lo, mem_filter] at h ⊢; exact ⟨hr', fun u hu => by rw [← hcl]; exact h.2 u hu⟩
  have h2 : r ∈ hi H R e U → r' ∈ hi H R e U := fun h => by
    rw [hi, mem_filter] at h ⊢; exact ⟨hr', fun u hu => by rw [← hcl]; exact h.2 u hu⟩
  unfold dsg dg at hr ⊢
  split_ifs at hr ⊢
  · have h3 := (mem_filter.1 hr).1
    exact absurd hadj ((mem_filter.1 h3).2 r' hr')
  · exact h1 hr
  · rcases mem_union.1 hr with h | h
    · exact mem_union_left _ (h1 h)
    · exact mem_union_right _ (h2 h)
  · simp at hr

end Label

lemma num_mono {U U' : Finset V} (h : U ⊆ U') : num H U ≤ num H U' := card_le_card (sub_mono h)

lemma num_empty : num H ∅ = 1 := by
  unfold num
  rw [card_eq_one]; refine ⟨∅, ?_⟩
  ext Y; rw [mem_sub, subset_empty, mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, fun a ha => by rw [h] at ha; simp at ha⟩⟩

lemma tc_exists {U : Finset V} (h : 2 ^ θ ≤ num H U) : ∃ t, 2 ^ θ ≤ num H (cut H R e U t) := by
  refine ⟨U.sup (cl H R e) + 1, ?_⟩
  have : cut H R e U (U.sup (cl H R e) + 1) = U := filter_true_of_mem fun r hr => Nat.lt_succ_of_le (le_sup hr)
  rw [this]; exact h

lemma tc_spec {U : Finset V} (h : 2 ^ θ ≤ num H U) : 2 ^ θ ≤ num H (cut H R e U (tc H R e θ U)) := by
  classical
  have h' := tc_exists (R := R) (e := e) h
  unfold tc; rw [dif_pos h']; exact Nat.find_spec h'

lemma tc_pred (hθ : 1 ≤ θ) {U : Finset V} (h : 2 ^ θ ≤ num H U) :
    1 ≤ tc H R e θ U ∧ num H (cut H R e U (tc H R e θ U - 1)) < 2 ^ θ := by
  classical
  have h' := tc_exists (R := R) (e := e) h
  have h1 : 1 ≤ tc H R e θ U := by
    by_contra hc
    have h0 : tc H R e θ U = 0 := by omega
    have h2 := tc_spec (R := R) (e := e) h
    rw [h0] at h2
    have h3 : cut H R e U 0 = ∅ := filter_eq_empty_iff.2 fun _ _ => Nat.not_lt_zero _
    rw [h3, num_empty] at h2
    have : 2 ^ 1 ≤ 2 ^ θ := Nat.pow_le_pow_right two_pos hθ
    omega
  refine ⟨h1, ?_⟩
  have h2 : tc H R e θ U = Nat.find h' := by unfold tc; rw [dif_pos h']
  rw [h2] at h1 ⊢
  exact not_le.1 (Nat.find_min h' (by omega))

section Bounds

variable (hp : ∀ r ∈ R, (R.filter fun x => H.Adj r x).card ≤ 1) (he : Function.Injective e) (hθ : 1 ≤ θ)
include hp he hθ

lemma card_step {U : Finset V} (hU : U ⊆ R) (h : 2 ^ θ ≤ num H U) :
    (cut H R e U (tc H R e θ U) \ cut H R e U (tc H R e θ U - 1)).card ≤ 2 := by
  refine card_same hp he (sdiff_subset.trans ((filter_subset _ _).trans hU)) ?_
  have key : ∀ a ∈ cut H R e U (tc H R e θ U) \ cut H R e U (tc H R e θ U - 1), cl H R e a = tc H R e θ U - 1 := by
    intro a ha
    rw [mem_sdiff, cut, cut, mem_filter, mem_filter, not_and, not_lt] at ha
    have := ha.2 ha.1.1; have := ha.1.2
    omega
  exact fun a ha b hb => (key a ha).trans (key b hb).symm

lemma num_kpt_le {U : Finset V} (hU : U ⊆ R) (h : 2 ^ θ ≤ num H U) : num H (kpt H R e θ U) ≤ 2 ^ 6 * 2 ^ θ := by
  obtain ⟨-, h2⟩ := tc_pred (R := R) (e := e) hθ h
  set W := cut H R e U (tc H R e θ U - 1) with hWd
  have h3 := card_sub_le (H := H) W (kpt H R e θ U)
  have h4 : (kpt H R e θ U \ W).card ≤ 6 := by
    have h5 : kpt H R e θ U \ W ⊆ (cut H R e U (tc H R e θ U) \ W) ∪ dsg H R e θ U := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      rcases mem_union.1 hx1 with hx1 | hx1
      · unfold kb at hx1; rw [if_pos h] at hx1
        exact mem_union_left _ (mem_sdiff.2 ⟨hx1, hx2⟩)
      · exact mem_union_right _ hx1
    have h6 := (card_le_card h5).trans (card_union_le _ _)
    have h7 := card_step hp he hθ hU h
    rw [← hWd] at h7
    have h8 := card_dsg (θ := θ) hp he hU
    omega
  exact h3.trans (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h4) h2.le)

/-- Elements kept for `U`, available for `U'` and beyond the last label kept for `U'`. -/
lemma card_beyond {U U' : Finset V} (hU : U ⊆ R) (hU' : U' ⊆ R) {Δ : ℕ} (hΔ : (U' \ U).card ≤ Δ) :
    ((kb H R e θ U ∩ U') \ kb H R e θ U').card ≤ 2 * Δ + 2 := by
  set T := (kb H R e θ U ∩ U') \ kb H R e θ U' with hT
  by_cases hb' : 2 ^ θ ≤ num H U'
  swap
  · have : T = ∅ := by
      rw [hT]; unfold kb; rw [if_neg hb']
      exact sdiff_eq_empty_iff_subset.2 inter_subset_right
    rw [this]; simp
  set t' := tc H R e θ U' with ht'
  have hTt : ∀ r ∈ T, r ∈ U ∧ t' ≤ cl H R e r := by
    intro r hr
    rw [hT, mem_sdiff, mem_inter] at hr
    refine ⟨kb_subset U hr.1.1, ?_⟩
    by_contra hc
    refine hr.2 ?_
    unfold kb; rw [if_pos hb']; exact mem_filter.2 ⟨hr.1.2, not_le.1 hc⟩
  -- `W` is the part before the last label
  obtain ⟨W, hWU, hW1, hW2, hW3⟩ : ∃ W ⊆ U, num H W < 2 ^ θ ∧ (T \ W).card ≤ 2 ∧
      ∀ r ∈ T, r ∈ W → ∀ x ∈ U, cl H R e x < t' → x ∈ W := by
    by_cases hb : 2 ^ θ ≤ num H U
    · obtain ⟨-, h2⟩ := tc_pred (R := R) (e := e) hθ hb
      refine ⟨cut H R e U (tc H R e θ U - 1), filter_subset _ _, h2, ?_, fun r hr hrW x hx hxt => ?_⟩
      · refine (card_le_card (sdiff_subset_sdiff (fun r hr => ?_) subset_rfl)).trans (card_step hp he hθ hU hb)
        have := (mem_inter.1 (mem_sdiff.1 hr).1).1
        unfold kb at this; rwa [if_pos hb] at this
      · have h3 := (mem_filter.1 hrW).2
        have h4 := (hTt r hr).2
        exact mem_filter.2 ⟨hx, by omega⟩
    · refine ⟨U, subset_rfl, not_le.1 hb, ?_, fun _ _ _ x hx _ => hx⟩
      rw [sdiff_eq_empty_iff_subset.2 fun r hr => (hTt r hr).1]; simp
  have hTW : (T ∩ W).card ≤ 2 * Δ := by
    rcases (T ∩ W).eq_empty_or_nonempty with h0 | ⟨r, hr⟩
    · rw [h0]; simp
    obtain ⟨hr1, hr2⟩ := mem_inter.1 hr
    set A := cut H R e U' t' ∩ W with hA
    have h1 : num H A * num H (T ∩ W) ≤ num H W := by
      have key : ∀ a ∈ A, ∀ b ∈ T ∩ W, cl H R e a < cl H R e b := fun a ha b hb =>
        lt_of_lt_of_le (mem_filter.1 (mem_inter.1 ha).1).2 (hTt b (mem_inter.1 hb).1).2
      refine card_sub_mul_le inter_subset_right inter_subset_right (disjoint_left.2 fun a ha hb => ?_) fun a ha b hb hadj => ?_
      · exact absurd (key a ha a hb) (lt_irrefl _)
      · refine absurd (key a ha b hb) (not_lt.2 (cl_adj hp ?_ ?_ hadj).ge)
        · exact hU (hWU (mem_inter.1 ha).2)
        · exact hU (hWU (mem_inter.1 hb).2)
    have h2 : num H (cut H R e U' t') ≤ 2 ^ Δ * num H A := by
      refine (card_sub_le (H := H) A _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_))
      refine (card_le_card fun x hx => ?_).trans hΔ
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      obtain ⟨hx3, hx4⟩ := mem_filter.1 hx1
      refine mem_sdiff.2 ⟨hx3, fun hxU => hx2 (mem_inter.2 ⟨hx1, hW3 r hr1 hr2 x hxU hx4⟩)⟩
    have h3 := tc_spec (R := R) (e := e) hb'
    obtain ⟨k, hk1, hk2⟩ := pow_le_card_sub (H := H) (U := T ∩ W) fun r hr =>
      (card_le_card (filter_subset_filter _ (inter_subset_right.trans (hWU.trans hU)))).trans
        (hp r (hU (hWU (mem_inter.1 hr).2)))
    have h4 : num H A * num H (T ∩ W) < 2 ^ Δ * num H A := h1.trans_lt (hW1.trans_le (h3.trans h2))
    rw [mul_comm] at h4
    have h5 : 2 ^ k < 2 ^ Δ := hk2.trans_lt (lt_of_mul_lt_mul_right h4 (Nat.zero_le _))
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h5
    omega
  have := card_sdiff_add_card_inter T W
  omega

end Bounds

lemma kpt_sdiff_cor (U U' : Finset V) (hU : U ⊆ R) : kpt H R e θ U \ cor H R e θ U U' ⊆
    (dsg H R e θ U ∪ dsg H R e θ U') ∪ ((U \ U' ∪ U' \ U) ∪
      (((U \ U' ∪ U' \ U).biUnion fun x => R.filter fun y => H.Adj x y) ∪
        ((kb H R e θ U ∩ U') \ kb H R e θ U'))) := by
  intro r hr
  obtain ⟨hr1, hr2⟩ := mem_sdiff.1 hr
  by_contra hc
  obtain ⟨hc1, hc2⟩ := not_or.1 (mt mem_union.2 hc)
  obtain ⟨c1, c2⟩ := not_or.1 (mt mem_union.2 hc1)
  obtain ⟨c3, hc3⟩ := not_or.1 (mt mem_union.2 hc2)
  obtain ⟨c4, c5⟩ := not_or.1 (mt mem_union.2 hc3)
  have hkb : r ∈ kb H R e θ U := (mem_union.1 hr1).resolve_right c1
  have hrU := kb_subset _ hkb
  have hrU' : r ∈ U' := by
    by_contra h; exact c3 (mem_union_left _ (mem_sdiff.2 ⟨hrU, h⟩))
  have hkb' : r ∈ kb H R e θ U' := by
    by_contra h; exact c5 (mem_sdiff.2 ⟨mem_inter.2 ⟨hkb, hrU'⟩, h⟩)
  refine hr2 (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_inter.2 ⟨hkb, hkb'⟩, fun x _ hadj => ?_⟩, fun h => ?_⟩)
  · by_contra hne
    refine c4 (mem_biUnion.2 ⟨x, ?_, mem_filter.2 ⟨hU hrU, hadj.symm⟩⟩)
    by_cases hx : x ∈ U
    · exact mem_union_left _ (mem_sdiff.2 ⟨hx, fun h => hne ⟨fun _ => h, fun _ => hx⟩⟩)
    · refine mem_union_right _ (mem_sdiff.2 ⟨?_, hx⟩)
      by_contra h; exact hne ⟨fun h' => absurd h' hx, fun h' => absurd h' h⟩
  · rcases mem_union.1 h with h | h
    exacts [c1 h, c2 h]

lemma cor_card (hp : ∀ r ∈ R, (R.filter fun x => H.Adj r x).card ≤ 1) (he : Function.Injective e) (hθ : 1 ≤ θ)
    {U U' : Finset V} (hU : U ⊆ R) (hU' : U' ⊆ R) {Δ : ℕ} (hD : (U \ U' ∪ U' \ U).card ≤ Δ) :
    (kpt H R e θ U).card ≤ (cor H R e θ U U').card + (4 * Δ + 10) := by
  have h2 := card_dsg (θ := θ) hp he hU
  have h3 := card_dsg (θ := θ) hp he hU'
  have h4 := card_biUnion_le_card_mul (U \ U' ∪ U' \ U) (fun x => R.filter fun y => H.Adj x y) 1 fun x hx => hp x (by
    rcases mem_union.1 hx with h | h
    · exact hU (mem_sdiff.1 h).1
    · exact hU' (mem_sdiff.1 h).1)
  have h5 := card_beyond (θ := θ) hp he hθ hU hU' (Δ := Δ) ((card_le_card subset_union_right).trans hD)
  have k1 := card_le_card (kpt_sdiff_cor (H := H) (e := e) (θ := θ) U U' hU)
  have k2 := card_union_le (dsg H R e θ U ∪ dsg H R e θ U') ((U \ U' ∪ U' \ U) ∪
      (((U \ U' ∪ U' \ U).biUnion fun x => R.filter fun y => H.Adj x y) ∪ ((kb H R e θ U ∩ U') \ kb H R e θ U')))
  have k3 := card_union_le (dsg H R e θ U) (dsg H R e θ U')
  have k4 := card_union_le (U \ U' ∪ U' \ U)
    (((U \ U' ∪ U' \ U).biUnion fun x => R.filter fun y => H.Adj x y) ∪ ((kb H R e θ U ∩ U') \ kb H R e θ U'))
  have k5 := card_union_le ((U \ U' ∪ U' \ U).biUnion fun x => R.filter fun y => H.Adj x y)
    ((kb H R e θ U ∩ U') \ kb H R e θ U')
  have k6 := card_le_card_sdiff_add_card (t := cor H R e θ U U') (s := kpt H R e θ U)
  omega

lemma cor_symm (U U' : Finset V) : cor H R e θ U U' = cor H R e θ U' U := by
  unfold cor
  rw [inter_comm, union_comm (dsg H R e θ U)]
  congr 1
  refine filter_congr fun r _ => ?_
  simp only [iff_comm]

/-- The labels and the choice, for a graph and a set `R`. -/
noncomputable def choice (H : SimpleGraph V) [i : DecidableRel H.Adj] (R : Finset V) (e : V → ℕ) (θ Δ : ℕ)
    (deg : ∀ v, (univ.filter fun w => H.Adj v w).card ≤ Δ) (pair : ∀ r ∈ R, (R.filter fun x => H.Adj r x).card ≤ 1)
    (pos : 1 ≤ θ) : Pack V where
  H := H
  dec := i
  R := R
  θ := θ
  Δ := Δ
  c := 4 * Δ + 10
  deg := deg
  pair := pair
  pos := pos
  kept Z := kpt H R e θ (avl H R Z)
  jj Z p := cor H R e θ (avl H R Z) (avl H R (tog p Z))
  dd Z := dsg H R e θ (avl H R Z)

variable {Δ : ℕ} {deg : ∀ v, (univ.filter fun w => H.Adj v w).card ≤ Δ}
  {pair : ∀ r ∈ R, (R.filter fun x => H.Adj r x).card ≤ 1} {pos : 1 ≤ θ}

/-- **The choice has the required properties.** -/
theorem choice_good (he : Function.Injective e) : (choice H R e θ Δ deg pair pos).Good := by
  set s := choice H R e θ Δ deg pair pos with hs
  have hU : ∀ Z, avl H R Z ⊆ R := fun Z => filter_subset _ _
  have hav : ∀ Z Z', (∀ a ∉ R, a ∈ Z ↔ a ∈ Z') → avl H R Z = avl H R Z' := fun Z Z' h => Pack.av_congr (s := s) h
  have htog : ∀ Z Z' p, (∀ a ∉ R, a ∈ Z ↔ a ∈ Z') → ∀ a ∉ R, a ∈ tog p Z ↔ a ∈ tog p Z' := by
    intro Z Z' p h a ha
    by_cases hap : a = p
    · subst hap; rw [mem_tog, mem_tog, h a ha]
    · rw [mem_tog_of_ne hap, mem_tog_of_ne hap, h a ha]
  refine
    { kept_congr := fun Z Z' h => by change kpt H R e θ (avl H R Z) = _; rw [hav Z Z' h]; rfl
      dd_congr := fun Z Z' h => by change dsg H R e θ (avl H R Z) = _; rw [hav Z Z' h]; rfl
      jj_congr := fun Z Z' p h => by
        change cor H R e θ (avl H R Z) (avl H R (tog p Z)) = _
        rw [hav Z Z' h, hav _ _ (htog Z Z' p h)]; rfl
      kept_sub := fun Z => kpt_subset _
      kept_closed := fun Z r hr r' hr' hadj => ?_
      kept_small := fun Z h => ?_
      kept_ge := fun Z h => ?_
      kept_le := fun Z h => ?_
      jj_symm := fun Z p => by
        change cor H R e θ (avl H R (tog p Z)) (avl H R (tog p (tog p Z))) = cor H R e θ (avl H R Z) (avl H R (tog p Z))
        rw [tog_tog, cor_symm]
      jj_sub := fun Z p r hr => ?_
      jj_closed := fun Z p r hr r' hr' hadj => ?_
      jj_card := fun Z p hpR => ?_
      dd_disj := fun Z p => ?_ }
  · rcases mem_union.1 hr with h | h
    · exact mem_union_left _ (kb_closed pair (hU Z) r h r' hr' hadj)
    · exact mem_union_right _ (dsg_closed pair (hU Z) r h r' hr' hadj)
  · have h' : ¬ 2 ^ θ ≤ num H (avl H R Z) := not_le.2 h
    change kpt H R e θ (avl H R Z) = avl H R Z
    unfold kpt kb dsg; rw [if_neg h', if_neg h', union_empty]
  · have h' : 2 ^ θ ≤ num H (avl H R Z) := h
    refine (tc_spec (R := R) (e := e) h').trans (num_mono ?_)
    refine subset_trans ?_ (subset_union_left (s₂ := dsg H R e θ (avl H R Z)))
    unfold kb; rw [if_pos h']
  · refine (num_kpt_le pair he pos (hU Z) h).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_))
    change 6 ≤ 4 * Δ + 10; omega
  · have := (mem_sdiff.1 hr).1
    exact mem_union_left _ (mem_inter.1 (mem_filter.1 this).1).1
  · -- closedness of the core
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hr
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    obtain ⟨h5, h6⟩ := mem_inter.1 h3
    have hrU := kb_subset _ h5
    have hrU' := kb_subset _ h6
    have hr'U : r' ∈ avl H R Z := kpt_subset _ hr'
    have hr'U' : r' ∈ avl H R (tog p Z) := (h4 r' (hU _ hr'U) hadj).1 hr'U
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_inter.2 ⟨kb_closed pair (hU _) r h5 r' hr'U hadj,
      kb_closed pair (hU _) r h6 r' hr'U' hadj⟩, fun x hx hx' => ?_⟩, fun hc => h2 ?_⟩
    · have : x = r := card_le_one.1 (pair r' (hU _ hr'U)) x (mem_filter.2 ⟨hx, hx'⟩) r
        (mem_filter.2 ⟨hU _ hrU, hadj.symm⟩)
      rw [this]; exact ⟨fun _ => hrU', fun _ => hrU⟩
    · rcases mem_union.1 hc with hc | hc
      · exact mem_union_left _ (dsg_closed pair (hU _) r' hc r hrU hadj.symm)
      · exact mem_union_right _ (dsg_closed pair (hU _) r' hc r hrU' hadj.symm)
  · -- size of the core
    change (kpt H R e θ (avl H R Z)).card ≤ (cor H R e θ (avl H R Z) (avl H R (tog p Z))).card + (4 * Δ + 10)
    set U := avl H R Z with hUd
    set U' := avl H R (tog p Z) with hU'd
    set D := U \ U' ∪ U' \ U with hD
    have hDp : D ⊆ univ.filter fun w => H.Adj p w := by
      have key : ∀ Z : Finset V, avl H R Z \ avl H R (tog p Z) ⊆ univ.filter fun w => H.Adj p w := by
        intro Z r hr
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hr
        rw [avl, mem_filter] at h1 h2
        push Not at h2
        obtain ⟨a, ha, haR, hadj⟩ := h2 h1.1
        have hap : a = p := by
          by_contra hc
          exact h1.2 a ((mem_tog_of_ne hc).1 ha) haR hadj
        rw [← hap]; exact mem_filter.2 ⟨mem_univ _, hadj.symm⟩
      refine union_subset (key Z) ?_
      have := key (tog p Z)
      rwa [tog_tog] at this
    have hDc : D.card ≤ Δ := (card_le_card hDp).trans (deg p)
    exact cor_card pair he pos (hU Z) (hU (tog p Z)) hDc
  · exact disjoint_left.2 fun a ha ha' => (mem_sdiff.1 ha).2 (mem_union_left _ ha')

/-- **One of the two cases of the reinsertion holds.** -/
theorem choice_split (he : Function.Injective e) : (choice H R e θ Δ deg pair pos).Split := by
  intro Z h
  have hUR : avl H R Z ⊆ R := filter_subset _ _
  have hb : 2 ^ θ ≤ num H (avl H R Z) := h
  change ∃ d, (d ∈ kpt H R e θ (avl H R Z) ∧ d ∈ dsg H R e θ (avl H R Z) ∧ ∀ r ∈ avl H R Z, ¬ H.Adj d r) ∨
    ((∀ r ∈ avl H R Z, ∃ r' ∈ avl H R Z, H.Adj r r') ∧
      (∃ q, (avl H R Z \ kpt H R e θ (avl H R Z)).card = 4 * q) ∧ d ∈ kpt H R e θ (avl H R Z) ∧
        d ∈ dsg H R e θ (avl H R Z))
  generalize avl H R Z = U at hUR hb
  have hdsg : dsg H R e θ U = dg H R e θ U := by unfold dsg; rw [if_pos hb]
  have hsubk : dsg H R e θ U ⊆ kpt H R e θ U := subset_union_right
  by_cases hsg : (sg H U).Nonempty
  · obtain ⟨d, hd, hmin⟩ := exists_min_image (sg H U) (cl H R e) hsg
    have h1 : d ∈ dsg H R e θ U := by
      rw [hdsg]; unfold dg; rw [if_pos hsg]; exact mem_filter.2 ⟨hd, hmin⟩
    exact ⟨d, Or.inl ⟨hsubk h1, h1, (mem_filter.1 hd).2⟩⟩
  have hall : ∀ r ∈ U, ∃ r' ∈ U, H.Adj r r' := by
    intro r hr
    by_contra hc
    push Not at hc
    exact hsg ⟨r, mem_filter.2 ⟨hr, hc⟩⟩
  have hne : U.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl
    rw [num_empty] at hb
    have : 2 ^ 1 ≤ 2 ^ θ := Nat.pow_le_pow_right two_pos pos
    omega
  obtain ⟨d, hd, hmin⟩ := exists_min_image U (cl H R e) hne
  have hdlo : d ∈ lo H R e U := mem_filter.2 ⟨hd, hmin⟩
  have hdd : d ∈ dsg H R e θ U := by
    rw [hdsg]; unfold dg; rw [if_neg hsg]; split_ifs
    · exact hdlo
    · exact mem_union_left _ hdlo
  refine ⟨d, Or.inr ⟨hall, ?_, hsubk hdd, hdd⟩⟩
  have hpU : ∀ T ⊆ U, ∀ r ∈ T, (T.filter fun x => H.Adj r x).card ≤ 1 := fun T hT r hr =>
    (card_le_card (filter_subset_filter _ (hT.trans hUR))).trans (pair r (hUR (hT hr)))
  -- unions of components have an even number of elements
  have heven : ∀ T ⊆ U, (∀ r ∈ T, ∀ r' ∈ U, H.Adj r r' → r' ∈ T) → ∃ h, T.card = 2 * h := by
    intro T hT hcl
    obtain ⟨h, h1, -⟩ := sgs_double (H := H) _ T le_rfl (hpU T hT) fun r hr => by
      obtain ⟨r', hr', hadj⟩ := hall r (hT hr)
      exact ⟨r', hcl r hr r' hr' hadj, hadj⟩
    exact ⟨h, h1⟩
  have hcl' : ∀ r ∈ U, ∀ r' ∈ U, H.Adj r r' → cl H R e r = cl H R e r' := fun r hr r' hr' hadj =>
    cl_adj pair (hUR hr) (hUR hr') hadj
  have hkb : kb H R e θ U = cut H R e U (tc H R e θ U) := by unfold kb; rw [if_pos hb]
  set C := cut H R e U (tc H R e θ U) with hC
  set O := U \ (C ∪ lo H R e U) with hO
  by_cases h4 : O.card % 4 = 0
  · have e1 : kpt H R e θ U = C ∪ lo H R e U := by
      unfold kpt; rw [hkb, hdsg]; unfold dg; rw [if_neg hsg, if_pos h4]
    refine ⟨O.card / 4, ?_⟩
    rw [e1]; change O.card = _; omega
  · have e1 : kpt H R e θ U = C ∪ (lo H R e U ∪ hi H R e U) := by
      unfold kpt; rw [hkb, hdsg]; unfold dg; rw [if_neg hsg, if_neg h4]
    have hOU : O ⊆ U := sdiff_subset
    have hmemO : ∀ x, x ∈ O ↔ x ∈ U ∧ tc H R e θ U ≤ cl H R e x ∧ ∃ u ∈ U, cl H R e u < cl H R e x := by
      intro x
      rw [hO, mem_sdiff, mem_union, hC, cut, lo, mem_filter, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        push Not at h2
        obtain ⟨u, hu, hu'⟩ := h2.2 h1
        exact ⟨h1, h2.1 h1, u, hu, hu'⟩
      · rintro ⟨h1, h2, u, hu, hu'⟩
        refine ⟨h1, ?_⟩
        rintro (h | h)
        · exact absurd h.2 (not_lt.2 h2)
        · exact absurd (h.2 u hu) (not_le.2 hu')
    obtain ⟨a, ha⟩ := heven O hOU fun r hr r' hr' hadj => by
      rw [hmemO] at hr ⊢
      rw [← hcl' r hr.1 r' hr' hadj]; exact ⟨hr', hr.2⟩
    obtain ⟨b, hb'⟩ := heven (hi H R e U) (filter_subset _ _) fun r hr r' hr' hadj => by
      rw [hi, mem_filter] at hr ⊢
      rw [← hcl' r hr.1 r' hr' hadj]; exact ⟨hr', hr.2⟩
    have hOne : O.Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h0; rw [h0] at h4; simp at h4
    obtain ⟨x, hx⟩ := hOne
    obtain ⟨hxU, hx1, u, hu, hu'⟩ := (hmemO x).1 hx
    have hhiO : hi H R e U ⊆ O := by
      intro y hy
      obtain ⟨hyU, hy'⟩ := mem_filter.1 hy
      exact (hmemO y).2 ⟨hyU, hx1.trans (hy' x hxU), u, hu, hu'.trans_le (hy' x hxU)⟩
    have hhine : (hi H R e U).Nonempty := by
      obtain ⟨m, hm, hmax⟩ := exists_max_image U (cl H R e) hne
      exact ⟨m, mem_filter.2 ⟨hm, hmax⟩⟩
    have hhi2 : (hi H R e U).card ≤ 2 := card_same pair he ((filter_subset _ _).trans hUR) (hi_same U)
    have hhi1 := hhine.card_pos
    have e2 : U \ kpt H R e θ U = O \ hi H R e U := by
      rw [e1, hO, sdiff_sdiff_left, ← union_assoc]
    rw [e2, card_sdiff_of_subset hhiO]
    exact ⟨(O.card - 2) / 4, by omega⟩

end Choice

end IndepPos
