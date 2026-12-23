module

public import RuskeySavage.Levels.ContractingForests
public import RuskeySavage.Levels.GapFromRows
public import RuskeySavage.Tools.RemovalStatement

@[expose] public section

/-!
# Contracting links and forbidding links

`contract`: from (F1) to (F3) for a forest `P`, contract a set `K` of links (all in different pieces) and forbid a
small set `X` of links. If the positions touched, `Θ`, are locally few, one gets (F1) to (F3) for the new forest
`P' = P ∪ K`, with `(a, B)` replaced by `(a/2, B + 1)` and a loss of `3 m₀` rows in the lists 1 to 3 and of `2 |Θ|`
rows in the lists 4. The correction of the weights is the removal proposition (`ToolRemoval`), applied in each region.

The places of `P'` are renamed: if an isolated position `v` is used through its place `(v, false)`, the place that
remains is called `(v, false)` in `P'`. This is the map `phi`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ}

/-! ## Extension by zero -/

section Ext

variable {β : Type} [Fintype β] [DecidableEq β]

/-- Extension by zero of a weight on a subtype. -/
noncomputable def extW (S : Finset β) (Y : Sym2 {p // p ∈ S} → ℝ) (e : Sym2 β) : ℝ :=
  ∑ e' : Sym2 {p // p ∈ S}, if e'.map Subtype.val = e then Y e' else 0

lemma extW_mk {S : Finset β} (Y : Sym2 {p // p ∈ S} → ℝ) (p q : {p // p ∈ S}) :
    extW S Y s(p.1, q.1) = Y s(p, q) := by
  unfold extW
  rw [sum_eq_single s(p, q)]
  · rw [if_pos (by simp)]
  · intro e' _ he
    refine if_neg fun h => he ?_
    exact Sym2.map.injective Subtype.val_injective (h.trans (by simp))
  · exact fun h => absurd (mem_univ _) h

lemma extW_off {S : Finset β} (Y : Sym2 {p // p ∈ S} → ℝ) {p q : β} (h : ¬ (p ∈ S ∧ q ∈ S)) :
    extW S Y s(p, q) = 0 := by
  refine sum_eq_zero fun e' _ => if_neg fun h' => h ?_
  induction e' using Sym2.ind with
  | h a b =>
    rw [Sym2.map_mk] at h'
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ a.2, h2 ▸ b.2⟩
    · exact ⟨h2 ▸ b.2, h1 ▸ a.2⟩

end Ext

/-! ## The gap of a region under (F1) to (F3) -/

section Region

variable {a B t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {P : Finset (Sym2 (V n))}
  {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool} {A : V n → Finset (V n)}

lemma freeHor_free {e : Sym2 (V n)} (h : e ∈ freeHor M o) : e ∈ freeE M := by
  unfold freeHor at h; exact (mem_filter.1 h).1

lemma exists_mem_of_card {γ : Type*} {s : Finset γ} {t : ℝ} (ht : 1 ≤ t) (h : t ≤ s.card) : s.Nonempty := by
  rw [← card_pos]
  have : (0 : ℝ) < s.card := by linarith
  exact_mod_cast this

/-- (F2), (F3) give the rows for all the active places. -/
lemma rows_of_wiring (hW : Wiring a B t₁ t₄ M o P W Prot priv A) (h1 : 1 ≤ t₁) {C : ℝ}
    (h4 : (n : ℝ) ^ (-C) * regSize o ≤ t₄) (j : Bool) : RowsOK C M o j W (Active P) priv A where
  sub x y hy := (hW.A_sub x y hy).2
  star p hp y hy _ := hW.A_link p hp y hy
  one x _ := by
    obtain ⟨y, hy⟩ := exists_mem_of_card h1 (hW.A_card x)
    exact ⟨y, hy, hW.prot_active y (hW.A_sub x y hy).1⟩
  two x _ i hg := by
    obtain ⟨k, hk⟩ := exists_mem_of_card h1 (hW.list2 i x hg)
    obtain ⟨-, h2, h3, h5⟩ := mem_filter.1 hk
    exact ⟨k, h2, h3, (hW.link _ _ h5).1, (hW.link _ _ h5).2.1, h5⟩
  three x _ i i' hii hi hi' _ _ := by
    obtain ⟨k, hk⟩ := exists_mem_of_card h1 (hW.list3 x i i' hii hi hi')
    obtain ⟨hk1, -, e1, e2, e3, e4⟩ := mem_filter.1 hk
    exact ⟨k, (mem_list3.1 hk1).1, (hW.link _ _ e1).2.1, (hW.link _ _ e2).2.1, (hW.link _ _ e3).2.1,
      e1, e2, e3, e4⟩
  four i hi := by
    refine h4.trans ((hW.list4 j i hi).trans ?_)
    have h : ((list4 M o j i).filter fun x => x ∈ Prot ∧ fl i x ∈ Prot ∧
        W s((x, priv x), (fl i x, priv (fl i x))) ≠ 0) ⊆ (list4 M o j i).filter fun x =>
          Active P (pv priv x) ∧ Active P (pv priv (fl i x)) ∧ W s(pv priv x, pv priv (fl i x)) ≠ 0 := by
      intro x hx
      obtain ⟨h1, -, -, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨h1, (hW.link _ _ h2).1, (hW.link _ _ h2).2.1, h2⟩
    exact_mod_cast card_le_card h

/-- The active places of the region `j`. -/
noncomputable def plR (o : Option (Fin n)) (P : Finset (Sym2 (V n))) (j : Bool) : Finset (Place n) :=
  univ.filter fun p => Active P p ∧ regBit o p.1 = j

lemma mem_plR {j : Bool} {p : Place n} : p ∈ plR o P j ↔ Active P p ∧ regBit o p.1 = j := by
  simp [plR]

lemma regBit_eq_iff {j : Bool} (hj : o = none → j = false) (v : V n) : regBit o v = j ↔ v ∈ region o j := by
  cases o with
  | none => simp [regBit, hj rfl]
  | some s => simp [regBit]

/-- Linked places are in the same region. -/
lemma Wiring.reg_eq (hW : Wiring a B t₁ t₄ M o P W Prot priv A) {p q : Place n} (h : W s(p, q) ≠ 0) :
    regBit o p.1 = regBit o q.1 := by
  have h1 := (hW.link _ _ h).2.2.1
  obtain ⟨i, hi⟩ := adj_iff_flip.1 (show (Q n).Adj p.1 q.1 from (mem_freeE.1 (freeHor_free h1)).1)
  rw [hi] at h1 ⊢
  exact (regBit_fl (mem_freeHor_mk.1 h1).2 _).symm

/-- Degrees in a region. -/
lemma Wiring.deg_region (hW : Wiring a B t₁ t₄ M o P W Prot priv A) {j : Bool} {p : Place n}
    (hp : p ∈ plR o P j) : wdeg (restrictTo W (plR o P j)) p = 1 := by
  rw [← hW.deg_one p (mem_plR.1 hp).1]
  refine sum_congr rfl fun q _ => ?_
  rw [restrictTo_mk]
  by_cases hq : q ∈ plR o P j
  · rw [if_pos ⟨hp, hq⟩]
  · rw [if_neg fun h => hq h.2]
    by_contra h0
    refine hq (mem_plR.2 ⟨(hW.link _ _ (Ne.symm h0)).2.1, ?_⟩)
    rw [← Wiring.reg_eq hW (Ne.symm h0)]; exact (mem_plR.1 hp).2

/-- **The gap after contraction.** -/
theorem gap_of_wiring (hW : Wiring a B t₁ t₄ M o P W Prot priv A) (hM : ∀ v, deg M v ≤ 1) (h1 : 1 ≤ t₁)
    (h4 : (n : ℝ) ^ (-4 : ℝ) * regSize o ≤ t₄) (hn : 20 ≤ n) (j : Bool) :
    HasGap (restrictTo W (plR o P j)) ((n : ℝ) ^ (-(2 * max B 4 + 7))) := by
  have hge : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  by_cases hj : o = none ∧ j = true
  · -- no place
    have h0 : plR o P j = ∅ := by
      refine filter_eq_empty_iff.2 fun p _ h => ?_
      rw [hj.1, hj.2] at h; exact absurd h.2 (by simp [regBit])
    intro g
    refine ⟨0, ?_⟩
    have h5 : ∀ p, wdeg (restrictTo W (plR o P j)) p = 0 := fun p =>
      wdeg_restrict_off W _ (by rw [h0]; simp)
    simp only [h5, zero_mul, sum_const_zero, mul_zero]
    exact sum_nonneg fun e _ => mul_nonneg (by
      unfold restrictTo; split_ifs <;> [exact hW.nonneg e; exact le_rfl]) (sqDiff_nonneg g e)
  · have hj' : o = none → j = false := fun h => by
      cases j
      · rfl
      · exact absurd ⟨h, rfl⟩ hj
    have h5 := gap_of_act (rows_of_wiring hW h1 (C := max B 4) (by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h4
      exact Real.rpow_le_rpow_of_exponent_le hge (by linarith [le_max_right B 4])) j) hM
      (by linarith [le_max_right B 4]) hn hW.nonneg
      (fun e he => (Real.rpow_le_rpow_of_exponent_le hge (by linarith [le_max_left B 4])).trans (hW.floor e he))
      (S := plR o P j) (fun p => by rw [mem_plR, regBit_eq_iff hj']) (K := 1) (fun p => by
        by_cases hp : p ∈ plR o P j
        · exact (Wiring.deg_region hW hp).le
        · rw [wdeg_restrict_off W _ hp]; norm_num)
    rwa [div_one] at h5

end Region

/-! ## The new places -/

section Phi

variable {P : Finset (Sym2 (V n))} {K : Finset (Place n × Place n)}

/-- The places used by the contracted links. -/
noncomputable def used (K : Finset (Place n × Place n)) : Finset (Place n) :=
  K.image Prod.fst ∪ K.image Prod.snd

lemma mem_used {p : Place n} : p ∈ used K ↔ ∃ κ ∈ K, p = κ.1 ∨ p = κ.2 := by
  unfold used
  simp only [mem_union, mem_image]
  constructor
  · rintro (⟨κ, h, rfl⟩ | ⟨κ, h, rfl⟩)
    · exact ⟨κ, h, Or.inl rfl⟩
    · exact ⟨κ, h, Or.inr rfl⟩
  · rintro ⟨κ, h, rfl | rfl⟩
    · exact Or.inl ⟨κ, h, rfl⟩
    · exact Or.inr ⟨κ, h, rfl⟩

/-- The positions of the contracted links. -/
def posK (K : Finset (Place n × Place n)) : Finset (V n × V n) := K.image fun κ => (κ.1.1, κ.2.1)

/-- The new forest. -/
def newP (P : Finset (Sym2 (V n))) (K : Finset (Place n × Place n)) : Finset (Sym2 (V n)) :=
  P ∪ edgesOf (posK K)

/-- The links to contract: between active places, all in different pieces. -/
structure Links (P : Finset (Sym2 (V n))) (K : Finset (Place n × Place n)) : Prop where
  act : ∀ κ ∈ K, Active P κ.1 ∧ Active P κ.2 ∧ ¬ Reach P κ.1.1 κ.2.1
  diff : ∀ κ ∈ K, ∀ κ' ∈ K, κ ≠ κ' → ¬ Reach P κ.1.1 κ'.1.1 ∧ ¬ Reach P κ.1.1 κ'.2.1 ∧
    ¬ Reach P κ.2.1 κ'.1.1 ∧ ¬ Reach P κ.2.1 κ'.2.1

/-- The old place that corresponds to a new one. -/
noncomputable def phi (K : Finset (Place n × Place n)) (p : Place n) : Place n :=
  if p ∈ used K then (p.1, !p.2) else p

lemma phi_fst (p : Place n) : (phi K p).1 = p.1 := by unfold phi; split_ifs <;> rfl

lemma phi_of_not {p : Place n} (h : p ∉ used K) : phi K p = p := if_neg h

variable (hK : Links P K)
include hK

lemma Links.apart : Apart P (posK K) := by
  constructor
  · intro p hp
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hp
    obtain ⟨h1, h2, h3⟩ := hK.act κ hκ
    exact ⟨h1.deg_le_one, h2.deg_le_one, h3⟩
  · intro p hp p' hp' hne
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hp
    obtain ⟨κ', hκ', rfl⟩ := mem_image.1 hp'
    exact hK.diff κ hκ κ' hκ' fun h => hne (by rw [h])

/-- Two used places at the same position are equal. -/
lemma Links.used_inj {p q : Place n} (hp : p ∈ used K) (hq : q ∈ used K) (h : p.1 = q.1) : p = q := by
  obtain ⟨κ, hκ, hp⟩ := mem_used.1 hp
  obtain ⟨κ', hκ', hq⟩ := mem_used.1 hq
  have hr : Reach P p.1 q.1 := by rw [h]; exact Reachable.refl _
  by_cases hne : κ = κ'
  · subst hne
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rfl
    · exact absurd hr (hK.act κ hκ).2.2
    · exact absurd hr.symm' (hK.act κ hκ).2.2
    · rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hK.diff κ hκ κ' hκ' hne
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    exacts [absurd hr h1, absurd hr h2, absurd hr h3, absurd hr h4]

lemma Links.used_active {p : Place n} (hp : p ∈ used K) : Active P p := by
  obtain ⟨κ, hκ, rfl | rfl⟩ := mem_used.1 hp
  · exact (hK.act κ hκ).1
  · exact (hK.act κ hκ).2.1

variable (hP : IsLinearForest P)
include hP

/-- Degrees in the new forest. -/
lemma Links.deg_new (v : V n) : deg (newP P K) v = deg P v + if ∃ c, (v, c) ∈ used K then 1 else 0 := by
  obtain ⟨-, h1, h2, -⟩ := merge_links hP hK.apart
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    obtain ⟨κ, hκ, h3 | h3⟩ := mem_used.1 hc
    · have := (h2 _ (mem_image_of_mem _ hκ)).1
      rw [show v = κ.1.1 by rw [← h3]]; exact this
    · have := (h2 _ (mem_image_of_mem _ hκ)).2
      rw [show v = κ.2.1 by rw [← h3]]; exact this
  · rw [add_zero]
    refine h1 v fun p hp => ?_
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hp
    exact ⟨fun h' => h ⟨κ.1.2, mem_used.2 ⟨κ, hκ, Or.inl (by rw [h'])⟩⟩,
      fun h' => h ⟨κ.2.2, mem_used.2 ⟨κ, hκ, Or.inr (by rw [h'])⟩⟩⟩

/-- A new place is an unused old place. -/
lemma Links.phi_active {p : Place n} (hp : Active (newP P K) p) : Active P (phi K p) ∧ phi K p ∉ used K := by
  obtain ⟨v, c⟩ := p
  have hd := hK.deg_new hP v
  have hd1 := hp.deg_le_one
  simp only at hd1
  by_cases h : ∃ c, (v, c) ∈ used K
  · -- the position was isolated, and its place `false` remains
    rw [if_pos h] at hd
    have h0 : deg P v = 0 := by omega
    have hc : c = false := by
      cases c
      · rfl
      · have : deg (newP P K) v = 0 := by simpa [Active] using hp
        omega
    subst hc
    have hact : ∀ c, Active P (v, c) := fun c => by cases c <;> simp [Active, h0]
    obtain ⟨c, hcu⟩ := h
    unfold phi
    split_ifs with h1
    · refine ⟨hact _, fun h2 => ?_⟩
      have := hK.used_inj h1 h2 rfl
      simp at this
    · exact ⟨hact _, h1⟩
  · rw [if_neg h, add_zero] at hd
    have h1 : (v, c) ∉ used K := fun h' => h ⟨c, h'⟩
    rw [phi_of_not h1]
    refine ⟨?_, h1⟩
    unfold Active at hp ⊢
    simp only at hp ⊢
    rwa [hd] at hp

lemma Links.phi_inj {p q : Place n} (hp : Active (newP P K) p) (hq : Active (newP P K) q)
    (h : phi K p = phi K q) : p = q := by
  have h1 : p.1 = q.1 := by rw [← phi_fst (K := K) p, h, phi_fst]
  by_cases h2 : p ∈ used K
  · by_cases h3 : q ∈ used K
    · exact hK.used_inj h2 h3 h1
    · -- both are named `false`
      exfalso
      have hd := hK.deg_new hP p.1
      rw [if_pos ⟨p.2, h2⟩] at hd
      have a1 : ∀ r : Place n, r.1 = p.1 → Active (newP P K) r → r.2 = false := by
        intro r hr hra
        cases hc : r.2
        · rfl
        · have : deg (newP P K) r.1 = 0 := by simpa [Active, hc] using hra
          rw [hr] at this; omega
      exact h3 ((Prod.ext h1.symm ((a1 q h1.symm hq).trans (a1 p rfl hp).symm)) ▸ h2)
  · by_cases h3 : q ∈ used K
    · exfalso
      have hd := hK.deg_new hP q.1
      rw [if_pos ⟨q.2, h3⟩] at hd
      have a1 : ∀ r : Place n, r.1 = q.1 → Active (newP P K) r → r.2 = false := by
        intro r hr hra
        cases hc : r.2
        · rfl
        · have : deg (newP P K) r.1 = 0 := by simpa [Active, hc] using hra
          rw [hr] at this; omega
      exact h2 ((Prod.ext h1 ((a1 p h1 hp).trans (a1 q rfl hq).symm)) ▸ h3)
    · rwa [phi_of_not h2, phi_of_not h3] at h

lemma Links.phi_surj {q : Place n} (hq : Active P q) (hu : q ∉ used K) :
    ∃ p, Active (newP P K) p ∧ phi K p = q := by
  obtain ⟨v, c⟩ := q
  have hd := hK.deg_new hP v
  by_cases h : ∃ c, (v, c) ∈ used K
  · rw [if_pos h] at hd
    obtain ⟨c', hc'⟩ := h
    have hne : c' = !c := by
      cases c <;> cases c' <;> first | rfl | exact absurd hc' hu
    subst hne
    -- both places at `v`: the position is isolated
    have h0 : deg P v = 0 := by
      cases c
      · have := hK.used_active hc'
        simpa [Active] using this
      · simpa [Active] using hq
    refine ⟨(v, false), by simp [Active, hd, h0], ?_⟩
    unfold phi
    cases c
    · exact if_neg hu
    · exact if_pos hc'
  · rw [if_neg h, add_zero] at hd
    refine ⟨(v, c), ?_, phi_of_not hu⟩
    unfold Active at hq ⊢
    simp only at hq ⊢
    rwa [hd]

/-- **Count of the new places** with a property of the position. -/
lemma Links.card_new (T : V n → Prop) [DecidablePred T] :
    (univ.filter fun p : Place n => Active (newP P K) p ∧ T p.1).card +
      ((used K).filter fun p => T p.1).card = (univ.filter fun p : Place n => Active P p ∧ T p.1).card := by
  have h1 : (univ.filter fun p : Place n => Active P p ∧ T p.1) =
      (univ.filter fun p : Place n => Active (newP P K) p ∧ T p.1).image (phi K) ∪
        (used K).filter fun p => T p.1 := by
    ext q
    rw [mem_union, mem_image, mem_filter, mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      by_cases hu : q ∈ used K
      · exact Or.inr ⟨hu, h2⟩
      · obtain ⟨p, hp, hpq⟩ := hK.phi_surj hP h1 hu
        refine Or.inl ⟨p, mem_filter.2 ⟨mem_univ _, hp, ?_⟩, hpq⟩
        rw [← phi_fst (K := K) p, hpq]; exact h2
    · rintro (⟨p, hp, rfl⟩ | ⟨h1, h2⟩)
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
        exact ⟨mem_univ _, (hK.phi_active hP h1).1, by rw [phi_fst]; exact h2⟩
      · exact ⟨mem_univ _, hK.used_active h1, h2⟩
  rw [h1, card_union_of_disjoint, card_image_of_injOn]
  · intro p hp q hq h
    exact hK.phi_inj hP (mem_filter.1 (mem_coe.1 hp)).2.1 (mem_filter.1 (mem_coe.1 hq)).2.1 h
  · rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact (hK.phi_active hP (mem_filter.1 hp).2.1).2 (mem_filter.1 hq').1

/-- Components of the new forest. -/
lemma Links.reach_new (x y : V n) : Reach (newP P K) x y ↔ Reach P x y ∨ ∃ κ ∈ K,
    (Reach P x κ.1.1 ∧ Reach P κ.2.1 y) ∨ (Reach P x κ.2.1 ∧ Reach P κ.1.1 y) := by
  refine ((merge_links hP hK.apart).2.2.2 x y).trans (or_congr_right ?_)
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hp
    exact ⟨κ, hκ, h⟩
  · rintro ⟨κ, hκ, h⟩
    exact ⟨_, mem_image_of_mem _ hκ, h⟩

end Phi

end Combined.Lev
