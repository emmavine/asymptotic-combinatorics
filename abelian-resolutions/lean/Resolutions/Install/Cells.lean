module

public import Resolutions.Install.Verify

/-!
# The choice of the initial blocks
-/

@[expose] public section

namespace Resolutions.Inst

open Finset
open Groups.Inst (Fam greedy_choice overloaded)
open scoped Classical

variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

/-- Natural numbers which bound the sizes. -/
structure Size (E : Finset (Finset W)) (U : ι → Finset W) (d : Draw W ι) (mv : Finset (Move W ι)) (l : Finset (Op W ι))
    (K e₀ w bd cm : ℕ) : Prop where
  card : Fintype.card ι ≤ Fintype.card W
  many : ∀ k ∈ keys d l, Fintype.card W ≤ 2 * deg E k.1.2 + K
  res : ∀ v, deg (Rs d mv) v ≤ e₀
  row : ∀ i, (WW d mv l i).card ≤ w
  col : ∀ v, (univ.filter fun i => v ∈ WW d mv l i).card ≤ w
  bad : ∀ i, (Bad U d mv l i).card ≤ bd
  mult : ∀ p, (l.filter fun o => o.Pos p ∨ o.Neg p).card ≤ cm

variable {E : Finset (Finset W)} {U : ι → Finset W} {d : Draw W ι} {mv : Finset (Move W ι)} {l : Finset (Op W ι)}
variable {c : Key W ι → Finset W} {K e₀ w bd cm : ℕ}

/-- The other index of an operation. -/
def oth (o : Op W ι) (j : ι) : ι := if o.1.1 = j then o.1.2 else o.1.1

omit [Fintype W] [DecidableEq W] [Fintype ι] in
theorem oth_eq {o : Op W ι} {i j : ι} (h : o.Rows i j) : oth o j = i := by
  unfold oth
  rcases h with h | h
  · have h1 : o.1.1 = i := by rw [h]
    have h2 : o.1.2 = j := by rw [h]
    split_ifs with q
    · rw [h2, ← q, h1]
    · exact h1
  · have h1 : o.1.1 = j := by rw [h]
    have h2 : o.1.2 = i := by rw [h]
    rw [if_pos h1, h2]

section Counts

variable (Z : Size E U d mv l K e₀ w bd cm)
include Z

theorem keys_at (i : ι) : ((keys d l).filter fun k => k.1.1 = i).card ≤ 2 * w := by
  calc _ ≤ ((WW d mv l i) ×ˢ (univ : Finset Bool)).card := by
        refine card_le_card_of_injOn (fun k => (k.1.2, k.2)) (fun k hk => ?_) fun k hk k' hk' e => ?_
        · obtain ⟨h1, h2⟩ := mem_filter.1 hk
          exact mem_product.2 ⟨by rw [← h2]; exact key_W h1, mem_univ _⟩
        · have h2 := (mem_filter.1 hk).2
          have h2' := (mem_filter.1 hk').2
          have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          exact Prod.ext (Prod.ext (h2.trans h2'.symm) e1) e2
    _ ≤ _ := by rw [card_product, card_univ, Fintype.card_bool]; linarith [Z.row i]

theorem keys_name (v : W) : ((keys d l).filter fun k => k.1.2 = v).card ≤ 2 * w := by
  calc _ ≤ ((univ.filter fun i => v ∈ WW d mv l i) ×ˢ (univ : Finset Bool)).card := by
        refine card_le_card_of_injOn (fun k => (k.1.1, k.2)) (fun k hk => ?_) fun k hk k' hk' e => ?_
        · obtain ⟨h1, h2⟩ := mem_filter.1 hk
          exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, by rw [← h2]; exact key_W h1⟩, mem_univ _⟩
        · have h2 := (mem_filter.1 hk).2
          have h2' := (mem_filter.1 hk').2
          have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          exact Prod.ext (Prod.ext e1 (h2.trans h2'.symm)) e2
    _ ≤ _ := by rw [card_product, card_univ, Fintype.card_bool]; linarith [Z.col v]

theorem keys_card : (keys d l).card ≤ Fintype.card W * (2 * w) := by
  rw [card_eq_sum_card_fiberwise (f := fun k => k.1.1) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  refine (sum_le_sum fun i _ => keys_at Z i).trans ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ Z.card

theorem listed_card (j : ι) : ((keys d l).filter fun k => JJ l k j).card ≤ 2 * w + w * cm := by
  have sub : ((keys d l).filter fun k => JJ l k j) ⊆ ((keys d l).filter fun k => k.1.1 = j) ∪
      (WW d mv l j).biUnion fun v => (l.filter fun o => o.Pos (j, v) ∨ o.Neg (j, v)).image fun o => ((oth o j, v), false) := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_filter.1 hk
    rcases h2 with h2 | ⟨h2, o, ho, hp, hr⟩
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h2.symm⟩)
    · have ng := neg_of_pos hp hr
      refine mem_union_right _ (mem_biUnion.2 ⟨k.1.2, mem_WW.2 (.inr (.inr (.inl ⟨o, ho, .inr ng⟩))), ?_⟩)
      exact mem_image.2 ⟨o, mem_filter.2 ⟨ho, .inr ng⟩, Prod.ext (Prod.ext (oth_eq hr) rfl) h2.symm⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add (keys_at Z j) ?_))
  refine (card_biUnion_le_card_mul _ _ cm fun v _ => card_image_le.trans (Z.mult _)).trans ?_
  exact Nat.mul_le_mul_right _ (Z.row j)

theorem JJ_card (k : Key W ι) : (univ.filter fun j => JJ l k j).card ≤ 1 + cm := by
  have sub : (univ.filter fun j => JJ l k j) ⊆
      insert k.1.1 ((l.filter fun o => o.Pos k.1 ∨ o.Neg k.1).image fun o => oth o k.1.1) := by
    intro j hj
    rcases (mem_filter.1 hj).2 with h | ⟨_, o, ho, hp, hr⟩
    · exact mem_insert.2 (.inl h)
    · exact mem_insert.2 (.inr (mem_image.2 ⟨o, mem_filter.2 ⟨ho, .inl hp⟩, oth_eq hr.symm⟩))
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  have := (card_image_le (s := l.filter fun o => o.Pos k.1 ∨ o.Neg k.1) (f := fun o => oth o k.1.1)).trans (Z.mult k.1)
  omega

/-- The initial blocks which contain a point. -/
theorem init_card {t : Finset (Key W ι)} (ht : t ⊆ keys d l) {cap : ℕ} (F : Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap t c)
    (v : W) : (t.filter fun k => v ∈ c k).card ≤ 2 * w + cap := by
  have sub : (t.filter fun k => v ∈ c k) ⊆
      ((keys d l).filter fun k => k.1.2 = v) ∪ t.filter fun k => inc₁ k (c k) v := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_filter.1 hk
    by_cases e : v = k.1.2
    · exact mem_union_left _ (mem_filter.2 ⟨ht h1, e.symm⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h1, e, h2⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add (keys_name Z v) (F.load v)))

variable (G : Geo E)
include G

/-- The points listed at `j`. -/
theorem lst_card {t : Finset (Key W ι)} (ht : t ⊆ keys d l) {cap : ℕ} (F : Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap t c)
    (j : ι) : (univ.filter fun v => ∃ k ∈ t, JJ l k j ∧ Oth (c k) k.1.2 v).card ≤ (2 * w + w * cm) * 2 := by
  have sub : (univ.filter fun v => ∃ k ∈ t, JJ l k j ∧ Oth (c k) k.1.2 v) ⊆
      (t.filter fun k => JJ l k j).biUnion fun k => univ.filter fun v => Oth (c k) k.1.2 v := by
    intro v hv
    obtain ⟨k, h1, h2, h3⟩ := (mem_filter.1 hv).2
    exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨h1, h2⟩, mem_filter.2 ⟨mem_univ _, h3⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 2 fun k hk => ?_).trans ?_)
  · have g := F.good k (mem_filter.1 hk).1
    exact (card_oth G g.2.1 g.1).le
  · exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset_filter _ ht)).trans (listed_card Z j))

theorem exists_cells {cap ov : ℕ} (hc : 0 < cap) (hov : Fintype.card W * (2 * w) * 2 ≤ ov * cap)
    (tot : K + 2 * (e₀ + (2 * w + cap) + ((1 + cm) * (bd + (2 * w + w * cm) * 2) + ov)) < Fintype.card W) :
    ∃ c, Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap (keys d l) c := by
  refine greedy_choice (keys d l) _ _ (fun k b k' b' h => ?_) _ cap fun k hk t ht hkt c F => ?_
  · rcases h with h | ⟨j, v, h1, h2, h3, h4⟩
    · exact .inl h.symm
    · exact .inr ⟨j, v, h2, h1, h4, h3⟩
  set x := k.1.2 with hx
  let load : W → ℕ := fun v => (t.filter fun k' => inc₁ k' (c k') v).card
  let V : Finset W := ((univ.filter fun j => JJ l k j).biUnion fun j => Bad U d mv l j ∪
    univ.filter fun v => ∃ k' ∈ t, JJ l k' j ∧ Oth (c k') k'.1.2 v) ∪ univ.filter fun v => cap ≤ load v
  have hV : V.card ≤ (1 + cm) * (bd + (2 * w + w * cm) * 2) + ov := by
    refine (card_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (card_biUnion_le_card_mul _ _ (bd + (2 * w + w * cm) * 2) fun j _ => ?_).trans
        (Nat.mul_le_mul_right _ (JJ_card Z k))
      exact (card_union_le _ _).trans (add_le_add (Z.bad j) (lst_card Z G ht F j))
    · refine overloaded load (tot := t.card * 2) ?_ hc (le_trans ?_ hov)
      · have : ∑ v, load v = ∑ k' ∈ t, (univ.filter fun v => Oth (c k') k'.1.2 v).card := by
          simp only [load, card_filter]; exact sum_comm
        rw [this, ← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun k' hk' => (card_oth G (F.good k' hk').2.1 (F.good k' hk').1).le
      · exact Nat.mul_le_mul_right _ ((card_le_card ht).trans (keys_card Z))
  let B : Finset (Finset W) := ((Rs d mv).filter fun e => x ∈ e) ∪
    ((t.filter fun k' => x ∈ c k').image c) ∪ E.filter fun e => x ∈ e ∧ ∃ v ∈ V, v ≠ x ∧ v ∈ e
  have hB : B.card < (E.filter fun e => x ∈ e).card := by
    have h1 : B.card ≤ e₀ + (2 * w + cap) + ((1 + cm) * (bd + (2 * w + w * cm) * 2) + ov) := by
      refine (card_union_le _ _).trans (add_le_add ?_ ((card_through G x V).trans hV))
      exact (card_union_le _ _).trans (add_le_add (Z.res x) (card_image_le.trans (init_card Z ht F x)))
    have h2 : Fintype.card W ≤ 2 * deg E x + K := Z.many k hk
    change B.card < deg E x
    omega
  obtain ⟨e, he, hn⟩ := exists_mem_notMem_of_card_lt_card hB
  obtain ⟨n1, hex⟩ := mem_filter.1 he
  have n2 : e ∉ Rs d mv := fun q => hn (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨q, hex⟩)))
  have n3 : ∀ k' ∈ t, e ≠ c k' := fun k' hk' q =>
    hn (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨k', mem_filter.2 ⟨hk', q ▸ hex⟩, q.symm⟩)))
  have n4 : ∀ v, Oth e x v → v ∉ V := fun v h q => hn (mem_union_right _ (mem_filter.2 ⟨n1, hex, v, q, h.1, h.2⟩))
  refine ⟨e, ⟨hex, n1, n2, fun j v hj hv q => ?_⟩, fun k' hk' q => ?_, fun v hv => ?_⟩
  · exact n4 v hv (mem_union_left _ (mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩, mem_union_left _ q⟩))
  · rcases q with q | ⟨j, v, h1, h2, h3, h4⟩
    · exact n3 k' hk' q
    · exact n4 v h3 (mem_union_left _ (mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, h1⟩,
        mem_union_right _ (mem_filter.2 ⟨mem_univ _, k', hk', h2, h4⟩)⟩))
  · by_contra q
    exact n4 v hv (mem_union_right _ (mem_filter.2 ⟨mem_univ _, not_lt.1 q⟩))

end Counts

end Resolutions.Inst
