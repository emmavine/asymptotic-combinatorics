module

public import Duplex.Exchange.Pivot
public import Duplex.Patch.Bounds

@[expose] public section

/-!
# The demands of a good centre satisfy the hypotheses of the exchange

This is the field by field proof of `Patch.Request.Valid`.
-/

namespace Duplex.Exchange
open Finset Scales Patch
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Table V Cell n} {E : Exps} {S : Selection B E}
  {G : Type} [AddCommGroup G] {g : Grid S G} {η Q : ℝ}

namespace Grid

theorem site_valid (g : Grid S G) : g.site.Valid E n where
  three := B.three
  linear := B.linear
  X₀_sub := Selection.X_sub (Nat.zero_le _)
  X_sub := Selection.Xs_sub
  c_nonneg := g.c_nonneg
  c_X := g.c_X
  c_sum := g.c_sum

namespace Good
variable {f : Cell} (hf : g.Good f) (kept : Finset Cell)
include hf

/-- Two distinct cells with a common letter off the centre hit the centre at distinct letters. -/
theorem hit_of_ne {e e' : Cell} {u : V} (hne : e ≠ e') (h1 : u ∈ B.A e) (h2 : u ∈ B.A e') (hu : u ∉ B.A f)
    (h3 : ¬ Disjoint (B.A e) (B.A f)) (h4 : ¬ Disjoint (B.A e') (B.A f)) : B.Hit f e e' := by
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h3
  obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp h4
  refine ⟨x, hx, y, hy, fun h5 => hne ?_, hx', hy'⟩
  subst h5
  exact B.linear _ _ u x (fun h6 => hu (h6 ▸ hx')) h1 hx h2 hy

/-- A marked demand off the roles of `X 0` is a place. -/
theorem exists_spot {e : Cell} (h1 : e ∉ S.dom S.m) (h2 : ¬ Disjoint (B.A e) (B.A f)) (h3 : ¬ Disjoint (B.A e) S.marks)
    (h4 : Disjoint (B.A e) (S.X 0)) : ∃ v k, S.spot f v k = some e := by
  obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp h3
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h2
  have h5 : B.ty x ≠ B.ty v := B.ty_ne hx hv fun h => hf.not_mark hx' (h ▸ hv')
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h5
  refine ⟨v, k, Selection.spot_eq hv' (disjoint_left.mp h4 hv) h1 hv ?_⟩
  rw [hk, ← B.eq_lab hx']
  exact hx

theorem sum_O : ∑ e ∈ (g.request f kept).O, g.site.sig e = ∑ e ∈ (g.request f kept).init, g.site.sig e +
    ∑ e ∈ (g.request f kept).free, g.site.sig e + ∑ v, ∑ k, g.site.osig ((g.request f kept).place v k) := by
  let O : Finset Cell := (g.request f kept).O
  let P : Finset Cell := {e ∈ O | ¬ Disjoint (B.A e) S.marks ∧ Disjoint (B.A e) (S.X 0)}
  have hP : ∀ {e}, e ∈ P ↔ (e ∉ S.dom S.m ∧ ¬ Disjoint (B.A e) (B.A f)) ∧
      ¬ Disjoint (B.A e) S.marks ∧ Disjoint (B.A e) (S.X 0) := by
    intro e
    simp [P, O, request]
  have h1 : ∑ v, ∑ k, g.site.osig ((g.request f kept).place v k) = ∑ e ∈ P, g.site.sig e := by
    rw [← Fintype.sum_prod_type']
    have h2 : ∀ p : V × Fin 2, g.site.osig (S.spot f p.1 p.2) =
        ∑ e ∈ P, if S.spot f p.1 p.2 = some e then g.site.sig e else 0 := by
      intro p
      rcases hp : S.spot f p.1 p.2 with _ | e
      · simp [Site.osig]
      · have h3 : e ∈ P := by
          obtain ⟨h4, -, h5, h6, -⟩ := Selection.spot_some hp
          exact hP.mpr ⟨⟨h5, Selection.spot_touch hp⟩, not_disjoint_iff.mpr ⟨_, h6, h4⟩,
            Selection.role_X₀ (hf.spot_role hp).2 (Selection.spot_some hp).2.1⟩
        simp only [Option.some.injEq]
        rw [sum_ite_eq, if_pos h3]
        rfl
    refine (sum_congr rfl fun p _ => h2 p).trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hP.mp he
    obtain ⟨v, k, h7⟩ := hf.exists_spot h3 h4 h5 h6
    rw [sum_eq_single (v, k), if_pos h7]
    · rintro p - hp
      refine if_neg fun h8 => hp ?_
      have := hf.spot_inj h8 h7
      exact Prod.ext this.1 this.2
    · exact fun h8 => absurd (mem_univ _) h8
  rw [h1]
  have h2 : (g.request f kept).init = {e ∈ O | ¬ Disjoint (B.A e) (S.X 0)} := by ext e; simp [O, request]
  have h3 : (g.request f kept).free = {e ∈ O | Disjoint (B.A e) S.marks} := by ext e; simp [O, request]
  have h4 : ({e ∈ O | Disjoint (B.A e) (S.X 0)} : Finset Cell) = {e ∈ O | Disjoint (B.A e) S.marks} ∪ P := by
    ext e
    have : Disjoint (B.A e) S.marks → Disjoint (B.A e) (S.X 0) := fun h =>
      h.mono_right ((Selection.X_sub (Nat.zero_le _)).trans Selection.Xs_sub)
    simp only [P, mem_union, mem_filter]
    tauto
  have h5 : Disjoint ({e ∈ O | Disjoint (B.A e) S.marks} : Finset Cell) P :=
    disjoint_left.mpr fun e he he' => (mem_filter.mp he').2.1 (mem_filter.mp he).2
  rw [h2, h3, add_assoc, ← sum_union h5, ← h4, add_comm]
  exact (sum_filter_add_sum_filter_not O (fun e => Disjoint (B.A e) (S.X 0)) g.site.sig).symm

theorem count_le (i : ℕ) : (#{e | (e ∈ (g.request f kept).free ∨ ∃ v k, (g.request f kept).place v k = some e) ∧
    (g.request f kept).lev e = i} : ℝ) ≤ n ^ᵣ (E.s i + 2 * E.b) := by
  have h1 : ∀ e, (e ∈ (g.request f kept).free ∨ ∃ v k, (g.request f kept).place v k = some e) →
      S.lev e ≤ S.m ∧ e ∈ S.cand (S.lev e) ∧ Disjoint (B.A e) (S.X 0) ∧ ¬ Disjoint (B.A f) (B.A e) := by
    rintro e (he | ⟨v, k, he⟩)
    · obtain ⟨-, ⟨h1, h2⟩, h3⟩ := mem_filter.mp he
      have h4 := hf.cand h2 h1
      exact ⟨h4.1, h4.2, h3.mono_right ((Selection.X_sub (Nat.zero_le _)).trans Selection.Xs_sub),
        fun h => h2 h.symm⟩
    · have h2 := hf.spot_role he
      exact ⟨h2.1, (Selection.mem_role.mp h2.2).1, Selection.role_X₀ h2.2 (Selection.spot_some he).2.1,
        fun h => Selection.spot_touch he h.symm⟩
  by_cases hi : i ≤ S.m
  · refine le_trans ?_ (hf.count i hi)
    exact_mod_cast card_le_card fun e he => by
      obtain ⟨-, h2, h3⟩ := mem_filter.mp he
      have h4 := h1 e h2
      have h5 : S.lev e = i := h3
      rw [h5] at h4
      exact mem_filter.mpr h4.2
  · rw [filter_eq_empty_iff.mpr]
    · simpa using Real.rpow_nonneg (Nat.cast_nonneg n) _
    · rintro e - ⟨h2, h3⟩
      exact hi ((show S.lev e = i from h3) ▸ (h1 e h2).1)

theorem normal {v : V} {k : Fin 2} {e : Cell} (he : S.spot f v k = some e) (ho : e ∉ (g.request f kept).odd) :
    ∃ F : Finset Cell, room E n (S.lev e) ≤ #F ∧ ∀ e' ∈ F, e' ∉ S.dom S.m ∧ B.A e' ∩ S.marks = {v} ∧
      g.site.sig e' - g.site.sig e ∈ g.gauge.ball (err E n (S.lev e)) := by
  have h1 := hf.spot_role he
  have h2 : e ∉ g.exc v (S.lev e) := fun h => ho (mem_filter.mpr ⟨mem_univ _, v, k, he, h⟩)
  refine ⟨{e' ∈ S.role v (S.lev e) | g.box (S.lev e) (g.site.sig e') = g.box (S.lev e) (g.site.sig e)}, ?_, fun e' he' => ?_⟩
  · by_contra! hc
    refine h2 (mem_filter.mpr ⟨h1.2, ?_⟩)
    exact_mod_cast hc.trans_le (size_ge E n (S.lev e))
  · obtain ⟨h3, h4⟩ := mem_filter.mp he'
    obtain ⟨h5, h6⟩ := Selection.mem_role.mp h3
    exact ⟨Selection.cand_off h1.1 h5, h6, g.near _ h1.1 _ _ h4⟩

theorem not_odd {v : V} {k : Fin 2} {e : Cell} (he : S.spot f v k = some e) (h : e ∉ g.exc v (S.lev e)) :
    e ∉ (g.request f kept).odd := fun ho => by
  obtain ⟨-, v', k', h1, h2⟩ := mem_filter.mp ho
  rw [(hf.spot_inj he h1).1] at h
  exact h h2

theorem partner_spec {v : V} {k : Fin 2} {e : Cell} (he : S.spot f v k = some e) (ho : e ∈ (g.request f kept).odd) :
    (g.request f kept).side e v ≠ k ∧
      ∀ e', S.spot f v ((g.request f kept).side e v) = some e' → e' ∉ (g.request f kept).odd := by
  obtain ⟨-, v', k', h1, h2⟩ := mem_filter.mp ho
  obtain ⟨rfl, rfl⟩ := hf.spot_inj he h1
  rw [hf.side_eq he kept]
  exact ⟨(rev_ne k).symm, fun e' he' => hf.not_odd kept he' (hf.later he h2 he').2⟩

theorem ent_spec {q e : Cell} (hq : q ∈ (g.request f kept).need) (he : e ∈ g.ent (S.coll f q) (S.lev q)) :
    e ∉ S.dom S.m ∧ Disjoint (B.A e) (S.X 0) ∧ ∀ v ∈ B.A e, v ∈ S.marks →
      ∀ e', S.spot f v ((g.request f kept).side q v) = some e' → e' ∉ (g.request f kept).odd := by
  refine ⟨Selection.cand_off (hf.need_off hq).2.2 (ent_cand he), ent_X₀ he, fun v hv hv' e' he' => ?_⟩
  rcases hf.need_cases hq with ⟨-, h1, -⟩ | ⟨w, k, h1, -, h2⟩
  · rw [h1] at he
    exact absurd hv' (disjoint_left.mp (Selection.mem_free.mp he).2 hv)
  · rw [h2] at he
    obtain ⟨-, v', -, h3, -, h4, h5⟩ := mem_filter.mp he
    have h6 : v = v' := mem_singleton.mp ((Selection.mem_role.mp (exc_sub h4)).2 ▸ mem_inter.mpr ⟨hv, hv'⟩)
    subst h6
    have h7 := he'
    rw [hf.side_eq h1 kept v, Selection.spot, h3] at h7
    obtain ⟨i', -, -, h8, h9⟩ := h5 e' h7
    rw [← Selection.lev_eq (Selection.mem_role.mp h8).1] at h9
    exact hf.not_odd kept he' h9

theorem plenty {q : Cell} (hq : q ∈ (g.request f kept).need) (hr : q ∉ (g.request f kept).rare) :
    ∃ F ⊆ g.ent (S.coll f q) (S.lev q), room E n (S.lev q) ≤ #F ∧
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → B.A e ∩ B.A e' ⊆ (g.request f kept).own q) ∧
      ∀ e ∈ F, (g.request f kept).val g.site q e - (g.request f kept).val g.site q q ∈
        g.gauge.ball (err E n (S.lev q)) := by
  have h1 : ¬ g.Rare (S.coll f q) (S.lev q) q := fun h => hr (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨F, h2, h3, h4, h5⟩ := many_of_not_scarce B.linear h1
  refine ⟨F, h2, (size_ge E n _).trans (by exact_mod_cast h3), h4, fun e he => ?_⟩
  rw [hf.val_eq kept hq (h2 he), hf.val_eq kept hq (hf.need_ent hq)]
  exact g.near _ (hf.need_off hq).2.2 _ _ (h5 e he)

/-- A demand is not one of the entries which are excluded in advance. -/
theorem not_defect {q : Cell} (hq : q ∈ (g.request f kept).need) : q ∉ g.defect (S.coll f q) (S.lev q) := by
  intro hd
  have hi := (hf.need_off hq).2.2
  rcases hf.need_cases hq with ⟨-, h1, -, -, h2⟩ | ⟨v, k, h1, -, h2⟩
  · rw [h1] at hd
    exact h2 (hf.defect_free _ hi _ hd)
  · rw [h2] at hd
    have h3 := congrArg B.ty (hf.defect_role _ (B.lab_mem _ _) _ _ hi _ hd _ (Selection.spot_some h1).2.2.2.2
      (B.lab_mem _ _))
    rw [B.ty_lab, B.ty_lab] at h3
    exact rev_ne k (Fin.succAbove_right_injective h3)

theorem scarce {q : Cell} (hq : q ∈ (g.request f kept).need) (hr : q ∈ (g.request f kept).rare) :
    S.lev q = 0 ∧ (g.request f kept).pivot q = none ∧ ∀ W : Finset V, (#W : ℝ) ≤ n ^ᵣ (54 * E.s₀) →
      ∃ J ⊆ g.ent (S.coll f q) (S.lev q), (#J : ℝ) ≤ n ^ᵣ (36 * E.s₀) ∧ (∀ e ∈ J, Disjoint (B.A e) W) ∧
        (J : Set Cell).PairwiseDisjoint B.A ∧ ∑ e ∈ J, (g.request f kept).val g.site q e -
          (g.request f kept).val g.site q q ∈ g.gauge.ball (err E n 0) := by
  have h1 : g.Rare (S.coll f q) (S.lev q) q := (mem_filter.mp hr).2
  have h2 : S.lev q = 0 ∧ g.Summable (S.coll f q) q := by
    by_contra h
    exact hf.not_defect kept hq (mem_filter.mpr ⟨hf.need_ent hq, h1, h⟩)
  refine ⟨h2.1, pick_scarce h1, fun W hW => ?_⟩
  obtain ⟨J, h3, h4, h5, h6, h7⟩ := h2.2 W hW
  rw [← h2.1] at h3
  refine ⟨J, h3, h4, h5, h6, ?_⟩
  rw [hf.val_eq kept hq (hf.need_ent hq), sum_congr rfl fun e he => hf.val_eq kept hq (h3 he)]
  exact h7

theorem pivot_init (h : Large η Q n) (hη : 1000 * η ≤ E.p) {q : Cell} (hq : q ∈ (g.request f kept).need) {u : V}
    (hu : u ∈ (g.request f kept).own q) {e : Cell} (he : e ∈ (g.request f kept).init) : u ∉ B.A e := fun hue => by
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := mem_filter.mp he
  have h4 := hf.need_off hq
  have h5 : e ≠ q := fun h => h3 (h ▸ ent_X₀ (hf.need_ent hq))
  refine hf.apart u (hf.pivot_marks h hq hu) e (hf.lost h2 h1) q (hf.lost h4.2.1 h4.1) hue (hf.own_mem hu) ?_
    (hf.hit_of_ne h5 hue (hf.own_mem hu) (hf.pivot_central h hη hq hu) h2 h4.2.1)
  exact fun h6 => h3 (h6.mono_right ((Selection.X_sub (Nat.zero_le _)).trans Selection.Xs_sub))

theorem pivot_two (h : Large η Q n) (hη : 1000 * η ≤ E.p) (u : V) :
    #{q ∈ (g.request f kept).need | u ∈ (g.request f kept).own q} ≤ 2 := by
  have h1 : ∀ q ∈ ({q ∈ (g.request f kept).need | u ∈ (g.request f kept).own q} : Finset Cell),
      ∃ x ∈ B.A q, x ∈ B.A f ∧ x ≠ u := fun q hq => by
    obtain ⟨hq, hu⟩ := mem_filter.mp hq
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp (hf.need_off hq).2.1
    exact ⟨x, hx, hx', fun h2 => hf.pivot_central h hη hq hu (h2 ▸ hx')⟩
  have : Nonempty V := ⟨u⟩
  choose! x hx hx' hxu using h1
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 3)).erase (B.ty u)) (fun q => B.ty (x q)) (fun q hq => ?_)
    fun q hq q' hq' he => ?_).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  · exact mem_coe.mpr (mem_erase.mpr ⟨B.ty_ne (hx q hq) (hf.own_mem (mem_filter.mp hq).2) (hxu q hq), mem_univ _⟩)
  · have h2 := B.eq_of_ty (hx' q hq) (hx' q' hq') he
    exact B.linear _ _ u (x q) (hxu q hq).symm (hf.own_mem (mem_filter.mp hq).2) (hx q hq)
      (hf.own_mem (mem_filter.mp hq').2) (h2 ▸ hx q' hq')

theorem pivot_double (h : Large η Q n) (hη : 1000 * η ≤ E.p) :
    (#{u | 2 ≤ #{q ∈ (g.request f kept).need | u ∈ (g.request f kept).own q}} : ℝ) ≤ n ^ᵣ (E.s₀ / 2) := by
  refine le_trans ?_ hf.double
  exact_mod_cast card_le_card fun u hu => by
    obtain ⟨q, hq, q', hq', hne⟩ := one_lt_card.mp (mem_filter.mp hu).2
    obtain ⟨hq, hu⟩ := mem_filter.mp hq
    obtain ⟨hq', hu'⟩ := mem_filter.mp hq'
    have h1 := hf.need_off hq
    have h2 := hf.need_off hq'
    have h3 := hf.hit_of_ne hne (hf.own_mem hu) (hf.own_mem hu') (hf.pivot_central h hη hq hu) h1.2.1 h2.2.1
    have h4 := hf.hit_of_ne hne.symm (hf.own_mem hu') (hf.own_mem hu) (hf.pivot_central h hη hq hu) h2.2.1 h1.2.1
    have h5 := hf.pivot_marks h hq hu
    have h6 : ∀ q ∈ (g.request f kept).need, u ∈ (g.request f kept).own q → Disjoint (B.A q) S.marks →
        q ∈ g.pivots u := fun q hq hu hd => by
      rcases hf.need_cases hq with ⟨-, h7, h8, -⟩ | ⟨v, k, h7, -⟩
      · have h9 := hf.own_spec hu
        rw [h7] at h9
        exact mem_filter.mpr ⟨mem_univ _, _, (hf.need_off hq).2.2, h8, h9⟩
      · obtain ⟨h8, -, -, h9, -⟩ := Selection.spot_some h7
        exact absurd h8 (disjoint_left.mp hd h9)
    refine mem_filter.mpr ⟨mem_univ _, q, h6 q hq hu ?_, q', h6 q' hq' hu' ?_, h3⟩
    · by_contra hc
      exact hf.apart u h5 q (hf.lost h1.2.1 h1.1) q' (hf.lost h2.2.1 h2.1) (hf.own_mem hu) (hf.own_mem hu') hc h3
    · by_contra hc
      exact hf.apart u h5 q' (hf.lost h2.2.1 h2.1) q (hf.lost h1.2.1 h1.1) (hf.own_mem hu') (hf.own_mem hu) hc h4

theorem dup_le : (#{v | v ∉ S.Xs ∧ ∀ k, (S.spot f v k).isSome} : ℝ) ≤ n ^ᵣ (E.s S.m - E.b / 2) := by
  refine le_trans ?_ hf.dup
  have h1 : ∀ v ∉ S.Xs, ∀ k e, S.spot f v k = some e → e ∈ S.single := fun v hv k e he => by
    obtain ⟨h1, h2⟩ := hf.spot_role he
    have h3 : Disjoint (B.A e) (S.X (S.lev e)) := by
      rw [disjoint_left]
      intro w hw hw'
      have h4 := Selection.X_sub h1 hw'
      have h5 := mem_singleton.mp (Selection.role_sub h2 Selection.Xs_sub (mem_inter.mpr ⟨hw, h4⟩))
      exact hv (h5 ▸ h4)
    exact mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le h1),
      Selection.cand_R (Selection.mem_role.mp h2).1 h3⟩
  exact_mod_cast card_le_card fun v hv => by
    obtain ⟨-, hv, hs⟩ := mem_filter.mp hv
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hs 0)
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp (hs 1)
    exact mem_filter.mpr ⟨mem_univ _, hv, e, h1 v hv _ _ he, e', h1 v hv _ _ he', (Selection.spot_some he).2.2.2.1,
      (Selection.spot_some he').2.2.2.1, hf.hit_spot he he' (by simp)⟩

theorem charge_le : ∑ v with (∃ q ∈ (g.request f kept).need, v ∈ (g.request f kept).own q) ∨
    ∃ k, (S.spot f v k).isSome, g.c v ≤ n ^ᵣ (-E.b / 2) := by
  refine le_trans ?_ hf.charge
  have h1 : ({v | (∃ q ∈ (g.request f kept).need, v ∈ (g.request f kept).own q) ∨ ∃ k, (S.spot f v k).isSome} :
      Finset V) ⊆ ({e ∈ S.lost | ¬ Disjoint (B.A f) (B.A e)} : Finset Cell).biUnion B.A := by
    intro v hv
    rcases (mem_filter.mp hv).2 with ⟨q, hq, hu⟩ | ⟨k, hk⟩
    · have h2 := hf.need_off hq
      exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hf.lost h2.2.1 h2.1, fun h => h2.2.1 h.symm⟩, hf.own_mem hu⟩
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hk
      have h2 := Selection.spot_touch he
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨hf.lost h2 (Selection.spot_some he).2.2.1, fun h => h2 h.symm⟩,
        (Selection.spot_some he).2.2.2.1⟩
  refine (sum_le_sum_of_subset_of_nonneg h1 fun v _ _ => g.c_nonneg v).trans ?_
  exact sum_biUnion_le _ _ g.c_nonneg

/-- **The demands of a good centre.** -/
theorem valid (h : Large η Q n) (hη : 1000 * η ≤ E.p) : (g.request f kept).Valid g.site E n S.m where
  m_le := S.m_le
  free_marks e he := (mem_filter.mp he).2.2
  place_marks v k e he := ⟨(Selection.spot_some he).1, (Selection.spot_some he).2.1,
    (Selection.mem_role.mp (hf.spot_role he).2).2⟩
  place_ne v e he he' := absurd (hf.spot_inj he he').2 (by simp)
  place_X v hv hv' k := by
    have h1 : B.join v (B.lab f ((B.ty v).succAbove k)) ∉ S.dom S.m := fun h2 =>
      disjoint_left.mp (Selection.dom_off h2) (B.join_left _ _ Selection.ty_spot) hv
    show (S.spot f v k).isSome
    rw [Selection.spot, Selection.plc, if_pos ⟨Selection.Xs_sub hv, hv', h1⟩]
    rfl
  sum_O := hf.sum_O kept
  lev_free e he := (hf.cand (mem_filter.mp he).2.1.2 (mem_filter.mp he).2.1.1).1
  lev_place v k e he := (hf.spot_role he).1
  count := hf.count_le kept
  odd_place e he := by
    obtain ⟨-, v, k, h1, -⟩ := mem_filter.mp he
    exact ⟨v, k, h1⟩
  normal v k e he ho := hf.normal kept he ho
  partner v k e he ho := hf.partner_spec kept he ho
  ent_spec q hq e he := hf.ent_spec kept hq he
  plenty q hq hr := hf.plenty kept hq hr
  scarce q hq hr := hf.scarce kept hq hr
  pivot_marks q hq u hu := hf.pivot_marks h hq hu
  pivot_init q hq u hu e he := hf.pivot_init kept h hη hq hu he
  pivot_two u := hf.pivot_two kept h hη u
  pivot_double := hf.pivot_double kept h hη
  dup := hf.dup_le
  charge := hf.charge_le kept

end Good

end Grid

end

end Duplex.Exchange
