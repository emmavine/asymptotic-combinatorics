module

public import Resolutions.Install.Plan

/-!
# The degrees of the installed sets
-/

@[expose] public section

namespace Resolutions.Inst

open Finset
open Groups.Inst (Fam)
open scoped Classical

variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {E : Finset (Finset W)} {U : ι → Finset W} {d : Draw W ι} {mv : Finset (Move W ι)} {l : Finset (Op W ι)}
variable {c : Key W ι → Finset W} {g : Op W ι → Finset (Finset W) × Finset (Finset W)} {lam cap₁ cap₂ : ℕ}

theorem WW_sub (i : ι) : WW d mv l i ⊆ Bad U d mv l i := subset_union_right

omit [Fintype W] in
/-- The blocks of an exchange do not contain the points `x_l`, `y_l` of the operation. -/
theorem path_ne (X : ∀ q ∈ (o : Op W ι).2, q.1 ≠ q.2)
    (X' : ∀ q ∈ o.2, ∀ q' ∈ o.2, q ≠ q' → q.1 ≠ q'.1 ∧ q.1 ≠ q'.2 ∧ q.2 ≠ q'.2)
    (hc : ∀ q ∈ o.2, q.1 ∈ c ((o.1.1, q.1), false) ∧ q.2 ∈ c ((o.1.2, q.2), false)) {b : Finset (Finset W) × Finset (Finset W)}
    (R : Real E c o b) {q : W × W} (hq : q ∈ o.2) : deg (b.1 ∪ b.2) q.1 = 0 ∧ deg (b.1 ∪ b.2) q.2 = 0 := by
  have sep : ∀ v, deg (b.1 ∪ b.2) v = deg b.1 v + deg b.2 v := deg_union R.disj
  have sum1 : ∑ q' ∈ o.2, ((if q.1 = q'.1 then 1 else 0) - if q.1 = q'.2 then 1 else 0 : ℤ) = 1 := by
    rw [sum_eq_single_of_mem q hq]
    · rw [if_pos rfl, if_neg (X q hq)]; norm_num
    · intro q' hq' ne
      have := X' q hq q' hq' ne.symm
      rw [if_neg this.1, if_neg this.2.1]; norm_num
  have sum2 : ∑ q' ∈ o.2, ((if q.2 = q'.1 then 1 else 0) - if q.2 = q'.2 then 1 else 0 : ℤ) = -1 := by
    rw [sum_eq_single_of_mem q hq]
    · rw [if_pos rfl, if_neg (X q hq).symm]; norm_num
    · intro q' hq' ne
      have := X' q' hq' q hq ne
      rw [if_neg this.2.1.symm, if_neg (X' q hq q' hq' ne.symm).2.2]; norm_num
  have A : c ((o.1.1, q.1), false) ∈ cA c o := mem_image_of_mem _ hq
  have B : c ((o.1.2, q.2), false) ∈ cB c o := mem_image_of_mem _ hq
  constructor
  · have h := R.degrees q.1
    rw [sum1] at h
    have h1 := R.left q.1
    have h2 : deg (cB c o ∪ b.1) q.1 = 0 := by omega
    have h3 : deg b.1 q.1 = 0 := Nat.eq_zero_of_le_zero (h2 ▸ deg_mono subset_union_right _)
    have h4 : deg b.2 q.1 = 0 := by
      by_contra z
      obtain ⟨x, hx, hv⟩ := deg_ne.1 z
      have := matching_eq R.left (mem_union_left _ A) (mem_union_right _ hx) (hc q hq).1 hv
      exact R.fresh _ (mem_union_left _ A) (this ▸ mem_union_right _ hx)
    rw [sep, h3, h4]
  · have h := R.degrees q.2
    rw [sum2] at h
    have h1 := R.right q.2
    have h2 : deg (cA c o ∪ b.2) q.2 = 0 := by omega
    have h3 : deg b.2 q.2 = 0 := Nat.eq_zero_of_le_zero (h2 ▸ deg_mono subset_union_right _)
    have h4 : deg b.1 q.2 = 0 := by
      by_contra z
      obtain ⟨x, hx, hv⟩ := deg_ne.1 z
      have := matching_eq R.right (mem_union_left _ B) (mem_union_right _ hx) (hc q hq).2 hv
      exact R.fresh _ (mem_union_right _ B) (this ▸ mem_union_left _ hx)
    rw [sep, h3, h4]

variable (X : Ctx E U d mv l) (F₁ : Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap₁ (keys d l) c)
  (F₂ : Fam (good₂ E U d mv l c lam) (conf₂ c) (fun o b v => Free c o b v) cap₂ l g)

include X F₁ F₂

/-- A point of an exchange is not bad at the indices of the operation. -/
theorem path_bad {o : Op W ι} (ho : o ∈ l) {i : ι} (hi : At o i) {v : W} (hv : deg ((g o).1 ∪ (g o).2) v ≠ 0) :
    v ∉ Bad U d mv l i := by
  by_cases h : Imp c o v
  · obtain ⟨p, p1, p2, p3, _⟩ := imp_key ho h
    exact (F₁.good _ p3).2.2.2 i v (JJ_at ho p1 hi) p2
  · exact ((F₂.good o ho).2.2.1 i v hi ⟨hv, h⟩).1

omit X F₁ F₂ in
omit [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] in
theorem own_at {o : Op W ι} {b : Bool} {i : ι} (h : own (.inr (.inl (o, b)) : Piece W ι) = i) : At o i := by
  cases b
  · exact .inl h
  · exact .inr h

omit X F₁ F₂ in
omit [Fintype W] [Fintype ι] [DecidableEq ι] in
theorem deg_path {o : Op W ι} {b : Bool} {v : W} (h : deg (body c g (.inr (.inl (o, b)))) v ≠ 0) :
    deg ((g o).1 ∪ (g o).2) v ≠ 0 := by
  have := deg_mono (body_sub (c := c) (g := g) o b) v
  omega

/-- The pieces of the class `i` with a bad point are the initial blocks chosen for it, and a moved block. -/
theorem piece_bad {z : Piece W ι} (hz : z ∈ pcs d mv l) {i : ι} (hi : own z = i) {v : W} (hv : v ∈ Bad U d mv l i)
    (h : deg (body c g z) v ≠ 0) : (∃ b, z = .inl ((i, v), b) ∧ (((i, v), b) : Key W ι) ∈ keys d l) ∨
      ∃ x ∈ mv, z = .inr (.inr x) ∧ x.Pos (i, v) := by
  rcases z with k | ⟨o, b⟩ | x
  · have hk := mem_pcs_key.1 hz
    have con := deg_single.1 h
    have gd := F₁.good k hk
    refine .inl ?_
    by_cases ev : v = k.1.2
    · have ei : k.1.1 = i := hi
      obtain ⟨⟨i', x⟩, b⟩ := k
      simp only at ev ei
      subst ev ei
      exact ⟨b, rfl, hk⟩
    · have := gd.2.2.2 k.1.1 v (JJ_self k) ⟨ev, con⟩
      rw [show k.1.1 = i from hi] at this
      exact absurd hv this
  · exact absurd hv (path_bad X F₁ F₂ (mem_pcs_op.1 hz) (own_at hi) (deg_path h))
  · exact .inr ⟨x, mem_pcs_mv.1 hz, rfl, (show x.1.1 = i from hi).symm, deg_single.1 h⟩

/-- Two pieces of the class `i` with the common point `v` are equal, unless `v` is covered twice on purpose. -/
theorem piece_unique {z z' : Piece W ι} (hz : z ∈ pcs d mv l) (hz' : z' ∈ pcs d mv l) {i : ι} (hi : own z = i)
    (hi' : own z' = i) {v : W} (hv : v ∉ d.T i) (h : deg (body c g z) v ≠ 0) (h' : deg (body c g z') v ≠ 0) : z = z' := by
  -- a key of a place outside `T` is used positively by an operation
  have hb : ∀ b, (((i, v), b) : Key W ι) ∈ keys d l → b = false ∧ ∃ o ∈ l, o.Pos (i, v) := fun b hb => by
    rcases mem_keys.1 hb with q | q
    · exact absurd q hv
    · exact q
  by_cases bad : v ∈ Bad U d mv l i
  · rcases piece_bad X F₁ F₂ hz hi bad h with ⟨b, e, hk⟩ | ⟨x, hx, e, hp⟩ <;>
      rcases piece_bad X F₁ F₂ hz' hi' bad h' with ⟨b', e', hk'⟩ | ⟨x', hx', e', hp'⟩
    · rw [e, e', (hb b hk).1, (hb b' hk').1]
    · obtain ⟨-, o, ho, hop⟩ := hb b hk
      exact absurd hop (X.apart x' hx' o ho _ hp')
    · obtain ⟨-, o, ho, hop⟩ := hb b' hk'
      exact absurd hop (X.apart x hx o ho _ hp)
    · rw [e, e', X.m_one x hx x' hx' _ hp hp']
  -- every block which contains `v` is listed because of a key
  have key : ∀ z ∈ pcs d mv l, own z = i → deg (body c g z) v ≠ 0 →
      (∃ o b, z = .inr (.inl (o, b)) ∧ o ∈ l ∧ Free c o (g o) v ∧ At o i) ∨
      ∃ k ∈ keys d l, JJ l k i ∧ Oth (c k) k.1.2 v ∧
        (z = .inl k ∨ ∃ o b, z = .inr (.inl (o, b)) ∧ o ∈ l ∧ At o i ∧ k.2 = false ∧ o.Pos k.1 ∧ k.1.1 ≠ i) := by
    intro z hz hi h
    rcases z with k | ⟨o, b⟩ | x
    · have hk := mem_pcs_key.1 hz
      have con := deg_single.1 h
      refine .inr ⟨k, hk, by rw [← show k.1.1 = i from hi]; exact JJ_self k, ⟨fun e => bad ?_, con⟩, .inl rfl⟩
      rw [e, ← show k.1.1 = i from hi]
      exact WW_sub _ (key_W hk)
    · have ho := mem_pcs_op.1 hz
      have hat := own_at hi
      by_cases im : Imp c o v
      · obtain ⟨p, p1, p2, p3, p4⟩ := imp_key ho im
        refine .inr ⟨(p, false), p3, JJ_at ho p1 hat, p2, .inr ⟨o, b, rfl, ho, hat, rfl, p1, fun e => ?_⟩⟩
        have R := (F₂.good o ho).1
        obtain ⟨x, hx, cx⟩ := deg_ne.1 h
        have e : p.1 = i := e
        have ne := X.row o ho
        cases b
        · -- the class `o.1.1`
          have hi : o.1.1 = i := hi
          rcases p4 with ⟨q1, q2⟩ | ⟨q1, _⟩
          · have := matching_eq R.left (mem_union_left _ q2) (mem_union_right _ hx) p2.2 cx
            exact R.fresh _ (mem_union_left _ q2) (this ▸ mem_union_right _ hx)
          · exact ne (by rw [hi, ← e, q1])
        · have hi : o.1.2 = i := hi
          rcases p4 with ⟨q1, _⟩ | ⟨q1, q2⟩
          · exact ne (by rw [hi, ← e, q1])
          · have := matching_eq R.right (mem_union_left _ q2) (mem_union_right _ hx) p2.2 cx
            exact R.fresh _ (mem_union_right _ q2) (this ▸ mem_union_left _ hx)
      · exact .inl ⟨o, b, rfl, ho, ⟨deg_path h, im⟩, hat⟩
    · refine absurd (WW_sub (U := U) i (mem_WW.2 (.inr (.inr (.inr ⟨x, mem_pcs_mv.1 hz, .inl ?_⟩))))) bad
      exact ⟨(show x.1.1 = i from hi).symm, deg_single.1 h⟩
  have same : ∀ o b b', own (.inr (.inl (o, b)) : Piece W ι) = i → own (.inr (.inl (o, b')) : Piece W ι) = i → o ∈ l → b = b' := by
    intro o b b' h1 h2 ho
    have ne := X.row o ho
    cases b <;> cases b' <;> first | rfl | exact absurd (h1.trans h2.symm) ne | exact absurd (h2.trans h1.symm) ne
  rcases key z hz hi h with ⟨o, b, rfl, ho, fr, ha⟩ | ⟨k, hk, hJ, hO, hc⟩ <;>
    rcases key z' hz' hi' h' with ⟨o', b', rfl, ho', fr', ha'⟩ | ⟨k', hk', hJ', hO', hc'⟩
  · have : o = o' := by
      by_contra ne
      exact F₂.conf o ho o' ho' ne (.inr ⟨i, v, ha, ha', fr, fr'⟩)
    subst this
    rw [same o b b' hi hi' ho]
  · exact absurd ⟨k', hk', hJ', hO'⟩ ((F₂.good o ho).2.2.1 i v ha fr).2
  · exact absurd ⟨k, hk, hJ, hO⟩ ((F₂.good o' ho').2.2.1 i v ha' fr').2
  · have ek : k = k' := by
      by_contra ne
      exact F₁.conf k hk k' hk' ne (.inr ⟨i, v, hJ, hJ', hO, hO'⟩)
    subst ek
    rcases hc with rfl | ⟨o, b, rfl, ho, ha, kf, kp, kn⟩ <;> rcases hc' with rfl | ⟨o', b', rfl, ho', ha', _, kp', kn'⟩
    · rfl
    · exact absurd hi kn'
    · exact absurd hi' kn
    · have rw' : ∀ o : Op W ι, o.Pos k.1 → At o i → o.Rows k.1.1 i := by
        intro o hp ha
        obtain ⟨q, _, e | e⟩ := hp
        · have e1 : k.1.1 = o.1.1 := by rw [e]
          rcases ha with ha | ha
          · exact absurd (by rw [e1, ha]) kn
          · exact .inl (Prod.ext e1.symm ha)
        · have e1 : k.1.1 = o.1.2 := by rw [e]
          rcases ha with ha | ha
          · exact .inr (Prod.ext ha e1.symm)
          · exact absurd (by rw [e1, ha]) kn
      have : o = o' := X.uniq k.1 i o ho o' ho' kp (rw' o kp ha) kp' (rw' o' kp' ha')
      subst this
      rw [same o b b' hi hi' ho]

/-- A piece contains a point at most once. -/
theorem piece_le {z : Piece W ι} (hz : z ∈ pcs d mv l) (v : W) : deg (body c g z) v ≤ 1 := by
  rcases z with k | ⟨o, b⟩ | x
  · exact (card_le_card (filter_subset _ _)).trans (card_singleton _).le
  · have R := (F₂.good o (mem_pcs_op.1 hz)).1
    cases b
    · exact (deg_mono subset_union_right v).trans (R.left v)
    · exact (deg_mono subset_union_right v).trans (R.right v)
  · exact (card_le_card (filter_subset _ _)).trans (card_singleton _).le

theorem deg_zero {i : ι} {v : W} (h : v ∈ U i ∨ v ∈ d.R i) : deg (PP d mv l c g own i) v = 0 := by
  rw [deg_PP X F₁ F₂]
  refine sum_eq_zero fun z hz => ?_
  split_ifs with hi
  · by_contra q
    have bad : v ∈ Bad U d mv l i := mem_union_left _ (mem_union.2 h)
    rcases piece_bad X F₁ F₂ hz hi bad q with ⟨b, _, hk⟩ | ⟨x, hx, -, hp⟩
    · rcases mem_keys.1 hk with t | ⟨_, o, ho, hp⟩
      · rcases h with h | h
        · exact disjoint_left.1 (X.T_out i) t h
        · exact disjoint_left.1 (X.disj i) h t
      · have := X.pos o ho _ hp
        rcases h with h | h
        · exact this.1 h
        · exact this.2 h
    · have := X.m_out x hx _ hp
      rcases h with h | h
      · exact this.1 h
      · exact this.2.1 h
  · rfl

theorem deg_one {i : ι} {v : W} (h : v ∉ d.T i) : deg (PP d mv l c g own i) v ≤ 1 := by
  rw [deg_PP X F₁ F₂]
  by_cases q : ∃ z ∈ pcs d mv l, own z = i ∧ deg (body c g z) v ≠ 0
  · obtain ⟨z, hz, hi, hv⟩ := q
    rw [sum_eq_single_of_mem z hz]
    · rw [if_pos hi]; exact piece_le X F₁ F₂ hz v
    · intro z' hz' ne
      split_ifs with hi'
      · by_contra q
        exact ne (piece_unique X F₁ F₂ hz' hz hi' hi h q hv)
      · rfl
  · push Not at q
    rw [sum_eq_zero]
    · exact zero_le_one
    · intro z hz
      split_ifs with hi
      · exact q z hz hi
      · rfl

theorem deg_two {i : ι} {v : W} (h : v ∈ d.T i) : deg (PP d mv l c g own i) v = 2 := by
  rw [deg_PP X F₁ F₂]
  have bad : v ∈ Bad U d mv l i := WW_sub _ (mem_WW.2 (.inl h))
  have hk : ∀ b, (((i, v), b) : Key W ι) ∈ keys d l := fun b => mem_keys.2 (.inl h)
  have val : ∀ b, deg (body c g (.inl ((i, v), b))) v = 1 := by
    intro b
    refine le_antisymm (piece_le X F₁ F₂ (mem_pcs_key.2 (hk b)) v) (Nat.one_le_iff_ne_zero.2 ?_)
    exact deg_single.2 (F₁.good _ (hk b)).1
  have sub : ({.inl ((i, v), false), .inl ((i, v), true)} : Finset (Piece W ι)) ⊆ pcs d mv l := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_pcs_key.2 (hk _)
    · rw [mem_singleton.1 hz]; exact mem_pcs_key.2 (hk _)
  rw [← sum_subset sub]
  · have ow : ∀ b, own (.inl ((i, v), b) : Piece W ι) = i := fun _ => rfl
    rw [sum_pair (by simp), if_pos (ow _), if_pos (ow _), val, val]
  · intro z hz nz
    split_ifs with hi
    · by_contra q
      rcases piece_bad X F₁ F₂ hz hi bad q with ⟨b, e, _⟩ | ⟨x, hx, -, hp⟩
      · apply nz; rw [e]
        cases b <;> simp
      · exact (X.m_out x hx _ hp).2.2 h
    · rfl

theorem PP_blocks (i : ι) : PP d mv l c g own i ⊆ E \ d.E₀ := by
  intro x hx
  obtain ⟨z, hz, hx⟩ := mem_biUnion.1 hx
  have hz := (mem_filter.1 hz).1
  rcases z with k | ⟨o, b⟩ | y
  · rw [mem_singleton.1 hx]
    have := F₁.good k (mem_pcs_key.1 hz)
    exact mem_sdiff.2 ⟨this.2.1, fun q => this.2.2.1 (mem_union_left _ q)⟩
  · have G := F₂.good o (mem_pcs_op.1 hz)
    have hx := body_sub o b hx
    exact mem_sdiff.2 ⟨G.1.sub hx, fun q => (G.2.2.2 x hx).1 (mem_union_left _ q)⟩
  · rw [mem_singleton.1 hx]
    exact mem_sdiff.2 (X.m_block y (mem_pcs_mv.1 hz))

end Resolutions.Inst
