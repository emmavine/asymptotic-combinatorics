module

public import Groups.Install.Plan

/-!
# The degrees of the installed sets
-/

@[expose] public section

namespace Groups.Inst

open Finset
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {d : Draw M ι} {l : Finset (Op M ι)} {c : Key M ι → M.Cell}
variable {g : Op M ι → Finset M.Cell × Finset M.Cell} {lam cap₁ cap₂ : ℕ}

theorem WW_sub (i : ι) : WW d l i ⊆ Bad U d l i := subset_union_right

theorem deg_single {e : M.Cell} {v : M.Nam} : M.deg {e} v ≠ 0 ↔ Con M e v := by
  rw [deg_ne]; exact ⟨fun ⟨x, hx, h⟩ => by rwa [mem_singleton.1 hx] at h, fun h => ⟨e, mem_singleton_self _, h⟩⟩

variable (F₁ : Fam (good₁ E U d l) (conf₁ l) inc₁ cap₁ (keys d l) c)
  (F₂ : Fam (good₂ E U d l c lam) (conf₂ c) (fun o b v => Free c o b v) cap₂ l g)

include F₁ F₂

/-- A name of a path is not bad at the indices of the operation. -/
theorem path_bad {o : Op M ι} (ho : o ∈ l) {i : ι} (hi : At o i) {v : M.Nam} (hv : M.deg ((g o).1 ∪ (g o).2) v ≠ 0) :
    v ∉ Bad U d l i := by
  by_cases h : Imp c o v
  · obtain ⟨p, p1, p2, p3, _⟩ := imp_key ho h
    exact (F₁.good _ p3).2.2.2 i v (JJ_at ho p1 hi) p2
  · exact ((F₂.good o ho).2.2.1 i v hi ⟨hv, h⟩).1

theorem own_at {o : Op M ι} {b : Bool} {i : ι} (h : own (.inr (o, b) : Piece M ι) = i) : At o i := by
  cases b
  · exact .inl h
  · exact .inr h

theorem deg_path {o : Op M ι} {b : Bool} {v : M.Nam} (h : M.deg (body c g (.inr (o, b))) v ≠ 0) :
    M.deg ((g o).1 ∪ (g o).2) v ≠ 0 := by
  have := deg_mono (body_sub (c := c) (g := g) o b) v
  omega

/-- The pieces of the class `i` with a bad name are the initial cells chosen for it. -/
theorem piece_bad {z : Piece M ι} (hz : z ∈ pcs d l) {i : ι} (hi : own z = i) {v : M.Nam} (hv : v ∈ Bad U d l i)
    (h : M.deg (body c g z) v ≠ 0) : ∃ b, z = .inl ((i, v), b) ∧ (((i, v), b) : Key M ι) ∈ keys d l := by
  rcases z with k | ⟨o, b⟩
  · have hk := mem_pcs_inl.1 hz
    have con := deg_single.1 h
    have gd := F₁.good k hk
    by_cases e : v.1 = k.1.2.1
    · have ev : v = k.1.2 := con_inj con gd.1 e
      have ei : k.1.1 = i := hi
      obtain ⟨⟨i', x⟩, b⟩ := k
      simp only at ev ei
      subst ev ei
      exact ⟨b, rfl, hk⟩
    · have := gd.2.2.2 k.1.1 v (JJ_self k) ⟨e, con⟩
      rw [show k.1.1 = i from hi] at this
      exact absurd hv this
  · exact absurd hv (path_bad F₁ F₂ (mem_pcs_inr.1 hz) (own_at F₁ F₂ hi) (deg_path F₁ F₂ h))

/-- Two pieces of the class `i` with the common name `v` are equal, unless `v` is covered twice on purpose. -/
theorem piece_unique (X : Ctx U d l) {z z' : Piece M ι} (hz : z ∈ pcs d l) (hz' : z' ∈ pcs d l) {i : ι} (hi : own z = i)
    (hi' : own z' = i) {v : M.Nam} (hv : v ∉ d.T i) (h : M.deg (body c g z) v ≠ 0) (h' : M.deg (body c g z') v ≠ 0) :
    z = z' := by
  by_cases bad : v ∈ Bad U d l i
  · obtain ⟨b, e, hk⟩ := piece_bad F₁ F₂ hz hi bad h
    obtain ⟨b', e', hk'⟩ := piece_bad F₁ F₂ hz' hi' bad h'
    have hb : ∀ b, (((i, v), b) : Key M ι) ∈ keys d l → b = false := fun b hb => by
      rcases mem_keys.1 hb with q | q
      · exact absurd q hv
      · exact q.1
    rw [e, e', hb b hk, hb b' hk']
  -- every cell which contains `v` is listed because of a key
  have key : ∀ z ∈ pcs d l, own z = i → M.deg (body c g z) v ≠ 0 → (∃ o b, z = .inr (o, b) ∧ o ∈ l ∧ Free c o (g o) v ∧ At o i) ∨
      ∃ k ∈ keys d l, JJ l k i ∧ Oth (c k) k.1.2 v ∧
        (z = .inl k ∨ ∃ o b, z = .inr (o, b) ∧ o ∈ l ∧ At o i ∧ k.2 = false ∧ o.Pos k.1 ∧ k.1.1 ≠ i) := by
    intro z hz hi h
    rcases z with k | ⟨o, b⟩
    · have hk := mem_pcs_inl.1 hz
      have con := deg_single.1 h
      refine .inr ⟨k, hk, by rw [← show k.1.1 = i from hi]; exact JJ_self k, ⟨fun e => bad ?_, con⟩, .inl rfl⟩
      rw [con_inj con (F₁.good k hk).1 e, ← show k.1.1 = i from hi]
      exact WW_sub _ (key_W hk)
    · have ho := mem_pcs_inr.1 hz
      have hat := own_at F₁ F₂ hi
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
      · exact .inl ⟨o, b, rfl, ho, ⟨deg_path F₁ F₂ h, im⟩, hat⟩
  have same : ∀ o b b', own (.inr (o, b) : Piece M ι) = i → own (.inr (o, b') : Piece M ι) = i → o ∈ l → b = b' := by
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
    · have rw' : ∀ o : Op M ι, o.Pos k.1 → At o i → o.Rows k.1.1 i := by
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

/-- A piece contains a name at most once. -/
theorem piece_le {z : Piece M ι} (hz : z ∈ pcs d l) (v : M.Nam) : M.deg (body c g z) v ≤ 1 := by
  rcases z with k | ⟨o, b⟩
  · exact (card_le_card (filter_subset _ _)).trans (card_singleton _).le
  · have R := (F₂.good o (mem_pcs_inr.1 hz)).1
    cases b
    · exact (deg_mono subset_union_right v).trans (R.left v)
    · exact (deg_mono subset_union_right v).trans (R.right v)

theorem deg_zero (X : Ctx U d l) {i : ι} {v : M.Nam} (h : v ∈ U i ∨ v ∈ d.R i) : M.deg (PP d l c g own i) v = 0 := by
  rw [deg_PP F₁ F₂]
  refine sum_eq_zero fun z hz => ?_
  split_ifs with hi
  · by_contra q
    have bad : v ∈ Bad U d l i := mem_union_left _ (mem_union.2 h)
    obtain ⟨b, _, hk⟩ := piece_bad F₁ F₂ hz hi bad q
    rcases mem_keys.1 hk with t | ⟨_, o, ho, hp⟩
    · rcases h with h | h
      · exact disjoint_left.1 (X.T_out i) t h
      · exact disjoint_left.1 (X.disj i) h t
    · have := X.pos o ho _ hp
      rcases h with h | h
      · exact this.1 h
      · exact this.2 h
  · rfl

theorem deg_one (X : Ctx U d l) {i : ι} {v : M.Nam} (h : v ∉ d.T i) : M.deg (PP d l c g own i) v ≤ 1 := by
  rw [deg_PP F₁ F₂]
  by_cases q : ∃ z ∈ pcs d l, own z = i ∧ M.deg (body c g z) v ≠ 0
  · obtain ⟨z, hz, hi, hv⟩ := q
    rw [sum_eq_single_of_mem z hz]
    · rw [if_pos hi]; exact piece_le F₁ F₂ hz v
    · intro z' hz' ne
      split_ifs with hi'
      · by_contra q
        exact ne (piece_unique F₁ F₂ X hz' hz hi' hi h q hv)
      · rfl
  · push Not at q
    rw [sum_eq_zero]
    · exact zero_le_one
    · intro z hz
      split_ifs with hi
      · exact q z hz hi
      · rfl

theorem deg_two {i : ι} {v : M.Nam} (h : v ∈ d.T i) : M.deg (PP d l c g own i) v = 2 := by
  rw [deg_PP F₁ F₂]
  have bad : v ∈ Bad U d l i := WW_sub _ (mem_WW.2 (.inl h))
  have hk : ∀ b, (((i, v), b) : Key M ι) ∈ keys d l := fun b => mem_keys.2 (.inl h)
  have val : ∀ b, M.deg (body c g (.inl ((i, v), b))) v = 1 := by
    intro b
    refine le_antisymm (piece_le F₁ F₂ (mem_pcs_inl.2 (hk b)) v) (Nat.one_le_iff_ne_zero.2 ?_)
    exact deg_single.2 (F₁.good _ (hk b)).1
  have sub : ({.inl ((i, v), false), .inl ((i, v), true)} : Finset (Piece M ι)) ⊆ pcs d l := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_pcs_inl.2 (hk _)
    · rw [mem_singleton.1 hz]; exact mem_pcs_inl.2 (hk _)
  rw [← sum_subset sub]
  · have ow : ∀ b, own (.inl ((i, v), b) : Piece M ι) = i := fun _ => rfl
    rw [sum_pair (by simp), if_pos (ow _), if_pos (ow _), val, val]
  · intro z hz nz
    split_ifs with hi
    · by_contra q
      obtain ⟨b, e, _⟩ := piece_bad F₁ F₂ hz hi bad q
      apply nz; rw [e]
      cases b <;> simp
    · rfl

theorem PP_cells (i : ι) : PP d l c g own i ⊆ E \ d.E₀ := by
  intro x hx
  obtain ⟨z, hz, hx⟩ := mem_biUnion.1 hx
  have hz := (mem_filter.1 hz).1
  rcases z with k | ⟨o, b⟩
  · rw [mem_singleton.1 hx]
    have := F₁.good k (mem_pcs_inl.1 hz)
    exact mem_sdiff.2 ⟨this.2.1, this.2.2.1⟩
  · have := (F₂.good o (mem_pcs_inr.1 hz)).2.2.2 x (body_sub o b hx)
    exact mem_sdiff.2 ⟨this.1, this.2.1⟩

end Groups.Inst
