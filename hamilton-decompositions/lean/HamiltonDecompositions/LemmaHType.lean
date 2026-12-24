module

public import HamiltonDecompositions.LemmaHComb

/-!
# Lemma H, combinatorial part: the types

The components of `M₁ ∪ M₂` are the minimal non-empty stable parts of `S`. The component of `v` is
`x 0 = v, y 0, x 1, y 1, …, x (a-1), y (a-1)`, with `M₁ (x i) = y i` and `M₂ (y i) = x (i+1)`. The removal of `v, u`
merges two components if `u` is in another component, keeps one component if `u = x i`, and cuts the component into two
if `u = y i`.
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem)
open scoped Classical

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {S T U : Finset α} {M M₁ M₂ N₁ N₂ : Perm α} {u v : α}

/-! ## Stable parts -/

theorem Cl.inter {T' : Finset α} (h : Cl M T) (h' : Cl M T') : Cl M (T ∩ T') := fun x hx => by
  rw [mem_inter] at hx ⊢; exact ⟨h x hx.1, h' x hx.2⟩

theorem Cl.sdiff {T' : Finset α} (hM : M ∈ mOn S) (h : Cl M T) (h' : Cl M T') : Cl M (T \ T') := fun x hx => by
  rw [mem_sdiff] at hx ⊢
  exact ⟨h x hx.1, fun e => hx.2 (by have := h' _ e; rwa [inv_of_mem hM] at this)⟩

theorem Cl.union {T' : Finset α} (h : Cl M T) (h' : Cl M T') : Cl M (T ∪ T') := fun x hx => by
  rw [mem_union] at hx ⊢; exact hx.imp (h x) (h' x)

/-- A non-empty part, stable by `M₁` and `M₂`, without a smaller one. -/
def IsMin (M₁ M₂ : Perm α) (T : Finset α) : Prop :=
  T.Nonempty ∧ Cl M₁ T ∧ Cl M₂ T ∧ ∀ T' ⊆ T, T'.Nonempty → Cl M₁ T' → Cl M₂ T' → T' = T

/-- The components of `M₁ ∪ M₂`. -/
def comps (S : Finset α) (M₁ M₂ : Perm α) : Finset (Finset α) := S.powerset.filter (IsMin M₁ M₂)

theorem mem_comps : T ∈ comps S M₁ M₂ ↔ T ⊆ S ∧ IsMin M₁ M₂ T := by rw [comps, mem_filter, mem_powerset]

theorem IsMin.eq {T' : Finset α} (h : IsMin M₁ M₂ T) (h' : IsMin M₁ M₂ T') {x : α} (hx : x ∈ T) (hx' : x ∈ T') :
    T = T' := by
  have hne : (T ∩ T').Nonempty := ⟨x, mem_inter.2 ⟨hx, hx'⟩⟩
  have c1 := h.2.1.inter h'.2.1
  have c2 := h.2.2.1.inter h'.2.2.1
  rw [← h.2.2.2 _ inter_subset_left hne c1 c2]
  exact h'.2.2.2 _ inter_subset_right hne c1 c2

theorem exists_comp (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) {x : α} (hx : x ∈ S) : ∃ T ∈ comps S M₁ M₂, x ∈ T := by
  have hS : S ∈ S.powerset.filter fun T => x ∈ T ∧ Cl M₁ T ∧ Cl M₂ T :=
    mem_filter.2 ⟨mem_powerset.2 (Subset.refl _), hx, fun y hy => mOn_apply_mem h₁ hy, fun y hy => mOn_apply_mem h₂ hy⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image _ card ⟨S, hS⟩
  obtain ⟨hTS, hxT, c1, c2⟩ := mem_filter.1 hT
  rw [mem_powerset] at hTS
  refine ⟨T, mem_comps.2 ⟨hTS, ⟨x, hxT⟩, c1, c2, fun T' hT' hne d1 d2 => ?_⟩, hxT⟩
  by_cases hx' : x ∈ T'
  · exact eq_of_subset_of_card_le hT' (hmin T' (mem_filter.2 ⟨mem_powerset.2 (hT'.trans hTS), hx', d1, d2⟩))
  · exfalso
    have := hmin (T \ T') (mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans hTS), mem_sdiff.2 ⟨hxT, hx'⟩,
      c1.sdiff h₁ d1, c2.sdiff h₂ d2⟩)
    rw [card_sdiff_of_subset hT'] at this
    have h1 := hne.card_pos
    have h2 := card_le_card hT'
    omega

/-- A family of minimal stable parts which covers `S` is the family of the components. -/
theorem comps_eq {P : Finset (Finset α)} (h : ∀ T ∈ P, T ⊆ S ∧ IsMin M₁ M₂ T) (hc : ∀ x ∈ S, ∃ T ∈ P, x ∈ T) :
    comps S M₁ M₂ = P := by
  ext T
  rw [mem_comps]
  refine ⟨fun hT => ?_, h T⟩
  obtain ⟨x, hx⟩ := hT.2.1
  obtain ⟨T', hT', hx'⟩ := hc x (hT.1 hx)
  rw [hT.2.eq (h T' hT').2 hx hx']; exact hT'

theorem IsMin.congr (h : IsMin M₁ M₂ T) (e₁ : ∀ x ∈ T, N₁ x = M₁ x) (e₂ : ∀ x ∈ T, N₂ x = M₂ x) :
    IsMin N₁ N₂ T := by
  refine ⟨h.1, fun x hx => by rw [e₁ x hx]; exact h.2.1 x hx, fun x hx => by rw [e₂ x hx]; exact h.2.2.1 x hx,
    fun T' hT' hne c1 c2 => h.2.2.2 T' hT' hne ?_ ?_⟩
  · intro x hx; rw [← e₁ x (hT' hx)]; exact c1 x hx
  · intro x hx; rw [← e₂ x (hT' hx)]; exact c2 x hx

/-! ## Stable parts after the removal -/

section del

variable (h : M ∈ mOn S) (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u) (hM : M v ≠ u)
include h hv hu hvu hM

theorem del_v : del M v u (M v) = M u := by
  have h1 := ne_of_mem h hv
  rw [del_apply h hv hu hvu hM, if_neg (by simp [h1, hM]), if_pos rfl]

theorem del_u : del M v u (M u) = M v := by
  have h2 := ne_of_mem h hu
  have h3 : M u ≠ v := fun e => hM (by rw [← e, inv_of_mem h])
  rw [del_apply h hv hu hvu hM, if_neg (by simp [h2, h3]), if_neg (fun e => hvu (M.injective e).symm), if_pos rfl]

theorem del_of {x : α} (h1 : x ≠ v) (h2 : x ≠ u) (h3 : x ≠ M v) (h4 : x ≠ M u) : del M v u x = M x := by
  rw [del_apply h hv hu hvu hM, if_neg (by simp [h1, h2]), if_neg h3, if_neg h4]

theorem del_agree (hT : Cl M T) (hvT : v ∉ T) (huT : u ∉ T) : ∀ x ∈ T, del M v u x = M x := by
  intro x hx
  refine del_of h hv hu hvu hM (fun e => hvT (e ▸ hx)) (fun e => huT (e ▸ hx)) ?_ ?_
  · rintro rfl; have := hT _ hx; rw [inv_of_mem h] at this; exact hvT this
  · rintro rfl; have := hT _ hx; rw [inv_of_mem h] at this; exact huT this

theorem cl_del (hU : Cl M U) (hvU : v ∈ U) (huU : u ∈ U) : Cl (del M v u) (U \ {v, u}) := by
  have hinv := inv_of_mem h
  have h1 := ne_of_mem h hv
  have h2 := ne_of_mem h hu
  have h3 : M u ≠ v := fun e => hM (by rw [← e, hinv])
  intro x hx
  rw [mem_sdiff, mem_insert, mem_singleton] at hx
  rw [del_apply h hv hu hvu hM, if_neg hx.2]
  split_ifs with e1 e2
  · rw [mem_sdiff]; exact ⟨hU _ huU, by simp [h3, h2]⟩
  · rw [mem_sdiff]; exact ⟨hU _ hvU, by simp [h1, hM]⟩
  · rw [mem_sdiff, mem_insert, mem_singleton]
    refine ⟨hU x hx.1, ?_⟩
    rintro (e | e)
    · exact e1 (by rw [← e, hinv])
    · exact e2 (by rw [← e, hinv])

theorem cl_of_out (hT : Cl (del M v u) T) (hvT : v ∉ T) (huT : u ∉ T) (hMT : M v ∉ T) : Cl M T := by
  have hMu : M u ∉ T := fun e => hMT (by have := hT _ e; rwa [del_u h hv hu hvu hM] at this)
  intro x hx
  have := hT x hx
  rwa [del_of h hv hu hvu hM (fun e => hvT (e ▸ hx)) (fun e => huT (e ▸ hx)) (fun e => hMT (e ▸ hx))
    (fun e => hMu (e ▸ hx))] at this

theorem cl_of_in (hT : Cl (del M v u) T) (hvT : v ∉ T) (huT : u ∉ T) (hMT : M v ∈ T) :
    Cl M (insert v (insert u T)) := by
  have hMu : M u ∈ T := by have := hT _ hMT; rwa [del_v h hv hu hvu hM] at this
  intro x hx
  rw [mem_insert, mem_insert] at hx
  rcases hx with rfl | rfl | hx
  · simp [hMT]
  · simp [hMu]
  · by_cases e1 : x = M v
    · rw [e1, inv_of_mem h]; simp
    by_cases e2 : x = M u
    · rw [e2, inv_of_mem h]; simp
    have := hT x hx
    rw [del_of h hv hu hvu hM (fun e => hvT (e ▸ hx)) (fun e => huT (e ▸ hx)) e1 e2] at this
    simp [this]

end del

section child

variable (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u) (hM₁ : M₁ v ≠ u) (hM₂ : M₂ v ≠ u)
include h₁ h₂ hv hu hvu hM₁ hM₂

/-- One component after the removal. -/
theorem min_del (c₁ : Cl M₁ U) (c₂ : Cl M₂ U) (hvU : v ∈ U) (huU : u ∈ U)
    (hU1 : ∀ T ⊆ U, T.Nonempty → Cl M₁ T → Cl M₂ T → v ∈ T ∨ u ∈ T)
    (hU2 : ∀ T ⊆ U, Cl M₁ T → Cl M₂ T → v ∈ T → u ∈ T → T = U)
    (hpath : ∀ T ⊆ U \ {v, u}, Cl (del M₁ v u) T → Cl (del M₂ v u) T → M₁ v ∈ T → M₂ v ∈ T) :
    IsMin (del M₁ v u) (del M₂ v u) (U \ {v, u}) := by
  have d₁ := cl_del h₁ hv hu hvu hM₁ c₁ hvU huU
  have d₂ := cl_del h₂ hv hu hvu hM₂ c₂ hvU huU
  have hM₁U : M₁ v ∈ U \ {v, u} := by
    rw [mem_sdiff]; exact ⟨c₁ v hvU, by simp [ne_of_mem h₁ hv, hM₁]⟩
  refine ⟨⟨_, hM₁U⟩, d₁, d₂, fun T hT hne e₁ e₂ => ?_⟩
  have hvT : v ∉ T := fun e => by have := hT e; simp at this
  have huT : u ∉ T := fun e => by have := hT e; simp at this
  have hTU : T ⊆ U := hT.trans sdiff_subset
  by_cases a1 : M₁ v ∈ T
  · have a2 := hpath T hT e₁ e₂ a1
    have hins : insert v (insert u T) = U := by
      refine hU2 _ ?_ (cl_of_in h₁ hv hu hvu hM₁ e₁ hvT huT a1) (cl_of_in h₂ hv hu hvu hM₂ e₂ hvT huT a2)
        (by simp) (by simp)
      intro x hx
      rw [mem_insert, mem_insert] at hx
      rcases hx with rfl | rfl | hx
      exacts [hvU, huU, hTU hx]
    rw [← hins]
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exacts [hvT hx, huT hx]⟩
    · rintro ⟨e | e | e, h'⟩
      exacts [absurd (Or.inl e) h', absurd (Or.inr e) h', e]
  · exfalso
    have a2 : M₂ v ∉ T := by
      intro a2
      have := hpath ((U \ {v, u}) \ T) sdiff_subset (d₁.sdiff (del_mem h₁ hv hu hvu hM₁) e₁)
        (d₂.sdiff (del_mem h₂ hv hu hvu hM₂) e₂) (mem_sdiff.2 ⟨hM₁U, a1⟩)
      exact (mem_sdiff.1 this).2 a2
    rcases hU1 T hTU hne (cl_of_out h₁ hv hu hvu hM₁ e₁ hvT huT a1) (cl_of_out h₂ hv hu hvu hM₂ e₂ hvT huT a2) with e | e
    exacts [hvT e, huT e]

/-- The components which contain neither `v` nor `u` do not change. -/
theorem min_other (hT : IsMin M₁ M₂ T) (hvT : v ∉ T) (huT : u ∉ T) : IsMin (del M₁ v u) (del M₂ v u) T :=
  hT.congr (del_agree h₁ hv hu hvu hM₁ hT.2.1 hvT huT) (del_agree h₂ hv hu hvu hM₂ hT.2.2.1 hvT huT)

end child

/-! ## The coordinates of the component of `v` -/

/-- `v = x 0, y 0, x 1, y 1, …, x (a-1), y (a-1)`. -/
structure Coord (M₁ M₂ : Perm α) (v : α) (a : ℕ) (x y : ℕ → α) : Prop where
  x0 : x 0 = v
  pos : 0 < a
  m1 : ∀ i, M₁ (x i) = y i
  m1' : ∀ i, M₁ (y i) = x i
  m2 : ∀ i, M₂ (y i) = x (i + 1)
  m2' : ∀ i, M₂ (x (i + 1)) = y i
  per : x a = v
  inj : ∀ i < a, ∀ j < a, x i = x j → i = j
  ne : ∀ i j, x i ≠ y j

theorem exists_coord (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S) : ∃ a x y, Coord M₁ M₂ v a x y := by
  set s : α → α := fun z => M₂ (M₁ z) with hs
  have hsinj : Function.Injective s := M₂.injective.comp M₁.injective
  have hmem : ∀ i, s^[i] v ∈ S := by
    intro i
    induction i with
    | zero => exact hv
    | succ i ih => rw [Function.iterate_succ_apply']; exact mOn_apply_mem h₂ (mOn_apply_mem h₁ ih)
  have hne : ∀ d j, s^[j + d] v ≠ M₁ (s^[j] v) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j e
      rcases d with _ | _ | d
      · exact ne_of_mem h₁ (hmem j) e.symm
      · rw [Nat.zero_add, Function.iterate_succ_apply'] at e
        exact ne_of_mem h₂ (mOn_apply_mem h₁ (hmem j)) e
      · refine ih d (by omega) (j + 1) ?_
        rw [show j + (d + 1 + 1) = (j + 1 + d) + 1 by omega, Function.iterate_succ_apply'] at e
        have e' := congrArg M₂ e
        rw [hs] at e'
        simp only at e'
        rw [inv_of_mem h₂] at e'
        rw [Function.iterate_succ_apply' (n := j)]
        change _ = M₁ (M₂ (M₁ (s^[j] v)))
        rw [← e', inv_of_mem h₁]
  have hp : 0 < Function.minimalPeriod s v :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hsinj.mem_periodicPts v)
  refine ⟨Function.minimalPeriod s v, fun i => s^[i] v, fun i => M₁ (s^[i] v), rfl, hp, fun _ => rfl,
    fun i => inv_of_mem h₁ _, fun i => ?_, fun i => ?_, Function.isPeriodicPt_minimalPeriod s v, ?_, fun i j e => ?_⟩
  · rw [Function.iterate_succ_apply']
  · rw [Function.iterate_succ_apply']; exact inv_of_mem h₂ _
  · intro i hi j hj e
    exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hj) e
  · beta_reduce at e
    rcases le_total j i with hij | hij
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact hne d j e
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact hne d i (by rw [e, inv_of_mem h₁])

/-- The component of `v`. -/
def orb (a : ℕ) (x y : ℕ → α) : Finset α := (range a).image x ∪ (range a).image y

namespace Coord

variable {a : ℕ} {x y : ℕ → α} (c : Coord M₁ M₂ v a x y)
include c

theorem yinj {i j : ℕ} (hi : i < a) (hj : j < a) (e : y i = y j) : i = j :=
  c.inj i hi j hj (by rw [← c.m1', ← c.m1', e])

theorem m1v : M₁ v = y 0 := by rw [← c.x0, c.m1]

theorem m2v : M₂ v = y (a - 1) := by
  have := c.m2' (a - 1)
  rwa [Nat.sub_add_cancel c.pos, c.per] at this

theorem mem_orb {z : α} : z ∈ orb a x y ↔ (∃ i < a, x i = z) ∨ ∃ i < a, y i = z := by
  simp [orb]

theorem v_mem : v ∈ orb a x y := c.mem_orb.2 (Or.inl ⟨0, c.pos, c.x0⟩)

theorem card_orb : (orb a x y).card = 2 * a := by
  unfold orb
  rw [card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, card_range]
  · ring
  · intro i hi j hj e
    exact c.yinj (mem_range.1 hi) (mem_range.1 hj) e
  · intro i hi j hj e
    exact c.inj i (mem_range.1 hi) j (mem_range.1 hj) e
  · rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, _, rfl⟩ := mem_image.1 hz
    obtain ⟨j, _, e⟩ := mem_image.1 hz'
    exact c.ne i j e.symm

theorem isMin : IsMin M₁ M₂ (orb a x y) := by
  refine ⟨⟨v, c.v_mem⟩, ?_, ?_, ?_⟩
  · intro z hz
    rw [c.mem_orb] at hz ⊢
    rcases hz with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, (c.m1 i).symm⟩
    · exact Or.inl ⟨i, hi, (c.m1' i).symm⟩
  · intro z hz
    rw [c.mem_orb] at hz ⊢
    rcases hz with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rcases i with _ | i
      · right; refine ⟨a - 1, by omega, ?_⟩; rw [c.x0, c.m2v]
      · right; exact ⟨i, by omega, (c.m2' i).symm⟩
    · left
      rw [c.m2]
      rcases Nat.lt_or_ge (i + 1) a with h | h
      · exact ⟨i + 1, h, rfl⟩
      · refine ⟨0, c.pos, ?_⟩
        rw [show i + 1 = a by omega, c.per, c.x0]
  · intro T hT hne c1 c2
    have hx : ∃ i < a, x i ∈ T := by
      obtain ⟨z, hz⟩ := hne
      rcases c.mem_orb.1 (hT hz) with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact ⟨i, hi, hz⟩
      · refine ⟨i, hi, ?_⟩; have := c1 _ hz; rwa [c.m1'] at this
    obtain ⟨i, hi, hxi⟩ := hx
    have step : ∀ k, x k ∈ T → x (k + 1) ∈ T := by
      intro k hk
      have := c2 _ (c1 _ hk)
      rwa [c.m1, c.m2] at this
    have up : ∀ k l, x k ∈ T → x (k + l) ∈ T := by
      intro k l hk
      induction l with
      | zero => exact hk
      | succ l ih => exact step _ ih
    have h0 : x 0 ∈ T := by
      have := up i (a - i) hxi
      rwa [Nat.add_sub_cancel' hi.le, c.per, ← c.x0] at this
    have hall : ∀ k, x k ∈ T := fun k => by have := up 0 k h0; rwa [Nat.zero_add] at this
    refine Subset.antisymm hT fun z hz => ?_
    rcases c.mem_orb.1 hz with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · exact hall k
    · rw [← c.m1]; exact c1 _ (hall k)

theorem sub (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S) : orb a x y ⊆ S := by
  have hx : ∀ i, x i ∈ S := by
    intro i
    induction i with
    | zero => rw [c.x0]; exact hv
    | succ i ih => rw [← c.m2, ← c.m1]; exact mOn_apply_mem h₂ (mOn_apply_mem h₁ ih)
  intro z hz
  rcases c.mem_orb.1 hz with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
  · exact hx k
  · rw [← c.m1]; exact mOn_apply_mem h₁ (hx k)

theorem mem_comps (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S) : orb a x y ∈ comps S M₁ M₂ :=
  LH.mem_comps.2 ⟨c.sub h₁ h₂ hv, c.isMin⟩

/-- The path `y 0, x 1, y 1, …` in a part stable after the removal. -/
theorem path (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u) (hM₁ : M₁ v ≠ u)
    (hM₂ : M₂ v ≠ u) {T : Finset α} (c1 : Cl (del M₁ v u) T) (c2 : Cl (del M₂ v u) T) (h0 : M₁ v ∈ T) {m : ℕ}
    (hm : m < a) (hx : ∀ l, 1 ≤ l → l ≤ m → x l ≠ u) (hy : ∀ l, 1 ≤ l → l ≤ m → y l ≠ u) : ∀ l ≤ m, y l ∈ T := by
  intro l
  induction l with
  | zero => intro _; rwa [← c.m1v]
  | succ l ih =>
    intro hl
    have hyl := ih (by omega)
    have hyu : y l ≠ u := by
      rcases Nat.eq_zero_or_pos l with rfl | hp
      · rw [← c.m1v]; exact hM₁
      · exact hy l hp (by omega)
    have hxT : x (l + 1) ∈ T := by
      have := c2 _ hyl
      rwa [del_of h₂ hv hu hvu hM₂ (fun e => c.ne 0 l (by rw [c.x0, e])) hyu ?_ ?_, c.m2] at this
      · rw [c.m2v]; intro e; have := c.yinj (by omega) (by omega) e; omega
      · intro e; apply hx (l + 1) (by omega) hl; rw [← c.m2, e, inv_of_mem h₂]
    have := c1 _ hxT
    rwa [del_of h₁ hv hu hvu hM₁ ?_ (hx _ (by omega) hl) ?_ ?_, c.m1] at this
    · intro e; have := c.inj (l + 1) (by omega) 0 c.pos (by rw [c.x0, e]); omega
    · rw [c.m1v]; exact c.ne _ _
    · intro e; apply hy (l + 1) (by omega) hl; rw [← c.m1, e, inv_of_mem h₁]

end Coord

end

end HamiltonDecompositions.LH
