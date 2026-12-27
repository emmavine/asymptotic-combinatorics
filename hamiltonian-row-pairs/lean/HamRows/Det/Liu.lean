module

public import HamRows.Steps

/-!
# Liu's identity

`det W[S] · per W[Sᶜ]` is a sum over the permutations which map `S` to itself. For a permutation `π` the sum over its invariant sets `S`
with the signs `(-1) ^ |S| · sign (π on S)` is `-1` for a single cycle; otherwise the sets which contain a given point `x` cancel in
pairs: add or remove a cycle which does not contain `x`.
-/

@[expose] public section

namespace HamRows.Det

open Finset Equiv
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `S` is invariant. -/
def Inv (π : Perm X) (S : Finset X) : Prop := ∀ x, π x ∈ S ↔ x ∈ S

/-- `π` on `S`, the identity elsewhere. -/
noncomputable def part (π : Perm X) (S : Finset X) : Perm X := if h : Inv π S then Perm.ofSubtype (π.subtypePerm h) else 1

theorem part_in {π : Perm X} {S : Finset X} (h : Inv π S) {x : X} (hx : x ∈ S) : part π S x = π x := by
  unfold part
  rw [dif_pos h, Perm.ofSubtype_apply_of_mem _ hx]; rfl

theorem part_out {π : Perm X} {S : Finset X} {x : X} (hx : x ∉ S) : part π S x = x := by
  unfold part
  split_ifs with h
  · exact Perm.ofSubtype_apply_of_not_mem _ hx
  · rfl

/-- The weight of an invariant set. -/
noncomputable def ep (π : Perm X) (S : Finset X) : ℤ := (-1) ^ S.card * (Perm.sign (part π S) : ℤ)

theorem inv_union {π : Perm X} {S T : Finset X} (h : Inv π S) (h' : Inv π T) : Inv π (S ∪ T) := fun x => by
  rw [mem_union, mem_union, h x, h' x]

theorem inv_sdiff {π : Perm X} {S T : Finset X} (h : Inv π S) (h' : Inv π T) : Inv π (S \ T) := fun x => by
  rw [mem_sdiff, mem_sdiff, h x, h' x]

theorem ep_union {π : Perm X} {S T : Finset X} (h : Inv π S) (h' : Inv π T) (d : Disjoint S T) : ep π (S ∪ T) = ep π S * ep π T := by
  have e : part π (S ∪ T) = part π S * part π T := by
    ext x
    rw [Perm.mul_apply]
    by_cases hT : x ∈ T
    · have hS : π x ∉ S := fun q => disjoint_left.1 d q ((h' x).2 hT)
      rw [part_in (inv_union h h') (mem_union_right _ hT), part_in h' hT, part_out hS]
    · rw [part_out hT]
      by_cases hS : x ∈ S
      · rw [part_in (inv_union h h') (mem_union_left _ hS), part_in h hS]
      · rw [part_out hS, part_out (by simp [hS, hT])]
  unfold ep
  rw [e, map_mul, card_union_of_disjoint d, pow_add]
  push_cast; ring

/-- The points in the cycle of `y`. -/
noncomputable def cyc (π : Perm X) (y : X) : Finset X := univ.filter fun x => π.SameCycle y x

theorem mem_cyc {π : Perm X} {y x : X} : x ∈ cyc π y ↔ π.SameCycle y x := by simp [cyc]

theorem inv_cyc (π : Perm X) (y : X) : Inv π (cyc π y) := fun x => by rw [mem_cyc, mem_cyc, Perm.sameCycle_apply_right]

/-- A cycle has the weight `-1`. -/
theorem ep_cyc (π : Perm X) (y : X) : ep π (cyc π y) = -1 := by
  have e : part π (cyc π y) = π.cycleOf y := by
    ext x
    by_cases h : x ∈ cyc π y
    · rw [part_in (inv_cyc π y) h, (mem_cyc.1 h).cycleOf_apply]
    · rw [part_out h, Perm.cycleOf_apply_of_not_sameCycle fun q => h (mem_cyc.2 q)]
  unfold ep
  rw [e]
  by_cases hy : π y = y
  · have c : cyc π y = {y} := by
      ext x
      rw [mem_cyc, mem_singleton]
      exact ⟨fun h => (h.eq_of_left hy).symm, fun h => by rw [h]⟩
    rw [c, (Perm.cycleOf_eq_one_iff π).2 hy]; simp
  · have c : cyc π y = (π.cycleOf y).support := by
      ext x
      rw [mem_cyc, Perm.mem_support_cycleOf_iff' hy]
    rw [(Perm.isCycle_cycleOf π hy).sign, c]
    push_cast
    rw [mul_neg, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

/-- **The cancellation.** -/
theorem sum_ep (π : Perm X) : ∑ S ∈ univ.filter (Inv π), (S.card : ℤ) * ep π S = if LongCycle.Long π then -(Fintype.card X : ℤ) else 0 := by
  have e1 : ∑ S ∈ univ.filter (Inv π), (S.card : ℤ) * ep π S = ∑ x : X, ∑ S ∈ (univ.filter (Inv π)).filter (fun S => x ∈ S), ep π S := by
    have : ∀ S : Finset X, (S.card : ℤ) * ep π S = ∑ x : X, if x ∈ S then ep π S else 0 := fun S => by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rw [sum_congr rfl fun S _ => this S, sum_comm]
    exact sum_congr rfl fun x _ => (sum_filter _ _).symm
  rw [e1]
  split_ifs with hl
  · have one : ∀ x : X, ∑ S ∈ (univ.filter (Inv π)).filter (fun S => x ∈ S), ep π S = -1 := by
      intro x
      have hu : cyc π x = univ := eq_univ_iff_forall.2 fun y => mem_cyc.2 (hl x y)
      have m : cyc π x ∈ (univ.filter (Inv π)).filter (fun S => x ∈ S) :=
        mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, inv_cyc π x⟩, mem_cyc.2 (Perm.SameCycle.refl π x)⟩
      refine (sum_eq_single_of_mem (cyc π x) m fun S hS ne => ?_).trans (ep_cyc π x)
      obtain ⟨h1, h2⟩ := mem_filter.1 hS
      have h1 : Inv π S := (mem_filter.1 h1).2
      refine absurd ?_ ne
      rw [hu]
      refine eq_univ_iff_forall.2 fun y => ?_
      obtain ⟨i, hi⟩ := (hl x y).exists_nat_pow_eq
      rw [← hi]
      clear hi
      induction i with
      | zero => exact h2
      | succ i ih => rw [pow_succ', Perm.mul_apply]; exact (h1 _).2 ih
    rw [sum_congr rfl fun x _ => one x, sum_const, card_univ, nsmul_eq_mul, mul_neg, mul_one]
  · refine sum_eq_zero fun x _ => ?_
    -- a point in another cycle
    obtain ⟨y, hy⟩ : ∃ y, ¬π.SameCycle y x := by
      by_contra q
      push Not at q
      exact hl fun a b => (q a).trans (q b).symm
    have xy : x ∉ cyc π y := fun q => hy (mem_cyc.1 q)
    have sub_or : ∀ S, Inv π S → cyc π y ⊆ S ∨ Disjoint S (cyc π y) := by
      intro S hS
      have closed : ∀ z w, π.SameCycle z w → z ∈ S → w ∈ S := by
        intro z w h hz
        obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
        induction i with
        | zero => exact hz
        | succ i ih => rw [pow_succ', Perm.mul_apply]; exact (hS _).2 (ih ⟨i, rfl⟩)
      by_cases h : y ∈ S
      · exact .inl fun z hz => closed y z (mem_cyc.1 hz) h
      · exact .inr (disjoint_left.2 fun z hz hz' => h (closed z y (mem_cyc.1 hz').symm hz))
    refine sum_involution (fun S _ => if cyc π y ⊆ S then S \ cyc π y else S ∪ cyc π y) (fun S hS => ?_) (fun S hS _ q => ?_)
      (fun S hS => ?_) (fun S hS => ?_)
    · have h1 : Inv π S := (mem_filter.1 (mem_filter.1 hS).1).2
      split_ifs with h
      · have e := ep_union (inv_sdiff h1 (inv_cyc π y)) (inv_cyc π y) sdiff_disjoint
        rw [sdiff_union_of_subset h, ep_cyc] at e
        rw [e]; ring
      · have e := ep_union h1 (inv_cyc π y) ((sub_or S h1).resolve_left h)
        rw [e, ep_cyc]; ring
    · have yy : y ∈ cyc π y := mem_cyc.2 (Perm.SameCycle.refl _ _)
      split_ifs at q with h
      · have := h yy
        rw [← q] at this
        exact (mem_sdiff.1 this).2 yy
      · exact h (by rw [← q]; exact subset_union_right)
    · obtain ⟨h0, h2⟩ := mem_filter.1 hS
      have h1 : Inv π S := (mem_filter.1 h0).2
      split_ifs with h
      · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, inv_sdiff h1 (inv_cyc π y)⟩, mem_sdiff.2 ⟨h2, xy⟩⟩
      · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, inv_union h1 (inv_cyc π y)⟩, mem_union_left _ h2⟩
    · have h1 : Inv π S := (mem_filter.1 (mem_filter.1 hS).1).2
      by_cases h : cyc π y ⊆ S
      · have h' : ¬cyc π y ⊆ S \ cyc π y := fun q => by
          have yy : y ∈ cyc π y := mem_cyc.2 (Perm.SameCycle.refl _ _)
          exact (mem_sdiff.1 (q yy)).2 yy
        simp only [if_pos h, if_neg h']
        exact sdiff_union_of_subset h
      · have h' : cyc π y ⊆ S ∪ cyc π y := subset_union_right
        simp only [if_neg h, if_pos h']
        rw [union_sdiff_right]
        exact sdiff_eq_self_of_disjoint ((sub_or S h1).resolve_left h)

/-! ## The expansion -/

/-- `σ` on `S` and `τ` on the complement. -/
noncomputable def glue (S : Finset X) (p : Perm S × Perm (Sᶜ : Finset X)) : Perm X := Perm.ofSubtype p.1 * Perm.ofSubtype p.2

theorem glue_in {S : Finset X} (p : Perm S × Perm (Sᶜ : Finset X)) (x : S) : glue S p x = p.1 x := by
  unfold glue
  rw [Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem p.2 (by simp), Perm.ofSubtype_apply_coe]

theorem glue_out {S : Finset X} (p : Perm S × Perm (Sᶜ : Finset X)) (x : (Sᶜ : Finset X)) : glue S p x = p.2 x := by
  unfold glue
  rw [Perm.mul_apply, Perm.ofSubtype_apply_coe, Perm.ofSubtype_apply_of_not_mem]
  exact mem_compl.1 (p.2 x).2

theorem glue_inv (S : Finset X) (p : Perm S × Perm (Sᶜ : Finset X)) : Inv (glue S p) S := by
  intro x
  by_cases h : x ∈ S
  · have := glue_in p ⟨x, h⟩
    simp only at this
    rw [this]; exact iff_of_true (p.1 _).2 h
  · have := glue_out p ⟨x, mem_compl.2 h⟩
    simp only at this
    rw [this]; exact iff_of_false (mem_compl.1 (p.2 _).2) h

theorem glue_part (S : Finset X) (p : Perm S × Perm (Sᶜ : Finset X)) : part (glue S p) S = Perm.ofSubtype p.1 := by
  ext x
  by_cases h : x ∈ S
  · rw [part_in (glue_inv S p) h, Perm.ofSubtype_apply_of_mem _ h]
    exact glue_in p ⟨x, h⟩
  · rw [part_out h, Perm.ofSubtype_apply_of_not_mem _ h]

theorem glue_inj (S : Finset X) : Function.Injective (glue S) := by
  rintro ⟨σ, τ⟩ ⟨σ', τ'⟩ h
  refine Prod.ext (Perm.ext fun x => Subtype.ext ?_) (Perm.ext fun x => Subtype.ext ?_)
  · exact (glue_in (σ, τ) x).symm.trans ((congrArg (fun π : Perm X => π x) h).trans (glue_in (σ', τ') x))
  · exact (glue_out (σ, τ) x).symm.trans ((congrArg (fun π : Perm X => π x) h).trans (glue_out (σ', τ') x))

theorem glue_surj {S : Finset X} {π : Perm X} (h : Inv π S) : ∃ p, glue S p = π := by
  have h' : ∀ x, π x ∈ (Sᶜ : Finset X) ↔ x ∈ (Sᶜ : Finset X) := fun x => by rw [mem_compl, mem_compl, h x]
  refine ⟨(π.subtypePerm h, π.subtypePerm h'), Perm.ext fun x => ?_⟩
  by_cases hx : x ∈ S
  · exact glue_in _ ⟨x, hx⟩
  · exact glue_out _ ⟨x, mem_compl.2 hx⟩

variable (W : Matrix X X ℝ)

/-- The determinant of `W[S]` times the permanent of `W[Sᶜ]`. -/
theorem expand (S : Finset X) : (W.submatrix (Subtype.val : S → X) Subtype.val).det *
    (W.submatrix (Subtype.val : (Sᶜ : Finset X) → X) Subtype.val).permanent =
      ∑ π ∈ univ.filter (fun π : Perm X => Inv π S), ((Perm.sign (part π S) : ℤ) : ℝ) * ∏ c, W c (π c) := by
  rw [← Matrix.det_transpose, ← Matrix.permanent_transpose, Matrix.det_apply', Matrix.permanent, sum_mul_sum, ← sum_product']
  have im : univ.filter (fun π : Perm X => Inv π S) = (univ ×ˢ univ).image (glue S) := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_product]
    exact ⟨fun h => glue_surj h, fun ⟨p, h⟩ => h ▸ glue_inv S p⟩
  rw [im, sum_image fun p _ q _ h => glue_inj S h]
  refine sum_congr rfl fun p _ => ?_
  rw [glue_part, Perm.sign_ofSubtype, ← prod_mul_prod_compl S fun c => W c (glue S p c), ← prod_coe_sort S, ← prod_coe_sort Sᶜ, mul_assoc]
  congr 2
  · exact prod_congr rfl fun x _ => by rw [glue_in]; rfl
  · exact prod_congr rfl fun x _ => by rw [glue_out]; rfl

theorem liu : Liu := by
  intro n W
  have e : ∀ S : Finset (Fin n), (-1 : ℝ) ^ S.card * (S.card : ℝ) * (W.submatrix (Subtype.val : S → Fin n) Subtype.val).det *
      (W.submatrix (Subtype.val : (Sᶜ : Finset (Fin n)) → Fin n) Subtype.val).permanent =
        ∑ π : Perm (Fin n), if Inv π S then (((S.card : ℤ) * ep π S : ℤ) : ℝ) * ∏ c, W c (π c) else 0 := by
    intro S
    rw [mul_assoc, expand, sum_filter, mul_sum]
    refine sum_congr rfl fun π _ => ?_
    split_ifs
    · unfold ep; push_cast; ring
    · rw [mul_zero]
  rw [sum_congr rfl fun S _ => e S, sum_comm, sum_filter, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun π _ => ?_
  rw [← sum_filter, ← sum_mul, ← Int.cast_sum, sum_ep]
  split_ifs
  · rw [Fintype.card_fin]; push_cast; ring
  · simp

end HamRows.Det
