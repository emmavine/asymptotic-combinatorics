module

public import RuskeySavage.Statements.PreparedForest
public import RuskeySavage.Paths.Blocks.Separation

@[expose] public section

/-!
# The crossing proposition: the data, and the forest `P` plus the verticals of a conflict-free set

`Z` is the weight of the proposition on paths and their ends, `s` the vertical direction. `vp Z s x` is the weight of
the vertical edge
at `x`, `bet P x = 2 - deg_P x`, `hz s Z` the horizontal part of `Z`. A set `S` of positions is admissible
(`Adm`) if it is stable under `x ↦ x^s`, carries vertical weight, and no component of `P` meets two of its
verticals. Then `QS s P S`, the forest `P` with the verticals of `S`, is a linear forest.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage
open Combined.Proofs.Pl

variable {n : ℕ}

lemma fl_fl' (i : Fin n) (x : V n) : fl i (fl i x) = x := by
  funext k
  simp only [fl, RuskeySavage.flip, Function.update_apply]
  by_cases h : k = i <;> simp [h]

lemma fl_at (i : Fin n) (x : V n) : fl i x i = !x i := by
  simp [fl, RuskeySavage.flip]

lemma fl_ne' (i : Fin n) (x : V n) : fl i x ≠ x := fun h => by
  have := congrFun h i
  rw [fl_at] at this
  cases hx : x i <;> rw [hx] at this <;> simp at this

/-- The representative in region `false` of the pair `{x, x^s}`. -/
def base (s : Fin n) (x : V n) : V n := if x s = true then fl s x else x

lemma base_or (s : Fin n) (x : V n) : base s x = x ∨ base s x = fl s x := by
  unfold base; split_ifs <;> simp

lemma base_at (s : Fin n) (x : V n) : base s x s = false := by
  unfold base
  split_ifs with h
  · rw [fl_at, h]; rfl
  · simpa using h

lemma base_fl (s : Fin n) (x : V n) : base s (fl s x) = base s x := by
  unfold base
  rw [fl_at]
  cases h : x s <;> simp [fl_fl']

lemma base_self {s : Fin n} {x : V n} (h : x s = false) : base s x = x := by
  unfold base; simp [h]

lemma base_eq {s : Fin n} {x y : V n} (h : base s x = base s y) : y = x ∨ y = fl s x := by
  rcases base_or s x with hx | hx <;> rcases base_or s y with hy | hy <;> rw [hx, hy] at h
  · exact Or.inl h.symm
  · right; rw [h, fl_fl']
  · exact Or.inr h.symm
  · left
    have := congrArg (fl s) h
    rw [fl_fl', fl_fl'] at this
    exact this.symm

lemma sym_base {s : Fin n} {β : Sort*} {f : V n → β} (hf : ∀ x, f (fl s x) = f x) (x : V n) :
    f (base s x) = f x := by
  rcases base_or s x with h | h
  · rw [h]
  · rw [h, hf]

/-! ## Signs and regions -/

lemma sgn_sq (x : V n) : sgn x = 1 ∨ sgn x = -1 := by unfold sgn; split_ifs <;> simp

lemma mem_reg {s : Fin n} {j : Bool} {x : V n} : x ∈ region (some s) j ↔ x s = j := by
  rw [mem_region]
  exact ⟨fun h => h s rfl, fun h t ht => by cases ht; exact h⟩

/-- A sum over the region `true` is the sum over the region `false`, moved by the vertical flip. -/
lemma sum_reg_true (s : Fin n) (f : V n → ℝ) :
    ∑ x ∈ region (some s) true, f x = ∑ x ∈ region (some s) false, f (fl s x) := by
  refine sum_nbij' (fun x => fl s x) (fun x => fl s x) ?_ ?_ (fun x _ => fl_fl' s x)
    (fun x _ => fl_fl' s x) (fun x _ => by rw [fl_fl'])
  · intro x hx
    rw [mem_reg] at hx ⊢; rw [fl_at, hx]; rfl
  · intro x hx
    rw [mem_reg] at hx ⊢; rw [fl_at, hx]; rfl

lemma sum_sgn_sym (s : Fin n) {f : V n → ℝ} (hf : ∀ x, f (fl s x) = f x) (j : Bool)
    (h : ∑ x ∈ region (some s) false, sgn x * f x = 0) :
    ∑ x ∈ region (some s) j, sgn x * f x = 0 := by
  cases j
  · exact h
  · rw [sum_reg_true]
    have : ∀ x, sgn (fl s x) * f (fl s x) = -(sgn x * f x) := fun x => by
      rw [sgn_fl, hf]; ring
    rw [sum_congr rfl fun x _ => this x, sum_neg_distrib, h, neg_zero]

/-! ## Vertical and horizontal parts -/

/-- Weight of the vertical edge at `x`. -/
def vp (Z : Sym2 (V n) → ℝ) (s : Fin n) (x : V n) : ℝ := Z s(x, fl s x)

lemma vp_fl (Z : Sym2 (V n) → ℝ) (s : Fin n) (x : V n) : vp Z s (fl s x) = vp Z s x := by
  unfold vp; rw [fl_fl', Sym2.eq_swap]

/-- Demand of `x`: number of places. -/
noncomputable def bet (P : Finset (Sym2 (V n))) (x : V n) : ℝ := 2 - (deg P x : ℝ)

open Classical in
/-- The horizontal part of `Z`. -/
noncomputable def hz (s : Fin n) (Z : Sym2 (V n) → ℝ) : Sym2 (V n) → ℝ :=
  fun e => if IsDir s e then 0 else Z e

/-- `a` is in the component of an end of the vertical at `u`. -/
def Att (P : Finset (Sym2 (V n))) (s : Fin n) (a u : V n) : Prop := Reach P a u ∨ Reach P a (fl s u)

lemma att_fl (P : Finset (Sym2 (V n))) (s : Fin n) (a u : V n) : Att P s a (fl s u) ↔ Att P s a u := by
  unfold Att; rw [fl_fl', or_comm]

/-- The data of the proposition on paths and their ends with two regions. -/
structure Ctx (a B : ℝ) (M F P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ) (s : Fin n) : Prop where
  hS : PlacesState a B M F P Z
  hM : ∀ v, deg M v ≤ 1
  hE : ∀ e ∈ M, e ∈ (Q n).edgeSet

namespace Ctx

variable {a B : ℝ} {M F P : Finset (Sym2 (V n))} {Z : Sym2 (V n) → ℝ} {s : Fin n}
  (c : Ctx a B M F P Z s)

include c

lemma deg_of_Z {x y : V n} (h : Z s(x, y) ≠ 0) : deg P x ≤ 1 := by
  by_contra hn
  have h2 : deg P x = 2 := by have := c.hS.forest.2.1 x; omega
  have h0 : wdeg Z x = 0 := by rw [c.hS.deg_eq, h2]; norm_num
  exact h (le_antisymm ((c.hS.weight.le_wdeg x y).trans h0.le) (c.hS.weight.nonneg _))

lemma free_of_Z {x y : V n} (h : Z s(x, y) ≠ 0) : s(x, y) ∈ freeE M := c.hS.weight.mem_of_ne h

lemma block_of_Z {x y : V n} (h : Z s(x, y) ≠ 0) : ¬ Reach (M ∪ F) x y := fun hr =>
  h (c.hS.between _ _ hr)

lemma notReach_of_Z {x y : V n} (h : Z s(x, y) ≠ 0) : ¬ Reach P x y := fun hr =>
  c.block_of_Z h (c.hS.block _ _ hr)

lemma ne_of_Z {x y : V n} (h : Z s(x, y) ≠ 0) : x ≠ y := fun e => by
  subst e; exact c.block_of_Z h (Reachable.refl _)

/-- A vertex of degree at most one has at most one other end in its component. -/
lemma ends_unique {H : Finset (Sym2 (V n))} (hH : IsLinearForest H) {x y z : V n} (hx : deg H x ≤ 1)
    (hy : deg H y ≤ 1) (hz' : deg H z ≤ 1) (hxy : Reach H x y) (hxz : Reach H x z) (h1 : y ≠ x)
    (h2 : z ≠ x) : y = z := by
  classical
  by_contra h3
  have h4 := comp_rr_le hH.1 hH.2.1 x
  have hsub : ({x, y, z} : Finset (V n)) ⊆ univ.filter (fun w => Reach H x w) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_filter.2 ⟨mem_univ _, Reachable.refl _⟩
    · exact mem_filter.2 ⟨mem_univ _, hxy⟩
    · exact mem_filter.2 ⟨mem_univ _, hxz⟩
  have h5 := (sum_le_sum_of_subset (f := fun w => ForestPieces.rr H w) hsub).trans h4
  rw [sum_insert (by simp [h1.symm, h2.symm]), sum_pair h3] at h5
  unfold ForestPieces.rr at h5
  omega

lemma M_reach {u v : V n} (h : s(u, v) ∈ M) : Reach P u v := Components.reach_of_pair_mem (c.hS.sub h)

omit c in
/-- Admissible sets of verticals. -/
structure Adm (P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ) (s : Fin n) (S : Finset (V n)) : Prop where
  sym : ∀ x, fl s x ∈ S ↔ x ∈ S
  cand : ∀ x ∈ S, vp Z s x ≠ 0
  free : ∀ x ∈ S, ∀ y ∈ S, ∀ a, Att P s a x → Att P s a y → base s x = base s y

omit c

/-- The verticals of `S`. -/
def DS (s : Fin n) (S : Finset (V n)) : Finset (Sym2 (V n)) := S.image fun x => s(x, fl s x)

/-- `P` with the verticals of `S`. -/
def QS (s : Fin n) (P : Finset (Sym2 (V n))) (S : Finset (V n)) : Finset (Sym2 (V n)) := P ∪ DS s S

lemma mem_DS {s : Fin n} {S : Finset (V n)} {e : Sym2 (V n)} : e ∈ DS s S ↔ ∃ x ∈ S, s(x, fl s x) = e :=
  mem_image

include c

lemma reachQ {S : Finset (V n)} (h : Adm P Z s S) {x y : V n} (hr : Reach (QS s P S) x y) :
    Reach P x y ∨ ∃ u ∈ S, Att P s x u ∧ Att P s y u := by
  refine Components.reach_closed (fun w => Reach P x w ∨ ∃ u ∈ S, Att P s x u ∧ Att P s w u) ?_ hr
    (Or.inl (Reachable.refl _))
  intro p q hp hpq
  rcases mem_union.1 hpq with hpq | hpq
  · have h1 : Reach P p q := Components.reach_of_pair_mem hpq
    rcases hp with hp | ⟨u, hu, hx, hp⟩
    · exact Or.inl (hp.trans' h1)
    · refine Or.inr ⟨u, hu, hx, ?_⟩
      rcases hp with hp | hp
      · exact Or.inl (h1.symm'.trans' hp)
      · exact Or.inr (h1.symm'.trans' hp)
  · obtain ⟨v, hv, he⟩ := mem_DS.1 hpq
    have hpv : Att P s p v ∧ Att P s q v := by
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl (Reachable.refl _), Or.inr (Reachable.refl _)⟩
      · exact ⟨Or.inr (Reachable.refl _), Or.inl (Reachable.refl _)⟩
    rcases hp with hp | ⟨u, hu, hx, hp⟩
    · refine Or.inr ⟨v, hv, ?_, hpv.2⟩
      rcases hpv.1 with h1 | h1
      · exact Or.inl (hp.trans' h1)
      · exact Or.inr (hp.trans' h1)
    · have hb := h.free u hu v hv p hp hpv.1
      refine Or.inr ⟨u, hu, hx, ?_⟩
      rcases base_eq hb with rfl | rfl
      · exact hpv.2
      · exact (att_fl _ _ _ _).1 hpv.2

lemma DS_not_P {S : Finset (V n)} (h : Adm P Z s S) {e : Sym2 (V n)} (he : e ∈ DS s S) : e ∉ P := by
  obtain ⟨x, hx, rfl⟩ := mem_DS.1 he
  exact fun hP => c.notReach_of_Z (h.cand x hx) (Components.reach_of_pair_mem hP)

omit c in
lemma deg_DS (s : Fin n) {S : Finset (V n)} (h : ∀ x, fl s x ∈ S ↔ x ∈ S) (v : V n) :
    deg (DS s S) v = if v ∈ S then 1 else 0 := by
  classical
  have key : (DS s S).filter (fun e => v ∈ e) = if v ∈ S then {s(v, fl s v)} else ∅ := by
    ext e
    constructor
    · intro he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      obtain ⟨x, hx, rfl⟩ := mem_DS.1 h1
      rcases Sym2.mem_iff.1 h2 with rfl | rfl
      · rw [if_pos hx]; exact mem_singleton_self _
      · rw [if_pos ((h x).2 hx), fl_fl', Sym2.eq_swap]; exact mem_singleton_self _
    · intro he
      split_ifs at he with hv
      · rw [mem_singleton.1 he]
        exact mem_filter.2 ⟨mem_DS.2 ⟨v, hv, rfl⟩, Sym2.mem_mk_left _ _⟩
      · exact absurd he (notMem_empty _)
  unfold deg
  rw [key]
  split_ifs <;> simp

lemma deg_QS {S : Finset (V n)} (h : Adm P Z s S) (v : V n) :
    deg (QS s P S) v = deg P v + if v ∈ S then 1 else 0 := by
  have hd : Disjoint P (DS s S) := Finset.disjoint_right.2 fun e he => c.DS_not_P h he
  rw [← deg_DS s h.sym v]
  unfold deg QS
  rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

lemma QS_le {S : Finset (V n)} (h : Adm P Z s S) : QS s P S ⊆ M ∪ freeE M := fun e he => by
  rcases mem_union.1 he with he | he
  · exact c.hS.le he
  · obtain ⟨x, hx, rfl⟩ := mem_DS.1 he
    exact mem_union_right _ (c.free_of_Z (h.cand x hx))

omit c in
lemma Adm.mono {S T : Finset (V n)} (h : Adm P Z s S) (hT : T ⊆ S) (hsym : ∀ x, fl s x ∈ T ↔ x ∈ T) :
    Adm P Z s T :=
  ⟨hsym, fun x hx => h.cand x (hT hx), fun x hx y hy => h.free x (hT hx) y (hT hy)⟩

/-- `P` with the verticals of an admissible set is a linear forest. -/
theorem QS_forest {S : Finset (V n)} (h : Adm P Z s S) : IsLinearForest (QS s P S) := by
  classical
  have hloop : IsLoopless (QS s P S) := fun e he => by
    rcases mem_union.1 he with he | he
    · exact c.hS.forest.1 e he
    · obtain ⟨x, hx, rfl⟩ := mem_DS.1 he
      rw [Sym2.mk_isDiag_iff]; exact c.ne_of_Z (h.cand x hx)
  refine ⟨hloop, fun v => ?_, ?_⟩
  · rw [c.deg_QS h]
    split_ifs with hv
    · have := c.deg_of_Z (h.cand v hv); omega
    · have := c.hS.forest.2.1 v; omega
  · -- add the verticals one index at a time
    have key : ∀ R : Finset (V n), (∀ x ∈ R, x ∈ S ∧ x s = false) →
        IsAcyc (P ∪ R.image fun x => s(x, fl s x)) := by
      intro R
      induction R using Finset.induction_on with
      | empty => intro _; simpa using c.hS.forest.2.2
      | @insert x R hx ih =>
        intro hR
        obtain ⟨hxS, hx0⟩ := hR x (mem_insert_self _ _)
        have hR' : ∀ y ∈ R, y ∈ S ∧ y s = false := fun y hy => hR y (mem_insert_of_mem hy)
        rw [image_insert, union_insert]
        have hsub : P ∪ R.image (fun x => s(x, fl s x)) ⊆ QS s P S :=
          union_subset_union subset_rfl (image_subset_image fun y hy => (hR' y hy).1)
        refine acyc_insert (hloop.mono hsub) (ih hR') (c.ne_of_Z (h.cand x hxS)) fun hr => ?_
        set T := R ∪ R.image (fl s) with hT
        have hTS : T ⊆ S := by
          intro y hy
          rcases mem_union.1 hy with hy | hy
          · exact (hR' y hy).1
          · obtain ⟨z, hz', rfl⟩ := mem_image.1 hy
            exact (h.sym z).2 (hR' z hz').1
        have hTsym : ∀ y, fl s y ∈ T ↔ y ∈ T := by
          have key : ∀ y ∈ T, fl s y ∈ T := by
            intro y hy
            rcases mem_union.1 hy with hy | hy
            · exact mem_union_right _ (mem_image_of_mem _ hy)
            · obtain ⟨z, hz', rfl⟩ := mem_image.1 hy
              rw [fl_fl']; exact mem_union_left _ hz'
          exact fun y => ⟨fun hy => by have := key _ hy; rwa [fl_fl'] at this, key y⟩
        have hr' : Reach (QS s P T) x (fl s x) := by
          refine reach_mono (union_subset_union subset_rfl ?_) hr
          exact image_subset_image subset_union_left
        rcases c.reachQ (h.mono hTS hTsym) hr' with h1 | ⟨u, hu, h1, -⟩
        · exact c.notReach_of_Z (h.cand x hxS) h1
        · have hb := h.free x hxS u (hTS hu) x (Or.inl (Reachable.refl _)) h1
          have hu' : base s u ∈ R := by
            rcases mem_union.1 hu with hu | hu
            · rw [base_self (hR' u hu).2]; exact hu
            · obtain ⟨z, hz', rfl⟩ := mem_image.1 hu
              rw [base_fl, base_self (hR' z hz').2]; exact hz'
          rw [← hb, base_self hx0] at hu'
          exact hx hu'
    have e : DS s S = (S.filter fun x => x s = false).image fun x => s(x, fl s x) := by
      ext e
      rw [mem_DS, mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        cases hxs : x s
        · exact ⟨x, mem_filter.2 ⟨hx, hxs⟩, rfl⟩
        · refine ⟨fl s x, mem_filter.2 ⟨(h.sym x).2 hx, by rw [fl_at, hxs]; rfl⟩, ?_⟩
          rw [fl_fl', Sym2.eq_swap]
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, (mem_filter.1 hx).1, rfl⟩
    rw [QS, e]
    exact key _ fun x hx => mem_filter.1 hx

end Ctx

end Combined.Proofs.Cr
