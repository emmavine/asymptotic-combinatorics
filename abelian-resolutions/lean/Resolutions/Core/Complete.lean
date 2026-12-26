module

public import Resolutions.Core.Resources

/-!
# Completing an outcome of the greedy procedure

`A`: a matching of remaining assignments which leaves few resources uncovered. The closing property assigns the last blocks; the
defects are repaired by the installed sets. The result is a family which contains `A`.
-/

@[expose] public section

namespace Resolutions.Cor

open Finset Inst
open scoped Classical

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {V : Finset W} {E : Finset (Finset W)} {U : ι → Finset W} {d : Draw W ι} {P : ι → Finset (Finset W)} {K : ℕ}

/-- The blocks assigned to `i` by `A`. -/
noncomputable def AA (A : Finset (ι × {e // e ∈ E})) (i : ι) : Finset (Finset W) := E.filter fun e => ∃ h : e ∈ E, (i, ⟨e, h⟩) ∈ A

theorem mem_AA {A : Finset (ι × {e // e ∈ E})} {i : ι} {e : Finset W} : e ∈ AA A i ↔ ∃ h : e ∈ E, (i, ⟨e, h⟩) ∈ A :=
  ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨h.1, h⟩⟩

/-- A matching of remaining assignments. -/
structure Mat (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) (d : Draw W ι) (P : ι → Finset (Finset W))
    (A : Finset (ι × {e // e ∈ E})) : Prop where
  mem : ∀ f ∈ A, ∀ u, Inc f u → u ∈ RS V E U d P
  mat : ∀ f ∈ A, ∀ f' ∈ A, f ≠ f' → ∀ u, Inc f u → ¬Inc f' u

section

variable {A : Finset (ι × {e // e ∈ E})} (H : Mat V E U d P A)

include H

theorem AA_cok {i : ι} {e : Finset W} (h : e ∈ AA A i) : COk d P e := by
  obtain ⟨he, hA⟩ := mem_AA.1 h
  exact mem_inl.1 (H.mem _ hA (.inl ⟨e, he⟩) rfl)

theorem AA_pok {i : ι} {e : Finset W} (h : e ∈ AA A i) {v : W} (hv : v ∈ e) : POk V U d P i v := by
  obtain ⟨he, hA⟩ := mem_AA.1 h
  exact mem_inr.1 (H.mem _ hA (.inr (i, v)) ⟨rfl, hv⟩)

theorem AA_disj {i j : ι} (ne : i ≠ j) : Disjoint (AA A i) (AA A j) := by
  refine disjoint_left.2 fun e h h' => ?_
  obtain ⟨he, hA⟩ := mem_AA.1 h
  obtain ⟨he', hA'⟩ := mem_AA.1 h'
  exact H.mat _ hA _ hA' (fun q => ne (congrArg Prod.fst q)) (.inl ⟨e, he⟩) rfl rfl

theorem AA_le (i : ι) (v : W) : deg (AA A i) v ≤ 1 := by
  refine card_le_one.2 fun e he e' he' => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  obtain ⟨h1', h2'⟩ := mem_filter.1 he'
  obtain ⟨hE, hA⟩ := mem_AA.1 h1
  obtain ⟨hE', hA'⟩ := mem_AA.1 h1'
  by_contra ne
  exact H.mat _ hA _ hA' (fun q => ne (congrArg Subtype.val (congrArg Prod.snd q))) (.inr (i, v)) ⟨rfl, h2⟩ ⟨rfl, h2'⟩

theorem P_AA (i j : ι) : Disjoint (P i) (AA A j) := disjoint_left.2 fun _ h h' => (AA_cok H h').2 i h

end

/-- What the class `i` has before the closing. -/
noncomputable def NN (P : ι → Finset (Finset W)) (A : Finset (ι × {e // e ∈ E})) (i : ι) : Finset (Finset W) := P i ∪ AA A i

noncomputable def Vh (V : Finset W) (U : ι → Finset W) (P : ι → Finset (Finset W)) (A : Finset (ι × {e // e ∈ E})) (i : ι) : Finset W :=
  univ.filter fun v => (v ∈ V ∧ v ∉ U i) ∧ deg (NN P A i) v = 0

theorem mem_Vh {A : Finset (ι × {e // e ∈ E})} {i : ι} {v : W} : v ∈ Vh V U P A i ↔ (v ∈ V ∧ v ∉ U i) ∧ deg (NN P A i) v = 0 := by
  simp [Vh]

/-- `f` makes the blocks of `G` its classes. -/
theorem family_of {G : ι → Finset (Finset W)} {S : ι → Finset W} (Gdisj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (GE : ∀ e, e ∈ E ↔ ∃ i, e ∈ G i) (Gdeg : ∀ i v, deg (G i) v = if v ∈ S i then 1 else 0) :
    ∃ f : E → ι, IsFamily E S f ∧ ∀ (e : E) i, f e = i ↔ e.1 ∈ G i := by
  choose f hf using fun e : E => (GE e.1).1 e.2
  have fiff : ∀ (e : E) i, f e = i ↔ e.1 ∈ G i := by
    intro e i
    constructor
    · intro h; rw [← h]; exact hf e
    · intro h
      by_contra ne
      exact disjoint_left.1 (Gdisj _ _ ne) (hf e) h
  refine ⟨f, fun i v => ⟨fun u => ?_, fun u c hc hv => ?_⟩, fiff⟩
  · have h1 := Gdeg i v
    rw [if_pos u] at h1
    obtain ⟨e, he⟩ := card_eq_one.1 h1
    have h2 : e ∈ (G i).filter fun e => v ∈ e := by rw [he]; exact mem_singleton_self _
    obtain ⟨h3, h4⟩ := mem_filter.1 h2
    refine ⟨⟨e, (GE e).2 ⟨i, h3⟩⟩, ⟨(fiff _ _).2 h3, h4⟩, fun c hc => Subtype.ext ?_⟩
    have : c.1 ∈ (G i).filter fun e => v ∈ e := mem_filter.2 ⟨(fiff _ _).1 hc.1, hc.2⟩
    rw [he] at this
    exact mem_singleton.1 this
  · have h1 := Gdeg i v
    rw [if_neg u] at h1
    exact deg_ne.2 ⟨c.1, (fiff _ _).1 hc, hv⟩ h1

/-- Sums over the points of a set of blocks. -/
theorem sum_deg_smul (Q : Finset (Finset W)) : ∑ v, (deg Q v : ℤ) • v = ∑ e ∈ Q, ∑ v ∈ e, v := by
  simp only [deg_eq, Nat.cast_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ e)]
  have h1 : ∑ v ∈ univ.filter (fun v => v ∈ e), (((if v ∈ e then 1 else 0 : ℕ) : ℤ)) • v = ∑ v ∈ e, v := by
    rw [filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun v hv => by rw [if_pos hv]; simp
  have h2 : ∑ v ∈ univ.filter (fun v => v ∉ e), (((if v ∈ e then 1 else 0 : ℕ) : ℤ)) • v = 0 :=
    sum_eq_zero fun v hv => by rw [if_neg (mem_filter.1 hv).2]; simp
  rw [h1, h2, add_zero]

section

variable {A : Finset (ι × {e // e ∈ E})} (B : Base K V E U d P) (H : Mat V E U d P A)

include B H

theorem NN_disj {i j : ι} (ne : i ≠ j) : Disjoint (NN P A i) (NN P A j) := by
  unfold NN
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨B.disj i j ne, P_AA H i j⟩, disjoint_union_right.2 ⟨(P_AA H j i).symm, ?_⟩⟩
  exact AA_disj H ne

theorem NN_sub (i : ι) : NN P A i ⊆ E \ d.E₀ := by
  refine union_subset (B.blocks i) fun e he => ?_
  exact mem_sdiff.2 ⟨(mem_AA.1 he).1, (AA_cok H he).1⟩

theorem deg_NN (i : ι) (v : W) : deg (NN P A i) v = deg (P i) v + deg (AA A i) v := deg_union (P_AA H i i) v

omit B in
theorem AA_zero {i : ι} {v : W} (h : ¬POk V U d P i v) : deg (AA A i) v = 0 := by
  by_contra q
  obtain ⟨e, he, hv⟩ := deg_ne.1 q
  exact h (AA_pok H he hv)

/-- The degree of a point before the closing. -/
theorem NN_eq (i : ι) (v : W) : deg (NN P A i) v + (if v ∈ Vh V U P A i then 1 else 0) =
    (if v ∈ V \ U i then 1 else 0) + if v ∈ d.T i then 1 else 0 := by
  have h1 := deg_NN B H i v
  have h2 := AA_le H i v
  by_cases u : v ∈ V ∧ v ∉ U i
  · by_cases t : v ∈ d.T i
    · have p := B.two i v t
      rw [if_neg fun h => by have := (mem_Vh.1 h).2; omega, if_pos (mem_sdiff.2 u), if_pos t, h1, p,
        AA_zero H fun h => by have := h.2.2; omega]
    · have p := B.one i v t
      have le : deg (NN P A i) v ≤ 1 := by
        by_cases z : deg (P i) v = 0
        · omega
        · have := AA_zero (i := i) (v := v) H fun h => z h.2.2
          omega
      by_cases z : deg (NN P A i) v = 0
      · rw [if_pos (mem_Vh.2 ⟨u, z⟩), if_pos (mem_sdiff.2 u), if_neg t, z]
      · rw [if_neg fun h => z (mem_Vh.1 h).2, if_pos (mem_sdiff.2 u), if_neg t]; omega
  · have t : v ∉ d.T i := fun h => u (T_out B h)
    have p : deg (P i) v = 0 := by
      by_cases hv : v ∈ V
      · exact B.zero i v (.inl (by by_contra q; exact u ⟨hv, q⟩))
      · exact P_V B hv
    rw [if_neg fun h => u (mem_Vh.1 h).1, if_neg fun h => u (mem_sdiff.1 h), if_neg t, h1, p, AA_zero H fun h => u h.1]

theorem R_sub (i : ι) : d.R i ⊆ Vh V U P A i := by
  intro v hv
  refine mem_Vh.2 ⟨R_out B hv, ?_⟩
  rw [deg_NN B H, B.zero i v (.inr hv), AA_zero H fun h => h.2.1 hv]

/-- The points of `Vh i` outside `R i` are remaining and uncovered. -/
theorem uncovered {i : ι} {v : W} (h : v ∈ Vh V U P A i) (r : v ∉ d.R i) :
    (.inr (i, v) : Res E ι) ∈ RS V E U d P ∧ ¬∃ f ∈ A, Inc f (.inr (i, v)) := by
  obtain ⟨u, z⟩ := mem_Vh.1 h
  rw [deg_NN B H] at z
  refine ⟨mem_inr.2 ⟨u, r, by omega⟩, ?_⟩
  rintro ⟨⟨j, e⟩, hf, h1, h2⟩
  have h1 : i = j := h1
  subst h1
  have : deg (AA A i) v ≠ 0 := deg_ne.2 ⟨e.1, mem_AA.2 ⟨e.2, hf⟩, h2⟩
  omega

/-- **The completion.** -/
theorem complete {a C : ℝ} (bal : ∀ i, ∑ v ∈ V \ U i, v = 0) (cl : d.Closing a V E U) (I : Installed a C E U d P)
    (x1 : ∀ i, ((univ.filter fun v => (.inr (i, v) : Res E ι) ∈ RS V E U d P ∧ ¬∃ f ∈ A, Inc f (.inr (i, v))).card : ℝ) ≤
      Groups.bb a (Fintype.card W) * Fintype.card W)
    (x2 : ∀ v, ((univ.filter fun i => (.inr (i, v) : Res E ι) ∈ RS V E U d P ∧ ¬∃ f ∈ A, Inc f (.inr (i, v))).card : ℝ) ≤
      Groups.bb a (Fintype.card W) * Fintype.card W) :
    ∃ f : E → ι, IsFamily E (fun i => V \ U i) f ∧ ∀ p ∈ A, f p.2 = p.1 := by
  set Eh := E \ univ.biUnion (NN P A) with hEh
  have subE : univ.biUnion (NN P A) ⊆ E := biUnion_subset.2 fun i _ => (NN_sub B H i).trans sdiff_subset
  have degEh : ∀ v, deg Eh v + ∑ i, deg (NN P A i) v = deg E v := by
    intro v
    rw [← deg_biUnion (fun i j ne => NN_disj B H ne) v]
    exact deg_sdiff subE v
  -- the number of the classes which must contain `v`
  have cardU : ∀ v, deg E v = ∑ i, if v ∈ V \ U i then 1 else 0 := fun v => by
    by_cases hv : v ∈ V
    · have h1 := B.set.gaps.name v hv
      have h2 : (univ.filter fun i => v ∈ U i).card + ∑ i, (if v ∈ V \ U i then 1 else 0) = Fintype.card ι := by
        rw [card_filter, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
        refine sum_congr rfl fun i _ => ?_
        by_cases u : v ∈ U i
        · rw [if_pos u, if_neg fun h => (mem_sdiff.1 h).2 u]
        · rw [if_neg u, if_pos (mem_sdiff.2 ⟨hv, u⟩)]
      omega
    · rw [sum_eq_zero fun i _ => if_neg fun h => hv (mem_sdiff.1 h).1]
      by_contra q
      obtain ⟨e, he, h⟩ := deg_ne.1 q
      exact hv ((B.set.sys.triple e he).1 h)
  have rest : d.Rest a V E U Eh (Vh V U P A) := by
    refine ⟨⟨fun e he => mem_sdiff.2 ⟨B.val.blocks he, fun h => ?_⟩, sdiff_subset⟩, fun i => ⟨R_sub B H i, ?_⟩, fun i => ?_,
      fun v => ?_, fun v => ?_⟩
    · obtain ⟨i, _, h⟩ := mem_biUnion.1 h
      exact (mem_sdiff.1 (NN_sub B H i h)).2 he
    · exact fun v h => mem_sdiff.2 (mem_Vh.1 h).1
    · refine le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) (x1 i)
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
      exact mem_filter.2 ⟨mem_univ _, uncovered B H h1 h2⟩
    · refine le_trans (Nat.cast_le.2 (card_le_card fun i hi => ?_)) (x2 v)
      obtain ⟨h1, h2⟩ := mem_sdiff.1 (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, uncovered B H h1 h2⟩
    · have h1 := sum_congr rfl fun i (_ : i ∈ (univ : Finset ι)) => NN_eq B H i v
      rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← cardU, ← card_filter (fun i => v ∈ d.T i)] at h1
      have h2 := degEh v
      omega
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := cl Eh (Vh V U P A) rest
  have FN : ∀ i j, Disjoint (NN P A i) (F j) := fun i j => disjoint_left.2 fun e h h' =>
    (mem_sdiff.1 ((f1 e).2 ⟨j, h'⟩)).2 (mem_biUnion.2 ⟨i, mem_univ _, h⟩)
  have FE : ∀ i, F i ⊆ E := fun i e h => (mem_sdiff.1 ((f1 e).2 ⟨i, h⟩)).1
  -- the defects
  set D : ι × W → ℤ := fun p => (deg (NN P A p.1) p.2 : ℤ) + deg (F p.1) p.2 - (if p.2 ∈ V \ U p.1 then 1 else 0) with hD
  have carr : Groups.Carried d.sg D := by
    rintro ⟨i, v⟩
    have key := NN_eq B H i v
    have fz : v ∉ Vh V U P A i → deg (F i) v = 0 := f4 i v
    have f1' : deg (F i) v ≤ 1 := f3 i v
    simp only [hD, Draw.sg]
    by_cases t : v ∈ d.T i
    · have nr : v ∉ Vh V U P A i := fun h => by
        have := (mem_Vh.1 h).2
        have p := B.two i v t
        have q := deg_NN B H i v
        omega
      rw [if_pos t, if_neg nr] at key
      rw [if_pos t, fz nr]
      right; push_cast; split_ifs at key ⊢ <;> omega
    · rw [if_neg t] at key
      by_cases hv : v ∈ Vh V U P A i
      · have u := mem_sdiff.2 (mem_Vh.1 hv).1
        rw [if_pos hv, if_pos u] at key
        rw [if_neg t, if_pos u]
        by_cases r : v ∈ d.R i
        · rw [if_pos r]
          omega
        · have := f5 i v (mem_sdiff.2 ⟨hv, r⟩)
          left; omega
      · rw [if_neg hv] at key
        rw [fz hv]
        left; push_cast; split_ifs at key ⊢ <;> omega
  have degNF : ∀ i v, D (i, v) = (deg (NN P A i ∪ F i) v : ℤ) - if v ∈ V \ U i then 1 else 0 := by
    intro i v
    rw [deg_union (FN i i)]; push_cast; rfl
  have NFE : ∀ i, NN P A i ∪ F i ⊆ E := fun i => union_subset ((NN_sub B H i).trans sdiff_subset) (FE i)
  have G : Geo E := geo_of fun t ht => (B.set.sys.triple t ht).2
  have defect : Defect d.sg D := by
    refine ⟨carr, fun v => ?_, fun i => ?_, fun i => ?_⟩
    · have h2 : ∑ i, deg (F i) v = deg Eh v := by
        rw [← deg_biUnion f2]
        congr 1
        ext e; rw [f1 e]; simp
      have h3 := degEh v
      have h4 := cardU v
      have h1 : ∑ i, D (i, v) = (∑ i, deg (NN P A i) v : ℕ) + (∑ i, deg (F i) v : ℕ) - (∑ i, (if v ∈ V \ U i then 1 else 0) : ℕ) := by
        simp only [hD, sum_sub_distrib, sum_add_distrib]
        push_cast; rfl
      rw [h1, h2, ← h4]; omega
    · -- the number of the points of a class is divisible by three
      obtain ⟨q, hq⟩ := B.set.three i
      refine ⟨((NN P A i ∪ F i).card : ℤ) - q, ?_⟩
      have h1 : ∑ v, D (i, v) = (∑ v, deg (NN P A i ∪ F i) v : ℕ) - (∑ v, (if v ∈ V \ U i then 1 else 0) : ℕ) := by
        simp only [degNF, sum_sub_distrib]
        push_cast; rfl
      have h2 : ∑ v, (if v ∈ V \ U i then 1 else 0) = (V \ U i).card := by
        rw [← card_filter, filter_mem_eq_inter, univ_inter]
      rw [h1, sum_deg G (NFE i), h2, hq]; push_cast; ring
    · have h1 : ∑ v, D (i, v) • v = ∑ v, (deg (NN P A i ∪ F i) v : ℤ) • v - ∑ v, (if v ∈ V \ U i then v else 0) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun v _ => ?_
        rw [degNF, sub_smul]
        split_ifs <;> simp
      rw [h1, sum_deg_smul, sum_eq_zero fun e he => (B.set.sys.triple e (NFE i he)).2.2, ← sum_filter, filter_mem_eq_inter, univ_inter,
        bal i, sub_self]
  -- the final classes
  obtain ⟨P', q1, q2, q3⟩ := I.swap D defect
  have P'P : ∀ i e, e ∈ P' i → ∃ j, e ∈ P j := by
    intro i e he
    have : e ∈ univ.biUnion P := by rw [← q2]; exact mem_biUnion.2 ⟨i, mem_univ _, he⟩
    obtain ⟨j, _, h⟩ := mem_biUnion.1 this
    exact ⟨j, h⟩
  have dA : ∀ i j, Disjoint (P' i) (AA A j) := fun i j => disjoint_left.2 fun e h h' => by
    obtain ⟨k, h⟩ := P'P i e h
    exact disjoint_left.1 (P_AA H k j) h h'
  have dF : ∀ i j, Disjoint (P' i) (F j) := fun i j => disjoint_left.2 fun e h h' => by
    obtain ⟨k, h⟩ := P'P i e h
    exact disjoint_left.1 (FN k j) (mem_union_left _ h) h'
  have dAF : ∀ i j, Disjoint (AA A i) (F j) := fun i j => disjoint_left.2 fun e h h' =>
    disjoint_left.1 (FN i j) (mem_union_right _ h) h'
  set G : ι → Finset (Finset W) := fun i => P' i ∪ AA A i ∪ F i with hG
  have Gdeg : ∀ i v, deg (G i) v = if v ∈ V \ U i then 1 else 0 := by
    intro i v
    have h1 : deg (G i) v = deg (P' i) v + deg (AA A i) v + deg (F i) v := by
      rw [hG]; dsimp only
      rw [deg_union (disjoint_union_left.2 ⟨dF i i, dAF i i⟩), deg_union (dA i i)]
    have h2 := q3 i v
    simp only [hD] at h2
    rw [deg_NN B H] at h2
    split_ifs at h2 ⊢ <;> push_cast at h2 <;> omega
  have Gdisj : ∀ i j, i ≠ j → Disjoint (G i) (G j) := by
    intro i j ne
    simp only [hG, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨⟨⟨q1 i j ne, (dA j i).symm⟩, (dF j i).symm⟩, ⟨dA i j, AA_disj H ne⟩, (dAF j i).symm⟩, ⟨dF i j, dAF i j⟩, f2 i j ne⟩
  have GE : ∀ e, e ∈ E ↔ ∃ i, e ∈ G i := by
    intro e
    constructor
    · intro he
      by_cases h : e ∈ univ.biUnion (NN P A)
      · obtain ⟨i, _, h⟩ := mem_biUnion.1 h
        rcases mem_union.1 h with h | h
        · have : e ∈ univ.biUnion P' := by rw [q2]; exact mem_biUnion.2 ⟨i, mem_univ _, h⟩
          obtain ⟨j, _, h⟩ := mem_biUnion.1 this
          exact ⟨j, mem_union_left _ (mem_union_left _ h)⟩
        · exact ⟨i, mem_union_left _ (mem_union_right _ h)⟩
      · obtain ⟨i, h⟩ := (f1 e).1 (mem_sdiff.2 ⟨he, h⟩)
        exact ⟨i, mem_union_right _ h⟩
    · rintro ⟨i, h⟩
      rcases mem_union.1 h with h | h
      · rcases mem_union.1 h with h | h
        · obtain ⟨j, h⟩ := P'P i e h
          exact (mem_sdiff.1 (B.blocks j h)).1
        · exact (mem_AA.1 h).1
      · exact FE i h
  obtain ⟨f, hf, fiff⟩ := family_of Gdisj GE Gdeg
  refine ⟨f, hf, fun p hp => (fiff _ _).2 (mem_union_left _ (mem_union_right _ (mem_AA.2 ⟨p.2.2, hp⟩)))⟩

end

end Resolutions.Cor
