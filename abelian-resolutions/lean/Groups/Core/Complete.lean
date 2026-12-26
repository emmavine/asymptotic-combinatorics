module

public import Groups.Core.Resources

/-!
# Completing an outcome of the greedy procedure

`A`: a matching of remaining assignments which leaves few resources uncovered. The closing property assigns the last cells; the
defects are repaired by the installed sets. The result is a completion which contains `A`.
-/

@[expose] public section

namespace Groups.Cor

open Finset Inst
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {d : Draw M ι} {P : ι → Finset M.Cell} {K : ℕ}

/-- The cells assigned to `i` by `A`. -/
noncomputable def AA (A : Finset (ι × M.Cell)) (i : ι) : Finset M.Cell := univ.filter fun e => (i, e) ∈ A

theorem mem_AA {A : Finset (ι × M.Cell)} {i : ι} {e : M.Cell} : e ∈ AA A i ↔ (i, e) ∈ A := by simp [AA]

/-- A matching of remaining assignments. -/
structure Mat (E : Finset M.Cell) (U : ι → Finset M.Nam) (d : Draw M ι) (P : ι → Finset M.Cell) (A : Finset (ι × M.Cell)) :
    Prop where
  mem : ∀ f ∈ A, ∀ k, res M f k ∈ RS E U d P
  mat : ∀ f ∈ A, ∀ f' ∈ A, f ≠ f' → ∀ k k', res M f k ≠ res M f' k'

section

variable {A : Finset (ι × M.Cell)} (B : Base K E U d P) (H : Mat E U d P A)

include H

theorem AA_cok {i : ι} {e : M.Cell} (h : e ∈ AA A i) : COk E d P e := mem_inl.1 (H.mem _ (mem_AA.1 h) 0)

theorem AA_pok {i : ι} {e : M.Cell} (h : e ∈ AA A i) {v : M.Nam} (hv : Con M e v) : POk U d P i v := by
  obtain ⟨k, hk⟩ := (res_inr (f := (i, e)) (i := i) (v := v)).2 ⟨rfl, hv⟩
  exact mem_inr.1 (hk ▸ H.mem _ (mem_AA.1 h) k)

theorem AA_disj {i j : ι} (ne : i ≠ j) : Disjoint (AA A i) (AA A j) := by
  refine disjoint_left.2 fun e h h' => ?_
  exact H.mat _ (mem_AA.1 h) _ (mem_AA.1 h') (fun q => ne (congrArg Prod.fst q)) 0 0 rfl

theorem AA_le (i : ι) (v : M.Nam) : M.deg (AA A i) v ≤ 1 := by
  refine card_le_one.2 fun e he e' he' => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  obtain ⟨h1', h2'⟩ := mem_filter.1 he'
  by_contra ne
  obtain ⟨k, hk⟩ := (res_inr (f := (i, e)) (i := i) (v := v)).2 ⟨rfl, h2⟩
  obtain ⟨k', hk'⟩ := (res_inr (f := (i, e')) (i := i) (v := v)).2 ⟨rfl, h2'⟩
  exact H.mat _ (mem_AA.1 h1) _ (mem_AA.1 h1') (fun q => ne (congrArg Prod.snd q)) k k' (hk.trans hk'.symm)

theorem P_AA (i j : ι) : Disjoint (P i) (AA A j) :=
  disjoint_left.2 fun _ h h' => (AA_cok H h').2.2 i h

end

/-- What the class `i` has before the closing. -/
noncomputable def NN (P : ι → Finset M.Cell) (A : Finset (ι × M.Cell)) (i : ι) : Finset M.Cell := P i ∪ AA A i

noncomputable def Vh (U : ι → Finset M.Nam) (P : ι → Finset M.Cell) (A : Finset (ι × M.Cell)) (i : ι) : Finset M.Nam :=
  univ.filter fun v => v ∉ U i ∧ M.deg (NN P A i) v = 0

theorem mem_Vh {A : Finset (ι × M.Cell)} {i : ι} {v : M.Nam} : v ∈ Vh U P A i ↔ v ∉ U i ∧ M.deg (NN P A i) v = 0 := by simp [Vh]

section

variable {A : Finset (ι × M.Cell)} (B : Base K E U d P) (H : Mat E U d P A)

include B H

theorem NN_disj {i j : ι} (ne : i ≠ j) : Disjoint (NN P A i) (NN P A j) := by
  unfold NN
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨B.disj i j ne, P_AA H i j⟩, disjoint_union_right.2 ⟨(P_AA H j i).symm, ?_⟩⟩
  exact AA_disj H ne

theorem NN_sub (i : ι) : NN P A i ⊆ E \ d.E₀ := by
  refine union_subset (B.cells i) fun e he => ?_
  have := AA_cok H he
  exact mem_sdiff.2 ⟨this.1, this.2.1⟩

theorem deg_NN (i : ι) (v : M.Nam) : M.deg (NN P A i) v = M.deg (P i) v + M.deg (AA A i) v := deg_union (P_AA H i i) v

theorem AA_zero {i : ι} {v : M.Nam} (h : ¬POk U d P i v) : M.deg (AA A i) v = 0 := by
  by_contra q
  obtain ⟨e, he, hv⟩ := deg_ne.1 q
  exact h (AA_pok H he hv)

/-- The degree of a name before the closing. -/
theorem NN_eq (i : ι) (v : M.Nam) : M.deg (NN P A i) v + (if v ∈ Vh U P A i then 1 else 0) + (if v ∈ U i then 1 else 0) =
    1 + if v ∈ d.T i then 1 else 0 := by
  have h1 := deg_NN B H i v
  have h2 := AA_le H i v
  by_cases u : v ∈ U i
  · have t : v ∉ d.T i := fun h => disjoint_left.1 (B.val.T_out i) h u
    rw [if_neg fun h => (mem_Vh.1 h).1 u, if_pos u, if_neg t, h1, B.zero i v (.inl u), AA_zero B H fun h => h.1 u]
  · by_cases t : v ∈ d.T i
    · have p := B.two i v t
      rw [if_neg fun h => by have := (mem_Vh.1 h).2; omega, if_neg u, if_pos t, h1, p,
        AA_zero B H fun h => by have := h.2.2; omega]
    · have p := B.one i v t
      have le : M.deg (NN P A i) v ≤ 1 := by
        by_cases z : M.deg (P i) v = 0
        · omega
        · have := AA_zero (i := i) (v := v) B H fun h => z h.2.2
          omega
      by_cases z : M.deg (NN P A i) v = 0
      · rw [if_pos (mem_Vh.2 ⟨u, z⟩), if_neg u, if_neg t, z]
      · rw [if_neg fun h => z (mem_Vh.1 h).2, if_neg u, if_neg t]; omega

theorem R_sub (i : ι) : d.R i ⊆ Vh U P A i := by
  intro v hv
  refine mem_Vh.2 ⟨fun u => disjoint_left.1 (B.val.R_out i) hv u, ?_⟩
  rw [deg_NN B H, B.zero i v (.inr hv), AA_zero B H fun h => h.2.1 hv]

/-- The names of `Vh i` outside `R i` are remaining and uncovered. -/
theorem uncovered {i : ι} {v : M.Nam} (h : v ∈ Vh U P A i) (r : v ∉ d.R i) :
    (.inr (i, v) : Res M ι) ∈ RS E U d P ∧ ¬∃ f ∈ A, ∃ k, res M f k = .inr (i, v) := by
  obtain ⟨u, z⟩ := mem_Vh.1 h
  rw [deg_NN B H] at z
  refine ⟨mem_inr.2 ⟨u, r, by omega⟩, ?_⟩
  rintro ⟨⟨j, e⟩, hf, hk⟩
  obtain ⟨h1, h2⟩ := res_inr.1 hk
  have h1 : j = i := h1
  subst h1
  exact deg_ne.2 ⟨e, mem_AA.2 hf, h2⟩ (by omega)

/-- **The completion.** -/
theorem complete {a C : ℝ} (bal : Balanced M U) (cl : d.Closing a E U) (I : Installed M a C E U d P)
    (x1 : ∀ i, ((univ.filter fun v => (.inr (i, v) : Res M ι) ∈ RS E U d P ∧ ¬∃ f ∈ A, ∃ k, res M f k = .inr (i, v)).card : ℝ) ≤
      2 * (bb a M.n * M.n))
    (x2 : ∀ v, ((univ.filter fun i => (.inr (i, v) : Res M ι) ∈ RS E U d P ∧ ¬∃ f ∈ A, ∃ k, res M f k = .inr (i, v)).card : ℝ) ≤
      bb a M.n * M.n) :
    ∃ f : E → ι, IsCompletion M.L E U f ∧ ∀ p ∈ A, ∃ h : p.2 ∈ E, f ⟨p.2, h⟩ = p.1 := by
  set Eh := E \ univ.biUnion (NN P A) with hEh
  have subE : univ.biUnion (NN P A) ⊆ E := biUnion_subset.2 fun i _ => (NN_sub B H i).trans sdiff_subset
  have degEh : ∀ v, M.deg Eh v + ∑ i, M.deg (NN P A i) v = M.deg E v := by
    intro v
    rw [← deg_biUnion (fun i j ne => NN_disj B H ne) v, ← deg_union sdiff_disjoint, sdiff_union_of_subset subE]
  have cardU : ∀ v, M.deg E v + (univ.filter fun i => v ∈ U i).card = M.n := fun v => by
    rw [← B.set.name v]; exact deg_compl E v
  have rest : d.Rest a E U Eh (Vh U P A) := by
    refine ⟨⟨fun e he => mem_sdiff.2 ⟨B.val.cells he, fun h => ?_⟩, sdiff_subset⟩, fun i => ⟨R_sub B H i, ?_⟩, fun i => ?_,
      fun v => ?_, fun v => ?_⟩
    · obtain ⟨i, _, h⟩ := mem_biUnion.1 h
      exact (mem_sdiff.1 (NN_sub B H i h)).2 he
    · exact disjoint_left.2 fun v h => (mem_Vh.1 h).1
    · refine le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) (x1 i)
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
      exact mem_filter.2 ⟨mem_univ _, uncovered B H h1 h2⟩
    · refine le_trans (Nat.cast_le.2 (card_le_card fun i hi => ?_)) (x2 v)
      obtain ⟨h1, h2⟩ := mem_sdiff.1 (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, uncovered B H h1 h2⟩
    · have h1 := sum_congr rfl fun i (_ : i ∈ (univ : Finset ι)) => NN_eq B H i v
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, ← card_filter, sum_const, card_univ,
        B.set.card, smul_eq_mul, mul_one] at h1
      have h2 := degEh v
      have h3 := cardU v
      omega
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := cl Eh (Vh U P A) rest
  have FN : ∀ i j, Disjoint (NN P A i) (F j) := fun i j => disjoint_left.2 fun e h h' =>
    (mem_sdiff.1 ((f1 e).2 ⟨j, h'⟩)).2 (mem_biUnion.2 ⟨i, mem_univ _, h⟩)
  -- the defects
  set D : ι × M.Nam → ℤ := fun p => (M.deg (NN P A p.1) p.2 : ℤ) + M.deg (F p.1) p.2 + (if p.2 ∈ U p.1 then 1 else 0) - 1 with hD
  have carr : Carried d.sg D := by
    rintro ⟨i, v⟩
    have key := NN_eq B H i v
    have fz : v ∉ Vh U P A i → M.deg (F i) v = 0 := f4 i v
    have f1' : M.deg (F i) v ≤ 1 := f3 i v
    simp only [hD, Draw.sg]
    by_cases t : v ∈ d.T i
    · have nr : v ∉ Vh U P A i := fun h => by
        have := (mem_Vh.1 h).2
        have p := B.two i v t
        have q := deg_NN B H i v
        omega
      rw [if_pos t, if_neg nr] at key
      rw [if_pos t, fz nr]
      right; push_cast; split_ifs at key ⊢ <;> omega
    · rw [if_neg t] at key
      by_cases hv : v ∈ Vh U P A i
      · have u := (mem_Vh.1 hv).1
        rw [if_pos hv, if_neg u] at key
        rw [if_neg t, if_neg u]
        by_cases r : v ∈ d.R i ∧ v.1 ≠ 2
        · rw [if_pos r]
          omega
        · have := f5 i v hv (by by_contra q; push Not at q; exact r q)
          left; omega
      · rw [if_neg hv] at key
        rw [fz hv]
        left; push_cast; split_ifs at key ⊢ <;> omega
  have vert : ∀ i x, D (i, (2, x)) = 0 := by
    intro i x
    rcases carr (i, (2, x)) with h | h
    · exact h
    · rw [h]
      unfold Draw.sg
      rw [if_neg fun t => B.val.vert i _ t rfl, if_neg fun q => q.2 rfl]
  have kindsum : ∀ (w : M.α → M.H) (i : ι) (k : Fin 3), ∑ x, D (i, (k, x)) • w x =
      ∑ e ∈ NN P A i ∪ F i, w (M.na e k) + ∑ x, (if (k, x) ∈ U i then w x else 0) - ∑ x, w x := by
    intro w i k
    have h1 : ∀ Q : Finset M.Cell, ∑ x, (M.deg Q (k, x) : ℤ) • w x = ∑ e ∈ Q, w (M.na e k) := by
      intro Q
      simp only [deg_eq, Nat.cast_sum, sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_eq_single (M.na e k)]
      · rw [if_pos (show Con M e (k, M.na e k) from rfl)]; simp
      · intro x _ ne
        rw [if_neg fun h : Con M e (k, x) => ne h.symm]; simp
      · exact fun h => absurd (mem_univ _) h
    rw [← h1, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [deg_union (FN i i)]
    simp only [hD]
    split_ifs <;> push_cast <;> simp only [add_smul, sub_smul, one_smul, zero_smul]
  have defect : Defect d.sg D := by
    refine ⟨carr, vert, fun v => ?_, fun i k => ?_, fun i => ?_⟩
    · have h1 : ∑ i, D (i, v) = (∑ i, M.deg (NN P A i) v : ℕ) + (∑ i, M.deg (F i) v : ℕ) +
          ((univ.filter fun i => v ∈ U i).card : ℤ) - M.n := by
        simp only [hD, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, B.set.card, card_filter]
        push_cast; simp
      have h2 : ∑ i, M.deg (F i) v = M.deg Eh v := by
        rw [← deg_biUnion f2]
        congr 1
        ext e; rw [f1 e]; simp
      have h3 := degEh v
      have h4 := cardU v
      rw [h1, h2]; omega
    · -- all the kinds have the same sum
      have h1 : ∀ k, ∑ x, D (i, (k, x)) = ((NN P A i ∪ F i).card : ℤ) + ((U i).filter fun v => v.1 = k).card - M.n := by
        intro k
        have a1 : ∑ x, D (i, (k, x)) = (∑ x, M.deg (NN P A i ∪ F i) (k, x) : ℕ) + (∑ x, (if (k, x) ∈ U i then 1 else 0) : ℕ) - M.n := by
          simp only [hD, deg_union (FN i i), sum_sub_distrib, sum_add_distrib, sum_const, card_univ]
          push_cast; simp
        rw [a1, sum_deg_kind, ← card_kind]
      have h2 : ∑ x, D (i, (2, x)) = 0 := sum_eq_zero fun x _ => vert i x
      rw [h1, B.set.kind i 2] at h2
      rw [h1, B.set.kind i k, h2]
    · have e2 : ∑ x, D (i, (2, x)) • M.π x = 0 := sum_eq_zero fun x _ => by rw [vert, zero_smul]
      have s0 := kindsum M.π i 0
      have s1 := kindsum M.π i 1
      have s2 := kindsum M.π i 2
      rw [e2] at s2
      rw [Fintype.sum_prod_type, Fin.sum_univ_three]
      change ∑ x, D (i, (0, x)) • M.π x + ∑ x, D (i, (1, x)) • M.π x + ∑ x, D (i, (2, x)) • M.π x = 0
      have hom : ∑ e ∈ NN P A i ∪ F i, M.π (M.na e 0) + ∑ e ∈ NN P A i ∪ F i, M.π (M.na e 1) =
          ∑ e ∈ NN P A i ∪ F i, M.π (M.na e 2) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun e _ => (M.hom e.1 e.2).symm
      have b := bal i
      have b' : ∑ v ∈ U i, M.lab v = ∑ x, (if ((0 : Fin 3), x) ∈ U i then M.π x else 0) +
          ∑ x, (if ((1 : Fin 3), x) ∈ U i then M.π x else 0) - ∑ x, (if ((2 : Fin 3), x) ∈ U i then M.π x else 0) := by
        have : ∑ v ∈ U i, M.lab v = ∑ v : M.Nam, if v ∈ U i then M.lab v else 0 := by
          rw [← sum_filter]; congr 1; ext v; simp
        rw [this, Fintype.sum_prod_type, Fin.sum_univ_three, sub_eq_add_neg, ← sum_neg_distrib]
        refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine sum_congr rfl fun x _ => ?_ <;> split_ifs <;> simp [Model.lab]
      rw [b'] at b
      rw [e2, add_zero, s0, s1]
      unfold Model.sigma at b
      have : ∀ x0 x1 x2 u0 u1 u2 s : M.H, x0 + x1 = x2 → u0 + u1 - u2 = s → 0 = x2 + u2 - s → x0 + u0 - s + (x1 + u1 - s) = 0 := by
        intro x0 x1 x2 u0 u1 u2 s h1 h2 h3
        have e : x0 + u0 - s + (x1 + u1 - s) = (x0 + x1 - x2) + (u0 + u1 - u2 - s) + (x2 + u2 - s) := by abel
        rw [e, h1, h2, ← h3]; abel
      exact this _ _ _ _ _ _ _ hom b s2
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
  set G : ι → Finset M.Cell := fun i => P' i ∪ AA A i ∪ F i with hG
  have Gdeg : ∀ i v, (M.deg (G i) v : ℤ) = 1 - if v ∈ U i then 1 else 0 := by
    intro i v
    have h1 : M.deg (G i) v = M.deg (P' i) v + M.deg (AA A i) v + M.deg (F i) v := by
      rw [hG]; dsimp only
      rw [deg_union (disjoint_union_left.2 ⟨dF i i, dAF i i⟩), deg_union (dA i i)]
    rw [h1]; push_cast
    rw [q3 i v]
    simp only [hD]
    rw [deg_NN B H]; push_cast; ring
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
          exact (mem_sdiff.1 (B.cells j h)).1
        · exact (AA_cok H h).1
      · exact (mem_sdiff.1 ((f1 e).2 ⟨i, h⟩)).1
  choose f hf using fun e : E => (GE e.1).1 e.2
  have fiff : ∀ (e : E) i, f e = i ↔ e.1 ∈ G i := by
    intro e i
    constructor
    · intro h; rw [← h]; exact hf e
    · intro h
      by_contra ne
      exact disjoint_left.1 (Gdisj _ _ ne) (hf e) h
  refine ⟨f, fun i v => ⟨fun u => ?_, fun u c hc hv => ?_⟩, fun p hp => ?_⟩
  · have h1 := Gdeg i v
    rw [if_neg u] at h1
    have h1 : M.deg (G i) v = 1 := by omega
    obtain ⟨e, he⟩ := card_eq_one.1 h1
    have h2 : e ∈ (G i).filter fun e => M.na e v.1 = v.2 := by rw [he]; exact mem_singleton_self _
    obtain ⟨h3, h4⟩ := mem_filter.1 h2
    refine ⟨⟨e, (GE e).2 ⟨i, h3⟩⟩, ⟨(fiff _ _).2 h3, h4⟩, fun c hc => Subtype.ext ?_⟩
    have : c.1 ∈ (G i).filter fun e => M.na e v.1 = v.2 := mem_filter.2 ⟨(fiff _ _).1 hc.1, hc.2⟩
    rw [he] at this
    exact mem_singleton.1 this
  · have h1 := Gdeg i v
    rw [if_pos u] at h1
    have h1 : M.deg (G i) v = 0 := by omega
    have : M.deg (G i) v ≠ 0 := deg_ne.2 ⟨c.1, (fiff _ _).1 hc, hv⟩
    exact this h1
  · have h1 : p.2 ∈ AA A p.1 := mem_AA.2 hp
    have h2 : p.2 ∈ G p.1 := mem_union_left _ (mem_union_right _ h1)
    exact ⟨(GE _).2 ⟨p.1, h2⟩, (fiff _ _).2 h2⟩

end

end Groups.Cor
