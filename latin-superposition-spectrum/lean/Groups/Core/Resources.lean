module

public import Groups.Install.Tools

/-!
# The resources which remain after the random sets and the installed sets
-/

@[expose] public section

namespace Groups.Cor

open Finset Inst
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- What is used about the sets `P i`. -/
structure Base (K : ℕ) (E : Finset M.Cell) (U : ι → Finset M.Nam) (d : Draw M ι) (P : ι → Finset M.Cell) : Prop where
  set : Setting M K E U
  val : d.Valid E U
  cells : ∀ i, P i ⊆ E \ d.E₀
  disj : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  zero : ∀ i v, v ∈ U i ∨ v ∈ d.R i → M.deg (P i) v = 0
  two : ∀ i, ∀ v ∈ d.T i, M.deg (P i) v = 2
  one : ∀ i v, v ∉ d.T i → M.deg (P i) v ≤ 1

variable (E : Finset M.Cell) (U : ι → Finset M.Nam) (d : Draw M ι) (P : ι → Finset M.Cell)

def COk (e : M.Cell) : Prop := e ∈ E ∧ e ∉ d.E₀ ∧ ∀ i, e ∉ P i

def POk (i : ι) (v : M.Nam) : Prop := v ∉ U i ∧ v ∉ d.R i ∧ M.deg (P i) v = 0

/-- The remaining resources. -/
noncomputable def RS : Finset (Res M ι) := univ.filter fun u => Sum.elim (COk E d P) (fun p => POk U d P p.1 p.2) u

variable {E U d P} {K : ℕ}

theorem mem_inl {e : M.Cell} : (.inl e : Res M ι) ∈ RS E U d P ↔ COk E d P e := by simp [RS]

theorem mem_inr {i : ι} {v : M.Nam} : (.inr (i, v) : Res M ι) ∈ RS E U d P ↔ POk U d P i v := by simp [RS]

theorem res_zero (f : ι × M.Cell) : res M f 0 = .inl f.2 := rfl

theorem res_succ (f : ι × M.Cell) (k : Fin 3) : res M f k.succ = .inr (f.1, (k, M.na f.2 k)) := rfl

theorem res_all {S : Finset (Res M ι)} {f : ι × M.Cell} :
    (∀ k, res M f k ∈ S) ↔ (.inl f.2 : Res M ι) ∈ S ∧ ∀ k : Fin 3, (.inr (f.1, (k, M.na f.2 k)) : Res M ι) ∈ S :=
  ⟨fun h => ⟨h 0, fun k => h k.succ⟩, fun h k => Fin.cases h.1 h.2 k⟩

/-- `f` uses the pair `(i, v)`: it has the index `i` and its cell contains `v`. -/
theorem res_inr {f : ι × M.Cell} {i : ι} {v : M.Nam} : (∃ k, res M f k = .inr (i, v)) ↔ f.1 = i ∧ Con M f.2 v := by
  constructor
  · rintro ⟨k, h⟩
    induction k using Fin.cases with
    | zero => exact absurd h (by rw [res_zero]; simp)
    | succ k =>
      rw [res_succ] at h
      have h := Sum.inr.inj h
      have h2 : (k, M.na f.2 k) = v := congrArg Prod.snd h
      exact ⟨congrArg Prod.fst h, by rw [← h2]; rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨v.1.succ, by rw [res_succ, h1, show M.na f.2 v.1 = v.2 from h2]⟩

theorem res_inl {f : ι × M.Cell} {e : M.Cell} : (∃ k, res M f k = .inl e) ↔ f.2 = e := by
  constructor
  · rintro ⟨k, h⟩
    induction k using Fin.cases with
    | zero => exact Sum.inl.inj h
    | succ k => exact absurd h (by rw [res_succ]; simp)
  · intro h; exact ⟨0, by rw [res_zero, h]⟩

theorem sum_deg_kind (Q : Finset M.Cell) (k : Fin 3) : ∑ x, M.deg Q (k, x) = Q.card := by
  simp only [deg_eq]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_congr rfl fun e _ => ?_
  have : ∀ x, (if Con M e (k, x) then 1 else 0) = if M.na e k = x then 1 else 0 := fun x => rfl
  simp only [this, sum_ite_eq, mem_univ, if_true]

theorem deg_univ (v : M.Nam) : M.deg univ v = M.n := card_con v

theorem deg_compl (Q : Finset M.Cell) (v : M.Nam) : M.deg Q v + M.deg Qᶜ v = M.n := by
  rw [← deg_union disjoint_compl_right, union_compl, deg_univ]

theorem deg_biUnion {Q : ι → Finset M.Cell} (h : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (v : M.Nam) :
    M.deg (univ.biUnion Q) v = ∑ i, M.deg (Q i) v := by
  simp only [deg_eq]
  exact sum_biUnion fun i _ j _ ne => h i j ne

theorem card_ite {β : Type} [Fintype β] (p : β → Prop) [DecidablePred p] : (univ.filter p).card = ∑ i, if p i then 1 else 0 :=
  card_filter _ _

theorem card_kind (Q : Finset M.Nam) (k : Fin 3) : (Q.filter fun v => v.1 = k).card = ∑ x, if (k, x) ∈ Q then 1 else 0 := by
  rw [← card_filter]
  refine (card_bij (fun x _ => (k, x)) (fun x hx => ?_) (fun a _ b _ h => congrArg Prod.snd h) fun v hv => ?_).symm
  · exact mem_filter.2 ⟨(mem_filter.1 hx).2, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hv
    exact ⟨v.2, mem_filter.2 ⟨mem_univ _, by rw [← h2]; exact h1⟩, Prod.ext h2.symm rfl⟩

variable (B : Base K E U d P)
include B

/-- The remaining cells which contain a name. -/
theorem count_cells (v : M.Nam) :
    (univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ (.inl e : Res M ι) ∈ RS E U d P).card +
      M.deg Eᶜ v + M.deg d.E₀ v + ∑ i, M.deg (P i) v = M.n := by
  have h1 : Disjoint d.E₀ (univ.biUnion P) := by
    refine disjoint_left.2 fun e h h' => ?_
    obtain ⟨i, _, h'⟩ := mem_biUnion.1 h'
    exact (mem_sdiff.1 (B.cells i h')).2 h
  have h2 : Disjoint Eᶜ (d.E₀ ∪ univ.biUnion P) := by
    refine disjoint_left.2 fun e h h' => mem_compl.1 h ?_
    rcases mem_union.1 h' with h' | h'
    · exact B.val.cells h'
    · obtain ⟨i, _, h'⟩ := mem_biUnion.1 h'
      exact (mem_sdiff.1 (B.cells i h')).1
  have h3 : (univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ (.inl e : Res M ι) ∈ RS E U d P).card =
      M.deg (Eᶜ ∪ (d.E₀ ∪ univ.biUnion P))ᶜ v := by
    unfold Model.deg
    congr 1
    ext e
    rw [mem_filter, mem_filter, mem_inl]
    simp only [mem_univ, true_and, mem_compl, mem_union, mem_biUnion, not_or, not_not, not_exists]
    exact ⟨fun h => ⟨⟨h.2.1, h.2.2.1, h.2.2.2⟩, h.1⟩, fun h => ⟨h.2, h.1.1, h.1.2.1, h.1.2.2⟩⟩
  have h4 := deg_compl (Eᶜ ∪ (d.E₀ ∪ univ.biUnion P)) v
  rw [deg_union h2, deg_union h1, deg_biUnion B.disj] at h4
  rw [h3]; omega

theorem pair_eq (i : ι) (v : M.Nam) : (if POk U d P i v then 1 else 0) + (if v ∈ U i then 1 else 0) +
    (if v ∈ d.R i then 1 else 0) + M.deg (P i) v = 1 + if v ∈ d.T i then 1 else 0 := by
  by_cases u : v ∈ U i
  · have r : v ∉ d.R i := fun h => disjoint_left.1 (B.val.R_out i) h u
    have t : v ∉ d.T i := fun h => disjoint_left.1 (B.val.T_out i) h u
    rw [if_neg fun h => h.1 u, if_pos u, if_neg r, if_neg t, B.zero i v (.inl u)]
  · by_cases r : v ∈ d.R i
    · have t : v ∉ d.T i := fun h => disjoint_left.1 (B.val.disj i) r h
      rw [if_neg fun h => h.2.1 r, if_neg u, if_pos r, if_neg t, B.zero i v (.inr r)]
    · by_cases t : v ∈ d.T i
      · have h2 := B.two i v t
        rw [if_neg fun h => by have := h.2.2; omega, if_neg u, if_neg r, if_pos t, h2]
      · have h1 := B.one i v t
        by_cases z : M.deg (P i) v = 0
        · rw [if_pos ⟨u, r, z⟩, if_neg u, if_neg r, if_neg t, z]
        · rw [if_neg fun h => z h.2.2, if_neg u, if_neg r, if_neg t]; omega

/-- The remaining indices for a name. -/
theorem count_indices (v : M.Nam) :
    (univ.filter fun i : ι => (.inr (i, v) : Res M ι) ∈ RS E U d P).card + (univ.filter fun i => v ∈ U i).card +
      (univ.filter fun i => v ∈ d.R i).card + ∑ i, M.deg (P i) v = M.n + (univ.filter fun i => v ∈ d.T i).card := by
  simp only [mem_inr, card_ite]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl fun i _ => pair_eq B i v, sum_add_distrib, sum_const,
    card_univ, B.set.card]
  simp

/-- The remaining names of one kind for an index. -/
theorem count_names (i : ι) (k : Fin 3) :
    (univ.filter fun x : M.α => (.inr (i, (k, x)) : Res M ι) ∈ RS E U d P).card + ((U i).filter fun v => v.1 = k).card +
      ((d.R i).filter fun v => v.1 = k).card + (P i).card = M.n + ((d.T i).filter fun v => v.1 = k).card := by
  rw [card_kind, card_kind, card_kind, ← sum_deg_kind (P i) k]
  simp only [mem_inr, card_ite]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl fun x _ => pair_eq B i (k, x), sum_add_distrib,
    sum_const, card_univ]
  simp

end Groups.Cor
