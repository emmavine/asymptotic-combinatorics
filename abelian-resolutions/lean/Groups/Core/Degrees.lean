module

public import Groups.Core.Complete
public import Groups.Install.Main

/-!
# The degrees of the remaining hypergraph, and the greedy family
-/

@[expose] public section

namespace Groups.Cor

open Finset Inst
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {d : Draw M ι} {P : ι → Finset M.Cell} {K : ℕ}

theorem card_not {β : Type} [Fintype β] (p : β → Prop) [DecidablePred p] [DecidablePred fun x => ¬p x] :
    (univ.filter p).card + (univ.filter fun x => ¬p x).card = Fintype.card β := by
  rw [← card_univ, card_filter_add_card_filter_not]

theorem exists_through (x : M.Nam) (V : Finset M.Nam) :
    ∃ T : Finset M.Cell, T.card ≤ V.card ∧ ∀ e, e ∈ T ↔ Con M e x ∧ ∃ v ∈ V, v.1 ≠ x.1 ∧ Con M e v :=
  ⟨_, card_through x V, fun e => by simp⟩

/-- The assignments whose resources all remain. -/
def Full (E : Finset M.Cell) (U : ι → Finset M.Nam) (d : Draw M ι) (P : ι → Finset M.Cell) (f : ι × M.Cell) : Prop :=
  ∀ k, res M f k ∈ RS E U d P

theorem full_iff {f : ι × M.Cell} : Full E U d P f ↔ COk E d P f.2 ∧ ∀ k : Fin 3, POk U d P f.1 (k, M.na f.2 k) := by
  unfold Full
  rw [res_all, mem_inl]
  exact and_congr Iff.rfl (forall_congr' fun k => mem_inr)

/-- Bounds for what is missing: `b₁` indices for a name, `b₂` cells for a name, `b₃` names for an index. -/
structure Miss (E : Finset M.Cell) (U : ι → Finset M.Nam) (d : Draw M ι) (P : ι → Finset M.Cell) (b₁ b₂ b₃ : ℕ) : Prop where
  ind : ∀ v, (univ.filter fun i => ¬POk U d P i v).card ≤ b₁
  cel : ∀ v, (univ.filter fun e => Con M e v ∧ ¬COk E d P e).card ≤ b₂
  nam : ∀ i, (univ.filter fun v => ¬POk U d P i v).card ≤ b₃

variable {b₁ b₂ b₃ : ℕ}

theorem deg_cell (B : Base K E U d P) (X : Miss E U d P b₁ b₂ b₃) {e : M.Cell} (he : COk E d P e) :
    M.n ≤ (univ.filter fun f : ι × M.Cell => (∃ k, res M f k = .inl e) ∧ Full E U d P f).card + 3 * b₁ := by
  have h1 : (univ.filter fun i : ι => ¬∀ k : Fin 3, POk U d P i (k, M.na e k)).card ≤ 3 * b₁ := by
    have sub : (univ.filter fun i : ι => ¬∀ k : Fin 3, POk U d P i (k, M.na e k)) ⊆
        (univ : Finset (Fin 3)).biUnion fun k => univ.filter fun i => ¬POk U d P i (k, M.na e k) := by
      intro i hi
      obtain ⟨k, hk⟩ := not_forall.1 (mem_filter.1 hi).2
      exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨mem_univ _, hk⟩⟩
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ b₁ fun k _ => X.ind _).trans ?_)
    rw [card_univ, Fintype.card_fin]
  have h2 := card_not fun i : ι => ∀ k : Fin 3, POk U d P i (k, M.na e k)
  have h3 : (univ.filter fun i : ι => ∀ k : Fin 3, POk U d P i (k, M.na e k)).card ≤
      (univ.filter fun f : ι × M.Cell => (∃ k, res M f k = .inl e) ∧ Full E U d P f).card := by
    refine card_le_card_of_injOn (fun i => (i, e)) (fun i hi => ?_) fun i _ j _ h => congrArg Prod.fst h
    exact mem_filter.2 ⟨mem_univ _, res_inl.2 rfl, full_iff.2 ⟨he, (mem_filter.1 hi).2⟩⟩
  rw [B.set.card] at h2
  omega

theorem deg_pair (X : Miss E U d P b₁ b₂ b₃) {i : ι} {v : M.Nam} (h : POk U d P i v) :
    M.n ≤ (univ.filter fun f : ι × M.Cell => (∃ k, res M f k = .inr (i, v)) ∧ Full E U d P f).card + (b₂ + b₃) := by
  have h1 : (univ.filter fun e : M.Cell => Con M e v ∧ Full E U d P (i, e)).card ≤
      (univ.filter fun f : ι × M.Cell => (∃ k, res M f k = .inr (i, v)) ∧ Full E U d P f).card := by
    refine card_le_card_of_injOn (fun e => (i, e)) (fun e he => ?_) fun e _ e' _ h => congrArg Prod.snd h
    obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
    exact mem_filter.2 ⟨mem_univ _, res_inr.2 ⟨rfl, h1⟩, h2⟩
  obtain ⟨T, T1, T2⟩ := exists_through (M := M) v (univ.filter fun v => ¬POk U d P i v)
  have sub : (univ.filter fun e : M.Cell => Con M e v) ⊆ (univ.filter fun e : M.Cell => Con M e v ∧ Full E U d P (i, e)) ∪
      ((univ.filter fun e => Con M e v ∧ ¬COk E d P e) ∪ T) := by
    intro e he
    have hc := (mem_filter.1 he).2
    by_cases f : Full E U d P (i, e)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hc, f⟩)
    · refine mem_union_right _ ?_
      by_cases c : COk E d P e
      · refine mem_union_right _ ((T2 e).2 ⟨hc, ?_⟩)
        have : ¬∀ k : Fin 3, POk U d P i (k, M.na e k) := fun q => f (full_iff.2 ⟨c, q⟩)
        obtain ⟨k, hk⟩ := not_forall.1 this
        refine ⟨(k, M.na e k), mem_filter.2 ⟨mem_univ _, hk⟩, fun q => hk ?_, rfl⟩
        have : (k, M.na e k) = v := con_inj (M := M) (e := e) rfl hc q
        rw [this]; exact h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hc, c⟩)
  have h2 := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add (X.cel v) (T1.trans (X.nam i)))) _))
  rw [card_con] at h2
  omega

/-- The number of the remaining resources. -/
theorem card_RS (B : Base K E U d P) (X : Miss E U d P b₁ b₂ b₃) : 4 * M.n ^ 2 ≤ (RS E U d P).card + M.n * (b₂ + b₃) := by
  have cR : Fintype.card (Res M ι) = 4 * M.n ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, B.set.card]; ring
  have h1 := card_not fun u : Res M ι => u ∈ RS E U d P
  rw [show (univ.filter fun u : Res M ι => u ∈ RS E U d P).card = (RS E U d P).card from congrArg card (by ext u; simp), cR] at h1
  have sub : (univ.filter fun u : Res M ι => u ∉ RS E U d P) ⊆
      (univ.filter fun e => ¬COk E d P e).image Sum.inl ∪
        (univ : Finset ι).biUnion fun i => (univ.filter fun v => ¬POk U d P i v).image fun v => .inr (i, v) := by
    intro u hu
    have hu := (mem_filter.1 hu).2
    rcases u with e | ⟨i, v⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, fun h => hu (mem_inl.2 h)⟩))
    · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, fun h => hu (mem_inr.2 h)⟩, rfl⟩⟩)
  have h2 := (card_le_card sub).trans (card_union_le _ _)
  have h3 : ((univ.filter fun e => ¬COk E d P e).image (Sum.inl : M.Cell → Res M ι)).card ≤ M.n * b₂ := by
    refine card_image_le.trans (cells_card _ fun v => le_trans (card_le_card fun e he => ?_) (X.cel v))
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_univ _, h2, (mem_filter.1 h1).2⟩
  have h4 : ((univ : Finset ι).biUnion fun i => (univ.filter fun v => ¬POk U d P i v).image fun v => (.inr (i, v) : Res M ι)).card ≤
      M.n * b₃ := by
    refine (card_biUnion_le_card_mul _ _ b₃ fun i _ => card_image_le.trans (X.nam i)).trans ?_
    rw [card_univ, B.set.card]
  rw [Nat.mul_add]
  omega

/-- What is missing. -/
theorem miss (B : Base K E U d P) {e₀ r pc pn : ℕ} (h₀ : ∀ v, M.deg d.E₀ v ≤ e₀) (r₁ : ∀ v, (univ.filter fun i => v ∈ d.R i).card ≤ r)
    (r₂ : ∀ i, (d.R i).card ≤ r) (p₁ : ∀ i, (P i).card ≤ pc) (p₂ : ∀ v, ∑ i, M.deg (P i) v ≤ pn) :
    Miss E U d P (K + r + pn) (K + e₀ + pn) (3 * K + r + 3 * pc) := by
  refine ⟨fun v => ?_, fun v => ?_, fun i => ?_⟩
  · have h1 := count_indices B v
    have h2 := card_not fun i : ι => POk U d P i v
    simp only [mem_inr] at h1
    rw [B.set.card] at h2
    have h3 := (B.set.name v).symm.le.trans (B.set.name_le v)
    have h4 := r₁ v
    have h5 := p₂ v
    omega
  · have h1 := count_cells B v
    have h2 : (univ.filter fun e => Con M e v ∧ ¬COk E d P e).card +
        (univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ (.inl e : Res M ι) ∈ RS E U d P).card = M.n := by
      rw [← card_con v, ← card_filter_add_card_filter_not (s := univ.filter fun e : M.Cell => Con M e v) (fun e => ¬COk E d P e),
        filter_filter, filter_filter]
      congr 2
      ext e
      rw [mem_filter, mem_filter, mem_inl, not_not]; rfl
    have h3 := B.set.name_le v
    have h4 := h₀ v
    have h5 := p₂ v
    omega
  · have sub : (univ.filter fun v => ¬POk U d P i v) ⊆ U i ∪ d.R i ∪ univ.filter fun v => M.deg (P i) v ≠ 0 := by
      intro v hv
      by_contra q
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at q
      exact (mem_filter.1 hv).2 ⟨q.1.1, q.1.2, q.2⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (card_U B.set i) (r₂ i))) ((names_card _).trans (Nat.mul_le_mul_left _ (p₁ i)))))

/-! ## The hypergraph -/

/-- The hypergraph of the remaining assignments. -/
noncomputable def HH (E : Finset M.Cell) (U : ι → Finset M.Nam) (d : Draw M ι) (P : ι → Finset M.Cell) :
    Hyp {u // u ∈ RS E U d P} {f : ι × M.Cell // Full E U d P f} where
  inc f k := ⟨res M f.1 k, f.2 k⟩
  inj f := by
    intro k k' h
    have h : res M f.1 k = res M f.1 k' := congrArg Subtype.val h
    induction k using Fin.cases with
    | zero =>
      induction k' using Fin.cases with
      | zero => rfl
      | succ k' => rw [res_zero, res_succ] at h; exact absurd h (by simp)
    | succ k =>
      induction k' using Fin.cases with
      | zero => rw [res_zero, res_succ] at h; exact absurd h (by simp)
      | succ k' =>
        rw [res_succ, res_succ] at h
        have := congrArg (fun p : ι × M.Nam => p.2.1) (Sum.inr.inj h)
        exact congrArg Fin.succ this
  lin f f' ne i i' j j' h1 h2 := by
    have h1 : res M f.1 i = res M f'.1 i' := congrArg Subtype.val h1
    have h2 : res M f.1 j = res M f'.1 j' := congrArg Subtype.val h2
    by_contra q
    apply ne
    -- the common resources determine the assignment
    have succ : ∀ {k : Fin 3} {k' : Fin 4}, res M f.1 k.succ = res M f'.1 k' →
        f'.1.1 = f.1.1 ∧ Con M f'.1.2 (k, M.na f.1.2 k) := fun {k k'} h => res_inr.1 ⟨k', by rw [← h, res_succ]⟩
    have zero : ∀ {k' : Fin 4}, res M f.1 0 = res M f'.1 k' → f'.1.2 = f.1.2 := fun {k'} h => res_inl.1 ⟨k', by rw [← h, res_zero]⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl q
        | succ j => exact (succ h2).1.symm
      | succ i => exact (succ h1).1.symm
    · induction i using Fin.cases with
      | zero => exact (zero h1).symm
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (zero h2).symm
        | succ j =>
          have a := (succ h1).2
          have b := (succ h2).2
          have ij : i ≠ j := fun e => q (by rw [e])
          exact cell_ext (v := (i, M.na f.1.2 i)) (v' := (j, M.na f.1.2 j)) ij rfl rfl a b

theorem HH_mat {Q : Finset {f : ι × M.Cell // Full E U d P f}} (h : (HH E U d P).Matching Q) : Mat E U d P (Q.image Subtype.val) := by
  refine ⟨fun f hf => ?_, fun f hf f' hf' ne k k' e => ?_⟩
  · obtain ⟨q, _, rfl⟩ := mem_image.1 hf
    exact q.2
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hf
    obtain ⟨q', hq', rfl⟩ := mem_image.1 hf'
    exact h q hq q' hq' (fun z => ne (by rw [z])) k k' (Subtype.ext e)

theorem HH_cov {Q : Finset {f : ι × M.Cell // Full E U d P f}} {u : {u // u ∈ RS E U d P}} :
    (HH E U d P).Covers Q u ↔ ∃ f ∈ Q.image Subtype.val, ∃ k, res M f k = u.1 := by
  constructor
  · rintro ⟨f, hf, k, h⟩
    exact ⟨f.1, mem_image_of_mem _ hf, k, congrArg Subtype.val h⟩
  · rintro ⟨f, hf, k, h⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hf
    exact ⟨q, hq, k, Subtype.ext h⟩

end Groups.Cor
