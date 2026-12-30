module

public import Decomp.Reserve.Statement
public import Decomp.Round.Integral

@[expose] public section

/-!
# Balanced orientations

A `2 q`-regular graph has an orientation with all in- and out-degrees equal to `q`: every edge chooses its tail, with the weights `1 / 2`, and the
integrality of bipartite matrices gives an exact choice.
-/

namespace Decomp.Reserve

open Finset Realization Decomp.Sector Decomp.Extract Decomp.Thin

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
lemma sum_ones_ncard {α : Type} [Fintype α] (P : α → Prop) : ∑ x, (if P x then (1 : ℝ) else 0) = ({x | P x}.ncard : ℝ) := by
  rw [sum_boole, Set.ncard_eq_toFinset_card']; congr 2; ext; simp

/-- The rows of a `0-1` matrix. -/
lemma sum_ones_row {α β : Type} [Fintype β] (A : α → β → Prop) (x : α) : ∑ y, ones A x y = ({y | A x y}.ncard : ℝ) := by
  classical
  rw [← sum_ones_ncard]; exact sum_congr rfl fun y _ => by unfold ones; congr

lemma sum_ones_col {α β : Type} [Fintype α] (A : α → β → Prop) (y : β) : ∑ x, ones A x y = ({x | A x y}.ncard : ℝ) := by
  classical
  rw [← sum_ones_ncard]; exact sum_congr rfl fun y _ => by unfold ones; congr

theorem exists_balanced {H : SimpleGraph V} {q : ℕ} (hH : IsRegular H (2 * q)) : ∃ Q, Balanced H q Q := by
  classical
  let Ed := {e : Sym2 V // e ∈ H.edgeSet}
  let M : Ed → V → ℝ := fun e v => if v ∈ e.1 then 1 / 2 else 0
  have row : ∀ e : Ed, ∑ v, M e v = ((1 : ℕ) : ℝ) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := H.ne_of_adj he
      have : ∀ v, M ⟨s(x, y), he⟩ v = (if v = x then 1 / 2 else 0) + if v = y then (1 / 2 : ℝ) else 0 := by
        intro v
        simp only [M, Sym2.mem_iff]
        by_cases h1 : v = x
        · subst h1; simp [hxy]
        · by_cases h2 : v = y
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [sum_congr rfl fun v _ => this v, sum_add_distrib, sum_ite_eq', sum_ite_eq']; norm_num
  -- the edges at a vertex
  have bij : ∀ (v : V) (P : V → Prop) (S : Ed → Prop), (∀ y (h : H.Adj v y), S ⟨s(v, y), h⟩ ↔ P y) → (∀ y, P y → H.Adj v y) →
      {e : Ed | v ∈ e.1 ∧ S e}.ncard = {y | P y}.ncard := by
    intro v P S h1 h2
    symm
    refine Set.ncard_congr (fun y hy => ⟨s(v, y), h2 y hy⟩) (fun y hy => ⟨Sym2.mem_mk_left _ _, (h1 y (h2 y hy)).2 hy⟩) (fun y y' _ _ h => ?_) ?_
    · have := congrArg Subtype.val h
      exact Sym2.congr_right.1 this
    · rintro ⟨e, he⟩ ⟨hv, hS⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv
      exact ⟨y, (h1 y he).1 hS, rfl⟩
  have col : ∀ v, ∑ e, M e v = (q : ℝ) := by
    intro v
    have h1 : ∑ e, M e v = 1 / 2 * ∑ e : Ed, if v ∈ e.1 then (1 : ℝ) else 0 := by
      rw [mul_sum]; exact sum_congr rfl fun e _ => by simp only [M]; split_ifs <;> norm_num
    have h2 := bij v (fun y => H.Adj v y) (fun _ => True) (fun y h => by simp [h]) fun y h => h
    simp only [and_true] at h2
    have h3 : ∑ e : Ed, (if v ∈ e.1 then (1 : ℝ) else 0) = ({e : Ed | v ∈ e.1}.ncard : ℝ) := by
      rw [← sum_ones_ncard]; exact sum_congr rfl fun e _ => by congr
    rw [h1, h3, h2]
    have : ({y | H.Adj v y} : Set V).ncard = 2 * q := hH v
    rw [this]; push_cast; ring
  obtain ⟨C, c1, -, c3, c4⟩ := integral_matrix M (fun _ => 1) (fun _ => q) (fun e v => by simp only [M]; split_ifs <;> norm_num)
    (fun e v => by simp only [M]; split_ifs <;> norm_num) row col
  have mem : ∀ e v, C e v → v ∈ e.1 := fun e v h => by by_contra c; exact c1 e v h (if_neg c)
  have one : ∀ e, ∃! v, C e v := by
    intro e
    have h := c3 e
    rw [sum_ones_row, Nat.cast_one, Nat.cast_eq_one, Set.ncard_eq_one] at h
    obtain ⟨v, hv⟩ := h
    exact ⟨v, (Set.ext_iff.1 hv v).2 rfl, fun w hw => (Set.ext_iff.1 hv w).1 hw⟩
  let Q : V → V → Prop := fun x y => ∃ h : H.Adj x y, C ⟨s(x, y), h⟩ x
  have swap : ∀ x y (h : H.Adj x y), (⟨s(x, y), h⟩ : Ed) = ⟨s(y, x), h.symm⟩ := fun x y h => Subtype.ext Sym2.eq_swap
  have anti : ∀ x y, Q x y → ¬ Q y x := by
    rintro x y ⟨h, h1⟩ ⟨h', h2⟩
    rw [← swap x y h] at h2
    exact h.ne ((one _).unique h1 h2)
  have out : ∀ x, {y | Q x y}.ncard = q := by
    intro x
    rw [← bij x (fun y => Q x y) (fun e => C e x) (fun y h => ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩) fun y h => h.1]
    have h := c4 x
    rw [sum_ones_col, Nat.cast_inj] at h
    rw [← h]; congr 1; ext e; exact ⟨fun h => h.2, fun h => ⟨mem _ _ h, h⟩⟩
  refine ⟨Q, fun x y h => h.1, anti, out, fun y => ?_⟩
  have h1 : H.neighborSet y = {x | Q x y} ∪ {x | Q y x} := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, Set.mem_union, Set.mem_setOf_eq]
    refine ⟨fun h => ?_, fun h => h.elim (fun h => h.1.symm) fun h => h.1⟩
    obtain ⟨v, hv, -⟩ := one ⟨s(y, x), h⟩
    rcases Sym2.mem_iff.1 (mem _ _ hv) with rfl | rfl
    · exact .inr ⟨h, hv⟩
    · exact .inl ⟨h.symm, by rw [← swap y v h]; exact hv⟩
  have h2 := hH y
  rw [h1, Set.ncard_union_eq (Set.disjoint_left.2 fun x h h' => anti _ _ h h') (Set.toFinite _) (Set.toFinite _), out] at h2
  omega

end Decomp.Reserve
