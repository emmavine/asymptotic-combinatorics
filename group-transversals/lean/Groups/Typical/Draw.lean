module

public import Groups.Closing.Defs
public import Groups.Typical.Prob

/-!
# The random split

One variable with values in `Fin 6` for each cell and for each place `(i, v)`. The places which are not admissible have the
value `0`.
-/

@[expose] public section

namespace Groups.Typ

open Finset ClosingProof
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Var (M : Model) (ι : Type) := M.Cell ⊕ (ι × M.Nam)

/-- Admissible variables. -/
def Adm (E : Finset M.Cell) (U : ι → Finset M.Nam) : Var M ι → Prop
  | .inl e => e ∈ E
  | .inr (i, v) => v ∉ U i

/-- The laws of an admissible variable; `t`, `p`, `r = t + p`. -/
noncomputable def base (t p : ℝ) : Var M ι → Fin 6 → ℝ
  | .inl _ => ![1 - p, p / 4, p / 4, p / 4, p / 4, 0]
  | .inr (_, v) => if v.1 = 2 then ![1 - p, 0, p / 3, p / 3, 0, p / 3] else
      ![1 - t - (t + p), t, (t + p) / 4, (t + p) / 4, (t + p) / 4, (t + p) / 4]

noncomputable def law (E : Finset M.Cell) (U : ι → Finset M.Nam) (t p : ℝ) (k : Var M ι) (a : Fin 6) : ℝ :=
  if Adm E U k then base t p k a else if a = 0 then 1 else 0

section
variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {t p : ℝ}

theorem law_nonneg (t0 : 0 ≤ t) (p0 : 0 ≤ p) (h : 2 * t + p ≤ 1) (k : Var M ι) (a : Fin 6) : 0 ≤ law E U t p k a := by
  unfold law
  split_ifs
  · rcases k with e | ⟨i, v⟩
    · fin_cases a <;> simp [base] <;> linarith
    · simp only [base]
      split_ifs <;> fin_cases a <;> simp <;> linarith
  · norm_num
  · norm_num

theorem law_sum (k : Var M ι) : ∑ a, law E U t p k a = 1 := by
  unfold law
  split_ifs
  · rcases k with e | ⟨i, v⟩
    · simp [base, Fin.sum_univ_six]; ring
    · simp only [base]
      split_ifs <;> simp [Fin.sum_univ_six] <;> ring
  · simp

/-- The weight of a set of values without `0`. -/
theorem law_set {B : Finset (Fin 6)} (hB : (0 : Fin 6) ∉ B) (k : Var M ι) :
    ∑ a ∈ B, law E U t p k a = if Adm E U k then ∑ a ∈ B, base t p k a else 0 := by
  unfold law
  split_ifs with h
  · rfl
  · refine sum_eq_zero fun a ha => ?_
    rw [if_neg]; rintro rfl; exact hB ha

/-- The split which corresponds to an outcome. -/
def five (a : Fin 6) : Fin 5 := if h : a.val < 5 then ⟨a.val, h⟩ else 0

def spl (ω : Var M ι → Fin 6) : Split M ι where
  cl e := five (ω (.inl e))
  lab p := ω (.inr p)

theorem five_ne (a : Fin 6) : five a ≠ 0 ↔ a ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := by revert a; decide
theorem five_eq1 (a : Fin 6) : five a = 1 ↔ a ∈ ({1} : Finset (Fin 6)) := by revert a; decide
theorem five_eq2 (a : Fin 6) : five a = 2 ↔ a ∈ ({2} : Finset (Fin 6)) := by revert a; decide
theorem five_eq3 (a : Fin 6) : five a = 3 ↔ a ∈ ({3} : Finset (Fin 6)) := by revert a; decide
theorem five_eq4 (a : Fin 6) : five a = 4 ↔ a ∈ ({4} : Finset (Fin 6)) := by revert a; decide
theorem two_le (a : Fin 6) : 2 ≤ a ↔ a ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by revert a; decide
theorem eq_iff (a b : Fin 6) : a = b ↔ a ∈ ({b} : Finset (Fin 6)) := mem_singleton.symm

/-- The values which have a positive probability. -/
theorem law_pos {k : Var M ι} {a : Fin 6} (h : 0 < law E U t p k a) (ha : a ≠ 0) :
    Adm E U k ∧ (∀ i x, k = .inr (i, (2, x)) → a ≠ 1 ∧ a ≠ 4) := by
  unfold law at h
  split_ifs at h with g
  · refine ⟨g, ?_⟩
    rintro i x rfl
    constructor <;> rintro rfl <;> simp [base] at h
  · exact absurd h (lt_irrefl _)

/-! ## Two names determine a cell -/

theorem na_zero (e : M.Cell) : M.na e 0 = e.1 := rfl
theorem na_one (e : M.Cell) : M.na e 1 = e.2 := rfl
theorem na_two (e : M.Cell) : M.na e 2 = M.L e.1 e.2 := rfl

theorem cell_unique {e e' : M.Cell} {k k' : Fin 3} (hk : k ≠ k') (h : M.na e k = M.na e' k) (h' : M.na e k' = M.na e' k') :
    e = e' := by
  have key : ∀ {k k' : Fin 3}, k < k' → M.na e k = M.na e' k → M.na e k' = M.na e' k' → e = e' := by
    intro k k' hk h h'
    obtain ⟨x, y⟩ := e
    obtain ⟨x', y'⟩ := e'
    have c : ∀ k k' : Fin 3, k < k' → (k = 0 ∧ k' = 1) ∨ (k = 0 ∧ k' = 2) ∨ (k = 1 ∧ k' = 2) := by decide
    rcases c k k' hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Prod.ext h h'
    · have hx : x = x' := h
      subst hx
      exact Prod.ext rfl ((M.row x).1 h')
    · have hy : y = y' := h
      subst hy
      exact Prod.ext ((M.col y).1 h') rfl
  rcases lt_or_gt_of_ne hk with hk | hk
  · exact key hk h h'
  · exact key hk h' h

/-- Each name belongs to `n` cells. -/
theorem card_cells (v : M.Nam) : (univ.filter fun e : M.Cell => M.na e v.1 = v.2).card = M.n := by
  obtain ⟨k, x⟩ := v
  have c : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases c with rfl | rfl | rfl
  · refine card_bij' (s := univ.filter fun e : M.Cell => M.na e 0 = x) (t := univ) (fun e _ => e.2) (fun y _ => (x, y))
      (fun _ _ => mem_univ _) (fun y _ => mem_filter.2 ⟨mem_univ _, rfl⟩) (fun e he => ?_) fun _ _ => rfl
    exact Prod.ext (mem_filter.1 he).2.symm rfl
  · refine card_bij' (s := univ.filter fun e : M.Cell => M.na e 1 = x) (t := univ) (fun e _ => e.1) (fun y _ => (y, x))
      (fun _ _ => mem_univ _) (fun y _ => mem_filter.2 ⟨mem_univ _, rfl⟩) (fun e he => ?_) fun _ _ => rfl
    exact Prod.ext rfl (mem_filter.1 he).2.symm
  · refine card_bij (s := univ.filter fun e : M.Cell => M.na e 2 = x) (t := univ) (fun e _ => e.1) (fun _ _ => mem_univ _)
      (fun e he e' he' h => cell_unique (k := 0) (k' := 2) (by decide) h
        ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm)) fun y _ => ?_
    obtain ⟨z, hz⟩ := (M.row y).2 x
    exact ⟨(y, z), mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩

/-! ## The number of exceptions -/

variable {K : ℕ} (S : Setting M K E U)
include S

theorem bad_cell (v : M.Nam) : ((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => e ∉ E).card ≤ K := by
  refine le_trans (le_of_eq ?_) (S.name_le v)
  unfold Model.deg
  congr 1; ext e; simp only [mem_filter, mem_univ, true_and, mem_compl]; exact and_comm

theorem bad_index (v : M.Nam) : (univ.filter fun i => v ∈ U i).card ≤ K := (S.name v).symm.trans_le (S.name_le v)

theorem bad_kind (i : ι) (k : Fin 3) : ((U i).filter fun v => v.1 = k).card ≤ K := (S.kind i k).trans_le (S.kind_le i)

theorem bad_name (i : ι) (k : Fin 3) : (univ.filter fun x : M.α => (k, x) ∈ U i).card ≤ K := by
  refine le_trans (card_le_card_of_injOn (fun x => ((k, x) : M.Nam)) (fun x hx => ?_) fun x _ y _ h => ?_) (bad_kind S i k)
  · exact mem_filter.2 ⟨(mem_filter.1 hx).2, rfl⟩
  · exact (Prod.mk.inj h).2

theorem bad_other (i : ι) (v : M.Nam) {k : Fin 3} (hk : k ≠ v.1) :
    ((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => (k, M.na e k) ∈ U i).card ≤ K := by
  refine le_trans (card_le_card_of_injOn (fun e => ((k, M.na e k) : M.Nam)) (fun e he => ?_) fun e he e' he' h => ?_)
    (bad_kind S i k)
  · exact mem_filter.2 ⟨(mem_filter.1 he).2, rfl⟩
  · have h1 := (mem_filter.1 (mem_filter.1 he).1).2
    have h2 := (mem_filter.1 (mem_filter.1 he').1).2
    exact cell_unique hk (Prod.mk.inj h).2 (h1.trans h2.symm)

end

end Groups.Typ
