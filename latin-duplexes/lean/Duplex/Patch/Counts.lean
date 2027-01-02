module

public import Duplex.Patch.Tasks

@[expose] public section

/-!
# The numbers of cells and of forbidden letters
-/

namespace Duplex.Patch
open Finset Scales
open scoped Classical

noncomputable section

variable {V Cell G : Type*} [AddCommGroup G] [Fintype V] [Fintype Cell]

/-- The letters forbidden at the parameter `a`: those of the kept demands, the double pivots, the pivots and the marks with a
real place which are used soon, and the letters of large charge. -/
def Request.base (D : Request V Cell) (T : Site V Cell G) (E : Exps) (n : ℕ) (a : ℝ) : Finset V :=
  (((D.kept.biUnion T.A ∪ ({u | 2 ≤ #{q ∈ D.need | u ∈ D.own q}} : Finset V)) ∪
    ({u | ∃ q ∈ D.need, u ∈ D.own q ∧ E.s (D.lev q) ≤ a + 5 * E.b} : Finset V)) ∪
    ({v | v ∉ T.X ∧ ∃ k q, D.place v k = some q ∧ E.s (D.lev q) ≤ a + 5 * E.b} : Finset V)) ∪
    ({v | n ^ᵣ (-a - 6 * E.b) < T.c v} : Finset V)

variable {T : Site V Cell G} {D : Request V Cell} {E : Exps} {n m : ℕ} {η Q : ℝ}

section
variable (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 100 ≤ Q)
include h hη hQ

theorem sum_levels_le {g : ℕ → ℝ} {a c : ℝ} (hm : m ≤ E.top) (hg : ∀ i, n ^ᵣ (E.s i + 2 * E.b) * g i ≤ n ^ᵣ a)
    (hc : a + η ≤ c) : ∑ i ∈ range (m + 1), n ^ᵣ (E.s i + 2 * E.b) * g i ≤ n ^ᵣ c :=
  h.le_sum_const (by
    have : (m : ℝ) ≤ E.top := by exact_mod_cast hm
    simp only [card_range]; push_cast; linarith) (fun i _ => hg i) hc

variable (hD : D.Valid T E n m)
include hD

/-- Demands of the levels below a parameter. -/
theorem levels_le (a : ℝ) : ∑ e ∈ D.dem, (if E.s (D.lev e) ≤ a then (1 : ℝ) else 0) ≤ n ^ᵣ (a + 3 * E.b) := by
  refine (hD.sum_dem_le (g := fun i => if E.s i ≤ a then 1 else 0) fun i => by split_ifs <;> norm_num).trans ?_
  refine sum_levels_le h hη hQ hD.m_le (a := a + 2 * E.b) (fun i => ?_) (by expo E)
  split_ifs with hi
  · rw [mul_one]; exact h.mono (by linarith)
  · rw [mul_zero]; exact (h.pos _).le

/-- Cells used by the tasks below a parameter. -/
theorem cells_le (a : ℝ) : ∑ δ ∈ D.tasks with D.stage E δ ≤ a, D.cost E n δ ≤ n ^ᵣ (a + 4 * E.b) := by
  rw [sum_filter]
  refine (hD.sum_tasks_le (g := fun i => if E.s i ≤ a then 1 else 0)
    (r := if 50 * E.s₀ ≤ a then n ^ᵣ (36 * E.s₀) else 0) (fun i => by split_ifs <;> norm_num)
    (by split_ifs; exacts [(h.pos _).le, le_rfl]) (fun q _ hr => ?_) (fun q _ hr => ?_) fun p => ?_).trans ?_
  · simp [Request.stage, Request.cost, hr]
  · simp [Request.stage, Request.cost, hr]
  · by_cases hs : D.stage E (.inr p) ≤ a
    · rw [if_pos hs, if_pos (show E.s (D.levAt p.1 p.2.1) ≤ a from hs)]; exact le_rfl
    · rw [if_neg hs, if_neg (show ¬ E.s (D.levAt p.1 p.2.1) ≤ a from hs)]
  · refine h.le_add (a := a + 3 * E.b) (b := a + 3 * E.b) ?_ ?_ (by expo E) (by expo E)
    · refine h.le_const_mul (by have : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _; linarith)
        (sum_levels_le h hη hQ hD.m_le (a := a + 2 * E.b) (c := a + 2 * E.b + η) (fun i => ?_) le_rfl) ?_ (by expo E)
      · split_ifs with hi
        · rw [mul_one]; exact h.mono (by linarith)
        · rw [mul_zero]; exact (h.pos _).le
      · refine sum_nonneg fun i _ => mul_nonneg (h.pos _).le ?_
        split_ifs <;> norm_num
    · split_ifs with ha
      · rw [h.mul]; exact h.mono (by expo E)
      · rw [mul_zero]; exact (h.pos _).le

/-- Charge of the letters chosen freely. -/
theorem charges_le : ∑ δ ∈ D.tasks, D.cost E n δ * n ^ᵣ (-D.stage E δ - 6 * E.b) ≤ n ^ᵣ (-3 * E.b) := by
  refine (hD.sum_tasks_le (g := fun i => n ^ᵣ (-E.s i - 6 * E.b)) (r := n ^ᵣ (36 * E.s₀) * n ^ᵣ (-(50 * E.s₀) - 6 * E.b))
    (fun i => (h.pos _).le) (mul_nonneg (h.pos _).le (h.pos _).le) (fun q _ hr => ?_) (fun q _ hr => ?_) fun p => ?_).trans ?_
  · simp [Request.stage, Request.cost, hr]
  · simp [Request.stage, Request.cost, hr]
  · simp [Request.stage, Request.cost]
  · refine h.le_add (a := -4 * E.b + 2 * η) (b := -4 * E.b) ?_ ?_ (by expo E) (by expo E)
    · refine h.le_const_mul (by have : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _; linarith)
        (sum_levels_le h hη hQ hD.m_le (a := -4 * E.b) (c := -4 * E.b + η) (fun i => ?_) le_rfl) ?_ (by linarith)
      · rw [h.mul]; exact h.mono (by linarith)
      · exact sum_nonneg fun i _ => mul_nonneg (h.pos _).le (h.pos _).le
    · rw [h.mul, h.mul]; exact h.mono (by expo E)

/-- Sum of the errors of signature. -/
theorem errors_le : ∑ δ ∈ D.tasks, err E n (D.levT δ) ≤ n ^ᵣ (-1 - 90 * E.b) := by
  refine (hD.sum_tasks_le (g := err E n) (r := err E n 0) (fun i => (h.pos _).le) (h.pos _).le (fun q _ hr => le_rfl)
    (fun q hq hr => ?_) fun p => le_rfl).trans ?_
  · rw [Request.levT, (hD.scarce q hq hr).1]
  · refine h.le_add (a := -1 - 97 * E.b) (b := -1 - 97 * E.b) ?_ ?_ (by expo E) (by expo E)
    · refine h.le_const_mul (by have : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _; linarith)
        (sum_levels_le h hη hQ hD.m_le (a := -1 - 98 * E.b) (c := -1 - 98 * E.b + η) (fun i => ?_) le_rfl) ?_ (by expo E)
      · rw [err, h.mul]; exact h.mono (by linarith)
      · exact sum_nonneg fun i _ => mul_nonneg (h.pos _).le (h.pos _).le
    · rw [err, h.mul, E.s_zero]; exact h.mono (by expo E)

/-- The number of forbidden letters. -/
theorem base_card (hT : T.Valid E n) (hk : #D.kept ≤ 3) {a : ℝ} (ha : E.s₀ ≤ a) :
    (#(D.base T E n a) : ℝ) ≤ n ^ᵣ (a + 9 * E.b) := by
  have ht : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  have b1 : (#(D.kept.biUnion T.A) : ℝ) ≤ n ^ᵣ (a + 8 * E.b) := by
    have h1 : #(D.kept.biUnion T.A) ≤ 9 :=
      (card_biUnion_le_card_mul _ _ 3 fun e _ => (hT.three e).le).trans (by omega)
    have h2 : (#(D.kept.biUnion T.A) : ℝ) ≤ 9 := by exact_mod_cast h1
    exact h2.trans (h.const_le (by linarith) (by expo E))
  have b2 := hD.pivot_double.trans (h.mono (b := a + 8 * E.b) (by expo E))
  have hl := (levels_le h hη hQ hD (a + 5 * E.b)).trans (h.mono (b := a + 8 * E.b) (by linarith))
  have b3 : (#({u | ∃ q ∈ D.need, u ∈ D.own q ∧ E.s (D.lev q) ≤ a + 5 * E.b} : Finset V) : ℝ) ≤ n ^ᵣ (a + 8 * E.b) := by
    refine le_trans ?_ hl
    rw [← sum_filter, sum_const, nsmul_one]
    have h1 : ({u | ∃ q ∈ D.need, u ∈ D.own q ∧ E.s (D.lev q) ≤ a + 5 * E.b} : Finset V) ⊆
        ({q ∈ D.dem | E.s (D.lev q) ≤ a + 5 * E.b} : Finset Cell).biUnion D.own := fun u hu => by
      obtain ⟨q, hq, h1, h2⟩ := (mem_filter.mp hu).2
      exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hD.need_sub hq, h2⟩, h1⟩
    have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ 1 fun q _ => D.card_own q)
    rw [mul_one] at h2
    exact_mod_cast h2
  have b4 : (#({v | v ∉ T.X ∧ ∃ k q, D.place v k = some q ∧ E.s (D.lev q) ≤ a + 5 * E.b} : Finset V) : ℝ) ≤
      n ^ᵣ (a + 8 * E.b) := by
    refine le_trans ?_ ((hD.sum_places_le (g := fun i => if E.s i ≤ a + 5 * E.b then 1 else 0)
      fun i => by split_ifs <;> norm_num).trans hl)
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun v _ => ?_
    have h0 : ∀ k, 0 ≤ (D.place v k).elim 0 fun q => if E.s (D.lev q) ≤ a + 5 * E.b then (1 : ℝ) else 0 := fun k => by
      cases D.place v k with
      | none => simp
      | some q => simp only [Option.elim_some]; split_ifs <;> norm_num
    split_ifs with hv
    · obtain ⟨-, k, q, hp, hs⟩ := hv
      refine le_trans ?_ (single_le_sum (fun k _ => h0 k) (mem_univ k))
      simp [hp, hs]
    · rw [Nat.cast_zero]; exact sum_nonneg fun k _ => h0 k
  have b5 : (#({v | n ^ᵣ (-a - 6 * E.b) < T.c v} : Finset V) : ℝ) ≤ n ^ᵣ (a + 8 * E.b) := by
    have h1 : (#({v | n ^ᵣ (-a - 6 * E.b) < T.c v} : Finset V) : ℝ) * n ^ᵣ (-a - 6 * E.b) ≤ n ^ᵣ (2 * E.u) := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ T.c _ fun v hv => (mem_filter.mp hv).2.le).trans (le_trans ?_ hT.c_sum)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => hT.c_nonneg v
    have h2 := (le_div_iff₀ (h.pos _)).mpr h1
    rw [h.div] at h2
    exact h2.trans (h.mono (by expo E))
  refine ((Nat.cast_le (α := ℝ)).mpr (card_union_le _ _)).trans ?_
  push_cast
  have c1 := (Nat.cast_le (α := ℝ)).mpr (card_union_le ((D.kept.biUnion T.A ∪
    ({u | 2 ≤ #{q ∈ D.need | u ∈ D.own q}} : Finset V)) ∪
    ({u | ∃ q ∈ D.need, u ∈ D.own q ∧ E.s (D.lev q) ≤ a + 5 * E.b} : Finset V))
    ({v | v ∉ T.X ∧ ∃ k q, D.place v k = some q ∧ E.s (D.lev q) ≤ a + 5 * E.b} : Finset V))
  have c2 := (Nat.cast_le (α := ℝ)).mpr (card_union_le (D.kept.biUnion T.A ∪
    ({u | 2 ≤ #{q ∈ D.need | u ∈ D.own q}} : Finset V))
    ({u | ∃ q ∈ D.need, u ∈ D.own q ∧ E.s (D.lev q) ≤ a + 5 * E.b} : Finset V))
  have c3 := (Nat.cast_le (α := ℝ)).mpr (card_union_le (D.kept.biUnion T.A)
    ({u | 2 ≤ #{q ∈ D.need | u ∈ D.own q}} : Finset V))
  push_cast at c1 c2 c3
  have h5 := h.absorb (C := 5) (a := a + 8 * E.b) (b := a + 9 * E.b) (by linarith) (by expo E)
  linarith

end

end

end Duplex.Patch
