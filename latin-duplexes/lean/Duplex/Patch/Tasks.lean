module

public import Duplex.Patch.Data

@[expose] public section

/-!
# The tasks and their number

A task is a demand of `need`, or one of two copies of a place which is not exceptional.
All the sums over the tasks are bounded level by level.
-/

namespace Duplex.Patch
open Finset Scales
open scoped Classical

noncomputable section

variable {V Cell G : Type*} [AddCommGroup G] [Fintype V] [Fintype Cell]

namespace Request

variable (D : Request V Cell)

/-- The cell of some place. -/
def IsPlace (e : Cell) : Prop := ∃ v k, D.place v k = some e

def dem : Finset Cell := {e | e ∈ D.free ∨ ∃ v k, D.place v k = some e}

/-- The place is real and not exceptional. -/
def NormalAt (v : V) (k : Fin 2) : Prop := ∃ q, D.place v k = some q ∧ q ∉ D.odd

def levAt (v : V) (k : Fin 2) : ℕ := (D.place v k).elim 0 D.lev

/-- A demand, or the copy `β` of the place `k` of the mark `v`. -/
abbrev Task (V Cell : Type*) := Cell ⊕ (V × Fin 2 × Fin 2)

def tasks : Finset (Task V Cell) := D.need.disjSum {p | D.NormalAt p.1 p.2.1}

def levT : Task V Cell → ℕ
  | .inl q => D.lev q
  | .inr p => D.levAt p.1 p.2.1

def ownT : Task V Cell → Finset V
  | .inl q => D.own q
  | .inr p => {p.1}

variable (E : Exps) (n : ℕ)

/-- The parameter which orders the tasks. -/
def stage : Task V Cell → ℝ
  | .inl q => if q ∈ D.rare then 50 * E.s₀ else E.s (D.lev q)
  | .inr p => E.s (D.levAt p.1 p.2.1)

/-- Bound for the number of cells used by a task. -/
def cost : Task V Cell → ℝ
  | .inl q => if q ∈ D.rare then n ^ᵣ (36 * E.s₀) else 1
  | .inr _ => 1

theorem card_own (q : Cell) : #(D.own q) ≤ 1 := by
  unfold own; cases D.pivot q <;> simp

theorem card_ownT (δ : Task V Cell) : #(D.ownT δ) ≤ 1 := by
  cases δ with
  | inl q => exact D.card_own q
  | inr p => simp [ownT]

end Request

namespace Request.Valid

variable {T : Site V Cell G} {D : Request V Cell} {E : Exps} {n m : ℕ} (hD : D.Valid T E n m)
include hD

theorem place_inj {v v' : V} {k k' : Fin 2} {e : Cell} (h : D.place v k = some e) (h' : D.place v' k' = some e) :
    v = v' ∧ k = k' := by
  have h1 := (hD.place_marks v k e h).2.2
  rw [(hD.place_marks v' k' e h').2.2] at h1
  obtain rfl := singleton_injective h1
  refine ⟨rfl, ?_⟩
  fin_cases k <;> fin_cases k'
  · rfl
  · exact absurd h' (hD.place_ne _ e h)
  · exact absurd h (hD.place_ne _ e h')
  · rfl

/-- A sum over the places is a sum over their cells. -/
theorem sum_place {M : Type*} [AddCommMonoid M] (φ : Cell → M) :
    ∑ v, ∑ k, (D.place v k).elim 0 φ = ∑ e with D.IsPlace e, φ e := by
  have h1 : ∀ v k, (D.place v k).elim 0 φ = ∑ e with D.IsPlace e, if D.place v k = some e then φ e else 0 := by
    intro v k
    cases hp : D.place v k with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Option.some.injEq]
      rw [sum_ite_eq, if_pos (mem_filter.mpr ⟨mem_univ _, v, k, hp⟩)]
  simp only [h1]
  rw [← sum_product', sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨v, k, hp⟩ := (mem_filter.mp he).2
  rw [sum_eq_single (v, k)]
  · simp [hp]
  · rintro ⟨v', k'⟩ - hne
    refine if_neg fun h' => hne ?_
    obtain ⟨rfl, rfl⟩ := hD.place_inj hp h'
    rfl
  · simp

theorem lev_dem : ∀ e ∈ D.dem, D.lev e ≤ m := fun e he => by
  rcases (mem_filter.mp he).2 with h | ⟨v, k, h⟩
  · exact hD.lev_free e h
  · exact hD.lev_place v k e h

omit hD in
theorem need_sub (hD : D.Valid T E n m) : D.need ⊆ D.dem := fun e he => by
  rcases mem_union.mp he with h | h
  · exact mem_filter.mpr ⟨mem_univ _, .inl h⟩
  · exact mem_filter.mpr ⟨mem_univ _, .inr (hD.odd_place e h)⟩

/-- Level by level. -/
theorem sum_dem_le {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ∑ e ∈ D.dem, g (D.lev e) ≤ ∑ i ∈ range (m + 1), n ^ᵣ (E.s i + 2 * E.b) * g i := by
  rw [← sum_fiberwise_of_maps_to (g := D.lev) (t := range (m + 1))
    fun e he => mem_range.mpr (Nat.lt_succ_of_le (hD.lev_dem e he))]
  refine sum_le_sum fun i _ => ?_
  rw [sum_congr rfl fun e he => by rw [(mem_filter.mp he).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg i)
  have := hD.count i
  simpa only [dem, filter_filter] using this

theorem sum_places_le {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ∑ v, ∑ k, (D.place v k).elim 0 (fun q => g (D.lev q)) ≤ ∑ e ∈ D.dem, g (D.lev e) := by
  rw [hD.sum_place]
  refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => hg _
  exact mem_filter.mpr ⟨mem_univ _, .inr (mem_filter.mp he).2⟩

theorem card_rare_le : (#{q ∈ D.need | q ∈ D.rare} : ℝ) ≤ n ^ᵣ (E.s₀ + 2 * E.b) := by
  have h1 := hD.count 0
  rw [E.s_zero] at h1
  refine le_trans ?_ h1
  refine Nat.cast_le.mpr (card_le_card fun q hq => ?_)
  obtain ⟨hq, hr⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hD.need_sub hq)).2, (hD.scarce q hq hr).1⟩

/-- Bound for a sum over the tasks, from a bound `g` at each level and a bound `r` for the demands with partial sums. -/
theorem sum_tasks_le {f : Request.Task V Cell → ℝ} {g : ℕ → ℝ} {r : ℝ} (hg : ∀ i, 0 ≤ g i) (hr : 0 ≤ r)
    (h1 : ∀ q ∈ D.need, q ∉ D.rare → f (.inl q) ≤ g (D.lev q)) (h2 : ∀ q ∈ D.need, q ∈ D.rare → f (.inl q) ≤ r)
    (h3 : ∀ p, f (.inr p) ≤ g (D.levAt p.1 p.2.1)) :
    ∑ δ ∈ D.tasks, f δ ≤
      3 * ∑ i ∈ range (m + 1), n ^ᵣ (E.s i + 2 * E.b) * g i + n ^ᵣ (E.s₀ + 2 * E.b) * r := by
  have hd := hD.sum_dem_le hg
  have hp := (hD.sum_places_le hg).trans hd
  have a1 : ∑ q ∈ D.need, f (.inl q) ≤ ∑ i ∈ range (m + 1), n ^ᵣ (E.s i + 2 * E.b) * g i +
      n ^ᵣ (E.s₀ + 2 * E.b) * r := by
    calc ∑ q ∈ D.need, f (.inl q) ≤ ∑ q ∈ D.need, (g (D.lev q) + if q ∈ D.rare then r else 0) :=
          sum_le_sum fun q hq => by
            by_cases hqr : q ∈ D.rare
            · rw [if_pos hqr]; linarith [h2 q hq hqr, hg (D.lev q)]
            · rw [if_neg hqr, add_zero]; exact h1 q hq hqr
      _ = ∑ q ∈ D.need, g (D.lev q) + #{q ∈ D.need | q ∈ D.rare} * r := by
          rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add ((sum_le_sum_of_subset_of_nonneg hD.need_sub fun _ _ _ => hg _).trans hd)
          (mul_le_mul_of_nonneg_right hD.card_rare_le hr)
  have a2 : ∑ p : V × Fin 2 × Fin 2 with D.NormalAt p.1 p.2.1, f (.inr p) ≤
      2 * ∑ v, ∑ k, (D.place v k).elim 0 (fun q => g (D.lev q)) := by
    rw [sum_filter, Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have h4 : ∀ β : Fin 2, (if D.NormalAt v k then f (.inr (v, k, β)) else 0) ≤
        (D.place v k).elim 0 (fun q => g (D.lev q)) := fun β => by
      have h5 := h3 (v, k, β)
      simp only [levAt] at h5
      cases hpl : D.place v k with
      | none => simp [NormalAt, hpl]
      | some q =>
        rw [hpl] at h5
        split_ifs
        · exact h5
        · exact hg _
    rw [Fin.sum_univ_two]
    linarith [h4 0, h4 1]
  rw [tasks, sum_disjSum]
  linarith

end Request.Valid

end

end Duplex.Patch
