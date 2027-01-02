module

public import Duplex.Closure.Core
public import Duplex.Lattice.Bridge
public import Duplex.Plan.Main

@[expose] public section

/-!
# Centres, removed cells, removed stars, and the domain which they determine

A `Pop` contains a set `F` of centres, a set `R` of removed cells and a set `X` of letters whose stars are removed. It determines
the principal domain `main`, the other cells `side`, which touch a centre, and the frame of the two domains.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n}

structure Pop (n : ℕ) where
  F : Finset (Cell n)
  R : Finset (Cell n)
  X : Finset (Letter n)

/-- The principal cells which are not removed. -/
def main (K : Core L) (P : Pop n) : Finset (Cell n) := mask L K.H P.R P.X

/-- The other cells which are not removed and touch a centre. -/
def side (K : Core L) (P : Pop n) : Finset (Cell n) :=
  {e | e ∉ K.H ∧ (e ∉ P.R ∧ Disjoint (latin L e) P.X) ∧ ∃ f ∈ P.F, ¬ Disjoint (latin L f) (latin L e)}

def dom (K : Core L) (P : Pop n) : Finset (Cell n) := main K P ∪ side K P

/-- The remaining principal letters. -/
def live (K : Core L) (P : Pop n) : Finset (Letter n) := K.act \ P.X
/-- The remaining supplementary letters. -/
def extra (K : Core L) (P : Pop n) : Finset (Letter n) := K.actᶜ \ P.X

/-- The frame of the two domains, with the probabilities given by the centres. -/
def frame (K : Core L) (P : Pop n) : Frame n := Frame.ofCentres L (live K P) (extra K P) (main K P) (side K P) P.F

variable {K : Core L} {P P' : Pop n} {e f : Cell n} {v : Letter n}

theorem mem_main : e ∈ main K P ↔ e ∈ K.H ∧ e ∉ P.R ∧ Disjoint (latin L e) P.X := mem_mask

theorem mem_side : e ∈ side K P ↔ e ∉ K.H ∧ (e ∉ P.R ∧ Disjoint (latin L e) P.X) ∧ ∃ f ∈ P.F, ¬ Disjoint (latin L f) (latin L e) := by
  simp [side]

theorem mem_dom : e ∈ dom K P ↔ (e ∉ P.R ∧ Disjoint (latin L e) P.X) ∧
    (e ∈ K.H ∨ ∃ f ∈ P.F, ¬ Disjoint (latin L f) (latin L e)) := by
  rw [dom, mem_union, mem_main, mem_side]
  tauto

theorem dom_mono (hF : P'.F ⊆ P.F) (hR : P.R ⊆ P'.R) (hX : P.X ⊆ P'.X) : dom K P' ⊆ dom K P := fun e he => by
  rw [mem_dom] at he ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := he
  exact ⟨⟨fun h => h1 (hR h), h2.mono_right hX⟩, h3.imp id fun ⟨f, h4, h5⟩ => ⟨f, hF h4, h5⟩⟩

theorem main_sub_dom : main K P ⊆ dom K P := subset_union_left
theorem side_sub_dom : side K P ⊆ dom K P := subset_union_right

@[simp] theorem frame_L : (frame K P).L = L := rfl
@[simp] theorem frame_C : (frame K P).C = dom K P := rfl
@[simp] theorem frame_act : (frame K P).act = live K P := rfl
@[simp] theorem frame_sup : (frame K P).sup = extra K P := rfl

theorem live_union : v ∈ live K P ∪ extra K P ↔ v ∉ P.X := by
  simp only [live, extra, mem_union, mem_sdiff, mem_compl]
  tauto

theorem disj_live : Disjoint (live K P) (extra K P) := disjoint_left.mpr fun _ h1 h2 =>
  (mem_compl.mp (mem_sdiff.mp h2).1) (mem_sdiff.mp h1).1

theorem letters_side (he : e ∈ side K P) : latin L e ⊆ live K P ∪ extra K P := fun _ hv =>
  live_union.mpr (disjoint_left.mp (mem_side.mp he).2.1.2 hv)

theorem dom_letter (he : e ∈ dom K P) (hv : v ∈ latin L e) : v ∉ P.X := disjoint_left.mp (mem_dom.mp he).1.2 hv

/-! ## Degrees -/

/-- The number of cells of a set at a letter. -/
def deg (L : Square n) (T : Finset (Cell n)) (v : Letter n) : ℕ := #{e ∈ T | v ∈ latin L e}

theorem deg_le (hL : Duplex.IsLatin L) (T : Finset (Cell n)) (v : Letter n) : deg L T v ≤ n :=
  (card_le_card (filter_subset_filter _ (subset_univ T))).trans (card_star hL v).le

theorem sum_deg (T : Finset (Cell n)) : ∑ v, deg L T v = 3 * #T := by
  have h := swap (L := L) T fun _ _ => (1 : ℕ)
  simp only [sum_const, smul_eq_mul, mul_one, three] at h
  rw [show ∑ v, deg L T v = ∑ v, #{e ∈ T | v ∈ latin L e} from rfl, ← h, mul_comm]

/-- The letters with many cells in a set. -/
theorem card_heavy (T : Finset (Cell n)) (a : ℝ) : (#{v | a < deg L T v} : ℝ) * a ≤ 3 * #T := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun v hv => (mem_filter.mp hv).2.le).trans ?_
  have h := sum_le_sum_of_subset (f := fun v => deg L T v) (subset_univ {v : Letter n | a < (deg L T v : ℝ)})
  rw [sum_deg] at h
  exact_mod_cast h

theorem common_symm (e f : Cell n) : Plan.common L e f = Plan.common L f e := by rw [Plan.common, Plan.common, inter_comm]

/-- The letters of a cell, counted in the centres. -/
theorem sum_common (T : Finset (Cell n)) (e : Cell n) : ∑ f ∈ T, Plan.common L f e = ∑ x ∈ latin L e, (deg L T x : ℝ) := by
  have h := Plan.common_sum (L := L) T e fun _ => 1
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rw [← sum_congr rfl fun f _ => common_symm e f, h]
  rfl

theorem sum_common_le (hL : Duplex.IsLatin L) (T : Finset (Cell n)) (e : Cell n) : ∑ f ∈ T, Plan.common L f e ≤ 3 * n := by
  rw [sum_common]
  refine (sum_le_sum fun x _ => (Nat.cast_le.mpr (deg_le hL T x))).trans_eq ?_
  rw [sum_const, three, nsmul_eq_mul]
  norm_num

/-- **Pruning.** A set of cells has a large subset in which each letter has degree zero or at least `q`. -/
theorem exists_pruned (L : Square n) (F : Finset (Cell n)) {q : ℝ} (hq : 0 ≤ q) :
    ∃ F' ⊆ F, (∀ f ∈ F', ∀ v ∈ latin L f, q ≤ deg L F' v) ∧ (#F : ℝ) ≤ #F' + 3 * n * q := by
  have key : ∀ (k : ℕ) (F : Finset (Cell n)), #(F.biUnion (latin L)) ≤ k →
      ∃ F' ⊆ F, (∀ f ∈ F', ∀ v ∈ latin L f, q ≤ deg L F' v) ∧ (#F : ℝ) ≤ #F' + k * q := by
    intro k
    induction k with
    | zero =>
      intro F hF
      refine ⟨F, subset_rfl, fun f hf v hv => ?_, by simp⟩
      have h := card_eq_zero.mp (Nat.le_zero.mp hF)
      exact absurd (mem_biUnion.mpr ⟨f, hf, hv⟩) (by rw [h]; exact notMem_empty v)
    | succ k ih =>
      intro F hF
      by_cases h : ∀ f ∈ F, ∀ v ∈ latin L f, q ≤ deg L F v
      · exact ⟨F, subset_rfl, h, by push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
      push Not at h
      obtain ⟨f, hf, v, hv, hlt⟩ := h
      have h1 : #(({e ∈ F | v ∉ latin L e}).biUnion (latin L)) ≤ k := by
        have h2 : ({e ∈ F | v ∉ latin L e}).biUnion (latin L) ⊆ (F.biUnion (latin L)).erase v := fun w hw => by
          obtain ⟨e, he, hw⟩ := mem_biUnion.mp hw
          refine mem_erase.mpr ⟨fun h => (mem_filter.mp he).2 (h ▸ hw), mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, hw⟩⟩
        have h3 := card_le_card h2
        rw [card_erase_of_mem (mem_biUnion.mpr ⟨f, hf, hv⟩)] at h3
        omega
      obtain ⟨F', h2, h3, h4⟩ := ih _ h1
      refine ⟨F', h2.trans (filter_subset _ _), h3, ?_⟩
      have h5 : (#F : ℝ) = deg L F v + #{e ∈ F | v ∉ latin L e} := by
        have := card_filter_add_card_filter_not (s := F) fun e => v ∈ latin L e
        rw [deg]
        exact_mod_cast this.symm
      rw [h5]
      push_cast
      linarith
  have h1 : #(F.biUnion (latin L)) ≤ 3 * n := (card_le_univ _).trans (by simp)
  obtain ⟨F', h2, h3, h4⟩ := key _ F h1
  exact ⟨F', h2, h3, by exact_mod_cast h4⟩

/-! ## Allowed sizes -/

/-- The conditions on a population: degrees of the centres, and the sizes. -/
structure Sizes (K : Core L) (E : Exps) (P : Pop n) : Prop where
  cen : P.F ⊆ K.cen
  away : ∀ f ∈ P.F, f ∉ P.R ∧ Disjoint (latin L f) P.X
  stable : ∀ f ∈ P.F, ∀ v ∈ latin L f, n ^ᵣ (1 - E.u) ≤ deg L P.F v
  card_F : n ^ᵣ (2 - E.u / 2) ≤ #P.F
  card_R : (#P.R : ℝ) ≤ n ^ᵣ 1.39
  card_X : (#P.X : ℝ) ≤ n ^ᵣ 0.39
  deg_R : ∀ v ∉ P.X, (deg L P.R v : ℝ) ≤ n ^ᵣ (1 - E.b)

end

end Duplex.Selection
