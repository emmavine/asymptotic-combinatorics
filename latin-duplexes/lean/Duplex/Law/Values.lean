module

public import Duplex.Law.Sums
public import Duplex.Dense.Count
public import Duplex.Points.Drops

@[expose] public section

/-!
# Phases and amplitudes of functions of the copies

A chosen copy `first v` represents each letter `v`. The phases of a function of unit modulus at the chosen copies form a phase of the
letters. A stationary point of the law is a function of the letters.
-/

namespace Duplex.Law
open Finset Function ProperPlex Duplex.Dense Duplex.Transfer Duplex.Selection
open scoped ComplexConjugate

noncomputable section

variable {n m : ℕ} {L : Square n} {T : Finset (Cell n)} {q : Cell n → ℝ}

theorem exists_wave {z : ℂ} (h : ‖z‖ = 1) : ∃ t, wave t = z := by
  refine ⟨((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  rw [wave_coe, SteinerArithmetic.turn]
  have h1 := Complex.norm_mul_exp_arg_mul_I z
  rw [h, Complex.ofReal_one, one_mul] at h1
  rw [mul_div_cancel₀ _ (by positivity), mul_comm, h1]

open Classical in
/-- A point of the circle with a given value. -/
def ang (z : ℂ) : UnitAddCircle := if h : ∃ t, wave t = z then h.choose else 0

theorem wave_ang {z : ℂ} (h : ‖z‖ = 1) : wave (ang z) = z := by
  have h1 := exists_wave h
  rw [ang, dif_pos h1]
  exact h1.choose_spec

theorem wave_neg (t : UnitAddCircle) : wave (-t) = conj (wave t) := by
  have h := wave_sub 0 t
  rwa [zero_sub, wave_zero, one_mul] at h

theorem wave_sum {ι : Type} (s : Finset ι) (θ : ι → UnitAddCircle) : wave (∑ i ∈ s, θ i) = ∏ i ∈ s, wave (θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wave_zero]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, wave_add, ih]

theorem wave_cell (θ : Phase n) (e : Cell n) : wave (cellSum (latin L) θ e) = ∏ i, wave (θ (i, labels L e i)) := by
  rw [cell_total, wave_sum]
  rfl

theorem wave_near (t : UnitAddCircle) : ‖wave t - 1‖ ≤ 8 * ‖t‖ := by
  simpa [wave_zero] using chord_le t 0

theorem near_wave (t : UnitAddCircle) : 4 * ‖t‖ ≤ ‖wave t - 1‖ := by
  simpa [wave_zero] using le_chord t 0

namespace Lettering

variable (ℓ : Lettering L T m) (hm : 0 < m)

/-- The chosen copy of a letter. -/
def first (v : Letter n) : Fin m := if h : ∃ a, ℓ.letter v.1 a = v.2 then h.choose else ⟨0, hm⟩

theorem letter_first {v : Letter n} (hv : cap L T v ≠ 0) : ℓ.letter v.1 (ℓ.first hm v) = v.2 := by
  have h : ∃ a, ℓ.letter v.1 a = v.2 := by
    have h1 := ℓ.card v.1 v.2
    obtain ⟨a, ha⟩ := card_pos.mp (by rw [h1]; exact Nat.pos_of_ne_zero hv)
    exact ⟨a, (mem_filter.mp ha).2⟩
  rw [first, dif_pos h]
  exact h.choose_spec

/-- The chosen copy of the letter of a copy. -/
def rep (i : Fin 3) (a : Fin m) : Fin m := ℓ.first hm (i, ℓ.letter i a)

theorem letter_rep (i : Fin 3) (a : Fin m) : ℓ.letter i (ℓ.rep hm i a) = ℓ.letter i a := ℓ.letter_first hm (ℓ.cap_ne i a)

/-- The phases at the chosen copies. -/
def phaseOf (φ : Vect m) : Phase n := fun v => if cap L T v = 0 then 0 else ang (φ v.1 (ℓ.first hm v))

theorem wave_phaseOf {φ : Vect m} (hφ : ∀ i a, ‖φ i a‖ = 1) (i : Fin 3) (a : Fin m) :
    wave (ℓ.phaseOf hm φ (i, ℓ.letter i a)) = φ i (ℓ.rep hm i a) := by
  rw [phaseOf, if_neg (ℓ.cap_ne i a), wave_ang (hφ _ _)]
  rfl

/-- A triple of positive weight is over a cell of positive weight. -/
theorem exists_cell {e : Triple m} (h : (ℓ.law q).weight e ≠ 0) : ∃ c, labels L c = ℓ.vals e ∧ q c ≠ 0 := by
  rw [weight_eq] at h
  have h1 : toLabels L q (ℓ.vals e) ≠ 0 := fun h0 => h (by rw [h0, zero_div])
  by_contra! h2
  refine h1 ?_
  by_cases h3 : ∃ c, labels L c = ℓ.vals e
  · obtain ⟨c, hc⟩ := h3
    rw [← hc]
    exact (toLabels_cell c).trans (h2 c hc)
  · push Not at h3
    exact toLabels_off h3

include hm in
/-- **A stationary point is a function of the letters.** -/
theorem stationary_copy {u : Vect m} {lam : ℝ} (hs : Stationary (ℓ.law q).weight u lam) {i : Fin 3} {a b : Fin m}
    (h : ℓ.letter i a = ℓ.letter i b) : u i a = u i b := by
  have h1 : ∑ e : Triple m with e i = a, ((ℓ.law q).weight e : ℂ) * ∏ j ∈ univ.erase i, u j (e j) =
      ∑ e : Triple m with e i = b, ((ℓ.law q).weight e : ℂ) * ∏ j ∈ univ.erase i, u j (e j) := by
    rw [← sum_move i a b]
    refine sum_congr rfl fun e he => ?_
    rw [ℓ.weight_update e (by rw [(mem_filter.mp he).2, h])]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  have h2 := hs.2.2 i a
  have h3 := hs.2.2 i b
  have h4 : (lam : ℂ) ≠ 0 := by exact_mod_cast hs.2.1.ne'
  have h5 : (lam : ℂ) * conj (u i a) = lam * conj (u i b) := by
    rw [← h2, ← h3]
    congr 1
  exact (starRingEnd ℂ).injective (mul_left_cancel₀ h4 h5)

end Lettering

end

end Duplex.Law
