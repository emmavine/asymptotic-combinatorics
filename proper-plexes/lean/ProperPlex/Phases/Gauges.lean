module

public import ProperPlex.Phases.Bounds
import Mathlib.Tactic.Ring

/-! # The real representatives of the two gauge groups -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset

/-- Common constant for the proximity and correlation bounds. -/
def phaseC : ℝ := 10 ^ 6

/-- Common small constant for the energy thresholds. -/
def phasec : ℝ := 1 / 10 ^ 12

def phaseOrder : ℕ := 10 ^ 9

theorem phaseC_pos : 0 < phaseC := by norm_num [phaseC]
theorem phasec_pos : 0 < phasec := by norm_num [phasec]

variable {n : ℕ}

/-- A gauge on a Latin square is constant on each of the three types.
The sum of its three constant representatives is an integer. -/
def latinGauges (L : Square n) : Gauges (latin L) (latinOK n) where
  mem γ := ∃ β : Fin 3 → ℝ, Turns (∑ i, β i) 0 ∧ ∀ i x, γ (i, x) = β i
  zero := ⟨0, by simp; exact Turns.refl _, fun _ _ => rfl⟩
  add := by
    rintro γ δ ⟨β, hb, hγ⟩ ⟨α, ha, hδ⟩
    refine ⟨β + α, ?_, ?_⟩
    · simpa [sum_add_distrib] using hb.add ha
    · intro i x
      simp only [Pi.add_apply, hγ, hδ]
  neg := by
    rintro γ ⟨β, hb, hγ⟩
    refine ⟨-β, ?_, fun i x => by simp [hγ]⟩
    simpa [sum_neg_distrib] using (Turns.refl 0).sub hb
  cell := by
    rintro γ ⟨β, hb, hγ⟩ e
    rw [latin_sum, hγ, hγ, hγ]
    rwa [Fin.sum_univ_three] at hb
  total := by
    rintro γ ⟨β, hb, hγ⟩ k _
    rw [Fintype.sum_prod_type]
    simp_rw [hγ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    simpa only [mul_zero] using (hb.mul_nat n).mul_nat k

theorem latinGauges_mem (L : Square n) (γ : Fin 3 × Fin n → ℝ) :
    (latinGauges L).mem γ ↔
      ∃ β : Fin 3 → ℝ, Turns (∑ i, β i) 0 ∧ ∀ i x, γ (i, x) = β i := Iff.rfl

/-- A Steiner gauge is constant, and three times that constant is integral. -/
def steinerGauges {B : System n} (hB : IsSteiner B) :
    Gauges (steiner B) (steinerOK n) where
  mem γ := ∃ β : ℝ, Turns (3 * β) 0 ∧ ∀ v, γ v = β
  zero := ⟨0, by rw [mul_zero], fun _ => rfl⟩
  add := by
    rintro γ δ ⟨β, hb, hγ⟩ ⟨α, ha, hδ⟩
    exact ⟨β + α, by simpa [mul_add] using hb.add ha, fun v => by simp [hγ, hδ]⟩
  neg := by
    rintro γ ⟨β, hb, hγ⟩
    exact ⟨-β, by simpa using (Turns.refl 0).sub hb, fun v => by simp [hγ]⟩
  cell := by
    rintro γ ⟨β, hb, hγ⟩ e
    unfold cellSum
    simp_rw [hγ, sum_const, triples.steiner_card hB e, nsmul_eq_mul, Nat.cast_ofNat]
    exact hb
  total := by
    rintro γ ⟨β, hb, hγ⟩ k hk
    obtain ⟨m, hm⟩ := hk
    simp_rw [hγ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← Nat.cast_mul, hm, Nat.cast_mul, Nat.cast_ofNat,
      mul_comm (3 : ℝ) (m : ℝ), mul_assoc]
    simpa only [mul_zero] using hb.mul_nat m

theorem steinerGauges_mem {B : System n} (hB : IsSteiner B) (γ : Fin n → ℝ) :
    (steinerGauges hB).mem γ ↔ ∃ β : ℝ, Turns (3 * β) 0 ∧ ∀ v, γ v = β := Iff.rfl

variable {V E : Type} [Fintype V] [Fintype E] {A : E → Finset V} {ok : ℕ → Prop}
  (Γ : Gauges A ok) {γ : V → ℝ}

theorem Gauges.energy_add (hγ : Γ.mem γ) (θ : V → ℝ) :
    energy A (θ + γ) = energy A θ := by
  refine sum_congr rfl fun e _ => ?_
  have h : Turns (cellSum A (θ + γ) e) (cellSum A θ e) := by
    simpa [cellSum, sum_add_distrib] using (Turns.refl (cellSum A θ e)).add (Γ.cell hγ e)
  rw [h.turnDist_eq]

theorem Gauges.energy_sub (hγ : Γ.mem γ) (θ : V → ℝ) :
    energy A (θ - γ) = energy A θ := by
  rw [sub_eq_add_neg, Γ.energy_add (Γ.neg hγ)]

end ProperPlex

end
