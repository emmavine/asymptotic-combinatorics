module

public import ProperPlex.Flows.Statement
public import ProperPlex.Final.Existence

@[expose] public section

namespace ProperPlex.Flows

open Finset

variable {n ρ a s : ℕ} {B : System n}

noncomputable section

def nearHalf (ρ k : ℕ) : Prop := ρ ≤ 2*k + 9 ∧ 2*k ≤ ρ + 9

theorem nearHalf.dense {k : ℕ} (h : nearHalf ρ k) (hr : 18 ≤ ρ) : Dense (1/4) ρ k := by
  obtain ⟨hl,hu⟩ := h
  have ha : (ρ : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (show ρ ≤ 4*k by omega)
  have hb : 4 * (k : ℝ) ≤ 3 * ρ := by exact_mod_cast (show 4*k ≤ 3*ρ by omega)
  constructor <;> linarith

theorem choose_degrees (h : 3 ∣ ρ * n) (hr : 18 ≤ ρ) :
    ∃ a s : ℕ, a + 3*s = 2*ρ ∧ nearHalf ρ a ∧ nearHalf ρ s ∧
      steinerOK n a ∧ steinerOK n s := by
  let s := 3 * ((ρ+3)/6)
  let a := 2*ρ - 3*s
  have he : a + 3*s = 2*ρ := by dsimp [a,s]; omega
  have hd : 3 ∣ s * n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hx : 3 ∣ a * n := by
    have hu := dvd_mul_of_dvd_right hd 3
    have hv : 3 ∣ 2 * (ρ*n) := dvd_mul_of_dvd_right h 2
    rw [← mul_assoc, ← he, add_mul, mul_assoc 3] at hv
    exact (Nat.dvd_add_iff_left hu).mpr hv
  refine ⟨a,s,he,?_,?_,hx,hd⟩ <;> unfold nearHalf <;> dsimp [a,s] <;> omega

/-- Only continuity at the centre is needed, with a threshold independent of the order. -/
theorem entropy_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, ∀ ρ ≥ r, ∀ k, nearHalf ρ k → Real.log 2 - ε ≤ binaryEntropy ρ k := by
  let H : ℝ → ℝ := fun x => -(x * Real.log x + (1-x) * Real.log (1-x))
  have hc : ContinuousAt H (1/2) := by
    have hu : ContinuousAt (fun x : ℝ => 1-x) (1/2) := continuousAt_const.sub continuousAt_id
    have hx : ContinuousAt (fun x : ℝ => x) (1/2) := continuousAt_id
    exact ((hx.mul (hx.log (by norm_num))).add
      (hu.mul (hu.log (by norm_num)))).neg
  have he : H (1/2) = Real.log 2 := by
    dsimp [H]
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, one_div, Real.log_inv]
    ring
  obtain ⟨δ,hδ,ha⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (9 / δ)
  refine ⟨r, fun ρ hρ k hk => ?_⟩
  have ht := (div_lt_iff₀ hδ).mp (hr.trans_le (Nat.cast_le.mpr hρ))
  have hp : (0 : ℝ) < ρ := pos_of_mul_pos_left (show 0 < (ρ : ℝ) * δ by linarith) hδ.le
  have h₁ : (ρ : ℝ) ≤ 2*k + 9 := by exact_mod_cast hk.1
  have h₂ : 2*(k : ℝ) ≤ ρ + 9 := by exact_mod_cast hk.2
  have hb : dist ((k : ℝ)/ρ) (1/2) < δ := by
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith
  have h := ha hb
  rw [Real.dist_eq, he, abs_lt] at h
  change _ ≤ H ((k : ℝ)/ρ)
  linarith [h.1]

end

end ProperPlex.Flows
