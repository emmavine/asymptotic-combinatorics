module

public import Duplex.Closure.Fields

@[expose] public section

/-!
# The second closure has no direction

A phase `χ` is exact on the domain `D` of the second closure, and has on a larger domain `D₁` a small lift whose projection is
not zero. If a projection of the list on `D` were not zero, the combinations of the corresponding phase with `χ` would give
too many phases: the projection on `D` separates the multiples of the first one, the projection on `D₁` those of `χ`.
-/

namespace Duplex.Closure
open Finset ProperPlex Duplex.Dense Duplex.Lattice Scales

noncomputable section

variable {n : ℕ} {L : Square n} {D D₁ : Finset (Cell n)} {act act₁ hot : Finset (Letter n)} {ρ ρ₁ : Cell n → ℝ} {g g₁ : ℝ}
  {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p J : ℕ} {cut m r T ε M η Q a τ c σ ω : ℝ} {χ : Phase n} {w : Cell n → ℝ}

theorem Closed.zero_of_second (h : Closed L act D ρ g hot ε cut T m r φ δ p) (h₁ : Duplex.Dense L act₁ D₁ ρ₁ g₁)
    (hJ : 0 < J) (hε : (10 ^ 13 * J * ε) ^ J * n ≤ 1) (hχ : ∀ e ∈ D, cellSum (latin L) χ e = 0) (hw : Lift L D₁ M χ w)
    (hw0 : proj L act₁ D₁ w ≠ 0) (hM : 0 ≤ M) {N₁ N₂ : ℕ} (hN : 8 * 12 ^ J * (n : ℝ) < N₁ * N₂) (h1 : N₁ * cut ≤ 1 / 100)
    (h2 : N₁ * cut ≤ ε) (h3 : N₂ * M ≤ 1 / 100) : Zero L act D δ p := by
  refine zero_of_units fun j hj => by_contra fun h0 => ?_
  have hl := h.chain.lift j hj
  have hc := h.cut_nonneg
  let Θ (x : Fin N₁ × Fin N₂) : Phase n := ((x.1 : ℕ) : ℤ) • φ j + ((x.2 : ℕ) : ℤ) • χ
  have h4 (x : Fin N₁ × Fin N₂) : IsLift L D (Θ x) ((((x.1 : ℕ) : ℤ) : ℝ) • δ j) := by
    have h5 := ((IsLift.of_lift hl).zsmul ((x.1 : ℕ) : ℤ)).add ((IsLift.of_lift (Lift.zero hχ)).zsmul ((x.2 : ℕ) : ℤ))
    rwa [smul_zero, add_zero] at h5
  have h5 (x : Fin N₁ × Fin N₂) : ∀ e ∈ D, |((((x.1 : ℕ) : ℤ) : ℝ) • δ j) e| ≤ N₁ * cut := fun e he => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    refine mul_le_mul ?_ (hl.le e he) (abs_nonneg _) (Nat.cast_nonneg _)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast x.1.2.le
  have h6 := h.isHot.card_le_family Θ (fun x => (h4 x).cost_le.trans ((norm₁_le_card (by positivity) (h5 x)).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)))) (fun x y hxy hn => hxy ?_) hJ hε
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h6
    push_cast at h6
    linarith
  have h7 := h.dense.proj_eq_of_near ((h4 x).small fun e he => (h5 x e he).trans h1) ((h4 y).small fun e he => (h5 y e he).trans h1)
    hn
  have h8 : x.1 = y.1 := by
    rw [map_smul, map_smul, ← sub_eq_zero, ← sub_smul] at h7
    have h9 := (smul_eq_zero.mp h7).resolve_right h0
    exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h9)
  refine Prod.ext h8 (by_contra fun h9 => ?_)
  have h10 : Θ x - Θ y = (((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ)) • χ := by
    simp only [Θ, h8, sub_smul]
    abel
  rw [h10] at hn
  refine h₁.not_near_of_proj_ne (((IsLift.of_lift hw).zsmul _).small fun e he => ?_) ?_ hn
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    refine le_trans (mul_le_mul ?_ (hw.le e he) (abs_nonneg _) (Nat.cast_nonneg N₂)) h3
    have h11 : |((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ)| ≤ N₂ := abs_le.mpr ⟨by have := y.2.2; omega, by have := x.2.2; omega⟩
    exact_mod_cast h11
  · rw [map_smul]
    refine smul_ne_zero ?_ hw0
    intro h11
    have h12 : ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ) = 0 := by exact_mod_cast h11
    exact h9 (Fin.ext (by omega))

/-- **Second use.** With the cut `n ^ (-0.52)`, and a phase exact on the core with values at most `n ^ (-0.56)` on a larger
domain, there is no direction, and exact phases extend. -/
theorem second_alternative {K : Core L} (o : Output L K.act K.H K.ref hot 0.52 τ c φ δ p) (hL : Large η Q n)
    (hr : Range η Q 0.52 τ c J) (hb : K.Base σ) (hσ : η ≤ σ) (hω : ω / 300 ≤ τ) (h₁ : Duplex.Dense L act₁ D₁ ρ₁ g₁)
    (hχ : ∀ e ∈ K.H, cellSum (latin L) χ e = 0) (hw : Lift L D₁ (n ^ᵣ (-0.56)) χ w) (hw0 : proj L act₁ D₁ w ≠ 0) :
    K.Extends ∧ K.NoDirection ω := by
  have hη := hr.eta
  have hη0 := hL.eta
  have hQ := hr.const
  have hc := hr.gain_le
  refine o.of_zero hL hr hb hσ hω ?_
  have hc1 : n ^ᵣ (-0.009) ≤ 1 / 100 := (hL.le_inv_const (C := 100) (by linarith) (by norm_num) (by linarith)).trans_eq
    (by norm_num)
  have h1 : (⌊n ^ᵣ 0.51⌋₊ : ℝ) * n ^ᵣ (-0.52) ≤ n ^ᵣ (-0.009) :=
    hL.le_mul (hL.le_floor le_rfl (hL.pos _).le le_rfl) le_rfl (hL.pos _).le (by norm_num)
  have h2 : (⌊n ^ᵣ 0.55⌋₊ : ℝ) * n ^ᵣ (-0.56) ≤ n ^ᵣ (-0.009) :=
    hL.le_mul (hL.le_floor le_rfl (hL.pos _).le le_rfl) le_rfl (hL.pos _).le (by norm_num)
  refine o.closed.zero_of_second h₁ hr.J_pos (steps_ok hL hr.steps hr.gain) hχ hw hw0 (hL.pos _).le (N₁ := ⌊n ^ᵣ 0.51⌋₊)
    (N₂ := ⌊n ^ᵣ 0.55⌋₊) ?_ (h1.trans hc1) (h1.trans (hL.mono (by linarith))) (h2.trans hc1)
  have h3 : n ^ᵣ 1.05 ≤ (⌊n ^ᵣ 0.51⌋₊ : ℝ) * ⌊n ^ᵣ 0.55⌋₊ :=
    hL.ge_mul (hL.ge_floor (c := 0.505) le_rfl (by linarith) (by linarith)) (hL.ge_floor (c := 0.545) le_rfl (by linarith)
      (by linarith)) (by norm_num)
  have h4 := hL.absorb (a := 1) (b := 1 + η) hr.words le_rfl
  have h5 := hL.absorb (a := 1 + η) (b := 1.05) (C := 2) (by linarith) (by linarith)
  have h6 := hL.pos (1 + η)
  rw [← hL.self] at h4
  linarith

end

end Duplex.Closure
