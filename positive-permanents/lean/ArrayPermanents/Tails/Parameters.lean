module

public import ArrayPermanents.Charges.Sum

@[expose] public section

/-! Small constants and the normalized geometric estimate. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings Real Bundles Multi Layers Profiles Charges
open SteinerMatchings.Budget (damp)

namespace Tails

variable {d n k j l N r p : ℕ} {w : Weights d n} {u : Bundle d n}
    {β H τ C α t η δ : ℝ}

theorem choose_small (d : ℕ) (hH : 1 ≤ H) :
    ∃ η : ℝ, 0 < η ∧ ∀ β τ : ℝ, β ≤ η → τ ≤ η → Scalar.Ready d H β τ := by
  let A := 128 * (d:ℝ) * H^6
  let B := ((2:ℝ)^d * H^6)^2 * 2
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  let η := (16+A+B)⁻¹
  have hp : 0 < η := by unfold η; positivity
  have hx : (16+A+B)*η = 1 := mul_inv_cancel₀ (by positivity)
  have he (x y : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 16+A+B) (hy : y ≤ η) : x*y ≤ 1 :=
    (mul_le_mul_of_nonneg_left hy hx₁).trans
      ((mul_le_mul_of_nonneg_right hx₂ hp.le).trans_eq hx)
  refine ⟨η,hp,?_⟩
  intro b z hb' hz
  refine ⟨hH,?_,?_,?_⟩
  · linarith [he 16 b (by norm_num) (by linarith) hb']
  · rw [← mul_assoc]
    exact he A b ha (by linarith) hb'
  · unfold Matrices.Faint
    rw [← mul_assoc]
    exact he B z hb (by linarith) hz

theorem choose_width (hd : 4 ≤ d) (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ ∀ α, 0 < α → α ≤ a →
      ∀ n N : ℕ, 0 < n → N ≤ d*⌊α*(n:ℝ)⌋₊ → Scalar.scale d 0 n N ≤ t := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨t^2/((d:ℝ)*d),by positivity,?_⟩
  intro α hα he n N hn hN
  have hf : (N:ℝ) ≤ d * (⌊α*(n:ℝ)⌋₊:ℝ) := by exact_mod_cast hN
  have hx := hf.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hp.le)
  rw [Scalar.scale,Nat.add_zero,Real.sqrt_le_iff]
  refine ⟨ht.le,?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hu := (le_div_iff₀ (by positivity)).mp he
  refine (mul_le_mul_of_nonneg_left hx hp.le).trans ?_
  convert mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) n) using 1
  ring

theorem estimate (g : Valid w u (j+d*(n-k)) β H) (hk : k ≤ n) (l : ℕ) :
    ‖orderTerm w u k l j‖ ≤
      (orderCost d / H)^j * (orderCost d * β)^(d*(n-k)) * damp d n (loss w u) := by
  have hh : 0 < H := zero_lt_one.trans_le g.ready.one
  apply (mul_le_mul_iff_right₀ (pow_pos hh j)).mp
  refine (g.sum hk l).trans_eq ?_
  rw [div_pow,pow_add (orderCost _),mul_pow (orderCost _)]
  field_simp

end Tails

end

end ArrayPermanents
