module

public import ProperPlex.Selection.Adjustment

@[expose] public section

namespace ProperPlex.Probabilities
open Finset

noncomputable section

open Selection
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r k : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ} {D G : Finset E} {s : Stage V E r}
  {p W : E → ℝ} {φ η : V → ℝ} {δ ε : E → ℝ}

/-- The probability-weighted phase agrees with the prescribed
vertex total up to a stated error in turns. -/
def Fits (p : E → ℝ) (k : ℕ) (φ : V → ℝ) (δ : E → ℝ) (t : ℝ) : Prop :=
  turnDist ((∑ e, p e * δ e) - k * ∑ v, φ v) ≤ t

namespace Fits

variable {t u : ℝ}

theorem mono (h : Fits p k φ δ t) (ht : t ≤ u) : Fits p k φ δ u := le_trans h ht

theorem sub (h : Fits p k φ δ t) (g : Fits p k η ε u) :
    Fits p k (φ - η) (δ - ε) (t + u) := by
  unfold Fits
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [sub_sub_sub_comm]
  exact (turnDist_sub_le _ _).trans (add_le_add h g)

theorem sum {ι : Type} (I : Finset ι) {θ : ι → V → ℝ} {d : ι → E → ℝ}
    (h : ∀ i ∈ I, Fits p k (θ i) (d i) t) :
    Fits p k (∑ i ∈ I, θ i) (∑ i ∈ I, d i) (I.card * t) := by
  unfold Fits
  simp only [Finset.sum_apply,mul_sum]
  rw [sum_comm (t := I), sum_comm (s := (univ : Finset V)), ← sum_sub_distrib]
  apply (turnDist_sum_le _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => by simpa only [Fits,mul_sum] using h i hi

theorem elementary {θ : Fin r → V → ℝ} {d : Fin r → E → ℝ}
    (h : Matched A G q w k r θ d W n) (i : Fin r) :
    Fits (meanWeight A q w k G + W) k (θ i) (d i)
      (8 * ((r : ℝ)^3)^2 / (n : ℝ)^20) := by
  obtain ⟨z,hz⟩ := h i
  apply (turnDist_le_sub _ z).trans
  simp only [Pi.add_apply,add_mul,sum_add_distrib]
  rw [show (∑ e, meanWeight A q w k G e * d i e) + (∑ e, W e * d i e) -
      k * (∑ v, θ i v) = (∑ e, W e * d i e) - target A q w k G θ d i by
    unfold target
    ring]
  exact hz

theorem congr (h : Fits p k φ δ t)
    (ht : Turns ((k : ℝ) * ∑ v, η v) (k * ∑ v, φ v))
    (he : ∀ e, p e * ε e = p e * δ e) : Fits p k η ε t := by
  unfold Fits
  rw [sum_congr rfl fun e _ => he e, ((Turns.refl _).sub ht).turnDist_eq]
  exact h

theorem shift (h : Fits p k φ δ t) (hp : ∀ v, starSum A p v = (k : ℝ)) (ξ : V → ℝ) :
    Fits p k (φ + ξ) (δ + cellSum A ξ) t := by
  have he : ∑ e, p e * cellSum A ξ e = (k : ℝ) * ∑ v, ξ v := by
    simp only [cellSum,mul_sum]
    rw [← swap_stars A (fun e v => p e * ξ v)]
    apply sum_congr rfl
    intro v _
    rw [← sum_mul, show ∑ e ∈ star A v, p e = (k : ℝ) from hp v]
  unfold Fits
  simp only [Pi.add_apply,mul_add,sum_add_distrib,he,add_sub_add_right_eq_sub]
  exact h

end Fits

end

end ProperPlex.Probabilities
