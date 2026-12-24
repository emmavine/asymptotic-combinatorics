module

public import TwoFactorizations.ZeroFreeReduction
public import OneFactorizations.ClusterExpansion.RookDisc

/-!
# `ZeroFreeDisc`: three independent statements and the reduction

`W_G(t)` is a Gaussian moment in an auxiliary variable `s` of a polynomial `Q_t(s²)`, and on `‖x‖ ≥ N/2`
(`x = s²`), `Q_t(x) = ((x-1)/2)^N R_t(x)` with `R_t` given by a tilted Gaussian expectation with a second,
"double edge" field.

* `IdentityStep` (a): the exact identity;
* `ClusterStep` (b): `R_t = exp F` with `F` holomorphic and `‖F‖ ≤ δ N`;
* `SaddleStep` (c): the Gaussian moment of such a polynomial does not vanish. It does not mention graphs.
-/

@[expose] public section

namespace TwoFactorizations

open Finset Filter Polynomial
open OneFactorizations (regs Ymat)
open OneFactorizations.ClusterExpansion (haf E mom gs ind)
open scoped Classical Topology Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

/-- `E[Q(s²)]` for a standard Gaussian `s`. -/
def gaussMoment (Q : ℂ[X]) : ℂ := Q.sum fun k c => c * ((2 * k - 1).doubleFactorial : ℂ)

/-- `λ = (1 + 1/x) / 2`. -/
def lam (x : ℂ) : ℂ := (1 + x⁻¹) / 2

/-- The coefficients of `exp(-w + λ w²/2)`. -/
def hseq (l : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -1
  | m + 2 => (-hseq l (m + 1) + l * hseq l m) / (m + 2)

/-- The coefficients of `(1 + w + (1 - 1/x) w²/4) exp(-w + λ w²/2)`; this is `1 + O(w³)`. -/
def useq (x : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => hseq (lam x) 1 + hseq (lam x) 0
  | m + 2 => hseq (lam x) (m + 2) + hseq (lam x) (m + 1) + (1 - x⁻¹) / 4 * hseq (lam x) m

/-- The site functions, rescaled by `√λ`. -/
def uu (x : ℂ) (m : ℕ) : ℂ := useq x m / (lam x ^ (1 / 2 : ℂ)) ^ m

def hh2 (x : ℂ) (m : ℕ) : ℂ := hseq (lam x) m / (lam x ^ (1 / 2 : ℂ)) ^ m

/-- The covariance of the first field before the tilt: `λ Ω = 2(x+1)/(x-1)² t Y`. -/
def Wmat (G : SimpleGraph (Fin N)) (p : ℝ) (t x : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => 2 * (x + 1) / (x - 1) ^ 2 * t * (Ymat G p a b : ℂ)

/-- The tilted covariance `W (1 + W)⁻¹`, symmetrised (it is symmetric when `1 + W` is invertible). -/
def Gam (G : SimpleGraph (Fin N)) (p : ℝ) (t x : ℂ) : Fin N → Fin N → ℂ := fun a b =>
  ((Ring.inverse (1 + Wmat G p t x) * Wmat G p t x) a b +
    (Ring.inverse (1 + Wmat G p t x) * Wmat G p t x) b a) / 2

/-- The covariance of the second field, which removes the double edges. -/
def Cmat (G : SimpleGraph (Fin N)) (p : ℝ) (t x : ℂ) : Fin N → Fin N → ℂ := fun a b =>
  if a = b then 0 else -(2 / (x - 1) ^ 2) * (1 + t * (Ymat G p a b : ℂ)) ^ 2

/-- The site functions: `h` on `S`, `u` on `T \ S`, the constant `1` elsewhere. -/
def phi2 (u h : ℕ → ℂ) (T S : Finset (Fin N)) : Fin N → ℕ → ℂ :=
  fun a => if a ∈ S then h else if a ∈ T then u else Pi.single 0 1

/-- `E ∏_{a ∈ T} (u(ξ_a) + ζ_a h(ξ_a))`, after Wick's theorem in `ζ`. -/
def Xi2 (Γ C : Fin N → Fin N → ℂ) (u h : ℕ → ℂ) (T : Finset (Fin N)) : ℂ :=
  ∑ S ∈ T.powerset, haf C (ind S) * E Γ (phi2 u h T S)

/-- `R_t(x)`: the determinant factor times the two-field expectation. -/
def Rfun (G : SimpleGraph (Fin N)) (p : ℝ) (t x : ℂ) : ℂ :=
  mom (fun a b => Wmat G p t x a b) gs 0 * Xi2 (Gam G p t x) (Cmat G p t x) (uu x) (hh2 x) univ

/-- The radius exponent. -/
def etaZ : ℝ := 1 / 100000

/-- (a) The exact identity. -/
def IdentityStep : Prop :=
  ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs (2 * n + 1) (2 * j), NormBound 2 n j G →
    ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ etaZ → ∃ Q : ℂ[X],
      aeval t (Wpoly G (pdens n j)) = ((regs (2 * n + 1) 2).card : ℂ)⁻¹ * gaussMoment Q ∧
      ∀ x : ℂ, ((2 * n + 1 : ℕ) : ℝ) / 2 ≤ ‖x‖ →
        Q.eval x = ((x - 1) / 2) ^ (2 * n + 1) * Rfun G (pdens n j) t x

/-- (b) The two-field cluster estimate. -/
def ClusterStep : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs (2 * n + 1) (2 * j),
    NormBound 2 n j G → ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ etaZ → ∃ F : ℂ → ℂ,
      ∀ x : ℂ, ((2 * n + 1 : ℕ) : ℝ) / 2 ≤ ‖x‖ → DifferentiableAt ℂ F x ∧
        Rfun G (pdens n j) t x = Complex.exp (F x) ∧ ‖F x‖ ≤ δ * (2 * n + 1 : ℕ)

/-- (c) The saddle point in `s`. -/
def SaddleStep : Prop :=
  ∃ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ (Q : ℂ[X]) (F : ℂ → ℂ),
    (∀ x : ℂ, (N : ℝ) / 2 ≤ ‖x‖ → DifferentiableAt ℂ F x ∧
      Q.eval x = ((x - 1) / 2) ^ N * Complex.exp (F x) ∧ ‖F x‖ ≤ δ * N) →
    gaussMoment Q ≠ 0

theorem zeroFreeDisc_of_three (ha : IdentityStep) (hb : ClusterStep) (hc : SaddleStep) :
    ZeroFreeDisc := by
  obtain ⟨δ, hδ, hc⟩ := hc
  have hN : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp; omega) tendsto_id
  refine ⟨etaZ, by norm_num [etaZ], ?_⟩
  filter_upwards [ha, hb δ hδ, hN.eventually hc, eventually_gt_atTop 0] with n h1 h2 h3 hn0 j hj hjn G hG hNB t ht
  obtain ⟨Q, hQ, hQx⟩ := h1 j hj hjn G hG hNB t ht
  obtain ⟨F, hF⟩ := h2 j hj hjn G hG hNB t ht
  have h0 : gaussMoment Q ≠ 0 := h3 Q F fun x hx =>
    ⟨(hF x hx).1, by rw [hQx x hx, (hF x hx).2.1], (hF x hx).2.2⟩
  rw [hQ]
  refine mul_ne_zero (inv_ne_zero ?_) h0
  have : (regs (2 * n + 1) 2).Nonempty := by simpa using regs_nonempty (n := n) (j := 1) hn0
  exact_mod_cast this.card_pos.ne'

end

end TwoFactorizations
