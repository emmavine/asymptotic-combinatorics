module

public import BoundedDegree.Local.Boundary.Main

@[expose] public section

/-!
# Proposition XVII with removed vertices: per-site data and the four independent pieces

The vertices of `S` carry the observable `0` and the uniform measure (`dens p 0 0`), so that all
integrals stay on `Fin N`.
-/

namespace BoundedDegree.Local.Core

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Local BoundedDegree.Local.Boundary
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ}

/-- The observable: `ξ(z_v)` on the kept set, `0` on `S`. -/
def xiS (S : Finset (Fin N)) (j a : ℕ) (φ : Fin N → ℝ) (v : Fin N) : ℂ :=
  if v ∈ S then 0 else xi (a / j) j (circ (φ v))

/-- The common measure `Λ` on the kept set. -/
def d0 (S : Finset (Fin N)) (j a : ℕ) (v : Fin N) : ℝ → ℂ :=
  if v ∈ S then dens (a / j) 0 0 else dens (a / j) j a

/-- The measures `Λ_v` for the demands `a - l_v` in `G[C]`. -/
def dB (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (l : Fin N → ℕ) (v : Fin N) : ℝ → ℂ :=
  if v ∈ S then dens (a / j) 0 0 else dens (a / j) (j - rdeg G S v) (a - l v)

/-- The integrand of `𝒲_C(t, x)`. -/
def WSf (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (d : Fin N → ℝ → ℂ) (t x : ℂ)
    (φ : Fin N → ℝ) : ℂ :=
  (∏ v, d v (φ v))
    * exp (x * (∑ v, xiS S j a φ v) - t / (2 * N) * (∑ v, xiS S j a φ v) ^ 2)
    * ∏ e ∈ (GC G S).edgeFinset, (1 + t * edgeW (xiS S j a φ) e / j)

def WS (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (d : Fin N → ℝ → ℂ) (t x : ℂ) : ℂ :=
  ∫ φ, WSf G S j a d t x φ ∂(Measure.pi fun _ => arc)

/-- `J_C(I)` with the measures `Λ_v`. -/
def JS (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (l : Fin N → ℕ) (I : Set ℝ) : ℂ :=
  (Real.sqrt (N / (2 * π)) : ℂ)
    * ∫ x in I, (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * WS G S j a (dB G S j a l) 1 x

/-- `Ŵ_C(t; Λ_x)`. -/
def WhatS (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (x t : ℂ) : ℂ :=
  WS G S j a (d0 S j a) t x / psi j a x ^ Sᶜ.card

/-- The local polynomial of `G[C]`. -/
def StruncS (L : ℕ) (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (x : ℂ) : ℂ :=
  Sᶜ.card * log (psi j a x)
    + ∑ n ∈ range L, iteratedDeriv (n + 1) (fun t => log (WhatS G S j a x t)) 0 / ((n + 1).factorial : ℂ)

/-- The demands allowed in (lp-demands). -/
def Adm (S : Finset (Fin N)) (a : ℕ) (l : Fin N → ℕ) : Prop :=
  (∀ v ∈ S, l v = 0) ∧ (∀ v, l v ≤ a) ∧ ∑ v, l v ≤ a * S.card ∧ Even (∑ v ∈ Sᶜ, (a - l v))

/-! ## The pieces -/

/-- **Piece Z** (§ 7 on `G[C]`, common measure): zero-free disc and logarithm. -/
def ZCore (Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ (K : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
    ∀ G ∈ regs N j, ∀ S : Finset (Fin N), Clean j rho0 G S → ∀ x : ℝ, |x| ≤ c0 →
      ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (Metric.ball 0 ((j : ℝ) ^ tau0)) ∧ F 0 = 0 ∧
        ∀ t ∈ Metric.closedBall (0 : ℂ) ((j : ℝ) ^ tau0), exp (F t) = WhatS G S j a x t ∧ ‖F t‖ ≤ K * N

/-- **Piece P** (Proposition VII.4): the price of replacing `Λ` by the `Λ_v`. -/
def PCore (Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ C ≥ (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
    ∀ G ∈ regs N j, ∀ S : Finset (Fin N), Clean j rho0 G S →
      ∃ M : Fin N → Fin N → ℝ, (∀ u v, M u v = M v u) ∧ (∀ u v, 0 ≤ M u v) ∧ (∀ u, ∑ v, M u v ≤ C) ∧
        (∀ v, M v v ≤ C / j) ∧
        ∀ l : Fin N → ℕ, Adm S a l → ∀ x : ℝ, |x| ≤ c0 →
          ‖WS G S j a (dB G S j a l) 1 x‖ ≤ ‖WS G S j a (d0 S j a) 1 x‖
            * Real.exp (C * (S.card * (1 / (j : ℝ) + |x|)
                + (∑ u, ∑ v, dlt G S a j l u * M u v * dlt G S a j l v) / a + 1 / (N : ℝ) ^ 4))

/-- **Piece V** (Proposition VIII.5): the local polynomial of `G[C]` against that of `G`. -/
def VCore (L Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ C ≥ (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
    ∀ G ∈ regs N j, ∀ S : Finset (Fin N), Clean j rho0 G S → ∀ x : ℝ, |x| ≤ c0 →
      (StruncS L G S j a x).re ≤ (Strunc L G j a x).re + C * (S.card * (1 / (j : ℝ) + x ^ 2 + |x|))

/-- **Piece I** (Proposition XVI.3 and the lower bound of `I₀`). -/
def ICore (L Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∀ C ≥ (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ j a, Range Δ N j a → ∀ G ∈ regs N j,
      Real.exp (-(C' * (N / j + 1))) ≤ I0 L G j a c0 ∧
      ∀ S : Finset (Fin N), (S.card : ℝ) ≤ N * (j : ℝ) ^ (-(60 * rho0)) →
        Real.sqrt (N / (2 * π)) * ∫ x in Set.Icc (-c0) c0,
            Real.exp (-(N * x ^ 2 / 2) + (Strunc L G j a x).re + C * (S.card * (x ^ 2 + |x|)))
          ≤ I0 L G j a c0 * Real.exp (C' * (S.card * (j : ℝ) ^ (-(10 * rho0))))

/-- **Piece K** (XVII.4 to XVII.6): the two zones `x ≈ 0` and `x ≈ -2√a`. -/
def KCore (Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ κ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
    ∀ G ∈ regs N j, ∀ S : Finset (Fin N), Clean j rho0 G S → ∀ l : Fin N → ℕ, Adm S a l →
      ‖JS G S j a l Set.univ - 2 * JS G S j a l (Set.Icc (-c0) c0)‖ ≤ Real.exp (-(κ * N))

end

end BoundedDegree.Local.Core
