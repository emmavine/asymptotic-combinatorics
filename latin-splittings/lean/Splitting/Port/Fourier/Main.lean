module

/- Adapted from ProperPlex/Fourier/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Fourier.Expansion
public import Splitting.Port.Fourier.Gauge

/-! # Exact finite Fourier inversion for the mass of ordered partitions -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m M ρ : ℕ} [NeZero M] {A : E → Finset V} {k : Fin m → ℕ}

/-- Working modulus for the grid estimates. -/
def modulus (n : ℕ) : ℕ := 3 * n ^ 100

instance (n : ℕ) [NeZero n] : NeZero (modulus n) :=
  ⟨by unfold modulus; have hn := NeZero.pos n; positivity⟩

theorem modulus_gt {n : ℕ} (hn : 0 < n) (hρ : ρ ≤ n) : ρ < modulus n := by
  have h := Nat.le_self_pow (by decide : 100 ≠ 0) n
  unfold modulus
  omega

theorem three_dvd_modulus (n : ℕ) : 3 ∣ modulus n := dvd_mul_right _ _

@[simp] theorem free_card (b : Fin m) : Fintype.card (Free b) = m - 1 := by
  change Fintype.card {i : Fin m // ¬i = b} = _
  rw [Fintype.card_subtype_compl]
  simp

theorem domain_card (b : Fin m) (V : Type) [Fintype V] [DecidableEq V]
    (M : ℕ) [NeZero M] :
    Fintype.card (Domain b V M) = M ^ ((m - 1) * Fintype.card V) := by
  rw [Fintype.card_fun, Fintype.card_prod, free_card, ZMod.card]

theorem domain_pos (b : Fin m) (V : Type) [Fintype V] [DecidableEq V]
    (M : ℕ) [NeZero M] : 0 < (Fintype.card (Domain b V M) : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Domain b V M))

theorem character_sum (hreg : regular A ρ) (hk : ∑ i, k i = ρ) (hM : ρ < M)
    (b : Fin m) (c : E → Fin m) :
    (∑ a : Domain b V M, ZMod.stdAddChar (pairing a (gridPoint M (gap A k b c)))) =
      if Partition A k c then (Fintype.card (Domain b V M) : ℂ) else 0 := by
  have he := grid_zero_iff hreg hk hM b c
  by_cases hc : Partition A k c
  · rw [if_pos hc, he.mpr hc]
    simp [pairing, AddChar.map_zero_eq_one]
  · rw [if_neg hc]
    exact orthogonal _ (fun h => hc (he.mp h))

/-- The unnormalized sum equals the grid size times the partition mass. -/
theorem sum_integrand (hreg : regular A ρ) (hk : ∑ i, k i = ρ) (hM : ρ < M)
    (b : Fin m) (p : E → Fin m → ℝ) :
    (∑ a : Domain b V M, integrand A k p (angles a)) =
      (Fintype.card (Domain b V M) : ℂ) * (mass A k p : ℂ) := by
  simp_rw [expansion]
  rw [sum_comm, mass, sum_filter, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum, character_sum hreg hk hM]
  by_cases hc : Partition A k c <;> simp [hc, mul_comm]

theorem sum_integrand_re (hreg : regular A ρ) (hk : ∑ i, k i = ρ) (hM : ρ < M)
    (b : Fin m) (p : E → Fin m → ℝ) :
    (∑ a : Domain b V M, (integrand A k p (angles a)).re) =
      Fintype.card (Domain b V M) * mass A k p := by
  rw [← Complex.re_sum, sum_integrand hreg hk hM]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

/-- Finite Fourier inversion. A real formula avoids further complex coercions. -/
theorem inversion (hreg : regular A ρ) (hk : ∑ i, k i = ρ) (hM : ρ < M)
    (b : Fin m) (p : E → Fin m → ℝ) :
    mass A k p = (∑ a : Domain b V M, (integrand A k p (angles a)).re) /
      Fintype.card (Domain b V M) := by
  rw [eq_div_iff (domain_pos b V M).ne', sum_integrand_re hreg hk hM, mul_comm]

/-- It suffices to bound the unnormalized real sum. -/
theorem le_mass_iff (hreg : regular A ρ) (hk : ∑ i, k i = ρ) (hM : ρ < M)
    (b : Fin m) (p : E → Fin m → ℝ) (t : ℝ) :
    t ≤ mass A k p ↔ t * Fintype.card (Domain b V M) ≤
      ∑ a : Domain b V M, (integrand A k p (angles a)).re := by
  rw [inversion hreg hk hM b p, le_div_iff₀ (domain_pos b V M)]

end ProperPlex.Fourier

end
