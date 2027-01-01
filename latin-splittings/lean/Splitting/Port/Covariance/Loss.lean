module

/- Adapted from ProperPlex/Covariance/Loss.lean of the library ProperPlex. -/

public import Splitting.Port.Covariance.Penalty

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

theorem inactive_star (ht : triples A) (hl : LinearTriples A) (X : Finset V) (z : V → ℝ) :
    ∑ e ∈ univ \ active A X, ∑ v ∈ A e, z v ^ 2 ≤ X.card * ∑ v, z v ^ 2 := by
  rw [swap_incidence A _ (fun _ v => z v ^ 2),mul_sum]
  apply sum_le_sum
  intro v _
  rw [show (univ \ active A X).filter (fun e => v ∈ A e) = star A v \ active A X
      by ext; simp [and_comm], sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast linear_star_loss ht hl X v) (sq_nonneg _)

theorem inactive_energy (ht : triples A) (hl : LinearTriples A) (X : Finset V) (z : V → ℝ) :
    ∑ e ∈ univ \ active A X, cellSum A z e ^ 2 ≤ 3 * X.card * ∑ v, z v ^ 2 := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (inactive_star ht hl X z)
    (by norm_num : (0 : ℝ) ≤ 3))
  rw [Finset.mul_sum]
  exact sum_le_sum fun e _ => by simpa [ht e,cellSum] using sum_sq_bound (A e) z

theorem scalar_lower (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G) (z : V → ℝ) :
    (n : ℝ)/8 * (∑ v, z v ^ 2) ≤
      (∑ e ∈ active A X, cellSum A z e ^ 2) + penalty A q w z z := by
  have hn : 12 ≤ n := (show 12 ≤ r by have := hs.large; omega).trans hs.r_le
  have hq : n ≤ 4*q := by have := hg.degree_lo; have := hg.q_lo; omega
  have hx : 24 * X.card ≤ n :=
    (Nat.mul_le_mul_left _ hc.letters).trans
      (hs.pow_budget (by have := hs.large; omega) (by decide))
  have he : (n : ℝ)/8 + 3*X.card ≤ q := by
    have hq' : (n : ℝ) ≤ 4*q := by exact_mod_cast hq
    have hx' : 24*(X.card : ℝ) ≤ n := by exact_mod_cast hx
    linarith
  have hm := mul_le_mul_of_nonneg_right he
    (show 0 ≤ ∑ v, z v ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
  have hl := inactive_energy hg.three hg.linear X z
  have hv : 0 ≤ (w : ℝ) / 3 * (∑ v, z v) * (∑ v, z v) := by
    rw [mul_assoc, ← pow_two]
    positivity
  have ht := penalty_eq A q w z z
  simp only [← pow_two] at ht
  rw [← sum_sdiff (subset_univ (active A X)) (f := fun e => cellSum A z e ^ 2)] at ht
  linarith only [hm,ht,hv,hl]

theorem scalar_nonneg (hg : Geometry A n ρ q w) (hs : Scale n r) (z : V → ℝ) :
    0 ≤ penalty A q w z z := by
  have hn : 12 ≤ n := (show 12 ≤ r by have := hs.large; omega).trans hs.r_le
  have hq : 0 < q := by have := hg.degree_lo; have := hg.q_lo; omega
  exact penalty_nonneg hg.three hg.reg (hg.degree_pos hs.n_pos) hg.law hq z

end

end ProperPlex.Covariance
