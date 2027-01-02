module

public import Duplex.Transfer.Principal
public import Duplex.Selection.Spread

@[expose] public section

/-!
# The moment of the density along the direction of the core

`Tuning` is the only property of the two cases of the core which the next parts use: for each small number `β` there is a density whose
weights on the principal domain reproduce the sums of a centre, up to `β` times the linear form `measure`.
-/

namespace Duplex.Transfer
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n}

/-- Densities for a centre `f`. The function `direction K P h` is the projection of the direction of the core. -/
def Tuning (K : Core L) (P : Pop n) (E : Exps) (h : Cell n → ℝ) (f : Cell n) : Prop :=
  ∀ β : ℝ, |β| ≤ n ^ᵣ (-E.l) → ∃ ρ, Density L K.act K.H ρ ∧ (∀ e ∈ K.H, n ^ᵣ (-E.l) ≤ ρ e) ∧
    ∀ c : ℝ, |∑ e ∈ main K P, (2 * ρ e / n - phi L f e) * (c * direction K P h e) -
        β * (c * (∑ e ∈ main K P, |direction K P h e|) / n)| ≤
      n ^ᵣ (-0.04) * (|c| * (∑ e ∈ main K P, |direction K P h e|) / n)

variable {K : Core L} {P : Pop n} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {f : Cell n} {t ω : ℝ} {ψ : Phase n}

/-- The weights of a centre against a function with zero sums. -/
theorem sum_phi {D : Finset (Cell n)} {k : Cell n → ℝ} (hk : ∀ v, ∑ e ∈ D with v ∈ latin L e, k e = 0) (hf : f ∈ D) :
    ∑ e ∈ D, phi L f e * k e = -(n * k f) := by
  simp only [phi, sub_mul, sum_sub_distrib]
  rw [Plan.common_sum, sum_eq_zero fun x _ => hk x, zero_sub, sum_eq_single_of_mem f hf fun e _ hne => by
    rw [if_neg (Ne.symm hne), zero_mul], if_pos rfl]

/-- **First case**: a prescribed moment. -/
theorem tuning_of_moment (hP : Sizes K E P) (H : Setting K E η Q J h) (hM : K.Moment ω t h ψ) (hω : 3 * ω ≤ E.l) (hf : f ∈ P.F)
    (hb : n ^ 2 * |direction K P h f - h f| ≤ n ^ᵣ (-0.05)) : Tuning K P E h f := by
  intro β hβ
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hn := hL.n_pos
  have hD := hP.dense H
  set D := main K P with hDdef
  set k := direction K P h with hk
  have hsub : D ⊆ K.H := fun e he => (mem_main.mp he).1
  have hnear : ∑ e ∈ D, |k e - h e| + ∑ e ∈ K.H \ D, |h e| ≤ n ^ᵣ (-0.18) := hM.near _ _ (hP.admits H)
  have h0 : 0 ≤ ∑ e ∈ D, |k e - h e| := sum_nonneg fun _ _ => abs_nonneg _
  have h0' : 0 ≤ ∑ e ∈ K.H \ D, |h e| := sum_nonneg fun _ _ => abs_nonneg _
  have hone : ∑ e ∈ K.H \ D, |h e| + ∑ e ∈ D, |h e| = 1 := by
    rw [sum_sdiff hsub, ← hM.one]
    exact sum_subset (subset_univ _) fun e _ he => by rw [hM.off e he, abs_zero]
  have hsmall : n ^ᵣ (-0.18) ≤ 1 / 2 := by
    rw [one_div]
    exact hL.le_inv_const (by linarith [H.Q_large]) (by norm_num) (by expo E)
  set N := ∑ e ∈ D, |k e| with hN
  have hN1 : 1 / 2 ≤ N := by
    have h1 : ∑ e ∈ D, |h e| ≤ N + ∑ e ∈ D, |k e - h e| := by
      rw [hN, ← sum_add_distrib]
      exact sum_le_sum fun e _ => by linarith [abs_sub_abs_le_abs_sub (h e) (k e), abs_sub_comm (h e) (k e)]
    linarith
  have hN2 : N ≤ 2 := by
    have h1 : N ≤ ∑ e ∈ D, |h e| + ∑ e ∈ D, |k e - h e| := by
      rw [hN, ← sum_add_distrib]
      exact sum_le_sum fun e _ => by linarith [abs_sub_abs_le_abs_sub (k e) (h e)]
    linarith
  have hc : |β * N / 2| ≤ n ^ᵣ (-3 * ω) := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < N), abs_two]
    have h1 : |β| * N ≤ |β| * 2 := mul_le_mul_of_nonneg_left hN2 (abs_nonneg _)
    have h2 := hL.mono (a := -E.l) (b := -3 * ω) (by linarith)
    linarith
  obtain ⟨ρ, hρ, hlow, hmom⟩ := hM.dens f (hP.cen hf) _ hc
  refine ⟨ρ, hρ, fun e he => (hL.mono (by linarith)).trans (hlow e he), fun c => ?_⟩
  have h1 : ∑ e ∈ D, phi L f e * k e = -(n * k f) := sum_phi (fun v => hD.proj_sum h v) (hP.centre_main H hf)
  have h2 : |∑ e ∈ D, ρ e * k e - ∑ e ∈ K.H, ρ e * h e| ≤ 7 * n ^ᵣ (-0.18) := by
    rw [← sum_sdiff hsub (f := fun e => ρ e * h e), sub_add_eq_sub_sub, sub_right_comm, ← sum_sub_distrib]
    have h3 (s : Finset (Cell n)) (y : Cell n → ℝ) : |∑ e ∈ s, ρ e * y e| ≤ 7 * ∑ e ∈ s, |y e| := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
      rw [abs_mul, abs_of_nonneg (hρ.nonneg e)]
      exact mul_le_mul_of_nonneg_right ((hρ.le e).trans (by norm_num)) (abs_nonneg _)
    have h4 := h3 D fun e => k e - h e
    have h5 := h3 (K.H \ D) h
    simp only [mul_sub] at h4
    refine (abs_sub _ _).trans ?_
    linarith
  have h3 : ∑ e ∈ D, (2 * ρ e / n - phi L f e) * (c * k e) - β * (c * N / n) =
      c / n * (2 * (∑ e ∈ D, ρ e * k e - ∑ e ∈ K.H, ρ e * h e) + n ^ 2 * (k f - h f)) := by
    have h4 : ∑ e ∈ D, (2 * ρ e / n - phi L f e) * (c * k e) =
        c * (2 / n * ∑ e ∈ D, ρ e * k e - ∑ e ∈ D, phi L f e * k e) := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun e _ => by ring
    rw [h4, h1, hmom]
    field_simp
    ring
  rw [h3, abs_mul, abs_div, abs_of_pos hn]
  have h4 : |2 * (∑ e ∈ D, ρ e * k e - ∑ e ∈ K.H, ρ e * h e) + n ^ 2 * (k f - h f)| ≤ n ^ᵣ (-0.04) * N := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    have h5 := hL.absorb (C := 56) (a := -0.18) (b := -0.04) (by linarith [H.Q_large]) (by expo E)
    have h6 := hL.absorb (C := 4) (a := -0.05) (b := -0.04) (by linarith [H.Q_large]) (by expo E)
    have h7 := mul_le_mul_of_nonneg_left hN1 (hL.pos (-0.04)).le
    linarith
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  ring

/-- **Second case**: no direction. -/
theorem tuning_of_exact (H : Setting K E η Q J 0) (hE : K.Exact ω) (hQ : 8 * 10 ^ 30 ≤ Q) (f : Cell n) : Tuning K P E 0 f := by
  intro β _
  have hη := H.margin
  have hL := H.large
  obtain ⟨ρ, hρ, hlow⟩ := hE.dens
  refine ⟨ρ, hρ, fun e he => le_trans ?_ (hlow e he), fun c => ?_⟩
  · rw [one_div]
    exact hL.le_inv_const hQ (by norm_num) (by expo E)
  · have h1 : direction K P (0 : Cell n → ℝ) = 0 := map_zero _
    simp [h1]

end

end Duplex.Transfer
