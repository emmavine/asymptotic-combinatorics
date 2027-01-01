module

/- Adapted from ProperPlex/Classes/Distances.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.Control

/-! # Distances to grid gauges and recognition of short perturbations -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r M : ℕ} [NeZero M] {α K : ℝ} {b : Fin m}
    {A : E → Finset V} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {S : Finset (Domain b V M)} {a u z g : Domain b V M}

theorem distSq_component (θ : Angles b V) (i : Free b) :
    (∑ v, turnDist (θ i v) ^ 2) ≤ distSq θ :=
  single_le_sum (f := fun j => ∑ v, turnDist (θ j v) ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)

/-- Replacing one real gauge by its rounded version has bounded squared cost. -/
theorem round_cost (hv : Fintype.card V ≤ 3 * n) (hm : n ≤ M) {γ : V → ℝ}
    (i : Free b) (h : ∀ v, turnDist (γ v - angles g i v) ≤ 1 / (M : ℝ)) :
    (∑ v, turnDist (angles g i v - γ v) ^ 2) ≤ 3 := by
  have hp : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  calc
    _ ≤ ∑ _v : V, (1 / (M : ℝ)) ^ 2 := by
      refine sum_le_sum fun v _ => ?_
      rw [turnDist_sub_comm]
      exact pow_le_pow_left₀ (turnDist_nonneg _) (h v) 2
    _ ≤ 3 := by
      rw [sum_const, card_univ, nsmul_eq_mul, div_pow, one_pow, ← mul_div_assoc, mul_one,
        div_le_iff₀ (by positivity)]
      exact_mod_cast hv.trans (Nat.mul_le_mul_left 3
        (hm.trans (Nat.le_self_pow (by decide : 2 ≠ 0) M)))

theorem rounded_dist (hv : Fintype.card V ≤ 3 * n) (hm : n ≤ M) {γ : V → ℝ}
    (i : Free b) {B : ℝ}
    (hs : (∑ v, turnDist ((angles a i - angles u i) v - γ v) ^ 2) ≤ B)
    (h : ∀ v, turnDist (γ v - angles g i v) ≤ 1 / (M : ℝ)) :
    (∑ v, turnDist (angles (a - u - g) i v) ^ 2) ≤ 2 * B + 6 := by
  have hc := (angles_sub (a - u) g).trans ((angles_sub a u).sub (Congruent.refl _))
  calc
    _ ≤ 2 * ((∑ v, turnDist ((angles a i - angles u i) v - γ v) ^ 2) +
        ∑ v, turnDist (angles g i v - γ v) ^ 2) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [(hc i v).turnDist_eq]
      have h' := turnDist_sub_sq_le ((angles a i - angles u i) v - γ v) (angles g i v - γ v)
      rw [sub_sub_sub_cancel_right] at h'
      exact h'
    _ ≤ _ := by linarith only [hs, round_cost hv hm i h]

namespace Controlled

variable (h : Controlled A Γ n r S α K)
include h

theorem near_real (ha : a ∈ S) (hu : u ∈ S) (ht : together n A Γ a u) (i : Free b) :
    ∃ γ, Γ.mem γ ∧ (∑ v, turnDist ((angles a i - angles u i) v - γ v) ^ 2) ≤
      4 * phaseC * classRate α K * r := by
  obtain ⟨γ, hg, he⟩ := ht i
  refine ⟨γ, hg, ?_⟩
  apply le_of_mul_le_mul_left _ (by exact_mod_cast h.scale.n_pos : (0 : ℝ) < n)
  linarith only [he, mul_le_mul_of_nonneg_left (h.diff_energy ha hu i) phaseC_pos.le]

theorem near_grid (hv : Fintype.card V ≤ 3 * n) (hm : n ≤ M)
    (hg : GridGauges Γ b M) (ha : a ∈ S) (hu : u ∈ S) (ht : together n A Γ a u) :
    ∃ g : Domain b V M, GridGauge Γ g ∧
      distSq (angles (a - u - g)) ≤ classC α m K * r := by
  choose γ hγ hdist using h.near_real ha hu ht
  obtain ⟨g, hg, herr⟩ := hg.approx γ hγ
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast h.scale.r_pos
  have hp : 0 < classRate α K := zero_lt_one.trans_le (classRate_one α h.large)
  have hc := phaseC_pos
  refine ⟨g, hg, ?_⟩
  calc
    _ ≤ ∑ _i : Free b, (8 * phaseC * classRate α K + 6) * (r : ℝ) := by
      refine sum_le_sum fun i _ => (rounded_dist hv hm i (hdist i) (herr i)).trans ?_
      linarith only [hr]
    _ ≤ (m : ℝ) * ((8 * phaseC * classRate α K + 6) * r) := by
      rw [sum_const, card_univ, free_card, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (classC_distance α m h.large) (Nat.cast_nonneg _)

/-- The quadratic recognition criterion applies even if z crosses a cut of the grid. -/
theorem short_shift (hu : u ∈ S) (ha : u + z ∈ S) (hg : GridGauge Γ g)
    (hd : distSq (angles (z - g)) ≤ (r : ℝ) ^ 10) : together n A Γ (u + z) u := by
  obtain ⟨γ, hγ, he⟩ := hg
  have hθ : Congruent (angles (u + z) - angles u) (angles z) := by
    simpa only [add_sub_cancel_left] using (angles_add u z).sub (Congruent.refl (angles u))
  have hδ := (hθ.sub he.symm).trans (angles_sub z g).symm
  intro i
  refine h.bounds.short _ (γ i) (hγ i) ?_
    ((h.diff_energy ha hu i).trans (class_quadratic h.scale h.order))
  refine le_trans ?_ ((distSq_component _ i).trans (hd.trans (class_short h.scale)))
  exact le_of_eq (sum_congr rfl fun v _ => congrArg (· ^ 2) (hδ i v).turnDist_eq)

end Controlled
end ProperPlex.Fourier
end
