module

/- Adapted from ProperPlex/Classes/GaugeApprox.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.GaugeCount
import Mathlib.Tactic.FinCases

/-! # Approximation by grid gauges in the two structures -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset

variable {m n M : ℕ} [NeZero M]

/-- Round the first two constants and determine the remaining one by the gauge law. -/
def roundTriple (M : ℕ) (β : Fin 3 → ℝ) (i : Fin 3) : ZMod M :=
  if i = 2 then -(nearest M (β 0) + nearest M (β 1)) else nearest M (β i)

theorem roundTriple_total (M : ℕ) [NeZero M] (β : Fin 3 → ℝ) :
    Turns (∑ i, coord (roundTriple M β i)) 0 := by
  simp only [Fin.sum_univ_three, roundTriple, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, if_false, if_true]
  have h := (coord_neg (nearest M (β 0) + nearest M (β 1))).trans
    (coord_add (nearest M (β 0)) (nearest M (β 1))).neg
  exact ((Turns.refl _).add h).trans (Turns.of_eq (add_neg_cancel _))

theorem roundTriple_error (M : ℕ) [NeZero M] (β : Fin 3 → ℝ) (h : Turns (∑ i, β i) 0)
    (i : Fin 3) : turnDist (β i - coord (roundTriple M β i)) ≤ 1 / (M : ℝ) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hd : 1 / (2 * M : ℝ) + 1 / (2 * M : ℝ) = 1 / (M : ℝ) := by ring
  have he (j : Fin 3) (hj : j ≠ 2) :
      turnDist (β j - coord (roundTriple M β j)) ≤ 1 / (2 * M : ℝ) := by
    rw [turnDist_sub_comm, roundTriple, if_neg hj]
    exact nearest_error _ _
  by_cases hi : i = 2
  · subst i
    have hu := h.sub (roundTriple_total M β)
    rw [← sum_sub_distrib, Fin.sum_univ_three, sub_zero] at hu
    let x := fun j => β j - coord (roundTriple M β j)
    have hv : Turns (x 2) (-(x 0 + x 1)) := by
      change Turns (x 0 + x 1 + x 2) 0 at hu
      simpa only [add_sub_cancel_left, zero_sub] using hu.sub (Turns.refl (x 0 + x 1))
    rw [hv.turnDist_eq, turnDist_neg]
    exact (turnDist_add_le _ _).trans ((add_le_add (he 0 (by decide)) (he 1 (by decide))).trans_eq hd)
  · exact (he i hi).trans (by linarith only [hd, show 0 < 1 / (2 * M : ℝ) by positivity])

theorem latin_grid_gauges (L : Square n) (hn : 0 < n) (b : Fin m) (M : ℕ) [NeZero M] :
    GridGauges (latinGauges L) b M := by
  refine ⟨?_, latin_gauge_count L hn b M⟩
  intro γ hg
  choose β hβ hγ using (fun i => (latinGauges_mem L (γ i)).mp (hg i))
  let a : Domain b (Fin 3 × Fin n) M := fun x => roundTriple M (β x.1) x.2.1
  refine ⟨a, ⟨angles a, ?_, Congruent.refl _⟩, ?_⟩
  · intro i
    exact ⟨fun j => coord (roundTriple M (β i) j), roundTriple_total M (β i), fun _ _ => rfl⟩
  · rintro i ⟨j, x⟩
    rw [hγ]
    exact roundTriple_error M (β i) (hβ i) j

/-- When the modulus is divisible by three, the Steiner constants already lie on the grid. -/
theorem third_grid (hM : 3 ∣ M) {β : ℝ} (h : Turns (3 * β) 0) :
    ∃ x : ZMod M, Turns (coord x) β := by
  obtain ⟨z, hz⟩ := h
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  obtain ⟨s, hs⟩ := hM
  have hs' : (M : ℝ) = 3 * s := by exact_mod_cast hs
  have he : (((z * s : ℤ) : ℝ) / M) = β := by
    rw [div_eq_iff hm.ne']
    push_cast
    rw [hs']
    linarith only [congrArg (fun x : ℝ => x * s) hz]
  exact ⟨((z * s : ℤ) : ZMod M), (coord_cast rfl).trans (Turns.of_eq he)⟩

theorem steiner_grid_gauges {B : System n} (hB : IsSteiner B) (hn : 0 < n)
    (b : Fin m) (hM : 3 ∣ M) : GridGauges (steinerGauges hB) b M := by
  refine ⟨?_, steiner_gauge_count hB hn b M⟩
  intro γ hg
  choose β hβ hγ using (fun i => (steinerGauges_mem hB (γ i)).mp (hg i))
  choose x hx using (fun i => third_grid hM (hβ i))
  let a : Domain b (Fin n) M := fun t => x t.1
  have he : Congruent (angles a) γ :=
    fun i v => (hx i).trans (Turns.of_eq (hγ i v).symm)
  refine ⟨a, ⟨γ, hg, he⟩, ?_⟩
  intro i v
  rw [((Turns.refl _).sub (he i v)).turnDist_eq, sub_self, turnDist_zero]
  positivity

end ProperPlex.Fourier

end
