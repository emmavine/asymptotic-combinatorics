module

public import GrayCodes.PermutationClasses
public import GrayCodes.Hypercube
public import GrayCodes.CycleCountBound
public import GrayCodes.Asymptotics

@[expose] public section

/-!
# The main theorem, assuming the two permanent bounds

`H n` is the number of (unoriented) Hamiltonian cycles of the hypercube `Q_n`. We get
`log H_n / 2^n = log n − 1 + O(log n / n)`, hence `H_n^{1/2^n} ~ n/e`.

The only hypotheses are the Brégman and van der Waerden bounds.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GrayCodes

open Equiv SimpleGraph CycleLists Splicing

/-- Number of unoriented Hamiltonian cycles of `Q_n`. -/
noncomputable def H (n : ℕ) : ℕ := (hamCycleSet (Q n)).ncard

lemma card_cube (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- Markov's inequality on the allowed permutations. -/
lemma markov_allowed {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : ℝ) (hB : (∑ π ∈ allowed G, (numCycles π : ℝ)) ≤ B) (t : ℕ) :
    ((allowed G).card : ℝ) - B / (t + 1) ≤ (allowedLe G t).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := allowed G) (p := fun π => numCycles π ≤ t)
  have hle : (allowedLe G t) = (allowed G).filter (fun π => numCycles π ≤ t) := by
    unfold allowedLe; congr 1
  set big := (allowed G).filter (fun π => ¬ numCycles π ≤ t) with hbig
  have hsum : ((t : ℝ) + 1) * big.card ≤ ∑ π ∈ allowed G, (numCycles π : ℝ) := by
    calc ((t : ℝ) + 1) * big.card = ∑ π ∈ big, ((t : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ π ∈ big, (numCycles π : ℝ) := by
          apply Finset.sum_le_sum
          intro π hπ
          rw [hbig, Finset.mem_filter] at hπ
          have : t + 1 ≤ numCycles π := by omega
          exact_mod_cast this
      _ ≤ ∑ π ∈ allowed G, (numCycles π : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro _ _ _; positivity
  have ht : (0 : ℝ) < t + 1 := by positivity
  have hbigle : (big.card : ℝ) ≤ B / (t + 1) := by
    rw [le_div_iff₀ ht]; linarith
  rw [hle]
  have : ((allowed G).card : ℝ) = ((allowed G).filter (fun π => numCycles π ≤ t)).card + big.card := by
    rw [← hsplit]; push_cast; ring
  linarith

/-- **Main theorem**, assuming the two permanent bounds. -/
theorem main (hB : BregmanBound) (hV : VdWBound) :
    ∃ K : ℝ, ∃ n0 : ℕ, ∀ n ≥ n0,
      |Real.log (H n) / 2 ^ n - (Real.log n - 1)| ≤ K * Real.log n / n := by
  classical
  obtain ⟨C, d0, h5⟩ := cycle_count_bound hB hV
  refine asymptotics_of_bounds H (fun d => (allowed (Q d)).card) (fun d t => (allowedLe (Q d) t).card)
    C d0 ?_ ?_ ?_ ?_ ?_
  · -- lower bound for the product + classes + isomorphism
    intro d b t hb
    obtain ⟨tX, htX, htXnd, htXch, htXcov⟩ := Q_hamPath d
    obtain ⟨y0, ty, hty, hYnd, hYch, hYcov⟩ := Q_hamPath' b hb
    have hlen : ty.length = 2 ^ b - 1 := by
      have h1 : (y0 :: ty).toFinset = Finset.univ := by
        ext y; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]; exact hYcov y
      have h2 := List.toFinset_card_of_nodup hYnd
      rw [h1, Finset.card_univ, card_cube, List.length_cons] at h2
      omega
    have h1 := classes_bound (Q d) (Q b) tX htX htXnd htXch htXcov y0 ty hty hYnd hYch hYcov t
    rw [arcs_Q, hlen] at h1
    obtain ⟨e⟩ := Q_split d b
    have h2 := ham_le_of_iso e
    calc (allowedLe (Q d) t).card ^ (4 * (2 ^ b - 1))
        ≤ (∑ j ∈ Finset.range (t + 1), (d * 2 ^ d).choose j) ^ (4 * (2 ^ b - 1)) *
            (hamCycleSet (Q d □ (Q b □ cycleGraph 4))).ncard := h1
      _ ≤ (∑ j ∈ Finset.range (t + 1), (d * 2 ^ d).choose j) ^ (4 * (2 ^ b - 1)) *
            H (d + b + 2) := Nat.mul_le_mul_left _ h2
  · -- Markov, from the cycle-count bound
    intro d hd t
    have := markov_allowed (Q d) _ (h5 d hd) t
    simpa [mul_div_assoc] using this
  · -- van der Waerden for `Q_d`
    intro d
    have := hV (Fin d → Bool) (Q d).Adj d (Q_degree d) (Q_degree' d)
    simpa [allowed, card_cube] using this
  · -- two orientations
    intro n
    exact two_mul_ham_le_allowed (Q n)
  · -- Brégman for `Q_n`
    intro n hn
    have := hB (Fin n → Bool) (Q n).Adj n (by omega) (fun a => (Q_degree n a).le)
    simpa [allowed, card_cube] using this

end GrayCodes
