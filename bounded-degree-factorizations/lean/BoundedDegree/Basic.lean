module

public import BoundedDegree.Statement
public import BoundedDegree.Stirling

@[expose] public section

/-!
# Positivity of the main term, non-emptiness of the class of lists
-/

namespace BoundedDegree

open Finset Filter Topology

/-! ## Generalities -/

lemma cc_pos : 0 < cc := by unfold cc; positivity

lemma W_pos (N s : ℕ) : 0 < W N s := by
  unfold W
  apply pow_pos
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; simp
  · have h1 : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    have h2 : (0 : ℝ) < (s : ℝ) ^ ((s : ℝ) / 2) := Real.rpow_pos_of_pos (by exact_mod_cast h) _
    positivity

lemma Phi_pos (N : ℕ) {r : ℕ} (d : Fin r → ℕ) : 0 < Phi N d := by
  unfold Phi
  have := cc_pos
  have := W_pos N (N - 1)
  have : 0 < ∏ i, W N (d i) := prod_pos fun i _ => W_pos N (d i)
  positivity

lemma mainTerm_pos (N : ℕ) {r : ℕ} (d : Fin r → ℕ) : 0 < mainTerm N d := by
  unfold mainTerm; exact mul_pos (Phi_pos N d) (Real.exp_pos _)

/-- The class of lists is not empty: all ones for `N` even. -/
lemma admissible_ones {n : ℕ} (hn : 0 < n) : Admissible (2 * n) (fun _ : Fin (2 * n - 1) => 1) :=
  ⟨fun _ => one_pos, by simp, fun _ => ⟨n, by ring⟩⟩

/-- All twos for `N` odd. -/
lemma admissible_twos (n : ℕ) : Admissible (2 * n + 1) (fun _ : Fin n => 2) :=
  ⟨fun _ => two_pos, by simp [mul_comm], fun _ => ⟨2 * n + 1, by ring⟩⟩

/-- A list with all degrees equal to `s` satisfies `r s = N - 1`. -/
lemma sum_const_list {N r s : ℕ} {d : Fin r → ℕ} (hd : Admissible N d) (h : ∀ i, d i = s) : r * s = N - 1 := by
  have := hd.sum
  simpa [h] using this

end BoundedDegree
