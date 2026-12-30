module

public import RainbowMatchings.Returns.Dynamics

@[expose] public section

/-! Row estimates for arbitrary inputs to the transition and the final linear form. -/

namespace RainbowMatchings.Returns

open Finset Local
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- States reachable in a single step, with separate bounds for misses and hits. -/
structure Nearby (F : Vec n) (k : ℕ) (u v : ℝ) : Prop where
  miss : ∀ d S, k+1 ≤ marks d S → marks d S ≤ k+2 → |F d S| ≤ u
  hit : ∀ d S, k ≤ marks d S + 3 → marks d S ≤ k+2 → |F d S| ≤ v

variable {F : Vec n} {u v : ℝ}

lemma vertex_bound (hn : 4 ≤ n) (hf : Factorization s χ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (x : Fin n) (S : VSet n) (hx : x ∉ S) (h : Nearby F (S.card+1) u v) :
    |vertex s χ F x S| ≤ 4*u + 40*((S.card:ℝ)+1)/n*v := by
  refine le_trans (with_hits (t s χ x)
    (fun y c => L y (F (some c)) (insert x S) - L y (F (some c)) S)
    S (mass_c hn hf x) (mass_y hn hf x)
    (U := 2*u) (W := 2*(3*v)) (by positivity) (by positivity) ?_ ?_) ?_
  · intro y c ht hy _
    have hy' : y ∉ insert x S := by simp [hy, (t_ne ht).1.symm]
    rw [L_out hy', L_out hy]
    apply Local.abs_two
    · rw [abs_neg]
      have hc := card_out hy hx (t_ne ht).1.symm
      exact h.miss (some c) _ (by rw [marks]; omega) (by rw [marks]; omega)
    · rw [abs_neg]
      have hc := card_insert_of_notMem hy
      exact h.miss (some c) _ (by rw [marks]; omega) (by rw [marks]; omega)
  · intro y c _ _
    apply Local.abs_two
    · apply L_bound
      intro T h₁ h₂
      rw [card_insert_of_notMem hx] at h₁ h₂
      exact h.hit (some c) T (by rw [marks]; omega) (by rw [marks]; omega)
    · apply L_bound
      intro T h₁ h₂
      exact h.hit (some c) T (by rw [marks]; omega) (by rw [marks]; omega)
  · simp only [div_eq_mul_inv]
    linarith only [show 0 ≤ (S.card:ℝ) * (n:ℝ)⁻¹ * v by positivity,
      show 0 ≤ (n:ℝ)⁻¹ * v by positivity]

lemma colour_bound (hn : 4 ≤ n) (hf : Factorization s χ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (c : Fin n) (S : VSet n) (h : Nearby F (S.card+1) u v) :
    |colour s χ F c S| ≤ 4*u + 40*((S.card:ℝ)+1)/n*v := by
  let f := fun T => F none T - F (some c) T
  have hh := with_hits (fun a b => t s χ a b c) (fun a b => L a (L b f) S)
    S (fun a => mass_y hn hf a c) (fun b => mass_x hn hf b c)
    (U := 2*u) (W := 9*(2*v)) (by positivity) (by positivity)
    (by
      intro a b ht ha hb
      rw [LL_out ha hb (t_ne ht).1]
      have hc := card_out ha hb (t_ne ht).1
      apply Local.abs_two
      · exact h.miss none _ (by rw [marks]; omega) (by rw [marks]; omega)
      · exact h.miss (some c) _ (by rw [marks]; omega) (by rw [marks]; omega))
    (by
      intro a b _ _
      apply LL_bound
      intro T h₁ h₂
      apply Local.abs_two
      · exact h.hit none T (by rw [marks]; omega) (by rw [marks]; omega)
      · exact h.hit (some c) T (by rw [marks]; omega) (by rw [marks]; omega))
  change |(∑ a, ∑ b, t s χ a b c * L a (L b f) S) / 2| ≤ _
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh, hu, show 0 ≤ (S.card:ℝ) * (n:ℝ)⁻¹ * v by positivity,
    show 0 ≤ (n:ℝ)⁻¹ * v by positivity]

theorem step_bound (hn : 4 ≤ n) (hf : Factorization s χ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (d : Option (Fin n)) (S : VSet n) (h : Nearby F (marks d S) u v) :
    |step s χ F d S| ≤ 4*u + 40*(marks d S:ℝ)/n*v := by
  cases d with
  | none =>
    rw [step, marks]
    split
    · rename_i hS
      have hx := min'_mem S hS
      have hc : (S.erase (S.min' hS)).card + 1 = S.card := by
        rw [← card_insert_of_notMem (notMem_erase _ _), insert_erase hx]
      have hb := vertex_bound hn hf hu hv (S.min' hS) (S.erase (S.min' hS))
        (notMem_erase _ _) (by rw [hc]; exact h)
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, hc] at hb
      exact hb
    · rw [abs_zero]
      positivity
  | some c =>
    rw [step, marks, Nat.cast_add, Nat.cast_one]
    exact colour_bound hn hf hu hv c S h

lemma readout_bound (hn : 4 ≤ n) (hf : Factorization s χ) (hu : 0 ≤ u)
    (h : ∀ d S, marks d S = 3 → |F d S| ≤ u) : |readout s χ F| ≤ (n:ℝ) * u := by
  have hsum := weighted_triple (t s χ) (fun a b c => F (some c) {a,b}) hu (mass_xyz hn hf)
    (by intro a b c ht; exact h (some c) _ (by simp [marks, (t_ne ht).1]))
  rw [readout, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hsum]

end

end RainbowMatchings.Returns
