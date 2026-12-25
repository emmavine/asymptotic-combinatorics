module

public import Marginals.LatinCore

@[expose] public section

/-!
# Prescribed marginals for random Latin squares of even order

`latin_marginals`: every tristochastic array within `1/(8n)` of the constant array `1/n` is exactly
the array of probabilities `P(L i j = k)` of a random Latin square.
-/

namespace Marginals
open Finset

/-- The same theorem with the radius actually given by the proof, `n² / (8 (n-1)³) > 1/(8n)`.
For `n = 2` this radius is `1/2`, that is, the theorem covers every array with entries in `[0,1]`. -/
theorem latin_marginals_radius {n : ℕ} (hn : Even n) (w : Fin n → Fin n → Fin n → ℝ)
    (hsym : ∀ i j, ∑ k, w i j k = 1) (hcol : ∀ i k, ∑ j, w i j k = 1)
    (hrow : ∀ j k, ∑ i, w i j k = 1)
    (hw : ∀ i j k, |w i j k - 1 / n| ≤ (n : ℝ) ^ 2 / (8 * ((n : ℝ) - 1) ^ 3)) :
    ∃ p : LatinSquare n → ℝ, (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1 ∧
      ∀ i j k, ∑ L with L.1 i j = k, p L = w i j k := by
  obtain ⟨m, hm⟩ := hn
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · obtain rfl : n = 0 := hm
    have hL : IsLatin (fun i _ => i : Fin 0 → Fin 0 → Fin 0) := ⟨fun i => i.elim0, fun j => j.elim0⟩
    have : Unique (LatinSquare 0) :=
      ⟨⟨⟨_, hL⟩⟩, fun L => Subtype.ext (funext fun i => i.elim0)⟩
    exact ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun i => i.elim0⟩
  have : NeZero m := ⟨hpos.ne'⟩
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have key := exists_weights (ι := LatinSquare n) (E := Fin n × Fin n × Fin n)
    (fun L e => if L.1 e.1 e.2.1 = e.2.2 then 1 else 0) (fun e => w e.1 e.2.1 e.2.2) (by
      intro l
      obtain ⟨L, hL⟩ := exists_square_ge (m := m) (by omega : n = 2 * m)
        (G := fun i j k => w i j k - 1 / n)
        (fun j k => by simp [sum_sub_distrib, hrow, hn0])
        (fun i k => by simp [sum_sub_distrib, hcol, hn0])
        (fun i j => by simp [sum_sub_distrib, hsym, hn0]) hw (fun i j k => l (i, j, k))
      refine ⟨L, ?_⟩
      simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
      refine le_trans (le_of_eq ?_) hL
      simp only [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      ring)
  obtain ⟨p, hp0, hp1, hp⟩ := key
  refine ⟨p, hp0, hp1, fun i j k => ?_⟩
  rw [← hp (i, j, k), sum_filter]
  exact sum_congr rfl fun L _ => by simp

/-- **Theorem 1.8(a) of the article.** Let `n` be even and let `w` be an `n × n × n` array of real
numbers whose line sums in the three directions are `1`, with `|w i j k - 1/n| ≤ 1/(8n)`.
Then there is a probability distribution `p` on the Latin squares of order `n` such that, for all
`i, j, k`, the probability of `L i j = k` is exactly `w i j k`. -/
theorem latin_marginals {n : ℕ} (hn : Even n) (w : Fin n → Fin n → Fin n → ℝ)
    (hsym : ∀ i j, ∑ k, w i j k = 1) (hcol : ∀ i k, ∑ j, w i j k = 1)
    (hrow : ∀ j k, ∑ i, w i j k = 1)
    (hw : ∀ i j k, |w i j k - 1 / n| ≤ 1 / (8 * n)) :
    ∃ p : LatinSquare n → ℝ, (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1 ∧
      ∀ i j k, ∑ L with L.1 i j = k, p L = w i j k := by
  refine latin_marginals_radius hn w hsym hcol hrow fun i j k => (hw i j k).trans ?_
  have h2 : 2 ≤ n := by
    have := i.pos
    obtain ⟨m, rfl⟩ := hn
    omega
  have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have h1 : (0 : ℝ) < n - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((n : ℝ) - 1) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr; linarith
  nlinarith

end Marginals
