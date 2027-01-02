module

public import Duplex.Words.Data

@[expose] public section

/-!
# One more pair in a word

Removing one pair from `level` raises the multiplicities of its two letters.
-/

namespace Duplex.Words
open Finset Duplex.Pairs
open scoped BigOperators Classical

noncomputable section
variable {σ : Type} [Fintype σ] {b : σ → Fin 3} {a : σ → ℝ} {B : Matrix σ σ ℂ} {M N : ℕ}

lemma agree_pderiv {A : Type} [CommRing A] {f g : MvPolynomial σ A} (h : Agree (N + 1) f g) (j : σ) :
    Agree N (MvPolynomial.pderiv j f) (MvPolynomial.pderiv j g) := fun s hs => by
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, h _ (by rw [map_add, Finsupp.degree_single]; omega)]

lemma word_pderiv (k : σ →₀ ℕ) (j : σ) :
    Agree M (MvPolynomial.pderiv j (word (M + 1) b a k)) (word (M + 1) b a (k + Finsupp.single j 1 : σ →₀ ℕ)) := by
  intro s hs
  rw [word, word, coeff_pderiv_prod _ _ _ (by omega), coeff_prodPoly _ _ (by omega), ← mul_prod_erase _ _ (mem_univ j)]
  congr 1
  · rw [rowSeries, rowSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finsupp.add_apply, Finsupp.single_eq_same,
      ← invFac_succ (s j), show k j + 1 + s j = k j + (s j + 1) by ring]
    ring
  · refine prod_congr rfl fun v hv => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hv), add_zero]

/-- The recurrence on the number of pairs. -/
theorem level_word_succ (hB : B.IsSymm) (k : σ →₀ ℕ) {h : ℕ} (hM : 2 * h + 2 ≤ M) :
    2 * ((h : Ring3) + 1) * level (lift B) (h + 1) (word M b a k) =
      ∑ v, ∑ w, MvPolynomial.C (B v w) *
        level (lift B) h (word M b a (k + Finsupp.single v 1 + Finsupp.single w 1 : σ →₀ ℕ)) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 2 := ⟨M - 2, by omega⟩
  rw [lap_succ, lap_apply, laplace, map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  have g : Agree M (MvPolynomial.pderiv v (MvPolynomial.pderiv w (word (M + 2) b a k)))
      (word (M + 2) b a (k + Finsupp.single v 1 + Finsupp.single w 1 : σ →₀ ℕ)) := by
    refine (agree_pderiv (word_pderiv (M := M + 1) k w) v).trans ?_
    rw [show k + Finsupp.single v 1 + Finsupp.single w 1 = k + Finsupp.single w 1 + Finsupp.single v 1 from add_right_comm _ _ _]
    exact fun s hs => word_pderiv (M := M + 1) _ v s (by omega)
  rw [g.level (lift B) (lift_symm hB) (by omega)]
  rfl

lemma level_word_zero (k : σ → ℕ) : level (lift B) 0 (word M b a k) =
    ∏ v, power (MvPolynomial.C (a v : ℂ)) (1 + MvPolynomial.X (b v)) (k v) := by
  rw [level_zero, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, word, coeff_prodPoly _ _ (by simp)]
  refine prod_congr rfl fun v _ => ?_
  rw [rowSeries, PowerSeries.coeff_mk]; simp [invFac_zero]

end

end Duplex.Words
