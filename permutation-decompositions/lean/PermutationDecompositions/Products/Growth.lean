module

public import PermutationDecompositions.Scale.Conclusion

@[expose] public section

/-! Growth estimates for regular factors. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Products

variable {r p : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {G : ∀ i, SimpleGraph (X i)} {d : Fin r → ℕ}

theorem product_order {P : ℕ} (hc : ∀ i, (G i).Connected) (hd : ∀ i, 0 < d i)
    (hg : ∀ i x, ((G i).neighborSet x).ncard = d i)
    (hm : ∀ i, Fintype.card (X i) ≤ r^P) :
    2^r ≤ Fintype.card (∀ i, X i) ∧ Fintype.card (∀ i, X i) ≤ (r^P)^r := by
  have hl (i : Fin r) : 2 ≤ Fintype.card (X i) := by
    obtain ⟨x⟩ := (hc i).nonempty
    have hp : 0 < ((G i).neighborSet x).ncard := (hg i x).symm ▸ hd i
    obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
    have he : x ≠ y := ((show (G i).Adj x y from hy)).ne
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨x,y,he⟩
  rw [Fintype.card_pi]
  constructor
  · have hb : ∏ _ : Fin r, 2 ≤ ∏ i, Fintype.card (X i) :=
      Finset.prod_le_prod fun i _ => hl i
    simpa using hb
  have hb : ∏ i, Fintype.card (X i) ≤ ∏ _ : Fin r, r^P :=
    Finset.prod_le_prod fun i _ => hm i
  simpa using hb

theorem product_degree (hc : ∀ i, (G i).Connected) (hd : ∀ i, 0 < d i)
    (hg : ∀ i x, ((G i).neighborSet x).ncard = d i)
    (hm : ∀ i, Fintype.card (X i) ≤ r^p) :
    r ≤ ∑ i, d i ∧ ∑ i, d i ≤ r^(p+1) := by
  have hb : ∑ _ : Fin r, (1:ℕ) ≤ ∑ i, d i := sum_le_sum fun i _ => hd i
  refine ⟨by simpa using hb,?_⟩
  have he : ∑ i, d i ≤ ∑ _ : Fin r, r^p := by
    apply sum_le_sum
    intro i _
    obtain ⟨x⟩ := (hc i).nonempty
    rw [← hg i x]
    have hn := Set.ncard_le_card ((G i).neighborSet x)
    rw [Nat.card_eq_fintype_card] at hn
    exact hn.trans (hm i)
  simpa [pow_succ', mul_comm] using he

theorem loss (P r : ℕ) (hr : 3 ≤ r) :
    (r:ℝ)^2 * (r:ℝ)^P * (2*(r:ℝ)^P+1)^2 ≤ (r:ℝ)^(4*P+4) := by
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hp := one_le_pow₀ (n := P) hr1
  have h : 2 * (r:ℝ)^P + 1 ≤ (r:ℝ)^(P+1) := by
    rw [pow_succ]
    nlinarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity : 0 ≤ (r:ℝ)^2 * (r:ℝ)^P)).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ hr1 (by omega)

theorem growth (hr : 3 ≤ r) (hc : ∀ i, (G i).Connected) (hd : ∀ i, 0 < d i)
    (hg : ∀ i x, ((G i).neighborSet x).ncard = d i)
    (hm : ∀ i, Fintype.card (X i) ≤ r^p) :
    Scale.Growth (p+1) r (Fintype.card (∀ i, X i)) (∑ i, d i)
      ((r:ℝ)^2 * (r:ℝ)^(p+1) * (2*(r:ℝ)^(p+1)+1)^2) := by
  obtain ⟨h0,h1⟩ := product_order hc hd hg hm
  obtain ⟨h2,h3⟩ := product_degree hc hd hg hm
  refine ⟨by omega,?_,h2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos p)),h3,loss _ _ hr⟩
  exact h1.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by omega)) _)

end Products

end

end PermutationDecompositions
