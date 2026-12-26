module

public import Groups.Typical.Tests

/-!
# The good pairs in a product `J × Q`, for all `J` and `Q`
-/

@[expose] public section

namespace Groups.Typ

open Finset ClosingProof
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fail_sum {P : FinProd} {J : Type*} [Fintype J] {C : J → P.Outcome → Prop} {b : J → ℝ}
    (h : ∀ j, fail P (C j) ≤ b j) : fail P (fun ω => ∀ j, C j ω) ≤ ∑ j, b j :=
  (prob_mono P (B := fun ω => ∃ j, ¬C j ω) fun _ hω => not_forall.1 hω).trans
    ((prob_union P _).trans (sum_le_sum fun j _ => h j))

theorem fail_true {P : FinProd} {C : P.Outcome → Prop} (h : ∀ ω, C ω) : fail P C = 0 := by
  unfold fail FinProd.prob
  exact sum_eq_zero fun ω _ => if_neg (not_not.2 (h ω))

section
variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {t p : ℝ} (t0 : 0 ≤ t) (p0 : 0 ≤ p) (h2 : 2 * t + p ≤ 1)

theorem kw_five (k : Fin 3) (hk : k ≠ 2) : kw t p k {5} = (t + p) / 4 := by
  unfold kw; rw [sum_singleton, if_neg hk]; rfl

/-- The property of one pair `(J, Q)`. -/
def Pair (t p : ℝ) (z : M.α) (N : ℕ) (J : Finset ι) (Q : Finset M.Cell) (ω : Var M ι → Fin 6) : Prop :=
  (∀ e ∈ Q, M.na e 2 = z) → N ≤ J.card → N ≤ Q.card → ((t + p) / 4) ^ 2 / 2 * J.card * Q.card ≤
    (((J ×ˢ Q).filter fun m => ω (.inr (m.1, (0, M.na m.2 0))) = 5 ∧ ω (.inr (m.1, (1, M.na m.2 1))) = 5).card : ℝ)

variable {K : ℕ} (S : Setting M K E U)
include S

theorem test_pair (z : M.α) {N : ℕ} (hN : 8 * K ≤ N) (N0 : 0 < N) (hr : 0 < t + p) (J : Finset ι) (Q : Finset M.Cell)
    (hQ : ∀ e ∈ Q, M.na e 2 = z) (hJ : N ≤ J.card) (hQc : N ≤ Q.card) :
    fail (spc t0 p0 h2 E U) (Pair t p z N J Q) ≤
      2 * Real.exp (-(((t + p) / 4) ^ 2) ^ 2 * (J.card * Q.card) / 16) := by
  set s : ℝ := ((t + p) / 4) ^ 2 with hs
  have s0 : 0 < s := by positivity
  have j0 : (0 : ℝ) < J.card := by exact_mod_cast N0.trans_le hJ
  have k0 : (0 : ℝ) < Q.card := by exact_mod_cast N0.trans_le hQc
  have k8 : 8 * (K : ℝ) ≤ Q.card := by exact_mod_cast hN.trans hQc
  set c : ι × M.Cell → Fin 2 → Var M ι := fun m => ![.inr (m.1, (0, M.na m.2 0)), .inr (m.1, (1, M.na m.2 1))] with hc
  have inj : ∀ m ∈ J ×ˢ Q, ∀ m' ∈ J ×ˢ Q, ∀ j j', c m j = c m' j' → m = m' ∧ j = j' := by
    intro m hm m' hm' j j' h
    have q : M.na m.2 2 = M.na m'.2 2 := (hQ _ (mem_product.1 hm).2).trans (hQ _ (mem_product.1 hm').2).symm
    fin_cases j <;> fin_cases j' <;> simp only [hc, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
    · exact ⟨Prod.ext h.1 (cell_unique (k := 0) (k' := 2) (by decide) h.2 q), rfl⟩
    · exact absurd h.2.1 (by decide)
    · exact absurd h.2.1 (by decide)
    · exact ⟨Prod.ext h.1 (cell_unique (k := 1) (k' := 2) (by decide) h.2 q), rfl⟩
  have cT : ((J ×ˢ Q).card : ℝ) = J.card * Q.card := by rw [card_product]; push_cast; ring
  have x0 : 0 < s * (J.card * Q.card) / 4 := by positivity
  have conc := count_conc (h0 := law_nonneg (E := E) (U := U) t0 p0 h2) (h1 := law_sum) (J ×ˢ Q) c (fun _ => {5}) inj
    (card_pos.1 (by rw [card_product]; exact Nat.mul_pos (N0.trans_le hJ) (N0.trans_le hQc))) (by norm_num) x0
  have five0 : (0 : Fin 6) ∉ ({5} : Finset (Fin 6)) := by decide
  -- the exceptions
  have bad : (((J ×ˢ Q).filter fun m => ¬∀ j, Adm E U (c m j)).card : ℝ) ≤ 2 * K * J.card := by
    have sub : ((J ×ˢ Q).filter fun m => ¬∀ j, Adm E U (c m j)) ⊆ J.biUnion fun i =>
        (((univ.filter fun e : M.Cell => M.na e 2 = z).filter fun e => ((0, M.na e 0) : M.Nam) ∈ U i) ∪
          ((univ.filter fun e : M.Cell => M.na e 2 = z).filter fun e => ((1, M.na e 1) : M.Nam) ∈ U i)).image fun e => (i, e) := by
      rintro ⟨i, e⟩ he
      obtain ⟨he, no⟩ := mem_filter.1 he
      obtain ⟨hi, he⟩ := mem_product.1 he
      refine mem_biUnion.2 ⟨i, hi, mem_image_of_mem _ ?_⟩
      simp only [mem_union, mem_filter (s := univ.filter _), mem_filter (s := univ), mem_univ, true_and]
      have hz : M.na e 2 = z := hQ e he
      by_contra! h
      exact no fun j => by fin_cases j; exacts [h.1 hz, h.2 hz]
    have : ((J ×ˢ Q).filter fun m => ¬∀ j, Adm E U (c m j)).card ≤ J.card * (2 * K) := by
      refine (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun i _ => card_image_le.trans ((card_union_le _ _).trans ?_))
      have h1 := bad_other S i (2, z) (k := 0) (show (0 : Fin 3) ≠ 2 by decide)
      have h2 := bad_other S i (2, z) (k := 1) (show (1 : Fin 3) ≠ 2 by decide)
      exact (add_le_add h1 h2).trans_eq (two_mul K).symm
    have : (((J ×ˢ Q).filter fun m => ¬∀ j, Adm E U (c m j)).card : ℝ) ≤ J.card * (2 * K) := by exact_mod_cast this
    linarith
  have mean := mean_close (W := s) s0.le (fun m => ∀ j, Adm E U (c m j)) (T := J ×ˢ Q)
    (f := fun m => ∏ j : Fin 2, ∑ a ∈ ({5} : Finset (Fin 6)), law E U t p (c m j) a) (fun m _ g => by
      rw [Fin.prod_univ_two, law_set five0, law_set five0, if_pos (g 0), if_pos (g 1)]
      have e0 : ∑ a ∈ ({5} : Finset (Fin 6)), base t p (c m 0) a = (t + p) / 4 := kw_five 0 (by decide)
      have e1 : ∑ a ∈ ({5} : Finset (Fin 6)), base t p (c m 1) a = (t + p) / 4 := kw_five 1 (by decide)
      rw [e0, e1, hs]; ring) (fun m _ g => by
      obtain ⟨j, hj⟩ := not_forall.1 g
      exact prod_eq_zero (mem_univ j) (by rw [law_set five0, if_neg hj])) (b := 2 * K * J.card) (by convert bad)
  refine (fail_mono fun ω h => ?_).trans (conc.trans (le_of_eq ?_))
  · intro _ _ _
    have e : ((J ×ˢ Q).filter fun m => ω (.inr (m.1, (0, M.na m.2 0))) = 5 ∧ ω (.inr (m.1, (1, M.na m.2 1))) = 5) =
        (J ×ˢ Q).filter fun m => ∀ j : Fin 2, ω (c m j) ∈ ({5} : Finset (Fin 6)) := by
      refine filter_congr fun m _ => ?_
      simp only [Fin.forall_fin_two, mem_singleton]
      exact Iff.rfl
    rw [e]
    rw [cT] at mean
    have m1 := (abs_le.1 mean).1
    have m2 := (abs_le.1 h).1
    have m3 : 2 * (K : ℝ) * J.card * s ≤ s * (J.card * Q.card) / 4 := by
      have := mul_le_mul_of_nonneg_left k8 (show 0 ≤ s * J.card / 4 by positivity)
      linarith
    change s / 2 * J.card * Q.card ≤ _
    linarith
  · rw [cT]; congr 2
    have : (J.card : ℝ) * Q.card ≠ 0 := by positivity
    field_simp; push_cast; ring

/-- **The union bound.** -/
theorem test_pairs (z : M.α) {N : ℕ} (hN : 8 * K ≤ N) (N0 : 0 < N) (hr : 0 < t + p) {l : ℝ} (l0 : 0 ≤ l)
    (hl : l ≤ (((t + p) / 4) ^ 2) ^ 2 * N) :
    fail (spc t0 p0 h2 E U) (fun ω => ∀ (J : Finset ι) (Q : Finset M.Cell), Pair t p z N J Q ω) ≤
      2 * Real.exp (-l / 64) * Real.exp (2 * M.n * Real.exp (-l / 64)) := by
  set y := Real.exp (-l / 64) with hy
  have y0 : 0 < y := Real.exp_pos _
  have y1 : y ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set C := univ.filter fun e : M.Cell => M.na e 2 = z with hC
  have cC : C.card = M.n := card_cells (2, z)
  -- a sum over the subsets
  have pw : ∀ {β : Type} (T : Finset β), ∑ Q ∈ T.powerset, y ^ Q.card = (1 + y) ^ T.card := by
    intro β T
    have := sum_pow_mul_eq_add_pow y 1 T
    simp only [one_pow, mul_one] at this
    rw [this, add_comm]
  have each : ∀ (J : Finset ι) (Q : C.powerset), fail (spc t0 p0 h2 E U) (Pair t p z N J Q) ≤ 2 * y * (y ^ J.card * y ^ Q.1.card) := by
    intro J Q
    by_cases h : N ≤ J.card ∧ N ≤ Q.1.card
    · have hQ : ∀ e ∈ Q.1, M.na e 2 = z := fun e he => (mem_filter.1 (mem_powerset.1 Q.2 he)).2
      refine (test_pair t0 p0 h2 S z hN N0 hr J Q hQ h.1 h.2).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [hy, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hj : (N : ℝ) ≤ J.card := by exact_mod_cast h.1
      have hk : (N : ℝ) ≤ Q.1.card := by exact_mod_cast h.2
      have n1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
      set s := (((t + p) / 4) ^ 2) ^ 2 with hs
      have s0 : 0 ≤ s := by positivity
      have a1 : l * J.card ≤ s * (J.card * Q.1.card) := by
        have := mul_le_mul_of_nonneg_right hl (show (0 : ℝ) ≤ J.card by positivity)
        have := mul_le_mul_of_nonneg_left hk (show 0 ≤ s * J.card by positivity)
        linarith
      have a2 : l * Q.1.card ≤ s * (J.card * Q.1.card) := by
        have := mul_le_mul_of_nonneg_right hl (show (0 : ℝ) ≤ Q.1.card by positivity)
        have := mul_le_mul_of_nonneg_left hj (show 0 ≤ s * Q.1.card by positivity)
        linarith
      have a3 : l ≤ l * J.card := le_mul_of_one_le_right l0 (n1.trans hj)
      linarith
    · refine (fail_true fun ω _ hJ hQ => absurd ⟨hJ, hQ⟩ h).trans_le (by positivity)
  have big : fail (spc t0 p0 h2 E U) (fun ω => ∀ (J : Finset ι) (Q : C.powerset), Pair t p z N J Q ω) ≤
      ∑ J : Finset ι, ∑ Q : C.powerset, 2 * y * (y ^ J.card * y ^ Q.1.card) :=
    fail_sum fun J => fail_sum fun Q => each J Q
  refine (fail_mono (fun ω h J Q hQ => ?_)).trans (big.trans ?_)
  · exact h J ⟨Q, mem_powerset.2 fun e he => mem_filter.2 ⟨mem_univ _, hQ e he⟩⟩ hQ
  · have e : ∑ J : Finset ι, ∑ Q : C.powerset, 2 * y * (y ^ J.card * y ^ Q.1.card) = 2 * y * ((1 + y) ^ M.n * (1 + y) ^ M.n) := by
      simp only [← mul_sum]
      rw [← sum_mul, sum_coe_sort C.powerset fun Q => y ^ Q.card, pw, cC, ← powerset_univ, pw, card_univ, S.card]
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (1 + y) ^ M.n ≤ Real.exp (M.n * y) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) _
    refine (mul_le_mul h1 h1 (by positivity) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring

end

end Groups.Typ
