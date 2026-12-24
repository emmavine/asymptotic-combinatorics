module

public import OneFactorizations.MeanExpansion.Small
public import OneFactorizations.MeanExpansion.Large

@[expose] public section

/-!
# The mean of the Taylor polynomial
-/

namespace OneFactorizations.MeanExpansion

open Finset Filter OneFactorizations
open OneFactorizations.Sequential (Ptaylor)
open OneFactorizations.Cumulants OneFactorizations.Cumulants.SF
open scoped Classical Topology

noncomputable section

/-! ## The weight of a regular graph -/

/-- The centred adjacency matrix of a regular graph. -/
def regWeight {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (G : SimpleGraph (Fin (2 * n)))
    (hG : G ∈ regs (2 * n) j) : Weight (Fin (2 * n)) where
  y := Ymat G (pdens n j)
  a := (pdens n j)⁻¹ - 1
  symm u v := by simp only [Ymat, eq_comm (a := u), G.adj_comm u v]
  diag u := by simp [Ymat]
  row u := by
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    have h1 : ∀ v, Ymat G (pdens n j) u v
        = (if G.Adj u v then (pdens n j)⁻¹ else 0) - 1 + (if u = v then 1 else 0) := by
      intro v
      unfold Ymat
      split_ifs with h h' h'
      · subst h; exact absurd h' G.irrefl
      all_goals ring
    have hdeg : (univ.filter (G.Adj u)).card = j := by
      unfold regs at hG
      have := (mem_filter.1 hG).2 u
      convert this
    simp only [h1, sum_add_distrib, sum_sub_distrib]
    rw [← sum_filter, sum_const, hdeg, sum_const, sum_ite_eq, if_pos (mem_univ _), card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have e1 : ((dg n : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) - 1 := by
      unfold dg
      rw [Nat.cast_sub (by omega)]; norm_num
    unfold pdens
    rw [inv_div, mul_div_cancel₀ _ hj0, e1]
    ring
  sq u v h := by
    unfold Ymat
    rw [if_neg h]
    split_ifs <;> ring

/-! ## The coefficients of order at most four -/

lemma coeff_Fk {n k : ℕ} (Y : Weight (Fin (2 * n))) (G : SimpleGraph (Fin (2 * n))) (p : ℝ)
    (hY : Y.y = Ymat G p) (hn : 0 < n) (hk : k ≤ n) :
    (k.factorial : ℝ) * (Wpoly G p).coeff k = beta (2 * n) k * Fk Y k ∅ := by
  have h := moment_eq (i := k) G p ⟨0, by omega⟩ univ (by simpa using hk)
  rw [card_univ, Fintype.card_fin] at h
  have hd : dom (⟨0, by omega⟩ : Fin (2 * n)) (univ : Finset (Fin k)) = univ := by
    ext x; simp [mem_dom]
  rw [h, hd]
  unfold Fk Sk pr
  rw [mul_sum, hY]
  refine sum_congr rfl fun x _ => ?_
  have hinj : InjS x univ ↔ Function.Injective x :=
    ⟨fun h a b hab => h a b (mem_univ _) (mem_univ _) hab, fun h a b _ _ hab => h hab⟩
  simp only [Mx, rho, hinj, card_univ, Fintype.card_fin, notMem_empty, not_false_eq_true,
    implies_true, and_true]
  split_ifs <;> ring

/-- The recurrence between the derivatives of `W` and of `log W`. -/
lemma log_rec (P : Polynomial ℝ) (hP : P.eval 0 = 1) (n : ℕ) :
    ((n + 1).factorial : ℝ) * P.coeff (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) *
      iteratedDeriv (k + 1) (fun t => Real.log (P.eval t)) 0 *
      (((n - k).factorial : ℝ) * P.coeff (n - k)) := by
  set a : ℕ → ℝ := fun k => (k.factorial : ℝ) * P.coeff k with ha
  set l : ℕ → ℝ := fun k => iteratedDeriv k (fun t => Real.log (P.eval t)) 0 with hl
  set F : SF (Fin (n + 1)) := fun T => a T.card with hF
  have hF0 : F ∅ = 1 := by
    simp only [hF, ha, card_empty, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP
  set c : Fin (n + 1) := 0 with hc
  have h := congrFun (mul_D_cum hF0 c) univ
  rw [mul_comm, SF.mul_apply, D_apply, if_pos (mem_univ c)] at h
  set V : Finset (Fin (n + 1)) := univ.erase c with hV
  have hcV : c ∉ V := notMem_erase _ _
  have hUV : (univ : Finset (Fin (n + 1))) = insert c V := (insert_erase (mem_univ c)).symm
  have hVc : V.card = n := by
    rw [hV, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hFu : F univ = a (n + 1) := by simp only [hF, card_univ, Fintype.card_fin]
  rw [hFu, hUV, sum_powerset_insert hcV] at h
  have h1 : ∑ T ∈ V.powerset, D c (cum F) T * F (insert c V \ T) = 0 := by
    refine sum_eq_zero fun T hT => ?_
    rw [D_apply, if_neg (fun h => hcV (mem_powerset.1 hT h)), zero_mul]
  have h2 : ∑ T ∈ V.powerset, D c (cum F) (insert c T) * F (insert c V \ insert c T)
      = ∑ T ∈ V.powerset, l (T.card + 1) * a (V.card - T.card) := by
    refine sum_congr rfl fun T hT => ?_
    have hTV := mem_powerset.1 hT
    have hcT : c ∉ T := fun h => hcV (hTV h)
    have e : insert c V \ insert c T = V \ T := by
      rw [insert_sdiff_of_mem _ (mem_insert_self _ _), sdiff_insert_of_notMem hcV]
    have hcum : cum F (insert c T) = l (T.card + 1) := by
      rw [← card_insert_of_notMem hcT]
      exact (log_deriv_cum P hP (insert_nonempty c T)).symm
    rw [D_apply, if_pos (mem_insert_self _ _), e, hcum]
    simp only [hF]
    rw [card_sdiff_of_subset hTV]
  rw [h1, h2, zero_add, sum_powerset_apply_card (fun t => l (t + 1) * a (V.card - t)), hVc] at h
  show a (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * l (k + 1) * a (n - k)
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul, mul_assoc]

/-- The error terms of the first four coefficients. -/
def err {n : ℕ} (Y : Weight (Fin (2 * n))) : ℝ :=
  -(4 / 3) * beta (2 * n) 3 * T3 Y +
    beta (2 * n) 4 * (10 * S4 Y + 16 * Y.a * Q Y - 16 * (Y.a - 1) * T3 Y + 2 * C4 Y)

/-- The main term of the first four coefficients. -/
def mainT (n : ℕ) (a : ℝ) : ℝ :=
  let N : ℝ := ((2 * n : ℕ) : ℝ)
  let q : ℝ := N * (N - 1) * a
  beta (2 * n) 2 * q + 8 / 3 * beta (2 * n) 3 * (a - 1) * q +
    (beta (2 * n) 4 - beta (2 * n) 2 ^ 2) * q ^ 2 / 2 -
    8 * beta (2 * n) 4 * (N * ((N - 1) * a) ^ 2)

lemma four_eq {n : ℕ} (hn : 4 ≤ n) (Y : Weight (Fin (2 * n))) (G : SimpleGraph (Fin (2 * n)))
    (p : ℝ) (hY : Y.y = Ymat G p) :
    ∑ i ∈ Icc 1 4, iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G p).eval t)) 0 / i.factorial
      = mainT n Y.a + err Y := by
  set l : ℕ → ℝ := fun k => iteratedDeriv k (fun t => Real.log ((Wpoly G p).eval t)) 0 with hl
  have hA : ∀ k ≤ 4, (k.factorial : ℝ) * (Wpoly G p).coeff k = beta (2 * n) k * Fk Y k ∅ :=
    fun k hk => coeff_Fk Y G p hY (by omega) (by omega)
  have hP : (Wpoly G p).eval 0 = 1 := by
    have h := hA 0 (by omega)
    rw [Fk_zero] at h
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simpa [beta] using h
  have h0 : ((0 : ℕ).factorial : ℝ) * (Wpoly G p).coeff 0 = 1 := by
    rw [hA 0 (by omega), Fk_zero]; simp [beta]
  have h1 : ((1 : ℕ).factorial : ℝ) * (Wpoly G p).coeff 1 = 0 := by
    rw [hA 1 (by omega), F1_empty, mul_zero]
  have r0 := log_rec (Wpoly G p) hP 0
  have r1 := log_rec (Wpoly G p) hP 1
  have r2 := log_rec (Wpoly G p) hP 2
  have r3 := log_rec (Wpoly G p) hP 3
  simp only [sum_range_succ, sum_range_zero, zero_add] at r0 r1 r2 r3
  norm_num only [Nat.choose, Nat.reduceAdd, Nat.reduceSub] at r0 r1 r2 r3 h0 h1
  have e2 := hA 2 (by omega)
  have e3 := hA 3 (by omega)
  have e4 := hA 4 (by omega)
  rw [F2_empty] at e2
  rw [F3_empty] at e3
  rw [F4_empty, Hw_eq] at e4
  norm_num only [Nat.factorial] at r0 r1 r2 r3 h0 h1 e2 e3 e4
  have l1 : l 1 = 0 := by
    rw [h0, mul_one, h1, one_mul] at r0
    exact r0.symm
  have l2 : l 2 = beta (2 * n) 2 * (2 * Q Y) := by
    have r : 2 * (Wpoly G p).coeff 2
        = l 1 * (1 * (Wpoly G p).coeff 1) + l 2 * (1 * (Wpoly G p).coeff 0) :=
      r1.trans (by simp only [hl]; ring)
    rw [l1, h0] at r
    rw [← e2, r]; ring
  have l3 : l 3 = beta (2 * n) 3 * (16 * ((Y.a - 1) * Q Y) - 8 * T3 Y) := by
    have r : 6 * (Wpoly G p).coeff 3
        = l 1 * (2 * (Wpoly G p).coeff 2) + 2 * l 2 * (1 * (Wpoly G p).coeff 1)
          + l 3 * (1 * (Wpoly G p).coeff 0) :=
      r2.trans (by simp only [hl]; ring)
    rw [l1, h0, h1] at r
    rw [← e3, r]; ring
  have l4 : l 4 = beta (2 * n) 4 * (12 * Q Y ^ 2
      - 192 * (((2 * n : ℕ) : ℝ) * ((((2 * n : ℕ) : ℝ) - 1) * Y.a) ^ 2)
      + 240 * S4 Y - 384 * (-(Y.a * Q Y) + (Y.a - 1) * T3 Y) + 48 * C4 Y)
      - 3 * l 2 ^ 2 := by
    have r : 24 * (Wpoly G p).coeff 4
        = l 1 * (6 * (Wpoly G p).coeff 3) + 3 * l 2 * (2 * (Wpoly G p).coeff 2)
          + 3 * l 3 * (1 * (Wpoly G p).coeff 1) + l 4 * (1 * (Wpoly G p).coeff 0) :=
      r3.trans (by simp only [hl]; ring)
    rw [l1, h0, h1] at r
    rw [Fintype.card_fin] at e4
    have h22 : (2 : ℝ) * (Wpoly G p).coeff 2 = l 2 := by rw [e2, ← l2]
    rw [← e4, r, h22]; ring
  have hsum : ∑ i ∈ Icc 1 4, l i / i.factorial = l 1 + l 2 / 2 + l 3 / 6 + l 4 / 24 := by
    rw [show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num [Nat.factorial]
    ring
  show ∑ i ∈ Icc 1 4, l i / i.factorial = _
  rw [hsum, l4, l3, l2, l1]
  unfold mainT err Q
  rw [Fintype.card_fin]
  ring

/-! ## The main term -/

lemma beta_two (N : ℕ) : beta N 2 = (4 * (((N : ℝ) - 1) * ((N : ℝ) - 3)))⁻¹ := by
  unfold beta; simp only [prod_range_succ, prod_range_zero]; push_cast; ring

lemma beta_three (N : ℕ) :
    beta N 3 = (8 * (((N : ℝ) - 1) * ((N : ℝ) - 3) * ((N : ℝ) - 5)))⁻¹ := by
  unfold beta; simp only [prod_range_succ, prod_range_zero]; push_cast; ring

lemma beta_four (N : ℕ) :
    beta N 4 = (16 * (((N : ℝ) - 1) * ((N : ℝ) - 3) * ((N : ℝ) - 5) * ((N : ℝ) - 7)))⁻¹ := by
  unfold beta; simp only [prod_range_succ, prod_range_zero]; push_cast; ring

set_option maxHeartbeats 1000000 in
lemma main_bound {n : ℕ} (hn : 7 ≤ n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |mainT n a - (a / 4 + (5 * a + a ^ 2) / (12 * ((2 * n : ℕ) : ℝ)))|
      ≤ 150 / ((2 * n : ℕ) : ℝ) ^ 2 := by
  unfold mainT
  simp only [beta_two, beta_three, beta_four]
  have hN : (14 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 14 ≤ 2 * n)
  generalize ((2 * n : ℕ) : ℝ) = N at hN ⊢
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  have h3 : 0 < N - 3 := by linarith
  have h5 : 0 < N - 5 := by linarith
  have h7 : 0 < N - 7 := by linarith
  have k3 : N / 2 ≤ N - 3 := by linarith
  have k5 : N / 2 ≤ N - 5 := by linarith
  have k7 : N / 2 ≤ N - 7 := by linarith
  set e1 : ℝ := 9 * a / (4 * N * (N - 3)) with he1
  set e2 : ℝ := a * (a - 1) * (8 * N - 15) / (3 * N * (N - 3) * (N - 5)) with he2
  set e3 : ℝ := a ^ 2 * (14 * N ^ 3 - 116 * N ^ 2 + 318 * N - 315)
    / (4 * N * (N - 3) ^ 2 * (N - 5) * (N - 7)) with he3
  set e4 : ℝ := a ^ 2 * (14 * N ^ 2 - 71 * N + 105)
    / (2 * N * (N - 3) * (N - 5) * (N - 7)) with he4
  have key : (4 * ((N - 1) * (N - 3)))⁻¹ * (N * (N - 1) * a)
      + 8 / 3 * (8 * ((N - 1) * (N - 3) * (N - 5)))⁻¹ * (a - 1) * (N * (N - 1) * a)
      + ((16 * ((N - 1) * (N - 3) * (N - 5) * (N - 7)))⁻¹
          - ((4 * ((N - 1) * (N - 3)))⁻¹) ^ 2) * (N * (N - 1) * a) ^ 2 / 2
      - 8 * (16 * ((N - 1) * (N - 3) * (N - 5) * (N - 7)))⁻¹ * (N * ((N - 1) * a) ^ 2)
      - (a / 4 + (5 * a + a ^ 2) / (12 * N)) = e1 + e2 + e3 - e4 := by
    rw [he1, he2, he3, he4]
    have := h0.ne'
    have := h1.ne'
    have := h3.ne'
    have := h5.ne'
    have := h7.ne'
    field_simp
    ring
  rw [key]
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
  have b1 : |e1| ≤ 5 / N ^ 2 := by
    rw [he1, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_left k3 h0.le
    nlinarith [mul_le_mul_of_nonneg_right ha1 (sq_nonneg N)]
  have b2 : |e2| ≤ 33 / N ^ 2 := by
    have hd : 0 < 3 * N * (N - 3) * (N - 5) := by positivity
    have haa : |a * (a - 1)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have h8 : 0 ≤ 8 * N - 15 := by linarith
    rw [he2, abs_div, abs_mul (a * (a - 1)), abs_of_pos hd, abs_of_nonneg h8,
      div_le_div_iff₀ hd (by positivity)]
    have h := mul_le_mul k3 k5 (by positivity) h3.le
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 99 * N by positivity)
    have h4 := mul_le_mul_of_nonneg_right haa (mul_nonneg h8 (sq_nonneg N))
    have h5 : 8 * N - 15 ≤ 8 * N := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg N)
    linear_combination h4 + h6 + h2 + (67 / 4 : ℝ) * (pow_pos h0 3).le
  have b3 : |e3| ≤ 56 / N ^ 2 := by
    have hd : 0 < 4 * N * (N - 3) ^ 2 * (N - 5) * (N - 7) := by positivity
    have hnum : 0 ≤ 14 * N ^ 3 - 116 * N ^ 2 + 318 * N - 315 := by
      nlinarith [mul_nonneg (sq_nonneg N) (show 0 ≤ 14 * N - 116 by linarith)]
    have hle : 14 * N ^ 3 - 116 * N ^ 2 + 318 * N - 315 ≤ 14 * N ^ 3 := by
      nlinarith [mul_nonneg h0.le (show 0 ≤ 116 * N - 318 by linarith)]
    rw [he3, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg a) hnum) hd.le),
      div_le_div_iff₀ hd (by positivity)]
    have h := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) k3 2) k5 (by positivity)
      (by positivity)) k7 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 224 * N by positivity)
    have h4 := mul_le_mul ha2 hle hnum zero_le_one
    have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg N)
    refine h6.trans (le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))) <;> ring
  have b4 : |e4| ≤ 56 / N ^ 2 := by
    have hd : 0 < 2 * N * (N - 3) * (N - 5) * (N - 7) := by positivity
    have hnum : 0 ≤ 14 * N ^ 2 - 71 * N + 105 := by
      nlinarith [mul_nonneg h0.le (show 0 ≤ 14 * N - 71 by linarith)]
    have hle : 14 * N ^ 2 - 71 * N + 105 ≤ 14 * N ^ 2 := by linarith
    rw [he4, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg a) hnum) hd.le),
      div_le_div_iff₀ hd (by positivity)]
    have h := mul_le_mul (mul_le_mul k3 k5 (by positivity) h3.le) k7 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 112 * N by positivity)
    have h4 := mul_le_mul ha2 hle hnum zero_le_one
    have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg N)
    refine h6.trans (le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))) <;> ring
  have h := (abs_sub (e1 + e2 + e3) e4).trans (add_le_add_left
    ((abs_add_le _ _).trans (add_le_add_left (abs_add_le e1 e2) _)) _)
  refine h.trans ?_
  have : (5 + 33 + 56 + 56) / N ^ 2 = 5 / N ^ 2 + 33 / N ^ 2 + 56 / N ^ 2 + 56 / N ^ 2 := by ring
  have h9 : (5 + 33 + 56 + 56) / N ^ 2 ≤ 150 / N ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg N)
  linarith

/-! ## The triangle and the four-cycle -/

lemma simp1_inj {v k : ℕ} (s t : Fin k → Fin v) (h : ∀ e, s e ≠ t e)
    (hinj : Function.Injective fun e => s(s e, t e)) : simp1 s t = k := by
  unfold simp1
  rw [filter_true_of_mem, pg_edgeFinset s t h, card_image_of_injective _ hinj, card_univ,
    Fintype.card_fin]
  intro z hz
  rw [pg_edgeFinset s t h] at hz
  obtain ⟨e, -, rfl⟩ := mem_image.1 hz
  unfold mult
  rw [card_eq_one]
  refine ⟨e, ?_⟩
  ext f
  rw [mem_filter, mem_singleton]
  exact ⟨fun hf => hinj hf.2, fun hf => ⟨mem_univ _, by rw [hf]⟩⟩

lemma sum_fun_succ {V : Type*} [Fintype V] {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) :
    ∑ x, f x = ∑ a, ∑ x : Fin k → V, f (Fin.cons a x) := by
  rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
  rfl

lemma T3_pat {N : ℕ} (Y : Weight (Fin N)) :
    T3 Y = pat (fun e : Fin 3 => e) (fun e => e + 1) Y.y := by
  have h : ∀ x : Fin 3 → Fin N, (if Function.Injective x then ∏ e, Y.y (x e) (x (e + 1)) else 0)
      = ∏ e, Y.y (x e) (x (e + 1)) := by
    intro x
    split_ifs with hx
    · rfl
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, x a = x b ∧ a ≠ b := by
      simpa [Function.Injective] using hx
    have hcases : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
    symm
    rcases hcases a b hne with h | h
    · exact prod_eq_zero (mem_univ a) (by rw [← h, ← hab, Y.diag])
    · exact prod_eq_zero (mem_univ b) (by rw [← h, hab, Y.diag])
  unfold pat T3
  simp only [h]
  rw [sum_fun_succ]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_fun_succ]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_fun_succ]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique, Fin.prod_univ_three]
  rfl

lemma C4_pat {N : ℕ} (Y : Weight (Fin N)) :
    C4 Y = pat (fun e : Fin 4 => e) (fun e => e + 1) Y.y := by
  unfold pat C4
  rw [sum_fun_succ]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_fun_succ]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_fun_succ]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_fun_succ]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_unique]
  set x : Fin 4 → Fin N := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d default))) with hx
  have hp : ∏ e, Y.y (x e) (x (e + 1)) = Y.y a b * Y.y b c * Y.y c d * Y.y d a := by
    rw [Fin.prod_univ_four]; rfl
  have x0 : x 0 = a := rfl
  have x1 : x 1 = b := rfl
  have x2 : x 2 = c := rfl
  have x3 : x 3 = d := rfl
  rw [hp]
  by_cases hi : Function.Injective x
  · have h1 : c ≠ a := fun h => absurd (@hi 2 0 (by rw [x2, x0, h])) (by decide)
    have h2 : d ≠ a := fun h => absurd (@hi 3 0 (by rw [x3, x0, h])) (by decide)
    have h3 : d ≠ b := fun h => absurd (@hi 3 1 (by rw [x3, x1, h])) (by decide)
    rw [if_pos hi, if_pos ⟨h1, h2, h3⟩]
  rw [if_neg hi]
  split_ifs with h
  swap
  · rfl
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hne
  have hab : a ≠ b := fun e => hne (by rw [e, Y.diag]; ring)
  have hbc : b ≠ c := fun e => hne (by rw [e, Y.diag]; ring)
  have hcd : c ≠ d := fun e => hne (by rw [e, Y.diag]; ring)
  apply hi
  intro u v huv
  fin_cases u <;> fin_cases v <;> first
    | rfl
    | exact absurd huv hab
    | exact absurd huv hab.symm
    | exact absurd huv hbc
    | exact absurd huv hbc.symm
    | exact absurd huv hcd
    | exact absurd huv hcd.symm
    | exact absurd huv h1
    | exact absurd huv h1.symm
    | exact absurd huv h2
    | exact absurd huv h2.symm
    | exact absurd huv h3
    | exact absurd huv h3.symm

/-! ## Assembly -/

lemma emu_const_add {N j : ℕ} (h : (regs N j).Nonempty) (c : ℝ) (g f : SimpleGraph (Fin N) → ℝ)
    (hf : ∀ G ∈ regs N j, f G = c + g G) : Emu N j f = c + Emu N j g := by
  have h0 : ((regs N j).card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  unfold Emu
  rw [sum_congr rfl hf, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ h0]

set_option maxHeartbeats 2000000 in
/-- The first four coefficients. -/
lemma small_bound : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, n ≤ j → j ≤ dg n →
    let a := (1 - pdens n j) / pdens n j
    |Emu (2 * n) j (fun G => ∑ i ∈ Icc 1 4, iteratedDeriv i
          (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial) -
        (a / 4 + (5 * a + a ^ 2) / (12 * ((2 * n : ℕ) : ℝ)))| ≤
      C * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C3, h30, h3⟩ := pat_bound (fun e : Fin 3 => e) (fun e => e + 1) (by decide)
  obtain ⟨C4', h40, h4⟩ := pat_bound (fun e : Fin 4 => e) (fun e => e + 1) (by decide)
  have s3 : simp1 (fun e : Fin 3 => e) (fun e => e + 1) = 3 :=
    simp1_inj _ _ (by decide) (by unfold Function.Injective; decide)
  have s4 : simp1 (fun e : Fin 4 => e) (fun e => e + 1) = 4 :=
    simp1_inj _ _ (by decide) (by unfold Function.Injective; decide)
  -- the constant
  refine ⟨150 + (4 / 3 * 16 * C3 + 256 * (10 + 16 + 16 * C3 + 2 * C4')), ?_⟩
  filter_upwards [h3, h4, eventually_ge_atTop 7] with n hn3 hn4 hn7 j hj hjd a
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hNd
  have hN : (14 : ℝ) ≤ N := by rw [hNd]; exact_mod_cast (by omega : 14 ≤ 2 * n)
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hj0 : 0 < j := by omega
  have hj0' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hd0 : (0 : ℝ) < dg n := by exact_mod_cast (by unfold dg; omega : 0 < dg n)
  have hp0 : 0 < pdens n j := div_pos hj0' hd0
  have hp1 : pdens n j ≤ 1 := by
    unfold pdens; rw [div_le_one hd0]; exact_mod_cast hjd
  have hp2 : (pdens n j)⁻¹ ≤ 2 := by
    unfold pdens
    rw [inv_div, div_le_iff₀ hj0']
    exact_mod_cast (by unfold dg; omega : dg n ≤ 2 * j)
  have haa : a = (pdens n j)⁻¹ - 1 := by
    simp only [a]; rw [sub_div, div_self hp0.ne', one_div]
  have ha0 : 0 ≤ a := by
    have : 1 ≤ (pdens n j)⁻¹ := (one_le_inv₀ hp0).2 hp1
    linarith
  have ha1 : a ≤ 1 := by linarith
  have hne : (regs (2 * n) j).Nonempty := by
    have h := zbar_pos (by omega : 0 < n) (j := j) (by omega) hjd
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    unfold zbar Emu at h
    rw [h0] at h
    simp at h
  set E : SimpleGraph (Fin (2 * n)) → ℝ := fun G =>
    -(4 / 3) * beta (2 * n) 3 * pat (fun e : Fin 3 => e) (fun e => e + 1) (Ymat G (pdens n j)) +
    beta (2 * n) 4 * (10 * (∑ u, ∑ v, Ymat G (pdens n j) u v ^ 4) + 16 * a * (N * (N - 1) * a)
      - 16 * (a - 1) * pat (fun e : Fin 3 => e) (fun e => e + 1) (Ymat G (pdens n j))
      + 2 * pat (fun e : Fin 4 => e) (fun e => e + 1) (Ymat G (pdens n j))) with hE
  have hpt : ∀ G ∈ regs (2 * n) j, (∑ i ∈ Icc 1 4, iteratedDeriv i
      (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial)
        = mainT n a + E G := by
    intro G hG
    set Y := regWeight (by omega : 0 < n) hj0 G hG with hY
    have hYa : Y.a = a := haa.symm
    rw [four_eq (by omega) Y G (pdens n j) rfl, hYa]
    congr 1
    unfold err
    rw [T3_pat, C4_pat, hYa]
    unfold Q
    rw [hYa, Fintype.card_fin, ← hNd]
    rfl
  rw [emu_const_add hne (mainT n a) E _ hpt]
  -- the sizes of `beta`
  have hb : ∀ x : ℝ, N / 2 ≤ x - 0 → 0 < x := fun x h => by linarith
  have hb3 : 0 ≤ beta (2 * n) 3 ∧ beta (2 * n) 3 ≤ 16 / N ^ 3 := by
    rw [beta_three, ← hNd]
    have d1 : N / 2 ≤ N - 1 := by linarith
    have d3 : N / 2 ≤ N - 3 := by linarith
    have d5 : N / 2 ≤ N - 5 := by linarith
    have h := mul_le_mul (mul_le_mul d1 d3 (by positivity) (by linarith)) d5 (by positivity)
      (mul_nonneg (by linarith) (by linarith))
    have hpos : 0 < (N - 1) * (N - 3) * (N - 5) := lt_of_lt_of_le (by positivity) h
    refine ⟨inv_nonneg.2 (by positivity), ?_⟩
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hN0 3]
  have hb4 : 0 ≤ beta (2 * n) 4 ∧ beta (2 * n) 4 ≤ 256 / N ^ 4 := by
    rw [beta_four, ← hNd]
    have d1 : N / 2 ≤ N - 1 := by linarith
    have d3 : N / 2 ≤ N - 3 := by linarith
    have d5 : N / 2 ≤ N - 5 := by linarith
    have d7 : N / 2 ≤ N - 7 := by linarith
    have h := mul_le_mul (mul_le_mul (mul_le_mul d1 d3 (by positivity) (by linarith)) d5
      (by positivity) (mul_nonneg (by linarith) (by linarith))) d7 (by positivity)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    have hpos : 0 < (N - 1) * (N - 3) * (N - 5) * (N - 7) := lt_of_lt_of_le (by positivity) h
    refine ⟨inv_nonneg.2 (by positivity), ?_⟩
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hN0 4]
  -- the error
  set r : ℝ := N ^ (-(3 / 2 : ℝ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hN0.le _
  set M3 := Emu (2 * n) j fun G => pat (fun e : Fin 3 => e) (fun e => e + 1) (Ymat G (pdens n j))
    with hM3
  set M4 := Emu (2 * n) j fun G => pat (fun e : Fin 4 => e) (fun e => e + 1) (Ymat G (pdens n j))
    with hM4
  set M2 := Emu (2 * n) j fun G => ∑ u, ∑ v, Ymat G (pdens n j) u v ^ 4 with hM2
  have hc : ((regs (2 * n) j).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hEm : Emu (2 * n) j E = -(4 / 3) * beta (2 * n) 3 * M3 +
      beta (2 * n) 4 * (10 * M2 + 16 * a * (N * (N - 1) * a) - 16 * (a - 1) * M3 + 2 * M4) := by
    simp only [hE, hM2, hM3, hM4]
    unfold Emu
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul]
    field_simp
  have m3 : |M3| ≤ C3 * N ^ 3 * r := (hn3 j hj hjd).2.2 (by rw [s3])
  have m4 : |M4| ≤ C4' * N ^ 4 * r := (hn4 j hj hjd).2.2 (by rw [s4]; omega)
  have m2 : |M2| ≤ N ^ 2 := by
    have h : ∀ G ∈ regs (2 * n) j,
        |∑ u, ∑ v, Ymat G (pdens n j) u v ^ 4| ≤ N ^ 2 := by
      intro G _
      have h1 : ∀ u v, |Ymat G (pdens n j) u v ^ 4| ≤ 1 := by
        intro u v
        rw [abs_pow]
        refine pow_le_one₀ (abs_nonneg _) ?_
        unfold Ymat
        split_ifs
        · simp
        · rw [abs_le]; rw [haa] at ha0 ha1; constructor <;> linarith
        · simp
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ N fun u _ => ?_).trans_eq ?_
      · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun v _ => h1 u v).trans_eq ?_)
        rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hNd]
      · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, sq, hNd]
    have hc' : (0 : ℝ) < (regs (2 * n) j).card := by exact_mod_cast hne.card_pos
    rw [hM2]
    unfold Emu
    rw [abs_div, abs_of_pos hc', div_le_iff₀ hc']
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans_eq ?_)
    rw [nsmul_eq_mul, mul_comm]
  have hr4 : (N ^ 2)⁻¹ ≤ r := by
    have e : (N ^ 2)⁻¹ = N ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hN0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, hr]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hN2r : 1 ≤ N ^ 2 * r := by
    have := mul_le_mul_of_nonneg_left hr4 (sq_nonneg N)
    rwa [mul_inv_cancel₀ (pow_ne_zero _ hN0.ne')] at this
  have p4 : N ^ 2 ≤ N ^ 4 * r := by
    have := mul_le_mul_of_nonneg_left hN2r (sq_nonneg N)
    rw [mul_one] at this
    exact this.trans_eq (by ring)
  have p34 : N ^ 3 * r ≤ N ^ 4 * r :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 (by norm_num)) hr0
  set X : ℝ := 10 * M2 + 16 * a * (N * (N - 1) * a) - 16 * (a - 1) * M3 + 2 * M4 with hX
  have hXb : |X| ≤ (10 + 16 + 16 * C3 + 2 * C4') * (N ^ 4 * r) := by
    have t1 : |10 * M2| ≤ 10 * (N ^ 4 * r) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10)]
      exact mul_le_mul_of_nonneg_left (m2.trans p4) (by norm_num)
    have t2 : |16 * a * (N * (N - 1) * a)| ≤ 16 * (N ^ 4 * r) := by
      have h1 : 0 ≤ N * (N - 1) := mul_nonneg hN0.le (by linarith)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) (mul_nonneg h1 ha0))]
      have h2 : a * a ≤ 1 := by nlinarith
      have h3 : N * (N - 1) ≤ N ^ 2 := by nlinarith
      have h4 := mul_le_mul h2 h3 h1 zero_le_one
      calc 16 * a * (N * (N - 1) * a) = 16 * ((a * a) * (N * (N - 1))) := by ring
        _ ≤ 16 * (N ^ 4 * r) := mul_le_mul_of_nonneg_left
          (h4.trans ((one_mul _).le.trans p4)) (by norm_num)
    have t3 : |16 * (a - 1) * M3| ≤ 16 * C3 * (N ^ 4 * r) := by
      have h1 : |16 * (a - 1)| ≤ 16 := by
        rw [abs_le]; constructor <;> linarith
      have h2 : |M3| ≤ C3 * (N ^ 4 * r) := by
        refine m3.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left p34 h30
      rw [abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (mul_assoc _ _ _).symm
    have t4 : |2 * M4| ≤ 2 * C4' * (N ^ 4 * r) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc 2 C4', mul_assoc C4'] at *
      exact mul_le_mul_of_nonneg_left m4 (by norm_num)
    have h := (abs_add_le (10 * M2 + 16 * a * (N * (N - 1) * a) - 16 * (a - 1) * M3) (2 * M4)).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
    exact h.trans_eq (by ring)
  have hEb : |Emu (2 * n) j E| ≤
      (4 / 3 * 16 * C3 + 256 * (10 + 16 + 16 * C3 + 2 * C4')) * r := by
    rw [hEm]
    have u1 : |-(4 / 3) * beta (2 * n) 3 * M3| ≤ 4 / 3 * 16 * C3 * r := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 4 / 3),
        abs_of_nonneg hb3.1]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hb3.2 (by norm_num)) m3 (abs_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
    have u2 : |beta (2 * n) 4 * X| ≤ 256 * (10 + 16 + 16 * C3 + 2 * C4') * r := by
      rw [abs_mul, abs_of_nonneg hb4.1]
      refine (mul_le_mul hb4.2 hXb (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    exact (abs_add_le _ _).trans ((add_le_add u1 u2).trans_eq (by ring))
  have hm := main_bound hn7 ha0 ha1
  rw [← hNd] at hm
  have hm' : 150 / N ^ 2 ≤ 150 * r := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hr4 (by norm_num)
  have e : mainT n a + Emu (2 * n) j E - (a / 4 + (5 * a + a ^ 2) / (12 * N))
      = (mainT n a - (a / 4 + (5 * a + a ^ 2) / (12 * N))) + Emu (2 * n) j E := by ring
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add (hm.trans hm') hEb).trans_eq (by ring))

/-- **The mean of the Taylor polynomial.** -/
theorem taylorMean : TaylorMean := by
  refine ⟨4, fun L hL ε hε => ?_⟩
  obtain ⟨C, hsmall⟩ := small_bound
  have hlarge : ∀ i ∈ Icc 5 L, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, n ≤ j → j ≤ dg n →
      |Emu (2 * n) j fun G => iteratedDeriv i
        (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0| ≤
      C * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun i hi => large_bound (mem_Icc.1 hi).1
  choose! D hD using hlarge
  set K : ℝ := C + ∑ i ∈ Icc 5 L, D i / i.factorial with hK
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have hto : Tendsto (fun n : ℕ => K * ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hNt).const_mul K
  filter_upwards [hsmall, (eventually_all_finset (Icc 5 L)).2 hD, hto.eventually_le_const hε,
    eventually_gt_atTop 0] with n h1 h2 h3 hn j hj hjd a
  have h1' := h1 j hj hjd
  simp only at h1'
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n)
  set T : ℕ → SimpleGraph (Fin (2 * n)) → ℝ := fun i G => iteratedDeriv i
    (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 with hT
  have hsplit : Emu (2 * n) j (Ptaylor L n j)
      = Emu (2 * n) j (fun G => ∑ i ∈ Icc 1 4, T i G / i.factorial)
        + ∑ i ∈ Icc 5 L, Emu (2 * n) j (T i) / i.factorial := by
    have hU : ∀ G, Ptaylor L n j G
        = (∑ i ∈ Icc 1 4, T i G / i.factorial) + ∑ i ∈ Icc 5 L, T i G / i.factorial := by
      intro G
      have e : Icc 1 L = Icc 1 4 ∪ Icc 5 L := by
        ext i; simp only [mem_union, mem_Icc]; omega
      have d : Disjoint (Icc 1 4) (Icc 5 L) := by
        rw [disjoint_left]; intro i hi hi'
        rw [mem_Icc] at hi hi'; omega
      unfold Ptaylor
      rw [e, sum_union d]
    unfold Emu
    rw [sum_congr rfl fun G _ => hU G, sum_add_distrib, add_div]
    congr 1
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_div, div_right_comm]
  have hlb : |∑ i ∈ Icc 5 L, Emu (2 * n) j (T i) / i.factorial|
      ≤ (∑ i ∈ Icc 5 L, D i / i.factorial) * N ^ (-(3 / 2 : ℝ)) := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_div, Nat.abs_cast, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h2 i hi j hj hjd) (Nat.cast_nonneg _)
  have htot : |Emu (2 * n) j (Ptaylor L n j) - (a / 4 + (5 * a + a ^ 2) / (12 * N))|
      ≤ K * N ^ (-(3 / 2 : ℝ)) := by
    rw [hsplit, add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add h1' hlb).trans_eq ?_)
    rw [hK]; ring
  refine htot.trans ?_
  have e : N ^ (-(3 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) / N := by
    rw [eq_div_iff hN0.ne']
    conv_lhs => arg 2; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]; norm_num
  rw [e, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h3 hN0.le

/-- **The dense step.** -/
theorem stepDense' : Variance.StepDense' := stepDense'_of_taylorMean taylorMean

end

end OneFactorizations.MeanExpansion

