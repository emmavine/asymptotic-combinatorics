module

public import HamRows.Unif.Mart
public import HamRows.Unif.Tail
public import Variance.BlockUI.Main

/-!
# Proposition 8.2

`bound_mid` is `Variance.BlockUI.bound_a` with the mean of the truncated square under the row by row law as a hypothesis (there: a fourth
moment); this mean is given by `large_values`. The far tail is `Variance.BlockUI.bound_b`.
-/

@[expose] public section

namespace HamRows.Unif

open Finset Equiv Intercalates HamRows.Squares HamRows.First Filter
open Intercalates.Assembly (EU rounds length_rounds)
open Intercalates.Blocks (pathSum_range)
open Schedules (Kern pathSum)
open Variance.BlockUI (Num ovr ovr_nonneg level_le one_level exp_sub_one_le EU_mono EU_add EU_mul bound_b poly_exp tendsto_neg_rpow crude_small)
open scoped Classical Topology

noncomputable section

variable {n m : ℕ} {u : ℕ → ℕ → ℝ}

theorem bound_mid {e2 η c C : ℝ} (N : Num n e2 η c C) {T : ℕ} (hT : T ≤ n) (Z : List (Perm (Fin n)) → ℝ)
    (tail : ∀ u ≥ C, (qKern n).pr T (fun h => u ≤ |Z h|) ≤
      C * Real.exp (-(c * (u ^ 2 * (n : ℝ) ^ (-(2 * η))))) + C * Real.exp (-(c * (u * n) ^ (2 / 3 : ℝ))))
    {L B : ℝ} (mid : (qKern n).E T (fun h => ovr L (Z h)) [] ≤ B) {A : ℝ}
    (rel : LatinSeq.relEnt n T ≤ A * (n : ℝ) ^ (-(2 * e2))) :
    EU n (fun F => if L < |Z (rounds T F)| ∧ |Z (rounds T F)| ≤ (n : ℝ) ^ (1 / 2 + e2 / 2) then Z (rounds T F) ^ 2 else 0) ≤
      A * (n : ℝ) ^ (-e2) + 2 * B + 2 * C * ((n : ℝ) * (n + 1) * Real.exp (-(c / 8 * (n : ℝ) ^ (e2 - 2 * η)))) := by
  have N' := N
  obtain ⟨n1, e2a, e2b, ηa, ηb, c0, C1, h1, h2, h3⟩ := N'
  have nR : (3 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) < n := by linarith
  have nn1 : (1 : ℝ) ≤ n := by linarith
  set lam : ℝ := (n : ℝ) ^ (-e2) with hlam
  have lam0 : 0 < lam := Real.rpow_pos_of_pos n0 _
  set T0 : ℝ := (n : ℝ) ^ (1 / 2 + e2 / 2) with hT0
  have T0n : T0 ≤ n := by
    have := Real.rpow_le_rpow_of_exponent_le nn1 (show 1 / 2 + e2 / 2 ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  set f : List (Perm (Fin n)) → ℝ := fun h => if L < |Z h| ∧ |Z h| ≤ T0 then Z h ^ 2 else 0 with hf
  have f0 : ∀ h, 0 ≤ f h := fun h => by simp only [hf]; split_ifs <;> positivity
  have dv := Variance.Laws.donsker n T hT f lam lam0
  set M : ℝ := (qKern n).E T (fun h => Real.exp (lam * f h)) [] with hM
  have Ef : (qKern n).E T f [] ≤ B := by
    refine le_trans ((qKern n).E_mono fun h _ => ?_) mid
    simp only [hf]
    unfold ovr
    split_ifs with q1 q2 q2
    · exact le_rfl
    · exact absurd q1.1 q2
    · positivity
    · exact le_rfl
  -- the levels
  set lev : ℕ → List (Perm (Fin n)) → ℝ := fun j h => if 1 < lam * ((j : ℝ) + 1) ^ 2 ∧ (j : ℝ) ≤ T0 then
    Real.exp (lam * ((j : ℝ) + 1) ^ 2) * (if (j : ℝ) ≤ |Z h| then 1 else 0) else 0 with hlev
  set X : ℝ := 2 * C * Real.exp (-(c / 8 * (n : ℝ) ^ (e2 - 2 * η))) with hX
  have X0 : 0 ≤ X := by positivity
  have Elev : ∀ j ∈ range (n + 1), (qKern n).E T (lev j) [] ≤ X := by
    intro j _
    by_cases q : 1 < lam * ((j : ℝ) + 1) ^ 2 ∧ (j : ℝ) ≤ T0
    swap
    · have e : lev j = fun _ => 0 := by funext h; simp only [hlev, if_neg q]
      rw [e, (qKern n).E_const]; exact X0
    have e : lev j = fun h => Real.exp (lam * ((j : ℝ) + 1) ^ 2) * (if (j : ℝ) ≤ |Z h| then 1 else 0) := by
      funext h; simp only [hlev, if_pos q]
    obtain ⟨jC, le⟩ := one_level N q.1 q.2
    rw [e, (qKern n).E_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) le
    refine le_trans (le_of_eq ?_) (tail j jC)
    unfold Kern.pr
    congr 1
  have point : ∀ h, Real.exp (lam * f h) - 1 ≤ 2 * lam * f h + ∑ j ∈ range (n + 1), lev j h := by
    intro h
    refine (exp_sub_one_le (mul_nonneg lam0.le (f0 h))).trans ?_
    rw [mul_assoc]
    have lv := level_le (z := Z h) lam0 T0n
    refine add_le_add le_rfl (le_trans ?_ (lv.trans (sum_le_sum fun j _ => ?_)))
    · by_cases q : L < |Z h| ∧ |Z h| ≤ T0
      · have e : f h = Z h ^ 2 := by simp only [hf, if_pos q]
        rw [e]
        by_cases k : 1 < lam * Z h ^ 2
        · rw [if_pos k, if_pos ⟨k, q.2⟩]
        · rw [if_neg k]; split_ifs <;> positivity
      · have e : f h = 0 := by simp only [hf, if_neg q]
        rw [e, mul_zero, if_neg (by norm_num)]
        split_ifs <;> positivity
    · simp only [hlev]
      refine le_of_eq (if_congr Iff.rfl (congrArg _ (if_congr Iff.rfl rfl rfl)) rfl)
  have M1 : M - 1 ≤ 2 * lam * B + (n + 1) * X := by
    have e : M - 1 = (qKern n).E T (fun h => Real.exp (lam * f h) - 1) [] := by
      rw [(qKern n).E_sub, (qKern n).E_const]
    rw [e]
    refine ((qKern n).E_mono fun h _ => point h).trans ?_
    rw [(qKern n).E_add, (qKern n).E_mul, (qKern n).E_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left Ef (by positivity)) ?_
    refine (sum_le_card_nsmul _ _ _ Elev).trans (le_of_eq ?_)
    rw [card_range, nsmul_eq_mul]; push_cast; ring
  have Mpos : 0 < M := by
    have : (1 : ℝ) ≤ M := by
      rw [hM, ← (qKern n).E_const T (1 : ℝ) []]
      exact (qKern n).E_mono fun h _ => Real.one_le_exp (mul_nonneg lam0.le (f0 h))
    linarith
  have lg : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos Mpos
  refine dv.trans ?_
  rw [div_le_iff₀ lam0]
  have e1 : A * (n : ℝ) ^ (-(2 * e2)) = A * lam * lam := by
    rw [mul_assoc, hlam, ← Real.rpow_add n0]; congr 2; ring
  have nl : 1 ≤ n * lam := by
    have : (n : ℝ) * lam = (n : ℝ) ^ (1 + -e2) := by rw [Real.rpow_add n0, Real.rpow_one]
    rw [this]; exact Real.one_le_rpow nn1 (by linarith)
  have e2' : (n + 1) * X ≤ 2 * C * ((n : ℝ) * (n + 1) * Real.exp (-(c / 8 * (n : ℝ) ^ (e2 - 2 * η)))) * lam := by
    have := mul_le_mul_of_nonneg_left nl (show 0 ≤ ((n : ℝ) + 1) * X by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
    rw [hX]; ring
  rw [e1] at rel
  linarith

/-! ## The normalised martingale -/

/-- `martL u / √n` for histories of length `m`. -/
def Zm (u : ℕ → ℕ → ℝ) (m n : ℕ) (h : List (Perm (Fin n))) : ℝ := if h.length = m then martL u h / √n else 0

theorem abs_ex_Yu (hu : Coef u) (h : List (Perm (Fin n))) : |ex (hostG h) (Yu u h)| ≤ h.length := by
  have b : ∀ σ, |Yu u h σ| ≤ h.length := fun σ => (abs_Yu_le hu h σ).trans (Reveal.Wh_le h σ)
  by_cases ne : (matchings (hostG h)).Nonempty
  · exact (abs_ex_le _).trans (ex_le_of_le ne fun σ _ => b σ)
  · rw [not_nonempty_iff_eq_empty] at ne
    unfold ex
    rw [ne, sum_empty, zero_div, abs_zero]; exact Nat.cast_nonneg _

theorem abs_Zm_le (hu : Coef u) (hm : m ≤ n) (hn : 2 ≤ n) (h : List (Perm (Fin n))) : |Zm u m n h| ≤ (n : ℝ) ^ 3 := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  unfold Zm
  split_ifs with hl
  swap
  · rw [abs_zero]; positivity
  have a : |martL u h| ≤ n * (2 * n) := by
    unfold martL
    rw [pathSum_range]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have one : ∀ s ∈ range h.length, |Yu u (h.take s) (row h s) - ex (hostG (h.take s)) (Yu u (h.take s))| ≤ 2 * n := by
      intro s hs
      have l1 : ((h.take s).length : ℝ) ≤ n := by
        have := take_len (mem_range.1 hs)
        rw [this]; exact_mod_cast (by have := mem_range.1 hs; omega : s ≤ n)
      have b1 := (abs_Yu_le hu (h.take s) (row h s)).trans (Reveal.Wh_le _ _)
      have b2 := abs_ex_Yu hu (h.take s)
      exact (abs_sub _ _).trans (by linarith)
    refine (sum_le_sum one).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : h.length ≤ n)) (by positivity)
  have s1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by linarith)
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by linarith)]
  calc |martL u h| ≤ n * (2 * n) := a
    _ ≤ n * (n * n) := by gcongr
    _ = (n : ℝ) ^ 3 := by ring
    _ ≤ (n : ℝ) ^ 3 * √n := le_mul_of_one_le_right (by positivity) s1

theorem Vu_le (hu : Coef u) (hm : m ≤ n) (hn : 0 < n) : Vu u m n ≤ 3 * n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have s : ∑ s ∈ range m, ∑ r ∈ range s, u r s ^ 2 ≤ (n : ℝ) * n := by
    have one : ∀ s ∈ range m, ∑ r ∈ range s, u r s ^ 2 ≤ (n : ℝ) := by
      intro s hs
      refine (sum_le_sum fun r _ => (sq_le_one_iff_abs_le_one _).2 (hu r s)).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast (by have := mem_range.1 hs; omega : s ≤ n)
    refine (sum_le_sum one).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) n0.le
  unfold Vu
  calc Real.exp 1 / n * ∑ s ∈ range m, ∑ r ∈ range s, u r s ^ 2 ≤ 3 / n * (n * n) :=
        mul_le_mul (div_le_div_of_nonneg_right e3 n0.le) s (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 3 * n := by field_simp

/-- The large values under the row by row law. -/
theorem mid_bound (hu : Coef u) (hm : 2 * m ≤ n) (hn : 0 < n) {l η : ℝ} (hl : 0 < l) (hη0 : 0 ≤ η) (hη : η ≤ 1) (V0 : 0 < Vu u m n)
    (h1 : (qKern n).E m (fun h => |M2 u m h - Vu u m n|) [] ≤ η * Vu u m n)
    (h2 : ∑ s ∈ range m, (qKern n).E s (fun h => (qKern n).mean (fun σ => xi u h σ ^ 4) h) [] ≤ η * Vu u m n ^ 2) :
    (qKern n).E m (fun h => ovr l (Zm u m n h)) [] ≤ 2736 / l ^ 2 + 24 * η := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
  have V3 := Vu_le hu (by omega : m ≤ n) hn
  set V := Vu u m n
  have lv := large_values (qKern n) (xi u) V (T := m) (fun h _ => mean_xi u h) V0 (l := l * √n / 2) (by positivity)
  have e : (qKern n).E m (fun h => ovr l (Zm u m n h)) [] = (n : ℝ)⁻¹ * (qKern n).E m (fun h =>
      if 2 * (l * √n / 2) < |pathSum (xi u) h| then pathSum (xi u) h ^ 2 else 0) [] := by
    rw [← Kern.E_mul]
    refine E_congr_rect hm m [] rect_nil (by simp) fun h hl' hh => ?_
    simp only [List.nil_append] at hh ⊢
    have hl' : h.length = m := by simpa using hl'
    unfold ovr Zm
    rw [if_pos hl', mart_eq hm hl' hh, abs_div, abs_of_pos s0, show 2 * (l * √(n : ℝ) / 2) = l * √n by ring]
    have : (l < |pathSum (xi u) h| / √n) ↔ l * √n < |pathSum (xi u) h| := lt_div_iff₀ s0
    simp only [this]
    split_ifs
    · rw [div_pow, s2, div_eq_inv_mul]
    · rw [mul_zero]
  have a : (qKern n).E m (fun h => |Asum (qKern n) (xi u) h - V|) [] ≤ η * V := by
    refine le_trans (le_of_eq ?_) h1
    refine Kern.E_congr _ fun h hl' => ?_
    have hl' : h.length = m := by simpa using hl'
    unfold Asum M2
    rw [pathSum_range, hl']; rfl
  have b : ∑ s ∈ range m, (qKern n).E s (four (qKern n) (xi u)) [] ≤ η * V ^ 2 := h2
  rw [e, inv_mul_le_iff₀ n0]
  refine lv.trans ?_
  have c1 : 4 * (16 * V ^ 2 + 3 * ∑ s ∈ range m, (qKern n).E s (four (qKern n) (xi u)) []) / (l * √n / 2) ^ 2 ≤ n * (2736 / l ^ 2) := by
    have e1 : (l * √(n : ℝ) / 2) ^ 2 = l ^ 2 * n / 4 := by rw [div_pow, mul_pow, s2]; norm_num
    rw [e1, div_le_iff₀ (by positivity)]
    have e2 : n * (2736 / l ^ 2) * (l ^ 2 * n / 4) = 684 * (n : ℝ) ^ 2 := by field_simp; ring
    rw [e2]
    have v2 : V ^ 2 ≤ 9 * (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ V0.le V3 2; linarith [show (3 * (n : ℝ)) ^ 2 = 9 * (n : ℝ) ^ 2 by ring]
    have : η * V ^ 2 ≤ V ^ 2 := mul_le_of_le_one_left (sq_nonneg V) hη
    linarith
  have c2 : 8 * (qKern n).E m (fun h => |Asum (qKern n) (xi u) h - V|) [] ≤ n * (24 * η) := by
    have := mul_le_mul_of_nonneg_left V3 hη0
    linarith
  linarith

/-! ## The martingale under the uniform law -/

theorem poly_two {N X : ℝ} (hN : 1 ≤ N) (hX : 0 ≤ X) : N * (N + 1) * X ≤ 2 * (N ^ 2 * X) := by
  have : N * (N + 1) ≤ 2 * N ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right this hX
  linarith

set_option maxHeartbeats 1000000 in
theorem uniformM (PN : PairNear) (DS : DeltaSmall) (TT : Tails) :
    ∃ κ > (0 : ℝ), κ ≤ 1 / 1000 ∧ ∀ c₁ > (0 : ℝ), ∀ c₂ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ l : ℝ, 0 < l ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ,
      (m : ℝ) ≤ κ * n → c₂ * n ≤ m → ∀ u, Coef u → c₁ * (m : ℝ) ^ 2 / n ≤ Vu u m n →
        EU n (fun F => ovr l (Zm u m n (rounds m F))) ≤ ε := by
  obtain ⟨c0, c00, A0, m0, rel⟩ := Variance.Rate.entropyRate
  obtain ⟨Cc, m1, crude⟩ := Variance.Laws.crude
  obtain ⟨κ₀, κ₀0, κ₀1, UM⟩ := uniform_moments PN DS TT
  set δ : ℝ := min (1 / 200) (c0 / 128) with hδ
  have δ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have δ1 : δ ≤ 1 / 200 := min_le_left _ _
  have δc : 128 * δ ≤ c0 := by have := min_le_right (1 / 200) (c0 / 128); linarith
  set κ := min κ₀ (δ / 1000) with hκ
  have κ0 : 0 < κ := lt_min κ₀0 (by positivity)
  have κ1 : κ ≤ 1 / 1000 := (min_le_left _ _).trans κ₀1
  have κδ : 50 * κ ≤ δ := by have := min_le_right κ₀ (δ / 1000); linarith
  obtain ⟨C₂, C₂1, m2, tail⟩ := mart_tail_form δ0 (by linarith) κ0 κ1 κδ PN TT
  refine ⟨κ, κ0, κ1, fun c₁ hc₁ c₂ hc₂ ε hε => ?_⟩
  set e2 : ℝ := 64 * δ with he2
  set η : ℝ := 8 * δ with hη
  set c : ℝ := 1 / (4 * C₂) with hc
  have cpos : 0 < c := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 := ⟨2, rfl⟩
  have C1 : 1 ≤ C := by rw [hC]; norm_num
  set A : ℝ := max A0 0 with hA
  have κ0' : 0 < e2 - 2 * η := by rw [he2, hη]; linarith
  have e2a : 0 < e2 := by positivity
  -- the level
  set η' := min 1 (ε / 192) with hη'
  have η'0 : 0 < η' := lt_min one_pos (by positivity)
  set l : ℝ := √(21888 / ε) with hl
  have l0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have l2 : l ^ 2 = 21888 / ε := Real.sq_sqrt (by positivity)
  have midε : 2736 / l ^ 2 + 24 * η' ≤ ε / 4 := by
    have a : 2736 / l ^ 2 = ε / 8 := by rw [l2]; field_simp; norm_num
    have b : 24 * η' ≤ ε / 8 := by have := min_le_right 1 (ε / 192); linarith
    linarith
  obtain ⟨Lm, Lm0, m3, UM⟩ := UM c₁ hc₁ η' η'0
  -- the errors tend to zero
  have lim : Tendsto (fun n : ℕ => A * (n : ℝ) ^ (-e2) + 2 * C * (2 * ((n : ℝ) ^ 2 *
      Real.exp (-(c / 8 * (n : ℝ) ^ (e2 - 2 * η))))) + 2 * C * ((n : ℝ) ^ 6 * Real.exp (-(c / 2 * (n : ℝ) ^ (1 : ℝ)))))
      atTop (𝓝 0) := by
    have a1 := (tendsto_neg_rpow e2a).const_mul A
    have a2 := ((poly_exp 2 κ0' (show 0 < c / 8 by linarith)).const_mul 2).const_mul (2 * C)
    have a3 := (poly_exp 6 one_pos (show 0 < c / 2 by linarith)).const_mul (2 * C)
    have := (a1.add a2).add a3
    simpa only [mul_zero, add_zero] using this
  have g1 : ∀ᶠ n : ℕ in atTop, 8 * (n : ℝ) ^ (-e2) ≤ c * (n : ℝ) ^ (-(2 * η)) := by
    have t := (tendsto_neg_rpow κ0').const_mul 8
    rw [mul_zero] at t
    filter_upwards [t.eventually_le_const cpos, eventually_ge_atTop 1] with n h hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ) ^ (-(2 * η)) from Real.rpow_nonneg n0.le _)
    refine le_trans (le_of_eq ?_) this
    rw [mul_assoc, ← Real.rpow_add n0]; congr 2; ring
  have g2 : ∀ᶠ n : ℕ in atTop, 8 * (n : ℝ) ^ (-(e2 / 3)) ≤ c := by
    have t := (tendsto_neg_rpow (show 0 < e2 / 3 by linarith)).const_mul 8
    rw [mul_zero] at t
    exact t.eventually_le_const cpos
  have g3 : ∀ᶠ n : ℕ in atTop, 2 * C + 2 ≤ (n : ℝ) ^ (e2 / 2) :=
    ((tendsto_rpow_atTop (show 0 < e2 / 2 by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  have g4 : ∀ᶠ n : ℕ in atTop, Lm / c₂ ^ 2 ≤ (n : ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  obtain ⟨m4, H⟩ := eventually_atTop.1 (g1.and (g2.and (g3.and (g4.and ((crude_small (Cc := Cc) cpos
    (show 0 < e2 / 3 by linarith)).and ((lim.eventually_le_const (show 0 < ε / 2 by linarith)).and
      (LatinSeq.eventually_mul_bsize_le 2)))))))
  refine ⟨l, l0, max (max (max m0 m1) (max m2 m3)) (max m4 3), fun n hn m hm hm2 u hu hV => ?_⟩
  obtain ⟨q1, q2, q3, q4', q4, q5, q6⟩ := H n (by omega)
  have q7 : 2 * LatinSeq.blockSize n ≤ n := q6
  have n3 : 3 ≤ n := by omega
  have nR : (3 : ℝ) ≤ n := by exact_mod_cast n3
  have n0 : (0 : ℝ) < n := by linarith
  have m1000 : 1000 * m ≤ n := by
    have : (1000 * m : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have N : Num n e2 η c C := ⟨n3, e2a, by rw [he2]; linarith, by positivity, by rw [he2, hη]; linarith, cpos, C1, q1, q2, q3⟩
  have Tn : m ≤ n := by omega
  set Z : List (Perm (Fin n)) → ℝ := Zm u m n with hZ
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have tail' : ∀ w ≥ C, (qKern n).pr m (fun h => w ≤ |Z h|) ≤
      C * Real.exp (-(c * (w ^ 2 * (n : ℝ) ^ (-(2 * η))))) + C * Real.exp (-(c * (w * n) ^ (2 / 3 : ℝ))) := by
    intro w hw
    have w0 : 0 < w := by linarith
    rw [hC]
    refine le_trans (le_of_eq ?_) (tail n (by omega) m hm u hu w w0)
    unfold Kern.pr
    refine Kern.E_congr _ fun h hl' => ?_
    have hl' : h.length = m := by simpa using hl'
    refine if_congr ?_ rfl rfl
    change w ≤ |Zm u m n h| ↔ w * √n ≤ |martL u h|
    unfold Zm
    rw [if_pos hl', abs_div, abs_of_pos s0, le_div_iff₀ s0]
  have hL : Lm * n ≤ (m : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at q4'
    have b := mul_le_mul_of_nonneg_right q4' n0.le
    have d : (c₂ * n) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm2 2
    linarith
  obtain ⟨V0, um1, um2⟩ := UM n (by omega) m (hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) n0.le)) hL u hu hV
  have mid := (mid_bound hu (by omega) (by omega) l0 η'0.le (min_le_left _ _) V0 um1 um2).trans midε
  have rel' : LatinSeq.relEnt n m ≤ A * (n : ℝ) ^ (-(2 * e2)) := by
    refine (rel n (by omega) m (by omega)).trans ?_
    have r0 : 0 ≤ (n : ℝ) ^ (-c0) := Real.rpow_nonneg n0.le _
    refine (mul_le_mul_of_nonneg_right (le_max_left A0 0) r0).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [he2]; linarith)
  have ba := bound_mid N Tn Z tail' mid rel'
  have bb := bound_b N (Cc := Cc) (T := m) Z (fun f f0 => crude n (by omega) m Tn f f0) (fun h => abs_Zm_le hu Tn (by omega) h)
    (fun w hw => by
      refine le_trans (le_of_eq ?_) (tail' w hw)
      rfl)
  have split : ∀ F : Fin n → Perm (Fin n), ovr l (Z (rounds m F)) ≤
      (if l < |Z (rounds m F)| ∧ |Z (rounds m F)| ≤ (n : ℝ) ^ (1 / 2 + e2 / 2) then Z (rounds m F) ^ 2 else 0) +
        ovr ((n : ℝ) ^ (1 / 2 + e2 / 2)) (Z (rounds m F)) := by
    intro F
    unfold ovr
    by_cases p1 : l < |Z (rounds m F)|
    · by_cases p2 : |Z (rounds m F)| ≤ (n : ℝ) ^ (1 / 2 + e2 / 2)
      · rw [if_pos p1, if_pos ⟨p1, p2⟩, if_neg (not_lt.2 p2), add_zero]
      · rw [if_pos p1, if_neg fun q => p2 q.2, if_pos (not_le.1 p2), zero_add]
    · rw [if_neg p1]
      exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  refine (EU_mono split).trans ?_
  rw [EU_add]
  set X : ℝ := Real.exp (-(c / 8 * (n : ℝ) ^ (e2 - 2 * η))) with hX
  have t2 : 2 * C * ((n : ℝ) * (n + 1) * X) ≤ 2 * C * (2 * ((n : ℝ) ^ 2 * X)) :=
    mul_le_mul_of_nonneg_left (poly_two (by linarith) (Real.exp_pos _).le) (by linarith)
  have t3 : Real.exp (Cc * (n * Real.log n ^ 2)) * ((n : ℝ) ^ 6 * (2 * C * Real.exp (-(c * (n : ℝ) ^ (1 + e2 / 3))))) ≤
      2 * C * ((n : ℝ) ^ 6 * Real.exp (-(c / 2 * (n : ℝ) ^ (1 : ℝ)))) := by
    have := mul_le_mul_of_nonneg_left q4 (show 0 ≤ 2 * C * (n : ℝ) ^ 6 by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  linarith

/-! ## Proposition 8.2 -/

theorem split_ovr {S Z R l : ℝ} (e : S = Z + R) : (if 2 * l < |S| then S ^ 2 else 0) ≤ 4 * ovr l Z + 4 * R ^ 2 := by
  have o := ovr_nonneg l Z
  split_ifs with q
  · have t : |S| ≤ |Z| + |R| := by rw [e]; exact abs_add_le _ _
    rcases le_total |R| |Z| with c | c
    · have : ovr l Z = Z ^ 2 := if_pos (by linarith)
      rw [this, ← sq_abs S, ← sq_abs Z]
      nlinarith [abs_nonneg S, abs_nonneg Z, sq_nonneg R]
    · rw [← sq_abs S, ← sq_abs R]
      nlinarith [abs_nonneg S, abs_nonneg R]
  · positivity

theorem stepUniform : StepUniform := by
  intro PN DS TT _
  obtain ⟨κ, κ0, κ1, H⟩ := uniformM PN DS TT
  refine ⟨κ, κ0, κ1, fun c₁ hc₁ c₂ hc₂ ε hε => ?_⟩
  obtain ⟨l, l0, n₁, H⟩ := H c₁ hc₁ c₂ hc₂ (ε / 8) (by positivity)
  obtain ⟨n₂, D⟩ := DS (ε / 8) (by positivity)
  refine ⟨2 * l, max (max n₁ n₂) 1, fun n hn m hm hm2 u hu hV => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m1000 : 1000 * m ≤ n := by
    have : (1000 * m : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have a := H n (by omega) m hm hm2 u hu hV
  have b := (D n (by omega) m m1000).2.1
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
  have pt : ∀ F : Fin n → Perm (Fin n), (if 2 * l * √n < |statL u (rounds m F)| then statL u (rounds m F) ^ 2 / n else 0) ≤
      4 * ovr l (Zm u m n (rounds m F)) + 4 / n * DeltaL (rounds m F) ^ 2 := by
    intro F
    set h := rounds m F
    have hl : h.length = m := length_rounds m F
    have e : statL u h / √n = Zm u m n h + (statL u h - martL u h) / √n := by unfold Zm; rw [if_pos hl]; ring
    have sp := split_ovr (l := l) e
    have r : ((statL u h - martL u h) / √n) ^ 2 ≤ DeltaL h ^ 2 / n := by
      rw [div_pow, s2]
      refine div_le_div_of_nonneg_right ?_ n0.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (comp_le hu h) 2
    have c : (2 * l < |statL u h / √n|) ↔ 2 * l * √n < |statL u h| := by rw [abs_div, abs_of_pos s0]; exact lt_div_iff₀ s0
    rw [div_pow, s2] at sp
    simp only [c] at sp
    refine sp.trans ?_
    have : 4 / n * DeltaL h ^ 2 = 4 * (DeltaL h ^ 2 / n) := by ring
    rw [this]; linarith
  refine (EU_mono pt).trans ?_
  rw [EU_add, EU_mul, EU_mul]
  have d : 4 / n * EU n (fun F => DeltaL (rounds m F) ^ 2) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    have mn : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
    have q : (m : ℝ) ^ 4 / (n : ℝ) ^ 3 ≤ n := by
      rw [div_le_iff₀ (by positivity)]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) mn 4).trans (le_of_eq (by ring))
    calc 4 / n * (ε / 8 * ((m : ℝ) ^ 4 / (n : ℝ) ^ 3)) ≤ 4 / n * (ε / 8 * n) := by gcongr
      _ = ε / 2 := by field_simp; norm_num
  linarith

end

end HamRows.Unif
