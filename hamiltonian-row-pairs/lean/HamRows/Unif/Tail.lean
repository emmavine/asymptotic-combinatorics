module

public import HamRows.First.Main

/-!
# The exponential tail of the martingale (Proposition 8.1)

For `|λ| ≤ θ = n^(-4 δ)`, `E exp (λ M) ≤ exp (C λ² n^(1 + 8 δ))`; in the form used by `Variance.BlockUI`:
`P (|M| ≥ u √n) ≤ C exp (-c u² n^(-16 δ)) + C exp (-c (u n)^(2/3))`.
-/

@[expose] public section

namespace HamRows.Unif

open Finset Equiv Intercalates HamRows.Squares HamRows.First Filter
open Schedules (Kern pathSum pathSum_append)
open Intercalates.Blocks (pathSum_range)
open scoped Classical Topology

noncomputable section

variable {n m : ℕ} {u : ℕ → ℕ → ℝ}

theorem exp_le_quad (x : ℝ) : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have e1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases le_total |x| 1 with h | h
  · have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h)).2
    nlinarith [sq_nonneg x]
  · have x2 : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    rcases le_total 0 x with p | p
    · rw [abs_of_nonneg p] at *
      nlinarith [Real.exp_pos x]
    · rw [abs_of_nonpos p] at *
      have : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 p
      nlinarith [sq_nonneg x]

/-- One row. -/
theorem row_mgf {h : List (Perm (Fin n))} (ne : (nextSet h).Nonempty) (hu : Coef u) {K C₀ θ lam : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1)
    (hK : |ex (hostG h) (Yu u h)| ≤ K) (hW : ex (hostG h) (fun σ => Real.exp (2 * θ * Wh h σ)) ≤ C₀) (hl : |lam| ≤ θ) :
    ex (hostG h) (fun σ => Real.exp (lam * (Yu u h σ - ex (hostG h) (Yu u h)))) ≤ Real.exp (2 * Real.exp (2 * K) * C₀ * (lam ^ 2 / θ ^ 2)) := by
  set y := ex (hostG h) (Yu u h) with hy
  have K0 : 0 ≤ K := (abs_nonneg _).trans hK
  have pt : ∀ σ ∈ matchings (hostG h), Real.exp (lam * (Yu u h σ - y)) ≤
      1 + (lam * (Yu u h σ - y) + 2 * lam ^ 2 / θ ^ 2 * Real.exp (2 * K) * Real.exp (2 * θ * Wh h σ)) := by
    intro σ _
    set η := Yu u h σ - y with hη
    have a : |η| ≤ Wh h σ + K := (abs_sub _ _).trans (add_le_add (abs_Yu_le hu h σ) hK)
    have b := exp_le_quad (lam * η)
    have c : |lam * η| ≤ θ * |η| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    have d : (θ * |η|) ^ 2 ≤ 2 * Real.exp (θ * |η|) := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ θ * |η| by positivity)
      have := mul_nonneg θ0.le (abs_nonneg η); linarith
    have e : (lam * η) ^ 2 * Real.exp |lam * η| ≤ 2 * lam ^ 2 / θ ^ 2 * Real.exp (2 * K) * Real.exp (2 * θ * Wh h σ) := by
      calc (lam * η) ^ 2 * Real.exp |lam * η| ≤ (lam * η) ^ 2 * Real.exp (θ * |η|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 c) (sq_nonneg _)
        _ = lam ^ 2 / θ ^ 2 * ((θ * |η|) ^ 2 * Real.exp (θ * |η|)) := by rw [mul_pow, mul_pow, sq_abs]; field_simp
        _ ≤ lam ^ 2 / θ ^ 2 * (2 * Real.exp (θ * |η|) * Real.exp (θ * |η|)) := by gcongr
        _ = 2 * lam ^ 2 / θ ^ 2 * Real.exp (2 * (θ * |η|)) := by
            rw [show 2 * (θ * |η|) = θ * |η| + θ * |η| by ring, Real.exp_add]; ring
        _ ≤ 2 * lam ^ 2 / θ ^ 2 * (Real.exp (2 * K) * Real.exp (2 * θ * Wh h σ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_left a θ0.le
            have : θ * K ≤ K := by nlinarith
            linarith
        _ = _ := by ring
    linarith
  refine (ex_mono pt).trans ?_
  rw [ex_add, ex_const ne, ex_add, ex_const_mul, ex_const_mul]
  have z : ex (hostG h) (fun σ => Yu u h σ - y) = 0 := by rw [ex_sub, ex_const ne]; exact sub_self _
  rw [z, mul_zero, zero_add]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 2 * lam ^ 2 / θ ^ 2 * Real.exp (2 * K))
  have e : 2 * Real.exp (2 * K) * C₀ * (lam ^ 2 / θ ^ 2) = 2 * lam ^ 2 / θ ^ 2 * Real.exp (2 * K) * C₀ := by ring
  rw [e]; linarith

/-- The martingale. -/
theorem mart_mgf {lam c : ℝ} (hm : 2 * m ≤ n) (one : ∀ h : List (Perm (Fin n)), Rect h → h.length < m →
    ex (hostG h) (fun σ => Real.exp (lam * (Yu u h σ - ex (hostG h) (Yu u h)))) ≤ Real.exp c) :
    (qKern n).E m (fun h => Real.exp (lam * martL u h)) [] ≤ Real.exp (m * c) := by
  suffices S : ∀ j ≤ m, (qKern n).E j (fun h => Real.exp (lam * martL u h)) [] ≤ Real.exp (j * c) from S m le_rfl
  intro j
  induction j with
  | zero => intro _; simp [Kern.E, martL]
  | succ j ih =>
    intro hj
    rw [Kern.E_succ_real]
    refine (E_mono_rect (g := fun h => Real.exp c * Real.exp (lam * martL u h)) (by omega) fun h hl hh => ?_).trans ?_
    · have e : ∀ σ, Real.exp (lam * martL u (h ++ [σ])) = Real.exp (lam * martL u h) * Real.exp (lam * (Yu u h σ - ex (hostG h) (Yu u h))) := by
        intro σ
        unfold martL
        rw [pathSum_append, mul_add, Real.exp_add]
      simp only [e]
      rw [Kern.mean_mul, mean_ex (nextSet_nonempty hh (by omega)), mul_comm]
      exact mul_le_mul_of_nonneg_right (one h hh (by omega)) (Real.exp_pos _).le
    · rw [Kern.E_mul]
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Markov. -/
theorem mart_tail {lam v B : ℝ} (hl : 0 ≤ lam) (h1 : (qKern n).E m (fun h => Real.exp (lam * martL u h)) [] ≤ B)
    (h2 : (qKern n).E m (fun h => Real.exp (-lam * martL u h)) [] ≤ B) :
    (qKern n).pr m (fun h => v ≤ |martL u h|) ≤ 2 * (Real.exp (-(lam * v)) * B) := by
  unfold Kern.pr
  have pt : (qKern n).E m (fun h => if v ≤ |martL u h| then (1 : ℝ) else 0) [] ≤
      (qKern n).E m (fun h => Real.exp (-(lam * v)) * Real.exp (lam * martL u h) + Real.exp (-(lam * v)) * Real.exp (-lam * martL u h)) [] := by
    refine Kern.E_mono _ fun h _ => ?_
    split_ifs with q
    · rw [← Real.exp_add, ← Real.exp_add]
      rcases le_total 0 (martL u h) with p | p
      · rw [abs_of_nonneg p] at q
        have : 1 ≤ Real.exp (-(lam * v) + lam * martL u h) := Real.one_le_exp (by nlinarith)
        have := Real.exp_pos (-(lam * v) + -lam * martL u h); linarith
      · rw [abs_of_nonpos p] at q
        have : 1 ≤ Real.exp (-(lam * v) + -lam * martL u h) := Real.one_le_exp (by nlinarith)
        have := Real.exp_pos (-(lam * v) + lam * martL u h); linarith
    · positivity
  refine pt.trans ?_
  rw [Kern.E_add, Kern.E_mul, Kern.E_mul]
  have a := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(lam * v))).le
  have b := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(lam * v))).le
  linarith

/-- The two regimes of the tail: `X = 1 / θ`, `v = w √n`. -/
theorem tail_regimes {C₂ N X v P : ℝ} (hC : 1 ≤ C₂) (hN : 0 < N) (hX : 1 ≤ X) (hv : 0 ≤ v)
    (H : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 / X → P ≤ 2 * (Real.exp (-(lam * v)) * Real.exp (N * (C₂ * (lam ^ 2 * X ^ 2))))) :
    (v ≤ 2 * C₂ * N * X ∧ P ≤ 2 * Real.exp (-(v ^ 2 / (4 * C₂ * N * X ^ 2)))) ∨
      (2 * C₂ * N * X ≤ v ∧ P ≤ 2 * Real.exp (-(v / (2 * X)))) := by
  have X0 : 0 < X := by linarith
  have C0 : 0 < C₂ := by linarith
  rcases le_total v (2 * C₂ * N * X) with q | q
  · refine .inl ⟨q, ?_⟩
    have := H (v / (2 * C₂ * N * X ^ 2)) (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) X0]
      have := mul_le_mul_of_nonneg_right q X0.le
      linarith)
    refine this.trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 2; field_simp; ring
  · refine .inr ⟨q, ?_⟩
    have := H (1 / X) (by positivity) le_rfl
    refine this.trans ?_
    rw [← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
    have e : N * (C₂ * ((1 / X) ^ 2 * X ^ 2)) = C₂ * N := by field_simp
    rw [e]
    have : C₂ * N ≤ v / (2 * X) := by rw [le_div_iff₀ (by positivity)]; linarith
    have : 1 / X * v = 2 * (v / (2 * X)) := by field_simp
    linarith

/-- The form of the tail which is used in `Variance.BlockUI`, for `v = w √n`, `η = 8 δ`. -/
theorem tail_form {C₂ w P δ : ℝ} (hC : 1 ≤ C₂) (hδ : 0 < δ) (hn : 1 ≤ n) (hw : 0 < w)
    (H : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 / (n : ℝ) ^ (4 * δ) →
      P ≤ 2 * (Real.exp (-(lam * (w * √n))) * Real.exp (n * (C₂ * (lam ^ 2 * ((n : ℝ) ^ (4 * δ)) ^ 2))))) :
    P ≤ 2 * Real.exp (-(1 / (4 * C₂) * (w ^ 2 * (n : ℝ) ^ (-(2 * (8 * δ)))))) + 2 * Real.exp (-(1 / (4 * C₂) * (w * n) ^ (2 / 3 : ℝ))) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
  have C0 : 0 < C₂ := by linarith
  have c1 : 1 / (4 * C₂) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set X := (n : ℝ) ^ (4 * δ) with hX
  have X1 : 1 ≤ X := Real.one_le_rpow n1 (by positivity)
  have X0 : 0 < X := by linarith
  have e1 := Real.exp_pos (-(1 / (4 * C₂) * (w ^ 2 * (n : ℝ) ^ (-(2 * (8 * δ))))))
  have e2 := Real.exp_pos (-(1 / (4 * C₂) * (w * n) ^ (2 / 3 : ℝ)))
  have pX : (n : ℝ) ^ (-(2 * (8 * δ))) = (X ^ 4)⁻¹ := by
    rw [Real.rpow_neg n0.le, hX, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 2; push_cast; ring
  rcases tail_regimes hC n0 X1 (by positivity) H with ⟨-, a⟩ | ⟨-, a⟩
  · refine a.trans (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) two_pos.le) (le_add_of_nonneg_right (by positivity)))
    rw [mul_pow, s2, pX]
    have : w ^ 2 * n / (4 * C₂ * n * X ^ 2) = 1 / (4 * C₂) * (w ^ 2 * (X ^ 2)⁻¹) := by field_simp
    rw [this]
    have : (X ^ 4)⁻¹ ≤ (X ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ X1 (by norm_num))
    gcongr
  · -- the linear regime
    have lin : w * √n / (2 * X) = 1 / 2 * (w * (√n / X)) := by field_simp
    rw [lin] at a
    rcases le_total w (√n * X ^ 3) with q | q
    · refine a.trans (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) two_pos.le) (le_add_of_nonneg_right (by positivity)))
      rw [pX]
      have : w ^ 2 * (X ^ 4)⁻¹ ≤ w * (√n / X) := by
        have e : w * (√n / X) = w * (√n * X ^ 3) * (X ^ 4)⁻¹ := by field_simp
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [sq]; exact mul_le_mul_of_nonneg_left q hw.le
      exact mul_le_mul c1 this (by positivity) (by norm_num)
    · refine a.trans (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) two_pos.le) (le_add_of_nonneg_left (by positivity)))
      have : (w * n) ^ (2 / 3 : ℝ) ≤ w * (√n / X) := by
        have r : w * n ≤ (w * (√n / X)) ^ (3 / 2 : ℝ) := by
          have y0 : 0 ≤ w * (√n / X) := by positivity
          have sq2 : (w * n) ^ 2 ≤ ((w * (√n / X)) ^ (3 / 2 : ℝ)) ^ 2 := by
            have e : ((w * (√n / X)) ^ (3 / 2 : ℝ)) ^ 2 = (w * (√n / X)) ^ 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul y0, ← Real.rpow_natCast]; norm_num
            rw [e]
            have f : (w * (√n / X)) ^ 3 = w ^ 2 * (n * (w * √n / X ^ 3)) := by
              have : √(n : ℝ) ^ 3 = n * √n := by rw [pow_succ, s2]
              rw [mul_pow, div_pow, this]; ring
            rw [f, mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)
            rw [sq]
            refine mul_le_mul_of_nonneg_left ?_ n0.le
            rw [le_div_iff₀ (by positivity)]
            calc (n : ℝ) * X ^ 3 = √n * X ^ 3 * √n := by nth_rewrite 1 [← s2]; ring
              _ ≤ w * √n := mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg _)
          exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 sq2
        calc (w * n) ^ (2 / 3 : ℝ) ≤ ((w * (√n / X)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) r (by norm_num)
          _ = w * (√n / X) := by rw [← Real.rpow_mul (by positivity)]; norm_num
      exact mul_le_mul c1 this (by positivity) (by norm_num)

/-- **Proposition 8.1**, for `v = w √n`. -/
theorem mart_tail_form {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hκ : 0 < κ) (h1 : κ ≤ 1 / 1000) (hκδ : 50 * κ ≤ δ) (PN : PairNear)
    (TT : Tails) : ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, (m : ℝ) ≤ κ * n → ∀ u, Coef u → ∀ w : ℝ, 0 < w →
      (qKern n).pr m (fun h => w * √n ≤ |martL u h|) ≤
        2 * Real.exp (-(1 / (4 * C₂) * (w ^ 2 * (n : ℝ) ^ (-(2 * (8 * δ)))))) + 2 * Real.exp (-(1 / (4 * C₂) * (w * n) ^ (2 / 3 : ℝ))) := by
  obtain ⟨K, K1, n₁, HY⟩ := hyps hδ hδ1 hκ h1 hκδ PN TT
  obtain ⟨C₀, n₂, T⟩ := TT δ hδ hδ1 κ hκ h1 hκδ
  refine ⟨max 1 (2 * Real.exp (2 * K) * |C₀|), le_max_left _ _, max 1 (max n₁ n₂), fun n hn m hm u hu w hw => ?_⟩
  have n1 : 1 ≤ n := (le_max_left _ _).trans hn
  have n0r : (0 : ℝ) < n := by exact_mod_cast n1
  have n1r : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have H := (HY n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) m hm).1
  have small := H.small
  have mn : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  set C₂ := max 1 (2 * Real.exp (2 * K) * |C₀|) with hC₂
  set X := (n : ℝ) ^ (4 * δ) with hX
  have X1 : 1 ≤ X := Real.one_le_rpow n1r (by positivity)
  have X0 : 0 < X := by linarith
  refine tail_form (le_max_left _ _) hδ n1 hw fun lam l0 l1 => ?_
  have mgf : ∀ lam : ℝ, |lam| ≤ 1 / X → (qKern n).E m (fun h => Real.exp (lam * martL u h)) [] ≤ Real.exp (n * (C₂ * (lam ^ 2 * X ^ 2))) := by
    intro lam hl
    refine (mart_mgf (c := C₂ * (lam ^ 2 * X ^ 2)) (by omega) fun h hh hlen => ?_).trans ?_
    · have ne := H.next hh hlen.le
      have mK : |ex (hostG h) (Yu u h)| ≤ K := by
        have a := abs_mu_le H hu hh hlen.le
        unfold mu at a
        rw [mean_ex ne] at a
        refine a.trans ?_
        rw [← mul_div_assoc, div_le_iff₀ n0r, mul_comm K]
        exact mul_le_mul_of_nonneg_right mn (by linarith)
      have w1 := (T n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) h hh ((Nat.cast_le.2 hlen.le).trans hm)).2.2
      rw [Real.rpow_neg n0r.le, ← hX, ← one_div] at w1
      refine (row_mgf ne hu (by positivity) (by rw [div_le_one X0]; exact X1) mK w1 hl).trans (Real.exp_le_exp.2 ?_)
      have e : lam ^ 2 / (1 / X) ^ 2 = lam ^ 2 * X ^ 2 := by field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by positivity)
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right mn ?_)
      have : 0 ≤ C₂ := le_trans zero_le_one (le_max_left _ _)
      positivity
  have a := mgf lam (by rwa [abs_of_nonneg l0])
  have b := mgf (-lam) (by rwa [abs_neg, abs_of_nonneg l0])
  rw [neg_sq] at b
  exact mart_tail l0 a b

end

end HamRows.Unif
