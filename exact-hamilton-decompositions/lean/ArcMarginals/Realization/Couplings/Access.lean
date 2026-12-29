module

public import ArcMarginals.Realization.Couplings.Tools

@[expose] public section

/-!
# Access avoiding a polynomial set
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 800000

namespace Realization.Couplings

open Finset Matrix Filter Topology Toolbox Toolbox.Circuits

variable {ρ χ : Type} [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ] {W : ρ → χ → ℝ}
  {a B D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ}

variable {A : Matrix ρ ρ ℝ} {Ln J J' : ℕ} {z b η₂ εx e p' : ℝ} {K : Circuit ρ → ℝ}

lemma access (hdisp : Dispersed a D cd nn n W) (h : ρ ≃ χ) (hA' : A = Dm W h) (hA : Dbl A)
    (D' : Data A Ln z J b η₂) (hK0 : ∀ c, 0 ≤ K c)
    (hlong : ∀ c : Circuit ρ, Ln ≤ c.rows.card → c.rows.card ≤ 2 * Ln → c.rows.card ≠ 1 →
      K c = (Fintype.card ρ : ℝ) / Ln * (∏ x ∈ c.rows, z * A x (c.σ x)) *
        Real.exp (Tr J z A - Tr J z (res A c.rowsᶜ)))
    (hloop : ∀ r, K (loopC r) = theta * A r r) (hθ : 1 / 5 ≤ theta)
    (hB : 1 ≤ B) (hD0 : 0 ≤ D) (he : 1 ≤ e) (hn100 : 100 ≤ n) (hnn3 : nn ⌈e + D + 1⌉₊ ≤ n)
    (hb : b = cd * (n : ℝ) ^ (-a)) (hL100 : 100 ≤ Ln) (hLup : (Ln : ℝ) ≤ 2 * (n : ℝ) ^ (B + D + 4))
    (hp' : p' = e + B + D + 10) (hlate : ∀ d, J' ≤ d → ∀ x y, (A ^ d) x y ≤ (n : ℝ) ^ (-p'))
    (hεx : εx = 2 * (400 * (J' : ℝ)) ^ 2 * b ^ 2) (hεx1 : εx < 1) {ε : ℝ} (hle4 : εx ≤ ε)
    (S : Finset ρ) (hSc : (S.card : ℝ) ≤ (n : ℝ) ^ e) :
    ∃ Ex : Finset ρ, (Ex.card : ℝ) ≤ ε * S.card ∧
      (∀ u, u ∉ Ex → ∀ r, r ∉ Ex → 1 / 4000 * W u (h r) ≤
        ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r ∧
          ∀ v ∈ c.rows, v ∈ S → v = u ∨ v = r), K c) ∧
      ∀ u, u ∉ Ex → ∑ v ∈ S ∪ Ex, W u (h v) ≤ 1 / 2 := by
  classical
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn100
  have hn1' : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hbn0 : 0 ≤ b ^ 2 := sq_nonneg _
  have hεx0 : 0 ≤ εx := by rw [hεx]; positivity
  have hWA : ∀ u v, W u (h v) = A u v := fun u v => by rw [hA']; rfl
  simp only [hWA]
  have hstepR : ∀ (T : Finset ρ), (T.card : ℝ) * (n : ℝ) ^ D ≤ (n : ℝ) ^ ⌈e + D + 1⌉₊ → ∀ x : ρ → ℝ,
      (∀ v ∉ T, x v = 0) → ∑ u, (∑ v, A u v * x v) ^ 2 ≤ b ^ 2 * ∑ v ∈ T, x v ^ 2 := by
    intro T hT x hx
    rw [hA', hb]
    exact step_right hdisp h hnn3 hn1' hD0 T hT x hx
  have hstepL : ∀ (T : Finset ρ), (T.card : ℝ) * (n : ℝ) ^ D ≤ (n : ℝ) ^ ⌈e + D + 1⌉₊ → ∀ x : ρ → ℝ,
      (∀ u ∉ T, x u = 0) → ∑ v, (∑ u, A u v * x u) ^ 2 ≤ b ^ 2 * ∑ u ∈ T, x u ^ 2 := by
    intro T hT x hx
    rw [hA', hb]
    exact step_left hdisp h hnn3 hn1' hD0 T hT x hx
  have hL1 : (1 : ℕ) ≤ 2 * Ln := by omega
  set q : ρ → ρ → ℝ := fun u v => ∑ j ∈ Icc 1 (2 * Ln), ((A ^ j) u v + (A ^ j) v u) with hq
  have hq0 : ∀ u v, 0 ≤ q u v := fun u v => sum_nonneg fun j _ =>
    add_nonneg ((hA.pow j).nonneg _ _) ((hA.pow j).nonneg _ _)
  set η' : ℝ := (n : ℝ) ^ (-p') with hη'
  have hη'0 : 0 ≤ η' := by positivity
  have hlate' : ∀ d, J' ≤ d → ∀ x y, (A ^ d) x y ≤ η' := hlate
  have hb : ∀ Ex : Finset ρ, Ex.card ≤ S.card → (∀ u ∈ Ex, 1 / 100 < ∑ v ∈ S ∪ Ex, q u v) →
      (Ex.card : ℝ) ≤ εx * S.card := by
    intro Ex hEx hExq
    set T := S ∪ Ex with hT
    have hTc : (T.card : ℝ) ≤ 2 * S.card := by
      have := (card_union_le S Ex).trans (Nat.add_le_add_left hEx _)
      rw [← hT] at this
      exact_mod_cast this.trans_eq (two_mul _).symm
    have hne : (T.card : ℝ) ≤ 2 * (n : ℝ) ^ e := hTc.trans (by linarith)
    have hTD : (T.card : ℝ) * (n : ℝ) ^ D ≤ (n : ℝ) ^ ⌈e + D + 1⌉₊ := by
      refine (mul_le_mul_of_nonneg_right hne (by positivity)).trans ?_
      rw [← Real.rpow_natCast (n : ℝ) ⌈e + D + 1⌉₊]
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hn1' (Nat.le_ceil _))
      rw [Real.rpow_add hn0 (e + D), Real.rpow_add hn0 e, Real.rpow_one]
      have h2 : (2 : ℝ) ≤ n := by linarith
      have h3 : 0 ≤ (n : ℝ) ^ e * (n : ℝ) ^ D := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    set x : ρ → ℝ := fun w => if w ∈ T then 1 else 0 with hx
    have hxT : ∀ w ∉ T, x w = 0 := fun w hw => if_neg hw
    have ex : ∑ v ∈ T, x v ^ 2 = T.card := by
      rw [sum_congr rfl fun v hv => show x v ^ 2 = 1 by simp [hx, hv]]
      simp
    have hone : ∑ u, (∑ v ∈ T, A u v) ^ 2 ≤ b ^ 2 * T.card := by
      have h1 := hstepR T hTD x hxT
      rw [ex] at h1
      refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) h1
      congr 1
      simp only [hx, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    have hone' : ∑ u, (∑ v ∈ T, Aᵀ u v) ^ 2 ≤ b ^ 2 * T.card := by
      have h1 := hstepL T hTD x hxT
      rw [ex] at h1
      refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) h1
      congr 1
      simp only [hx, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      rfl
    have hs1 := sum_powers_le hA T Ex J' (2 * Ln) hη'0 hlate' hone
    have hs2 := sum_powers_le hA.transpose T Ex J' (2 * Ln) hη'0
      (fun j hj u v => by
        rw [← Matrix.transpose_pow, Matrix.transpose_apply]; exact hlate' j hj v u) hone'
    have hlow' : (Ex.card : ℝ) * (1 / 100) ≤
        ∑ j ∈ Icc 1 (2 * Ln), ∑ u ∈ Ex, ∑ v ∈ T, (A ^ j) u v +
          ∑ j ∈ Icc 1 (2 * Ln), ∑ u ∈ Ex, ∑ v ∈ T, (Aᵀ ^ j) u v := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun u hu => (hExq u hu).le).trans_eq ?_
      rw [← sum_add_distrib]
      simp only [← sum_add_distrib, hq]
      rw [sum_congr rfl fun u (_ : u ∈ Ex) => sum_comm (s := T) (t := Icc 1 (2 * Ln))
        (f := fun v j => (A ^ j) u v + (A ^ j) v u), sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      rw [← Matrix.transpose_pow, Matrix.transpose_apply]
    have htail : 4 * (Ln : ℝ) * (T.card * η') ≤ 1 / 200 := by
      have h3 : 4 * (Ln : ℝ) * (T.card * η') ≤
          4 * (2 * (n : ℝ) ^ (B + D + 4)) * (2 * (n : ℝ) ^ e * η') := by
        gcongr
      have h4 : 4 * (2 * (n : ℝ) ^ (B + D + 4)) * (2 * (n : ℝ) ^ e * η') =
          16 * (n : ℝ) ^ (-(6 : ℝ)) := by
        have : (n : ℝ) ^ (B + D + 4) * (n : ℝ) ^ e * η' = (n : ℝ) ^ (-(6 : ℝ)) := by
          rw [hη', ← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 1; rw [hp']; ring
        rw [← this]; ring
      have h5 : (n : ℝ) ^ (-(6 : ℝ)) ≤ 1 / 3200 := by
        rw [Real.rpow_neg hn0.le, one_div, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        refine inv_anti₀ (by norm_num) (le_trans ?_ (pow_le_pow_left₀ (by norm_num) hnR 6))
        norm_num
      linarith
    set y : ℝ := (Ex.card : ℝ) with hy
    set t : ℝ := b ^ 2 * T.card with ht
    have hy0 : 0 ≤ y := Nat.cast_nonneg _
    have ht0 : 0 ≤ t := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have h3 : y * (1 / 200) ≤ 2 * J' * Real.sqrt (y * t) := by
      have h4 := mul_le_mul_of_nonneg_left htail hy0
      have h5 : ((2 * Ln : ℕ) : ℝ) * (y * (T.card * η')) +
          ((2 * Ln : ℕ) : ℝ) * (y * (T.card * η')) = y * (4 * (Ln : ℝ) * (T.card * η')) := by
        push_cast; ring
      linarith
    have h6 : y ≤ (400 * J') ^ 2 * t := by
      rcases hy0.eq_or_lt with h7 | h7
      · rw [← h7]; positivity
      have h8 : y ≤ 400 * J' * Real.sqrt (y * t) := by linarith
      have h9 := pow_le_pow_left₀ hy0 h8 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hy0 ht0), sq y] at h9
      exact le_of_mul_le_mul_left (h9.trans_eq (by ring)) h7
    refine h6.trans ?_
    have h10 : t ≤ b ^ 2 * (2 * S.card) := mul_le_mul_of_nonneg_left hTc (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h10 (by positivity)).trans_eq ?_
    simp only [hεx]; ring
  obtain ⟨Ex, hExc, hExq⟩ := exists_exceptional q hq0 S (by norm_num : (0 : ℝ) ≤ 1 / 100) hεx0
    hεx1 hb
  have hQS : ∀ v, v ∉ Ex → ∀ (B' : Matrix ρ ρ ℝ), (B' = A ∨ B' = Aᵀ) →
      ∑ j ∈ Icc 1 (2 * Ln), ∑ w ∈ S, (B' ^ j) v w ≤ 1 / 100 := by
    intro v hv B' hB'
    refine le_trans ?_ (hExq v hv)
    rw [sum_comm]
    refine (sum_le_sum fun w _ => sum_le_sum fun j _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg subset_union_left fun w _ _ => hq0 v w)
    rcases hB' with rfl | rfl
    · exact le_add_of_nonneg_right ((hA.pow j).nonneg _ _)
    · rw [← Matrix.transpose_pow, Matrix.transpose_apply]
      exact le_add_of_nonneg_left ((hA.pow j).nonneg _ _)
  refine ⟨Ex, hExc.trans (mul_le_mul_of_nonneg_right hle4 (Nat.cast_nonneg _)),
    fun u hu r hr => ?_, fun u hu => ?_⟩
  · show 1 / 4000 * A u r ≤ _
    by_cases hur : r = u
    · subst hur
      have hmem : loopC r ∈ univ.filter (fun c : Circuit ρ => r ∈ c.rows ∧ c.σ r = r ∧
          ∀ v ∈ c.rows, v ∈ S → v = r ∨ v = r) :=
        mem_filter.2 ⟨mem_univ _, mem_singleton_self r, rfl, fun v hv _ =>
          Or.inl (mem_singleton.1 hv)⟩
      have h3 := single_le_sum (f := fun c => K c) (fun c _ => hK0 c) hmem
      rw [hloop r] at h3
      refine le_trans ?_ (h3.trans_eq (by congr))
      exact mul_le_mul_of_nonneg_right (by linarith [hθ]) (hA.nonneg r r)
    · refine (lower_pair (K) D' (hK0) hlong (S := S) hur
        (fun v hv B' hB' => hQS v ?_ B' hB')).trans_eq (by congr)
      rcases mem_insert.1 hv with rfl | hv
      · exact hr
      · rw [mem_singleton.1 hv]; exact hu
  · show ∑ v ∈ S ∪ Ex, A u v ≤ 1 / 2
    refine le_trans ?_ ((hExq u hu).trans (by norm_num : (1 : ℝ) / 100 ≤ 1 / 2))
    refine sum_le_sum fun v _ => ?_
    refine le_trans ?_ (single_le_sum (fun j _ => add_nonneg ((hA.pow j).nonneg u v)
      ((hA.pow j).nonneg v u)) (mem_Icc.2 ⟨le_rfl, hL1⟩))
    rw [pow_one]
    exact le_add_of_nonneg_right (hA.nonneg _ _)

end Realization.Couplings
