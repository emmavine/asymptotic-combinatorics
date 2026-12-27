module

public import Variance.BlockUI.Estimate

@[expose] public section

/-!
# `StepBlockUI`: the number of intercalates of two blocks is uniformly square integrable
-/

namespace Variance.BlockUI

open Finset Equiv Intercalates Filter
open Intercalates.Assembly (EU rounds blockS bmain exists_perm_blockStat EU_comp_perm sz_mul_le)
open Schedules (Kern sz)
open scoped Topology

variable {n : ℕ}

/-- The part of `z²` above the level `L`. -/
noncomputable def ovr (L z : ℝ) : ℝ := if L < |z| then z ^ 2 else 0

theorem ovr_nonneg (L z : ℝ) : 0 ≤ ovr L z := by unfold ovr; split_ifs <;> positivity

section One

variable {e2 η c C : ℝ}

/-- **Moderate values**, by the Donsker-Varadhan inequality. -/
theorem bound_a (N : Num n e2 η c C) (hD : Donsker) {T : ℕ} (hT : T ≤ n) (Z : List (Perm (Fin n)) → ℝ)
    (tail : ∀ u ≥ C, (qKern n).pr T (fun h => u ≤ |Z h|) ≤
      C * Real.exp (-(c * (u ^ 2 * (n : ℝ) ^ (-(2 * η))))) + C * Real.exp (-(c * (u * n) ^ (2 / 3 : ℝ))))
    {C4 : ℝ} (four : (qKern n).E T (fun h => Z h ^ 4) [] ≤ C4) {L : ℝ} (L1 : 1 ≤ L) {A : ℝ}
    (rel : LatinSeq.relEnt n T ≤ A * (n : ℝ) ^ (-(2 * e2))) :
    EU n (fun F => if L < |Z (rounds T F)| ∧ |Z (rounds T F)| ≤ (n : ℝ) ^ (1 / 2 + e2 / 2) then Z (rounds T F) ^ 2 else 0) ≤
      A * (n : ℝ) ^ (-e2) + 2 * C4 / L ^ 2 +
        2 * C * ((n : ℝ) * (n + 1) * Real.exp (-(c / 8 * (n : ℝ) ^ (e2 - 2 * η)))) := by
  classical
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
  have dv := hD n T hT f lam lam0
  set M : ℝ := (qKern n).E T (fun h => Real.exp (lam * f h)) [] with hM
  -- the fourth moment
  have L0 : 0 < L ^ 2 := by positivity
  have Ef : (qKern n).E T f [] ≤ C4 / L ^ 2 := by
    rw [div_eq_inv_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left four (inv_nonneg.2 L0.le))
    rw [← (qKern n).E_mul]
    refine (qKern n).E_mono fun h _ => ?_
    simp only [hf]
    split_ifs with q
    · rw [inv_mul_eq_div, le_div_iff₀ L0]
      have s : L ^ 2 ≤ Z h ^ 2 := by
        rw [← sq_abs (Z h)]; exact pow_le_pow_left₀ (by linarith) q.1.le 2
      calc Z h ^ 2 * L ^ 2 ≤ Z h ^ 2 * Z h ^ 2 := mul_le_mul_of_nonneg_left s (sq_nonneg _)
        _ = Z h ^ 4 := by ring
    · positivity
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
    refine add_le_add le_rfl (le_trans ?_ (level_le (z := Z h) lam0 T0n))
    by_cases q : L < |Z h| ∧ |Z h| ≤ T0
    · have e : f h = Z h ^ 2 := by simp only [hf, if_pos q]
      rw [e]
      by_cases k : 1 < lam * Z h ^ 2
      · rw [if_pos k, if_pos ⟨k, q.2⟩]
      · rw [if_neg k]; split_ifs <;> positivity
    · have e : f h = 0 := by simp only [hf, if_neg q]
      rw [e, mul_zero, if_neg (by norm_num)]
      split_ifs <;> positivity
  have M1 : M - 1 ≤ 2 * lam * (C4 / L ^ 2) + (n + 1) * X := by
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
  have e3 : 2 * lam * (C4 / L ^ 2) = 2 * C4 / L ^ 2 * lam := by ring
  rw [e1] at rel
  linarith

/-- **Large values**, by the crude comparison. -/
theorem bound_b (N : Num n e2 η c C) {Cc : ℝ} {T : ℕ} (Z : List (Perm (Fin n)) → ℝ)
    (hC : ∀ f : List (Perm (Fin n)) → ℝ, (∀ h, 0 ≤ f h) →
      EU n (fun F => f (rounds T F)) ≤ Real.exp (Cc * (n * Real.log n ^ 2)) * (qKern n).E T f [])
    (Zb : ∀ h, |Z h| ≤ (n : ℝ) ^ 3)
    (tail : ∀ u ≥ C, (qKern n).pr T (fun h => u ≤ |Z h|) ≤
      C * Real.exp (-(c * (u ^ 2 * (n : ℝ) ^ (-(2 * η))))) + C * Real.exp (-(c * (u * n) ^ (2 / 3 : ℝ)))) :
    EU n (fun F => ovr ((n : ℝ) ^ (1 / 2 + e2 / 2)) (Z (rounds T F))) ≤
      Real.exp (Cc * (n * Real.log n ^ 2)) * ((n : ℝ) ^ 6 * (2 * C * Real.exp (-(c * (n : ℝ) ^ (1 + e2 / 3))))) := by
  classical
  obtain ⟨t1, t2⟩ := far_tail N
  set T0 : ℝ := (n : ℝ) ^ (1 / 2 + e2 / 2) with hT0
  refine (hC (fun h => ovr T0 (Z h)) fun h => ovr_nonneg _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have le : (qKern n).E T (fun h => ovr T0 (Z h)) [] ≤ (n : ℝ) ^ 6 * (qKern n).pr T (fun h => T0 ≤ |Z h|) := by
    unfold Kern.pr
    rw [← (qKern n).E_mul]
    refine (qKern n).E_mono fun h _ => ?_
    unfold ovr
    split_ifs with q1 q2 q2
    · rw [mul_one, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Zb h) 2).trans (le_of_eq (by ring))
    · exact absurd q1.le q2
    · positivity
    · rw [mul_zero]
  exact le.trans (mul_le_mul_of_nonneg_left ((tail T0 t1).trans t2) (by positivity))

end One

/-! ## Limits -/

theorem poly_exp (p : ℕ) {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p * Real.exp (-(b * (n : ℝ) ^ κ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / κ) b hb).comp
    ((tendsto_rpow_atTop hκ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr fun n => ?_
  simp only [Function.comp]
  rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ hκ.ne', Real.rpow_natCast, neg_mul]

theorem tendsto_neg_rpow {κ : ℝ} (hκ : 0 < κ) : Tendsto (fun n : ℕ => (n : ℝ) ^ (-κ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop

/-- The crude comparison is absorbed. -/
theorem crude_small {Cc c e : ℝ} (hc : 0 < c) (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    Real.exp (Cc * (n * Real.log n ^ 2)) * Real.exp (-(c * (n : ℝ) ^ (1 + e))) ≤ Real.exp (-(c / 2 * (n : ℝ) ^ (1 : ℝ))) := by
  set δ : ℝ := c / (2 * (|Cc| + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have small := (isLittleO_log_rpow_atTop (show 0 < e / 2 by linarith)).def (Real.sqrt_pos.2 δ0)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually small, eventually_ge_atTop 1] with n h1 hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg n1), Real.norm_of_nonneg (Real.rpow_nonneg n0.le _)] at h1
  have sq : Real.log n ^ 2 ≤ δ * (n : ℝ) ^ e := by
    refine (pow_le_pow_left₀ (Real.log_nonneg n1) h1 2).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt δ0.le, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]
    congr 2; push_cast; ring
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set P : ℝ := (n : ℝ) ^ (1 + e) with hP
  have e1 : (n : ℝ) * (n : ℝ) ^ e = P := by rw [hP, Real.rpow_add n0, Real.rpow_one]
  have P0 : 0 ≤ P := by positivity
  have a : Cc * (n * Real.log n ^ 2) ≤ c / 2 * P := by
    have s0 : 0 ≤ (n : ℝ) * Real.log n ^ 2 := by positivity
    refine (mul_le_mul_of_nonneg_right ((le_abs_self Cc).trans (show |Cc| ≤ |Cc| + 1 by linarith)) s0).trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq n0.le) (show 0 ≤ |Cc| + 1 by positivity)
    refine this.trans (le_of_eq ?_)
    rw [← e1, hδ]; field_simp
  have b : (n : ℝ) ^ (1 : ℝ) ≤ P := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ c / 2 by linarith)
  linarith

/-! ## Two blocks at the beginning -/

theorem abs_zst_le {l : ℕ} (h : List (Perm (Fin n))) {ℓ : Fin l → ℕ} (hℓ : 1000 * ∑ a, ℓ a ≤ n) (n0 : 0 < n) (a b : Fin l) :
    |zst h ℓ a b| ≤ (n : ℝ) ^ 3 := by
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have lb : ∀ a, (ℓ a : ℝ) ≤ n := fun a => by
    have := single_le_sum (f := ℓ) (fun _ _ => Nat.zero_le _) (mem_univ a)
    exact_mod_cast (show ℓ a ≤ n by omega)
  have l0 : ∀ a, (0 : ℝ) ≤ ℓ a := fun a => Nat.cast_nonneg _
  have prod : (ℓ a : ℝ) * ℓ b ≤ n * n := mul_le_mul (lb a) (lb b) (l0 b) (by linarith)
  have s : (blockStat h ℓ a b : ℝ) ≤ (n : ℝ) ^ 4 := by
    have row : ∀ σ τ : Perm (Fin n), rowX σ τ ≤ n * n := fun σ τ => (card_le_univ _).trans (by simp)
    have : blockStat h ℓ a b ≤ ℓ a * (ℓ b * (n * n)) := by
      unfold blockStat
      calc _ ≤ ∑ _i ∈ range (ℓ a), ∑ _k ∈ range (ℓ b), n * n := by
            refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
            split_ifs
            · exact row _ _
            · exact Nat.zero_le _
        _ = _ := by simp
    have h' : (blockStat h ℓ a b : ℝ) ≤ (ℓ a : ℝ) * (ℓ b * (n * n)) := by exact_mod_cast this
    refine h'.trans ?_
    calc (ℓ a : ℝ) * (ℓ b * (n * n)) = (ℓ a : ℝ) * ℓ b * (n * n) := by ring
      _ ≤ n * n * (n * n) := mul_le_mul_of_nonneg_right prod (by positivity)
      _ = (n : ℝ) ^ 4 := by ring
  have m : 0 ≤ blockMain ℓ a b ∧ blockMain ℓ a b ≤ (n : ℝ) ^ 4 := by
    have n2 : (n : ℝ) * n ≤ (n : ℝ) ^ 4 := by
      rw [show (n : ℝ) * n = (n : ℝ) ^ 2 by ring]; exact pow_le_pow_right₀ nR (by norm_num)
    have la := l0 a
    have p0 : 0 ≤ (ℓ a : ℝ) * ℓ b := mul_nonneg la (l0 b)
    unfold blockMain
    split_ifs with q
    · have paa : (ℓ a : ℝ) * ℓ a ≤ n * n := mul_le_mul (lb a) (lb a) la (by linarith)
      constructor
      · rcases Nat.eq_zero_or_pos (ℓ a) with z | z
        · rw [z]; norm_num
        · have : (1 : ℝ) ≤ ℓ a := by exact_mod_cast z
          have := mul_nonneg la (show (0 : ℝ) ≤ (ℓ a : ℝ) - 1 by linarith)
          linarith
      · nlinarith
    · constructor <;> linarith
  unfold zst
  have nn : (0 : ℝ) < n := by linarith
  rw [abs_div, abs_of_pos nn, div_le_iff₀ nn, show (n : ℝ) ^ 3 * n = (n : ℝ) ^ 4 by ring, abs_le]
  have s0 : (0 : ℝ) ≤ blockStat h ℓ a b := Nat.cast_nonneg _
  constructor <;> linarith [m.1, m.2]

/-- **Two blocks at the beginning.** -/
theorem first_blocks (hR : Rate.EntropyRate) (hD : Donsker) (hC : Crude) (hT : TailQ) (hF : FourthQ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (l : ℕ) (ℓ : Fin l → ℕ), 1000 * ∑ a, ℓ a ≤ n → ∀ a b : Fin l, a ≤ b →
      EU n (fun F => ovr L (zst (rounds (∑ a, ℓ a) F) ℓ a b)) ≤ ε := by
  obtain ⟨c0, c00, C0, m0, rel⟩ := hR
  obtain ⟨Cc, m1, crude⟩ := hC
  obtain ⟨C4, m2, four⟩ := hF
  set e2 : ℝ := min c0 1 / 2 with he2
  have mpos : 0 < min c0 1 := lt_min c00 one_pos
  have e2a : 0 < e2 := by rw [he2]; linarith
  have e2b : e2 ≤ 1 / 2 := by rw [he2]; linarith [min_le_right c0 1]
  have e2c : 2 * e2 ≤ c0 := by rw [he2]; linarith [min_le_left c0 1]
  set η : ℝ := min (e2 / 8) (1 / 100) with hη
  have ηa : 0 < η := lt_min (by linarith) (by norm_num)
  have ηb : η ≤ e2 / 8 := min_le_left _ _
  obtain ⟨c, hc, C', m3, tail⟩ := hT η ηa (min_le_right _ _)
  set C : ℝ := max C' 1 with hCdef
  have C1 : 1 ≤ C := le_max_right _ _
  set A : ℝ := max C0 0 with hA
  set D4 : ℝ := max C4 0 with hD4
  -- the level
  set L : ℝ := max 1 (Real.sqrt (4 * D4 / ε)) with hL
  have L1 : 1 ≤ L := le_max_left _ _
  have LD : 2 * D4 / L ^ 2 ≤ ε / 2 := by
    have q : 0 ≤ 4 * D4 / ε := div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hε.le
    have s : 4 * D4 / ε ≤ L ^ 2 := by
      rw [← Real.sq_sqrt q]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    rw [div_le_iff₀ hε] at s
    rw [div_le_iff₀ (by positivity)]
    linarith
  have κ0 : 0 < e2 - 2 * η := by linarith
  -- the errors tend to zero
  have lim : Tendsto (fun n : ℕ => A * (n : ℝ) ^ (-e2) + 2 * C * (2 * ((n : ℝ) ^ 2 *
      Real.exp (-(c / 8 * (n : ℝ) ^ (e2 - 2 * η))))) + 2 * C * ((n : ℝ) ^ 6 * Real.exp (-(c / 2 * (n : ℝ) ^ (1 : ℝ)))))
      atTop (𝓝 0) := by
    have a1 := (tendsto_neg_rpow e2a).const_mul A
    have a2 := ((poly_exp 2 κ0 (show 0 < c / 8 by linarith)).const_mul 2).const_mul (2 * C)
    have a3 := (poly_exp 6 one_pos (show 0 < c / 2 by linarith)).const_mul (2 * C)
    have := (a1.add a2).add a3
    simpa only [mul_zero, add_zero] using this
  have g1 : ∀ᶠ n : ℕ in atTop, 8 * (n : ℝ) ^ (-e2) ≤ c * (n : ℝ) ^ (-(2 * η)) := by
    have t := (tendsto_neg_rpow κ0).const_mul 8
    rw [mul_zero] at t
    filter_upwards [t.eventually_le_const hc, eventually_ge_atTop 1] with n h hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ) ^ (-(2 * η)) from Real.rpow_nonneg n0.le _)
    refine le_trans (le_of_eq ?_) this
    rw [mul_assoc, ← Real.rpow_add n0]; congr 2; ring
  have g2 : ∀ᶠ n : ℕ in atTop, 8 * (n : ℝ) ^ (-(e2 / 3)) ≤ c := by
    have t := (tendsto_neg_rpow (show 0 < e2 / 3 by linarith)).const_mul 8
    rw [mul_zero] at t
    exact t.eventually_le_const hc
  have g3 : ∀ᶠ n : ℕ in atTop, 2 * C + 2 ≤ (n : ℝ) ^ (e2 / 2) :=
    ((tendsto_rpow_atTop (show 0 < e2 / 2 by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  obtain ⟨m4, H⟩ := eventually_atTop.1 (g1.and (g2.and (g3.and ((crude_small (Cc := Cc) hc
    (show 0 < e2 / 3 by linarith)).and ((lim.eventually_le_const (show 0 < ε / 2 by linarith)).and
      (LatinSeq.eventually_mul_bsize_le 2))))))
  refine ⟨L, max (max (max m0 m1) (max m2 m3)) (max m4 3), fun n hn l ℓ hℓ a b ab => ?_⟩
  have hm0 : n ≥ m0 := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hn
  have hm1 : n ≥ m1 := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hn
  have hm2 : n ≥ m2 := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn
  have hm3 : n ≥ m3 := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn
  have hm4 : n ≥ m4 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n3 : 3 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := H n hm4
  have q7 : 2 * LatinSeq.blockSize n ≤ n := q6
  have nR : (3 : ℝ) ≤ n := by exact_mod_cast n3
  have n0 : (0 : ℝ) < n := by linarith
  have N : Num n e2 η c C := ⟨n3, e2a, e2b, ηa, ηb, hc, C1, q1, q2, q3⟩
  set T : ℕ := ∑ a, ℓ a with hTdef
  have Tn : T ≤ n := by omega
  set Z : List (Perm (Fin n)) → ℝ := fun h => zst h ℓ a b with hZ
  have tail' : ∀ u ≥ C, (qKern n).pr T (fun h => u ≤ |Z h|) ≤
      C * Real.exp (-(c * (u ^ 2 * (n : ℝ) ^ (-(2 * η))))) + C * Real.exp (-(c * (u * n) ^ (2 / 3 : ℝ))) := by
    intro u hu
    refine (tail n hm3 l ℓ hℓ a b ab u ((le_max_left _ _).trans hu)).trans (add_le_add ?_ ?_) <;>
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have four' : (qKern n).E T (fun h => Z h ^ 4) [] ≤ D4 := (four n hm2 l ℓ hℓ a b ab).trans (le_max_left _ _)
  have rel' : LatinSeq.relEnt n T ≤ A * (n : ℝ) ^ (-(2 * e2)) := by
    refine (rel n hm0 T (by omega)).trans ?_
    have r0 : 0 ≤ (n : ℝ) ^ (-c0) := Real.rpow_nonneg n0.le _
    refine (mul_le_mul_of_nonneg_right (le_max_left C0 0) r0).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have ba := bound_a N hD Tn Z tail' four' L1 rel'
  have bb := bound_b N (Cc := Cc) (T := T) Z (fun f f0 => crude n hm1 T Tn f f0)
    (fun h => abs_zst_le h hℓ (by omega) a b) tail'
  have split : ∀ F : Fin n → Perm (Fin n), ovr L (Z (rounds T F)) ≤
      (if L < |Z (rounds T F)| ∧ |Z (rounds T F)| ≤ (n : ℝ) ^ (1 / 2 + e2 / 2) then Z (rounds T F) ^ 2 else 0) +
        ovr ((n : ℝ) ^ (1 / 2 + e2 / 2)) (Z (rounds T F)) := by
    intro F
    unfold ovr
    by_cases p1 : L < |Z (rounds T F)|
    · by_cases p2 : |Z (rounds T F)| ≤ (n : ℝ) ^ (1 / 2 + e2 / 2)
      · rw [if_pos p1, if_pos ⟨p1, p2⟩, if_neg (not_lt.2 p2), add_zero]
      · rw [if_pos p1, if_neg fun q => p2 q.2, if_pos (not_le.1 p2), zero_add]
    · rw [if_neg p1]
      exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  refine (EU_mono split).trans ?_
  rw [EU_add]
  -- the two error terms
  set X : ℝ := Real.exp (-(c / 8 * (n : ℝ) ^ (e2 - 2 * η))) with hX
  have t2 : 2 * C * ((n : ℝ) * (n + 1) * X) ≤ 2 * C * (2 * ((n : ℝ) ^ 2 * X)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : (n : ℝ) * (n + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-(c / 8 * (n : ℝ) ^ (e2 - 2 * η)))).le
    rw [← hX] at this
    linarith
  have t3 : Real.exp (Cc * (n * Real.log n ^ 2)) * ((n : ℝ) ^ 6 * (2 * C * Real.exp (-(c * (n : ℝ) ^ (1 + e2 / 3))))) ≤
      2 * C * ((n : ℝ) ^ 6 * Real.exp (-(c / 2 * (n : ℝ) ^ (1 : ℝ)))) := by
    have := mul_le_mul_of_nonneg_left q4 (show 0 ≤ 2 * C * (n : ℝ) ^ 6 by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  linarith

/-! ## The interleaved blocks -/

theorem mul_sz_le {K : ℕ} (hK : 2001 ≤ K) (hn : 2000 * K ≤ n) (J : Finset (Fin K)) (hJ : J.card ≤ 2) :
    1000 * ∑ a : Fin J.card, sz K n (J.orderEmbOfFin rfl a) ≤ n := by
  have h1 : (∑ a : Fin J.card, sz K n (J.orderEmbOfFin rfl a)) * K ≤ 2 * (n + K) := by
    rw [sum_mul]
    calc _ ≤ ∑ _a : Fin J.card, (n + K) := sum_le_sum fun a _ => sz_mul_le (J.orderEmbOfFin rfl a).2
      _ = J.card * (n + K) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hJ
  have h2 : 1000 * (∑ a : Fin J.card, sz K n (J.orderEmbOfFin rfl a)) * K ≤ n * K := by
    calc _ = 1000 * ((∑ a : Fin J.card, sz K n (J.orderEmbOfFin rfl a)) * K) := by ring
      _ ≤ 1000 * (2 * (n + K)) := Nat.mul_le_mul_left _ h1
      _ = 2000 * n + 2000 * K := by ring
      _ ≤ 2000 * n + n := by omega
      _ = 2001 * n := by ring
      _ ≤ K * n := Nat.mul_le_mul_right _ hK
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

/-- Proof of `StepBlockUI`. -/
theorem stepBlockUI : StepBlockUI := by
  intro hR hD hC hT hF K hK x y xy ε hε
  classical
  obtain ⟨L, n₀, H⟩ := first_blocks hR hD hC hT hF hε
  refine ⟨L, ?_⟩
  filter_upwards [eventually_ge_atTop (max n₀ (2000 * K))] with n hn
  set J : Finset (Fin K) := {x, y} with hJ
  set e := J.orderEmbOfFin rfl with he
  have size : 1000 * ∑ a, sz K n (e a) ≤ n := mul_sz_le (n := n) hK ((le_max_right _ _).trans hn) J card_le_two
  have rg : ∀ z ∈ J, ∃ a, e a = z := by
    intro z hz
    have : z ∈ Set.range e := by rw [he, range_orderEmbOfFin]; exact hz
    exact this
  obtain ⟨a, ha⟩ := rg x (by simp [hJ])
  obtain ⟨b, hb⟩ := rg y (by simp [hJ])
  have ab : a ≤ b := by rw [← e.le_iff_le, ha, hb]; exact xy
  obtain ⟨ρ, hρ⟩ := exists_perm_blockStat (n := n) (show 0 < K by omega) e (by omega)
  have main := H n ((le_max_left _ _).trans hn) J.card (fun a => sz K n (e a)) size a b ab
  rw [← EU_comp_perm ρ] at main
  refine le_trans (le_of_eq ?_) main
  congr 1
  funext F
  have m : blockMain (fun a => sz K n (e a)) a b = bmain K n x y := by
    have i : a = b ↔ x = y := by rw [← ha, ← hb, e.injective.eq_iff]
    unfold bmain blockMain
    simp only [ha, hb, i]
  have z : zst (rounds (∑ a, sz K n (e a)) (F ∘ ρ)) (fun a => sz K n (e a)) a b =
      ((blockS K F x y : ℝ) - bmain K n x y) / n := by
    unfold zst
    rw [hρ F a b, m, ha, hb]
  rw [z]
  rfl

end Variance.BlockUI
