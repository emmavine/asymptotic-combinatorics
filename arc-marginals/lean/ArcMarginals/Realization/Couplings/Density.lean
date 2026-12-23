module

public import ArcMarginals.Realization.Couplings.Tools
public import ArcMarginals.Realization.Couplings.Law
public import ArcMarginals.Realization.Permanent
public import ArcMarginals.Toolbox.Landmarks.Sectors

@[expose] public section

/-!
# Density of the normalized law and concentration at rank `n`
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 800000

namespace Realization.Couplings

open Finset Matrix Filter Topology Toolbox Toolbox.Circuits

variable {ρ χ : Type} [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ] {W : ρ → χ → ℝ}
  {a B D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ}

lemma density_le (hbisto : Bistochastic₂ W) (hdbl : ∀ g : ρ ≃ χ, Dbl (Dm W g)) {J : ℕ} {z b ε : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hfirst : ∀ g : ρ ≃ χ, ∀ d, 1 ≤ d → ∀ x y, (Dm W g ^ d) x y ≤ b) (hle3 : (J : ℝ) * b ≤ ε)
    (Z : ℝ) (hZ : Z = ∑ h' ∈ univ.filter (fun h' : ρ ≃ χ => ∀ u, W u (h' u) ≠ 0), muw W J z h')
    (Zpos : 0 < Z)
    (νsup : ∀ h : ρ ≃ χ, Supp W h → muHat W (muw W J z) h = muw W J z h / Z)
    (νns : ∀ h : ρ ≃ χ, ¬ Supp W h → muHat W (muw W J z) h = 0) (h : ρ ≃ χ) :
    muHat W (muw W J z) h ≤ Real.exp ((1 + ε) * Fintype.card ρ) * ∏ u, W u (h u) := by
  classical
  have hW0 := hbisto.nonneg
  change muHat W (muw W J z) h ≤ _
  have hprod0 : 0 ≤ ∏ u, W u (h u) := prod_nonneg fun u _ => hW0 _ _
  by_cases hs : Supp W h
  swap
  · rw [νns h hs]; exact mul_nonneg (Real.exp_pos _).le hprod0
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  set Tm : ℝ := J * (m * b) with hTm
  have hTr : ∀ g : ρ ≃ χ, 0 ≤ Tr J (z) (Dm W g) ∧ Tr J (z) (Dm W g) ≤ Tm := by
    intro g
    have ht : ∀ i, 1 ≤ i → 0 ≤ (Dm W g ^ i).trace ∧ (Dm W g ^ i).trace ≤ m * b := by
      intro i hi
      refine ⟨sum_nonneg fun u _ => ((hdbl g).pow i).nonneg _ _, ?_⟩
      refine (sum_le_sum fun u _ => hfirst g i hi u u).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    constructor
    · exact sum_nonneg fun i hi => div_nonneg (mul_nonneg (pow_nonneg hz0 _)
        (ht i (mem_Icc.1 hi).1).1) (Nat.cast_nonneg _)
    have pt : ∀ i ∈ Icc 1 J, z ^ i * (Dm W g ^ i).trace / i ≤ m * b := by
      intro i hi
      have hi1 := (mem_Icc.1 hi).1
      have h1 := ht i hi1
      refine (div_le_self (mul_nonneg (pow_nonneg hz0 _) h1.1) (by exact_mod_cast hi1)).trans ?_
      exact (mul_le_of_le_one_left h1.1 (pow_le_one₀ hz0 hz1)).trans h1.2
    refine (sum_le_sum pt).trans_eq ?_
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hμform : ∀ g : ρ ≃ χ, Supp W g →
      muw W J z g = (∏ u, W u (g u)) * Real.exp (-Tr J (z) (Dm W g)) := by
    intro g hg
    unfold muw
    rw [if_pos hg]; rfl
  have hper : Real.exp (-m) ≤ ∑ g : ρ ≃ χ, ∏ u, W u (g u) := by
    obtain ⟨g0, -⟩ := Toolbox.Landmarks.exists_matching W hW0 hbisto.row hbisto.col
    have hbs : Bistochastic (V := ρ) (fun i j => W j (g0 i)) :=
      ⟨fun i j => hW0 _ _, fun i => hbisto.col (g0 i), fun j => by
        rw [Equiv.sum_comp g0 (fun x => W j x), hbisto.row]⟩
    have h1 := exp_neg_card_le_permanent hbs
    refine h1.trans_eq ?_
    unfold Matrix.permanent
    rw [← Equiv.sum_comp (Equiv.equivCongr (Equiv.refl ρ) g0)]
    exact sum_congr rfl fun σ _ => prod_congr rfl fun i _ => rfl
  have hZlo : Real.exp (-Tm) * Real.exp (-m) ≤ Z := by
    refine (mul_le_mul_of_nonneg_left hper (Real.exp_pos _).le).trans ?_
    have e : ∑ g : ρ ≃ χ, ∏ u, W u (g u) =
        ∑ g ∈ univ.filter (fun g : ρ ≃ χ => ∀ u, W u (g u) ≠ 0), ∏ u, W u (g u) := by
      symm
      refine sum_filter_of_ne fun g _ hg u => ?_
      exact (prod_ne_zero_iff.1 hg) u (mem_univ u)
    rw [e, mul_sum, hZ]
    refine sum_le_sum fun g hg => ?_
    have hg' : Supp W g := (mem_filter.1 hg).2
    rw [hμform g hg', mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hTr g).2]))
      (prod_nonneg fun u _ => hW0 _ _)
  have hμle : muw W J z h ≤ ∏ u, W u (h u) := by
    rw [hμform h hs]
    refine mul_le_of_le_one_right hprod0 ?_
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by linarith [(hTr h).1])
  rw [νsup h hs, div_le_iff₀ Zpos]
  have h1 : 1 ≤ Real.exp ((1 + ε) * m) * (Real.exp (-Tm) * Real.exp (-m)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have h2 : Tm ≤ ε * m := by
      rw [hTm]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hle3 hm0)
      ring
    rw [add_mul, one_mul]; linarith
  calc muw W J z h ≤ ∏ u, W u (h u) := hμle
    _ ≤ (Real.exp ((1 + ε) * m) * (Real.exp (-Tm) * Real.exp (-m))) * ∏ u, W u (h u) :=
        le_mul_of_one_le_left hprod0 h1
    _ = Real.exp ((1 + ε) * m) * (∏ u, W u (h u)) * (Real.exp (-Tm) * Real.exp (-m)) := by ring
    _ ≤ Real.exp ((1 + ε) * m) * (∏ u, W u (h u)) * Z :=
        mul_le_mul_of_nonneg_left hZlo (mul_nonneg (Real.exp_pos _).le hprod0)

lemma concentration_at {Ln : ℕ} {ε0 : ℝ} {ν : (ρ ≃ χ) → ℝ} {K : (ρ ≃ χ) → Circuit ρ → ℝ}
    (M : Moves W Ln ε0 ν K) (hn100 : 100 ≤ n) (hLup : (Ln : ℝ) ≤ 2 * (n : ℝ) ^ (B + D + 4))
    (hB : 1 ≤ B) (hD : 1 ≤ D) (c' M₂ : ℝ) (d : ℕ) (hd : (d : ℝ) ≤ Real.exp ((n : ℝ) ^ c'))
    (A : ρ → χ → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ u v, (A u v).PosSemidef ∧
      ((n : ℝ) ^ (-(max c' 0 + max M₂ 0 + B + D + 10)) • 1 - A u v).PosSemidef)
    (hsum : (1 - ∑ u, ∑ v, W u v • A u v).PosSemidef) :
    prob ν (fun h => ¬ ((9 : ℝ) • 1 - ∑ u, A u (h u)).PosSemidef) ≤ Real.exp (-(n : ℝ) ^ M₂) := by
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn100
  have hn1' : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set cc : ℝ := max c' 0 with hcc
  set mm : ℝ := max M₂ 0 with hmm
  have hcc0 : 0 ≤ cc := le_max_right _ _
  have hmm0 : 0 ≤ mm := le_max_right _ _
  set Q : ℝ := (n : ℝ) ^ c' + (n : ℝ) ^ M₂ with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  set q : ℕ := ⌈Q⌉₊ + 2 with hqd
  set η : ℝ := (n : ℝ) ^ (-(cc + mm + B + D + 10)) with hη
  have hη0 : 0 ≤ η := by positivity
  have hqQ : Q ≤ q := by
    rw [hqd]; push_cast; linarith [Nat.le_ceil Q]
  have hqup : (q : ℝ) ≤ 5 * (n : ℝ) ^ (cc + mm) := by
    have h1 : (q : ℝ) ≤ Q + 3 := by
      rw [hqd]; push_cast; linarith [Nat.ceil_lt_add_one hQ0]
    have h2 : (n : ℝ) ^ c' ≤ (n : ℝ) ^ (cc + mm) :=
      Real.rpow_le_rpow_of_exponent_le hn1' (by linarith [le_max_left c' 0])
    have h3 : (n : ℝ) ^ M₂ ≤ (n : ℝ) ^ (cc + mm) :=
      Real.rpow_le_rpow_of_exponent_le hn1' (by linarith [le_max_left M₂ 0])
    have h4 : 1 ≤ (n : ℝ) ^ (cc + mm) := Real.one_le_rpow hn1' (by linarith)
    rw [hQ] at h1
    linarith
  have hqη : (q : ℝ) * (4 * (Ln) * η) ≤ 1 / 100 := by
    have h1 : (q : ℝ) * (4 * (Ln) * η) ≤
        5 * (n : ℝ) ^ (cc + mm) * (4 * (2 * (n : ℝ) ^ (B + D + 4)) * η) := by
      gcongr
    have h2 : 5 * (n : ℝ) ^ (cc + mm) * (4 * (2 * (n : ℝ) ^ (B + D + 4)) * η) =
        40 * (n : ℝ) ^ (-(6 : ℝ)) := by
      have : (n : ℝ) ^ (cc + mm) * (n : ℝ) ^ (B + D + 4) * η = (n : ℝ) ^ (-(6 : ℝ)) := by
        rw [hη, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
        congr 1; ring
      rw [← this]; ring
    have h5 : (n : ℝ) ^ (-(6 : ℝ)) ≤ 1 / 4000 := by
      rw [Real.rpow_neg hn0.le, one_div, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      refine inv_anti₀ (by norm_num) (le_trans ?_ (pow_le_pow_left₀ (by norm_num) hnR 6))
      norm_num
    linarith
  have h1 := M.concentration (m := Fin d) A hη0 hA hsum q (by omega) hqη
  refine h1.trans ?_
  rw [Fintype.card_fin]
  have h2 : (2 / 9 : ℝ) ≤ Real.exp (-1) := by
    have := Real.exp_neg_one_gt_d9
    linarith
  have h3 : (2 / 9 : ℝ) ^ q ≤ Real.exp (-(q : ℝ)) := by
    refine (pow_le_pow_left₀ (by norm_num) h2 q).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_neg_one]
  refine (mul_le_mul hd h3 (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  rw [hQ] at hqQ
  linarith

end Realization.Couplings
