module

public import SpectralFactors.Budget.Clock
public import SpectralFactors.Restriction.Main

@[expose] public section

/-! Power bounds implying all the inequalities for a vertex restriction. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Budget

variable {P : FinProd} {r : ℝ}

variable {d : ℕ} {D a B p q h L : ℝ}

lemma powers (hL : 1000 ≤ L) (hD : L^30 ≤ D) :
    288 * L^19 ≤ D ∧ 32 * L^4 ≤ D ∧ 18 * L^2 ≤ L^5 := by
  have h1 : 1 ≤ L := by linarith
  have aux {x : ℝ} (hx : x ≤ L) {i j : ℕ} (h : i < j) : x * L ^ i ≤ L ^ j :=
    calc
      _ ≤ L * L ^ i := mul_le_mul_of_nonneg_right hx (pow_nonneg (by linarith) _)
      _ = L ^ (i+1) := (pow_succ' _ _).symm
      _ ≤ L ^ j := pow_le_pow_right₀ h1 h
  exact ⟨(aux (by linarith) (by decide : 19 < 30)).trans hD,
    (aux (by linarith) (by decide : 4 < 30)).trans hD,aux (by linarith) (by decide)⟩

lemma cover (hL : 1000 ≤ L) (hD : L^30 ≤ D) (ht : time d ≤ L) (hp : D/L ≤ p*a) :
    2*time d*D ≤ (p*a / (12*L^8))^2 := by
  have hl : 0 < L := by linarith
  have hd : 0 < D := (pow_pos hl _).trans_le hD
  have he := (powers hL hD).1
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    hd.le).trans ?_
  apply le_trans _ (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hp (by positivity : 0 ≤ 12 * L^8)) 2)
  field_simp
  linarith only [he]

lemma local_test (hL : 1000 ≤ L) (hD : L^30 ≤ D) (ht : time d ≤ L) (hp : D/L ≤ p*a)
    (hB : B ≤ L) (hB0 : 0 ≤ B) :
    2*time d*(B*D) ≤ (p*a / 4)^2 := by
  have hl : 0 < L := by linarith
  have hd : 0 < D := (pow_pos hl _).trans_le hD
  have he := (powers hL hD).2.1
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right hB hd.le) (by positivity) (by positivity)).trans ?_
  apply le_trans _ (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 4)) 2)
  field_simp
  linarith only [he]

lemma boundary_test (hL : 1000 ≤ L) (hD : L^30 ≤ D) (ht : time d ≤ L)
    (hp : D/L ≤ p*a) (hB : B ≤ L) (hB0 : 0 ≤ B) (hh : D/L ≤ h) :
    18*time d*B*D^3 ≤ h^2*L^8*(p*a) := by
  have hl : 0 < L := by linarith
  have hd : 0 < D := (pow_pos hl _).trans_le hD
  calc
    _ ≤ 18*L*L*D^3 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hB hB0 (by positivity))
        (by positivity)
    _ ≤ (D/L)^2*L^8*(D/L) := by
      field_simp
      exact (show (18:ℝ) ≤ L by linarith).trans (le_self_pow₀ (by linarith) (by decide))
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) (by positivity))
      hp (by positivity) (by positivity)

theorem rules (hd : 1 ≤ d) (hL : 1000 ≤ L) (hD : L^30 ≤ D)
    (hcap : D ≤ d) (ht : time d ≤ L) (hB : B ≤ L) (hB0 : 0 ≤ B) (hp : 0 < p)
    (ha : 0 < a) (hc : 2*B ≤ a) (hh : D/L ≤ h) (hm : 64*h ≤ p*a)
    (hhD : 32*h ≤ D) (hg : 64*h*q ≤ p^2*a) :
    Restrict.Rules d (rate d) (fee d) D a B p q h (L^8) (time d) := by
  have hl : 1 ≤ L := by linarith
  have hl0 : 0 < L := by linarith
  have hd0 : 0 < D := (pow_pos hl0 _).trans_le hD
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hpa : D/L ≤ p*a := by linarith
  have hlD : L ≤ D := (le_self_pow₀ hl (by decide : (30:ℕ) ≠ 0)).trans hD
  refine ⟨hcap,hB.trans (hlD.trans hcap),hd,hB0,hd0,hp,ha,hh0,(rate_pos _).le,
    one_le_pow₀ hl, time_ge hd,cost hd,fee_le_one _,(pay hd).trans (time_ge hd),
    hc,hm,hhD,hg,?_,cover hL hD ht hpa,local_test hL hD ht hpa hB hB0,
    boundary_test hL hD ht hpa hB hB0 hh⟩
  have hcap' := hcap.trans (le_base d)
  have hl' := hlD.trans hcap'
  apply le_trans _ (amend hd)
  rw [show base d ^ 9 = base d ^ 8 * base d from pow_succ _ _, ← mul_assoc]
  gcongr

end Budget

end

end SpectralFactors
