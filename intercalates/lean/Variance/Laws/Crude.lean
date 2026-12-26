module

public import Variance.Laws.Donsker
public import GrayCodes.Bregman
public import GrayCodes.VanDerWaerden

@[expose] public section

/-!
# `Crude`, the density of the uniform law is at most `e^{C n log² n}`

On complete Latin squares: `1 = ∑ Q(F) ≤ L_n max Q` and van der Waerden bound the uniform probability `1 / L_n`,
Brègman bounds `Q(F)` from below. Then the rows after `t` are forgotten.
-/

namespace Variance.Laws

open Finset Equiv Intercalates
open Intercalates.Assembly (EU rounds ext ext_of_lt)
open LatinSeq (Z rem pre regs qW IsPartial facts)

variable {n : ℕ}

theorem log_factorial_le (j : ℕ) (hj : 1 ≤ j) :
    Real.log j.factorial ≤ j * Real.log j - j + Real.log j + 1 := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have j0 : (0 : ℝ) < j := by exact_mod_cast hj
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos j).ne')]
    have h : (j : ℝ) * (Real.log (j + 1) - Real.log j) ≤ j * Real.log (j + 1) - j * Real.log j := by ring_nf; exact le_rfl
    have k : 1 ≤ ((j : ℝ) + 1) * (Real.log (j + 1) - Real.log j) := by
      have l := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (j + 1) / j by positivity)
      rw [Real.log_div (by positivity) j0.ne', inv_div] at l
      have e : 1 - (j : ℝ) / (j + 1) = 1 / (j + 1) := by field_simp; ring
      rw [e, div_le_iff₀ (by positivity)] at l
      linarith
    nlinarith

/-- The two classical bounds for a `j`-regular graph. -/
theorem Z_bounds {G : LatinSeq.Bip n} {j : ℕ} (hj : 1 ≤ j) (hG : G ∈ regs n j) :
    ((j : ℝ) / Real.exp 1) ^ n ≤ Z G ∧ (Z G : ℝ) ≤ (j.factorial : ℝ) ^ ((n : ℝ) / j) := by
  classical
  obtain ⟨r, c⟩ := LatinSeq.mem_regs.1 hG
  constructor
  · have h := GrayCodes.vdwBound_proved (Fin n) G j (fun a => by rw [← r a]) (fun b => by rw [← c b])
    rw [Fintype.card_fin] at h
    refine h.trans (le_of_eq ?_)
    unfold Z; congr
  · have h := GrayCodes.bregmanBound_proved (Fin n) G j hj (fun a => le_of_eq (by rw [← r a]))
    rw [Fintype.card_fin] at h
    refine le_trans (le_of_eq ?_) h
    unfold Z; congr

/-- The ratio of the two bounds. -/
theorem ratio_le (hn : 1 ≤ n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (j.factorial : ℝ) ^ ((n : ℝ) / j) ≤ Real.exp (n * (Real.log n + 1) * (j : ℝ)⁻¹) * ((j : ℝ) / Real.exp 1) ^ n := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have f0 : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e : ((j : ℝ) / Real.exp 1) ^ n = Real.exp (n * (Real.log j - 1)) := by
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log j0]
  rw [Real.rpow_def_of_pos f0, e, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have l := log_factorial_le j hj
  have lj : Real.log j ≤ Real.log n := Real.log_le_log j0 (by exact_mod_cast hjn)
  have m := mul_le_mul_of_nonneg_right (l.trans (show _ ≤ (j : ℝ) * Real.log j - j + Real.log n + 1 by linarith))
    (div_nonneg n0 j0.le)
  refine m.trans (le_of_eq ?_)
  field_simp
  ring

theorem crude : Crude := by
  refine ⟨4, 3, fun n hn t ht f f0 => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set B : ℝ := ∏ i : Fin n, (((n - (i : ℕ) : ℕ) : ℝ) / Real.exp 1) ^ n with hB
  have B0 : 0 < B := prod_pos fun i _ => by
    have : (0 : ℝ) < ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - (i : ℕ) by have := i.2; omega)
    positivity
  set E : ℝ := ∏ i : Fin n, Real.exp (n * (Real.log n + 1) * (((n - (i : ℕ) : ℕ) : ℝ))⁻¹) with hE
  have E0 : 0 < E := prod_pos fun i _ => Real.exp_pos _
  have reg : ∀ F : Fin n → Perm (Fin n), IsPartial F → ∀ i : Fin n, rem (pre F i) ∈ regs n (n - i) := fun F hF i =>
    LatinSeq.rem_mem_regs (LatinSeq.isPartial_comp hF _ (Fin.castLE_injective _))
  -- the uniform probability
  have L0 : (0 : ℝ) < (facts n n).card := by exact_mod_cast LatinSeq.card_facts_pos n
  have up : (1 : ℝ) ≤ (facts n n).card * B⁻¹ := by
    have s := LatinSeq.sum_qW (n := n) n le_rfl
    rw [← s]
    have sup : ∑ σ : Fin n → Perm (Fin n), qW σ = ∑ σ ∈ facts n n, qW σ := by
      unfold facts
      rw [sum_filter]
      refine sum_congr rfl fun σ _ => ?_
      split_ifs with h
      · rfl
      · exact if_neg h
    rw [sup, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun F hF => ?_
    have hF' := LatinSeq.mem_facts.1 hF
    unfold qW
    rw [if_pos hF', hB, ← prod_inv_distrib]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have j1 : 1 ≤ n - (i : ℕ) := by have := i.2; omega
    have j0 : (0 : ℝ) < ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast j1
    exact inv_anti₀ (by positivity) (Z_bounds j1 (reg F hF' i)).1
  -- the sequential probability
  have dens : ∀ F ∈ facts n n, ((facts n n).card : ℝ)⁻¹ ≤ E * qW F := by
    intro F hF
    have hF' := LatinSeq.mem_facts.1 hF
    have low : (E * B)⁻¹ ≤ qW F := by
      unfold qW
      rw [if_pos hF', hE, hB, ← prod_mul_distrib, ← prod_inv_distrib]
      refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      have j1 : 1 ≤ n - (i : ℕ) := by have := i.2; omega
      have z : (0 : ℝ) < Z (rem (pre F i)) := by exact_mod_cast LatinSeq.Z_pre_pos hF' i
      exact inv_anti₀ z ((Z_bounds j1 (reg F hF' i)).2.trans (ratio_le (by omega) j1 (Nat.sub_le _ _)))
    have h1 : ((facts n n).card : ℝ)⁻¹ ≤ B⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ L0, mul_comm]; exact up
    refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left low E0.le))
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ E0.ne', one_mul]
  -- the constant
  have Ele : E ≤ Real.exp (4 * (n * Real.log n ^ 2)) := by
    rw [hE, ← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    rw [← mul_sum]
    have harm : ∑ i : Fin n, (((n - (i : ℕ) : ℕ) : ℝ))⁻¹ ≤ 1 + Real.log n := by
      have h := harmonic_le_one_add_log n
      refine le_trans (le_of_eq ?_) h
      rw [harmonic]
      push_cast
      rw [Fin.sum_univ_eq_sum_range (fun i => (((n - i : ℕ) : ℝ))⁻¹) n, ← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [show n - (n - 1 - i) = i + 1 by omega]; push_cast; rfl
    have l1 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le n0]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    refine (mul_le_mul_of_nonneg_left harm (by positivity)).trans ?_
    have q : (Real.log n + 1) * (1 + Real.log n) ≤ 4 * Real.log n ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left q n0.le
    linarith
  -- the comparison
  have e1 : EU n (fun F => f (rounds t F)) = ∑ F ∈ facts n n, ((facts n n).card : ℝ)⁻¹ * f (rounds t F) := by
    have m : latinSquares n = facts n n := by
      ext F
      rw [Intercalates.Assembly.mem_latinSquares, LatinSeq.mem_facts, LatinSeq.isLatinSquare_iff]
    unfold EU
    rw [m, smul_eq_mul, mul_sum]
  have rd : ∀ F : Fin n → Perm (Fin n), rounds t F = List.ofFn fun i : Fin t => F (Fin.castLE ht i) := by
    intro F
    unfold rounds
    congr 1
    funext i
    exact ext_of_lt F (i.2.trans_le ht)
  have marg := LatinSeq.Entropy.sum_qW_prefix_le (n := n) (fun τ : Fin t → Perm (Fin n) => f (List.ofFn τ))
    (fun τ => f0 _) ht
  rw [e1, E_eq ht]
  have s1 : ∑ F ∈ facts n n, ((facts n n).card : ℝ)⁻¹ * f (rounds t F) ≤
      E * ∑ F : Fin n → Perm (Fin n), qW F * f (List.ofFn fun i : Fin t => F (Fin.castLE ht i)) := by
    rw [mul_sum]
    refine (sum_le_sum fun F hF => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (facts n n)) fun F _ _ =>
      mul_nonneg E0.le (mul_nonneg (LatinSeq.qW_nonneg F) (f0 _)))
    rw [rd F, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dens F hF) (f0 _)
  refine s1.trans (mul_le_mul Ele marg (sum_nonneg fun F _ => mul_nonneg (LatinSeq.qW_nonneg F) (f0 _))
    (Real.exp_pos _).le)

end Variance.Laws
