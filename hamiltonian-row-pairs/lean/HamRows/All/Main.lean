module

public import HamRows.All.Few

/-!
# Theorem B (a), hence the limit law of theorem A

The normalisation by `√μ`, `μ = e m² / (2 n)`, makes the limit variances of the blocks independent of `m / n`: no subsequence is needed and
the case of few rows is not special. The limit theorem for families of variables is that of `Schedules/Limit.lean`.
-/

@[expose] public section

namespace HamRows.All

open Finset Equiv Intercalates Filter MeasureTheory ProbabilityTheory
open Intercalates.Assembly (EU lawU integral_lawU)
open scoped Topology NNReal

noncomputable section

local instance instMeas' {n : ℕ} : MeasurableSpace (Fin n → Perm (Fin n)) := ⊤

variable {n K : ℕ}

theorem card_act_eq {m : ℕ} (hm : m ≤ n) : (act n m).card = m := by
  refine Eq.trans ?_ (card_range m)
  refine card_bij (fun i _ => (i : ℕ)) (fun i hi => mem_range.2 (mem_filter.1 hi).2) (fun _ _ _ _ e => Fin.ext e) fun b hb => ?_
  have := mem_range.1 hb
  exact ⟨⟨b, by omega⟩, mem_filter.2 ⟨mem_univ _, this⟩, rfl⟩

theorem psum_one {m : ℕ} (hm : m ≤ n) : psum (act n m) (fun _ _ => 1) = (m : ℝ) * (m - 1) / 2 := by
  have two := psum_two (act n m) (g := fun _ _ => (1 : ℝ)) fun _ _ => rfl
  simp only [sum_const, nsmul_eq_mul, mul_one, card_act_eq hm] at two
  linarith

theorem psum_ham (m : ℕ) (F : Fin n → Perm (Fin n)) : psum (act n m) (fun i j => hamI (F i) (F j)) = numHamFirst m F := by
  classical
  unfold numHamFirst psum act
  rw [← sum_boole, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter]
  split_ifs with hi
  · refine sum_congr rfl fun j _ => ?_
    unfold hamI
    by_cases a : i < j <;> by_cases b : (j : ℕ) < m <;> by_cases c : IsHam (F i) (F j) <;> simp [a, b, c]
  · refine (sum_eq_zero fun j _ => if_neg fun q => hi ?_).symm
    have : (i : ℕ) < j := q.1
    exact this.trans q.2.1

/-- The normalised number of Hamiltonian pairs, and the blocks. -/
theorem norm_eq {m : ℕ} (hm : m ≤ n) (hn : 0 < n) (F : Fin n → Perm (Fin n)) :
    ((numHamFirst m F : ℝ) - muRows m n) / √(muRows m n) =
      ∑ p, Yp K m n p F + -(Real.exp 1 * m / (2 * n)) / √(muRows m n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have c := comb (K := K) m (fun _ => 1) F
  simp only [one_mul] at c
  rw [c]
  have h : psum (act n m) (fun i j => hF n F i j) = numHamFirst m F - Real.exp 1 / n * ((m : ℝ) * (m - 1) / 2) := by
    unfold hF
    rw [psum_sub, psum_ham]
    have : psum (act n m) (fun _ _ => Real.exp 1 / n) = Real.exp 1 / n * psum (act n m) fun _ _ => 1 := by
      rw [← psum_mul]; simp only [mul_one]
    rw [this, psum_one hm]
  rw [h, ← div_eq_inv_mul, ← add_div]
  congr 1
  unfold muRows
  field_simp
  ring

/-- Convergence of the characteristic functions. -/
theorem tendsto_exp {κ : ℝ} (hκ : 0 < κ) (FR : FirstRowsAt κ) {m : ℕ → ℕ} (hm : ∀ n, m n ≤ n)
    (hμ : Tendsto (fun n => muRows (m n) n) atTop atTop) (u : ℝ) :
    Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * (u * (((numHamFirst (m n) F : ℝ) - muRows (m n) n) / √(muRows (m n) n)) : ℝ)))
      atTop (𝓝 (Complex.exp (-((u ^ 2 * ((1 : ℝ≥0) : ℝ) / 2 : ℝ) : ℂ)))) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the order of the moments
  obtain ⟨k, hk, hk0, hkε⟩ : ∃ k : ℕ, Even k ∧ 0 < k ∧ 4 * (1 / 2) ^ k * Real.exp (2 * u ^ 2 * 1) < ε / 4 := by
    have h1 : Tendsto (fun k : ℕ => 4 * (1 / 2 : ℝ) ^ k * Real.exp (2 * u ^ 2 * 1)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 4).mul_const
        (Real.exp (2 * u ^ 2 * 1))
      simpa using this
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (h1.eventually_lt_const (by positivity : 0 < ε / 4))
    exact ⟨2 * (k₀ + 1), even_two_mul _, by omega, hk₀ _ (by omega)⟩
  -- the number of blocks
  obtain ⟨K, hK⟩ := exists_nat_ge (4 * k / κ)
  have hKk : 4 * (k : ℝ) ≤ κ * (K + 1) := by
    rw [div_le_iff₀ hκ] at hK; linarith
  let v : Fin (K + 1) × Fin (K + 1) → ℝ≥0 := fun p => (vb K p).toNNReal
  have hvR : ∀ p, (v p : ℝ) = vb K p := fun p => Real.coe_toNNReal _ (vb_nonneg p)
  have hV : ∑ p, (v p : ℝ) = 1 := by simp only [hvR]; exact sum_vb K
  have hsub : ∀ (s : Finset (Fin (K + 1) × Fin (K + 1))) (lam : Fin (K + 1) × Fin (K + 1) → ℝ), s.card ≤ k → (∀ p ∉ s, lam p = 0) →
      Tendsto (fun n => ∫ F, Complex.exp (Complex.I * (∑ p, lam p * Yp K (m n) n p F : ℝ)) ∂(lawU n)) atTop
        (𝓝 (Complex.exp (-(((∑ p, lam p ^ 2 * v p) / 2 : ℝ) : ℂ)))) := by
    intro s lam hs hlam
    simp only [integral_lawU, hvR]
    refine few hκ FR hm hμ s (le_trans ?_ hKk) lam hlam
    have : (s.card : ℝ) ≤ k := Nat.cast_le.2 hs
    linarith
  have hlim := Schedules.Limit.eventually_norm_charFun_sub_le (fun n => lawU n) (fun n p => Yp K (m n) n p)
    (fun n p => fun _ _ => trivial) v hk hk0 hsub u (by positivity : 0 < ε / 4)
  rw [hV] at hlim
  -- the centring
  have rem : Tendsto (fun n => |u| * (Real.exp 1 / 2 / √(muRows (m n) n))) atTop (𝓝 0) := by
    have := (Real.tendsto_sqrt_atTop.comp hμ).const_div_atTop (Real.exp 1 / 2)
    simpa using this.const_mul |u|
  filter_upwards [hlim, (tendsto_order.1 rem).2 (ε / 4) (by positivity), hμ.eventually_gt_atTop 0, eventually_ge_atTop 1] with n h1 h2 h3 h4
  have n0 : (0 : ℝ) < n := by exact_mod_cast h4
  set r : ℝ := -(Real.exp 1 * m n / (2 * n)) / √(muRows (m n) n) with hr
  have rb : |u * r| ≤ |u| * (Real.exp 1 / 2 / √(muRows (m n) n)) := by
    rw [abs_mul, hr, abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg (muRows (m n) n)),
      abs_of_nonneg (show 0 ≤ Real.exp 1 * (m n : ℝ) / (2 * n) by positivity)]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (abs_nonneg u)
    have : (m n : ℝ) ≤ n := Nat.cast_le.2 (hm n)
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos 1).le
    linarith
  simp only [integral_lawU] at h1
  have h5 : ‖(EU n fun F => Complex.exp (Complex.I * (u * (((numHamFirst (m n) F : ℝ) - muRows (m n) n) / √(muRows (m n) n)) : ℝ))) -
      EU n fun F => Complex.exp (Complex.I * (u * ∑ p, Yp K (m n) n p F : ℝ))‖ ≤ |u * r| := by
    refine (First.norm_EU_diff _ _).trans ?_
    have pt : ∀ F : Fin n → Perm (Fin n), ‖Complex.exp (Complex.I * (u * (((numHamFirst (m n) F : ℝ) - muRows (m n) n) / √(muRows (m n) n)) : ℝ)) -
        Complex.exp (Complex.I * (u * ∑ p, Yp K (m n) n p F : ℝ))‖ ≤ |u * r| := fun F => by
      refine (Schedules.norm_cexp_sub _ _).trans (le_of_eq ?_)
      rw [norm_eq (K := K) (hm n) h4 F, ← hr]
      congr 1; ring
    refine (Intercalates.Mean.EU_mono fun F _ => pt F).trans (le_of_eq ?_)
    exact Intercalates.Assembly.EU_const _
  rw [dist_eq_norm, NNReal.coe_one]
  have h6 := norm_sub_le_norm_sub_add_norm_sub
    (EU n fun F => Complex.exp (Complex.I * (u * (((numHamFirst (m n) F : ℝ) - muRows (m n) n) / √(muRows (m n) n)) : ℝ)))
    (EU n fun F => Complex.exp (Complex.I * (u * ∑ p, Yp K (m n) n p F : ℝ))) (Complex.exp (-((u ^ 2 * 1 / 2 : ℝ) : ℂ)))
  linarith

theorem stepRowsNormal : StepRowsNormal := by
  rintro ⟨κ, hκ, -, FR⟩ m hm hμ x
  exact cdf_of_exp one_ne_zero (tendsto_exp hκ FR hm hμ) x

end

end HamRows.All
