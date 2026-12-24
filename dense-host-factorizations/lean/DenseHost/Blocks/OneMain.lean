module

public import DenseHost.Blocks.One

@[expose] public section

/-!
# `StepOne`
-/

namespace DenseHost.Blocks

open Finset Filter Matrix Metric Polynomial OneFactorizations OneFactorizations.Common
open OneFactorizations.ClusterExpansion
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

/-- `(M-1)!! = (M-2j-1)!! ∏_{i<j} (M-2i-1)` for `M = 2m`. -/
lemma df_split (m : ℕ) : ∀ j ≤ m, (2 * m - 1).doubleFactorial =
    (2 * m - 2 * j - 1).doubleFactorial * ∏ i ∈ range j, (2 * m - 2 * i - 1) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [ih (by omega), prod_range_succ]
    have h : (2 * m - 2 * j - 1).doubleFactorial =
        (2 * m - 2 * j - 1) * (2 * m - 2 * (j + 1) - 1).doubleFactorial := by
      rcases eq_or_lt_of_le hj with h | h
      · rw [show 2 * m - 2 * j - 1 = 1 by omega, show 2 * m - 2 * (j + 1) - 1 = 0 by omega]; rfl
      · rw [show 2 * m - 2 * j - 1 = (2 * m - 2 * (j + 1) - 1) + 2 by omega,
          Nat.doubleFactorial_add_two]
    rw [h]; ring

/-- The product is at least `(m/e)^j`. -/
lemma prod_ge (m j : ℕ) (hj : j ≤ m) : (m : ℝ) ^ j ≤ Real.exp 1 ^ j * ∏ i ∈ range j, ((2 * m - 2 * i - 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; simp
  have j0 : (0 : ℝ) < j := by exact_mod_cast h0
  have jm : (j : ℝ) ≤ m := by exact_mod_cast hj
  have h1 : ∀ i ∈ range j, (m / j : ℝ) * ((j - i : ℕ) : ℝ) ≤ ((2 * m - 2 * i - 1 : ℕ) : ℝ) := by
    intro i hi
    have hij : i < j := mem_range.1 hi
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    rw [Nat.cast_sub hij.le, show 2 * m - 2 * i - 1 = 2 * m - (2 * i + 1) by omega,
      Nat.cast_sub (by omega), div_mul_eq_mul_div, div_le_iff₀ j0]
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m - j by linarith) (show (0 : ℝ) ≤ j - i - 1 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ m - j by linarith) (Nat.cast_nonneg i : (0 : ℝ) ≤ i),
      mul_nonneg (show (0 : ℝ) ≤ j - i - 1 by linarith) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h2 := prod_le_prod₀ (fun i _ => mul_nonneg (div_nonneg (Nat.cast_nonneg m) j0.le)
    (Nat.cast_nonneg _)) h1
  have h3 : ∏ i ∈ range j, (m / j : ℝ) * ((j - i : ℕ) : ℝ) = (m / j : ℝ) ^ j * j.factorial := by
    rw [prod_mul_distrib, prod_const, card_range]
    congr 1
    rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  rw [h3] at h2
  have h4 : (j : ℝ) ^ j ≤ Real.exp 1 ^ j * j.factorial := by
    have h := Real.pow_div_factorial_le_exp (j : ℝ) (Nat.cast_nonneg _) j
    rwa [div_le_iff₀ (by exact_mod_cast j.factorial_pos), ← Real.exp_one_pow] at h
  have h5 : (m : ℝ) ^ j = (m / j : ℝ) ^ j * (j : ℝ) ^ j := by
    rw [← mul_pow, div_mul_cancel₀ _ j0.ne']
  rw [h5]
  refine (mul_le_mul_of_nonneg_left h4 (pow_nonneg (div_nonneg (Nat.cast_nonneg m) j0.le) _)).trans ?_
  rw [show (m / j : ℝ) ^ j * (Real.exp 1 ^ j * j.factorial) =
    Real.exp 1 ^ j * ((m / j : ℝ) ^ j * j.factorial) by ring]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `b_j = M^j (M-2j-1)!!/(M-1)!!` satisfies `|b_j - 1| ≤ j² 6^j / M`. -/
lemma bj_bound (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) :
    |((2 * m : ℕ) : ℝ) ^ j * (2 * m - 2 * j - 1).doubleFactorial / (2 * m - 1).doubleFactorial - 1| ≤
      (j : ℝ) ^ 2 * 6 ^ j / (2 * m : ℕ) := by
  set M : ℝ := ((2 * m : ℕ) : ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast (by omega : 0 < 2 * m)
  set b : ℕ → ℝ := fun j => ∏ i ∈ range j, M / ((2 * m - 2 * i - 1 : ℕ) : ℝ) with hb
  have fpos : ∀ i < m, (0 : ℝ) < ((2 * m - 2 * i - 1 : ℕ) : ℝ) := fun i hi => by
    exact_mod_cast (by omega : 0 < 2 * m - 2 * i - 1)
  have e : M ^ j * (2 * m - 2 * j - 1).doubleFactorial / (2 * m - 1).doubleFactorial = b j := by
    have h := df_split m j hj
    have d0 : ((2 * m - 2 * j - 1).doubleFactorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have p0 : ∏ i ∈ range j, ((2 * m - 2 * i - 1 : ℕ) : ℝ) ≠ 0 :=
      (prod_pos fun i hi => fpos i (lt_of_lt_of_le (mem_range.1 hi) hj)).ne'
    rw [h, hb]
    simp only [prod_div_distrib, prod_const, card_range]
    push_cast [Nat.cast_prod] at p0 ⊢
    field_simp
  have hge : ∀ i < m, 1 ≤ M / ((2 * m - 2 * i - 1 : ℕ) : ℝ) := fun i hi => by
    rw [one_le_div (fpos i hi), hM]; exact_mod_cast (by omega : 2 * m - 2 * i - 1 ≤ 2 * m)
  have mono : ∀ l ≤ m, 1 ≤ b l ∧ b l - 1 ≤ b l * ((l : ℝ) ^ 2 / M) := by
    intro l
    induction l with
    | zero => simp [hb]
    | succ l ih =>
      intro hl
      have hlm : l < m := by omega
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hs : b (l + 1) = b l * (M / ((2 * m - 2 * l - 1 : ℕ) : ℝ)) := prod_range_succ _ _
      have hg := hge l hlm
      have hb1 : 1 ≤ b (l + 1) := by rw [hs]; exact one_le_mul_of_one_le_of_one_le h1 hg
      refine ⟨hb1, ?_⟩
      have f0 := fpos l hlm
      have fv : ((2 * m - 2 * l - 1 : ℕ) : ℝ) = M - (2 * l + 1) := by
        rw [show 2 * m - 2 * l - 1 = 2 * m - (2 * l + 1) by omega, Nat.cast_sub (by omega), hM]
        push_cast; ring
      have step : b (l + 1) - b l = b (l + 1) * ((2 * l + 1) / M) := by
        have : b l = b (l + 1) * ((M - (2 * l + 1)) / M) := by
          rw [hs, fv]
          rw [fv] at f0
          field_simp
        rw [this]; field_simp; ring
      have hbl : b l ≤ b (l + 1) := by rw [hs]; exact le_mul_of_one_le_right (by linarith) hg
      have h3 : b l * ((l : ℝ) ^ 2 / M) ≤ b (l + 1) * ((l : ℝ) ^ 2 / M) :=
        mul_le_mul_of_nonneg_right hbl (div_nonneg (sq_nonneg _) M0.le)
      have e2 : b (l + 1) * (((l + 1 : ℕ) : ℝ) ^ 2 / M) =
          b (l + 1) * ((l : ℝ) ^ 2 / M) + b (l + 1) * ((2 * l + 1) / M) := by
        push_cast; ring
      rw [e2]
      linarith
  obtain ⟨h1, h2⟩ := mono j hj
  have h6 : b j ≤ 6 ^ j := by
    have h := prod_ge m j hj
    have p0 : 0 < ∏ i ∈ range j, ((2 * m - 2 * i - 1 : ℕ) : ℝ) :=
      prod_pos fun i hi => fpos i (lt_of_lt_of_le (mem_range.1 hi) hj)
    rw [hb]
    simp only [prod_div_distrib, prod_const, card_range]
    rw [div_le_iff₀ p0, hM, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ j) p0.le
    have := Real.exp_one_lt_d9
    linarith
  rw [e, abs_of_nonneg (by linarith)]
  refine h2.trans ?_
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ M0.le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h6 (sq_nonneg _)

/-- The absolute constant of the tail of the series. -/
def S2 : ℝ := ∑' j : ℕ, (j : ℝ) ^ 2 * (3 / 4) ^ j

lemma S2_summable : Summable fun j : ℕ => (j : ℝ) ^ 2 * (3 / 4) ^ j :=
  summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_of_nonneg] <;> norm_num)

lemma S2_nonneg : 0 ≤ S2 := tsum_nonneg fun _ => by positivity

set_option maxHeartbeats 2000000 in
/-- The estimate for one host, with explicit smallness conditions. -/
lemma one_bound {N n g k : ℕ} {c₀ β : ℝ} (hc : 0 < c₀) (G : SimpleGraph (Fin N)) (hNdef : N = 2 * n)
    (hn : 1 ≤ n) (hreg : IsRegular G g) (hdense : c₀ * (N : ℝ) ≤ g) (hnorm : opNorm (centred G g) ≤ β)
    (hk : 1 ≤ k) (hβ : 0 < β) (hN : (1 : ℝ) / (N : ℝ) ≤ β) (hβ1 : β ≤ 1 / 100000)
    (hβc : β ≤ c₀) (hkβ : (k : ℝ) * Real.sqrt β ≤ 1 / 100000)
    {q : ℝ} (hq : 2048 * Real.exp 1 * k * (272 / c₀) * Real.sqrt (10 * β) * Real.exp 1 ^ 2 ≤ q)
    (hq1 : q ≤ 1 / 2) :
    |((pms (k := k) G fun _ => ()).card : ℝ) / (((2 * n * k - 1).doubleFactorial : ℝ) * pp n g ^ (n * k) *
      Real.exp (1 / 4 + 1 / (4 * pp n g))) - 1| ≤
      2 * β / c₀ + 2 * q + 2 * Real.exp (4 + 17 / c₀) * S2 / (N : ℝ) := by
  have N0 : 0 < N := by omega
  have NR : (0 : ℝ) < N := by exact_mod_cast N0
  have g0R : (0 : ℝ) < g := lt_of_lt_of_le (mul_pos hc NR) hdense
  have g0 : 0 < g := by exact_mod_cast g0R
  have gN : g < N := by
    have v : Fin N := ⟨0, N0⟩
    have h1 := hreg v
    have h2 : (univ.filter (G.Adj v)) ⊆ univ.erase v := fun u hu =>
      mem_erase.2 ⟨fun h => G.irrefl (h ▸ (mem_filter.1 hu).2), mem_univ _⟩
    have h3 := card_le_card h2
    rw [h1, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3
    omega
  set p := pp n g with hpd
  have hp : p = (g : ℝ) / N := by rw [hpd, hNdef]; rfl
  have p0 : 0 < p := by rw [hp]; positivity
  have p1 : p ≤ 1 := by rw [hp, div_le_one NR]; exact_mod_cast gN.le
  have cp : c₀ ≤ p := by rw [hp, le_div_iff₀ NR]; exact hdense
  -- the centred matrix
  set R : Matrix (Fin N) (Fin N) ℝ := centred G g with hRd
  set Rc : Matrix (Fin N) (Fin N) ℂ := R.map Complex.ofReal with hRc
  have Rv : ∀ a b, R a b = (if G.Adj a b then (1 : ℝ) else 0) / g - 1 / N := fun a b => rfl
  have Rsym : ∀ a b, R a b = R b a := fun a b => by rw [Rv, Rv]; simp only [G.adj_comm]
  have Rcsym : ∀ a b, Rc a b = Rc b a := fun a b => by simp only [hRc, Matrix.map_apply, Rsym a b]
  have hsymm : Rcᵀ = Rc := by
    ext a b; exact Rcsym b a
  have hherm : Rc.IsHermitian := by
    ext a b
    rw [conjTranspose_apply]
    simp only [hRc, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Rsym a b]
  have hsum : ∀ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) = g := fun a => by
    have := sum_adj hreg a
    simpa only [adj, of_apply] using this
  have Rrow : ∀ a, ∑ b, R a b = 0 := by
    intro a
    simp only [Rv]
    rw [sum_sub_distrib, ← sum_div, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have Rsq : ∀ a, ∑ b, R a b ^ 2 = 1 / g - 1 / N := by
    intro a
    have e : ∀ b, R a b ^ 2 = (if G.Adj a b then (1 : ℝ) else 0) * (1 / g ^ 2 - 2 / (g * N)) + 1 / N ^ 2 := by
      intro b
      rw [Rv]
      split_ifs <;> (field_simp; ring)
    simp only [e]
    rw [sum_add_distrib, ← sum_mul, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have Rabs : ∀ a b, |R a b| ≤ 1 / g := by
    intro a b
    have h1 : (1 : ℝ) / N ≤ 1 / g := one_div_le_one_div_of_le g0R (by exact_mod_cast gN.le)
    have h2 : (0 : ℝ) ≤ 1 / N := by positivity
    rw [Rv, abs_le]
    split_ifs
    · constructor <;> linarith [show (0 : ℝ) ≤ 1 / g by positivity]
    · rw [zero_div]; constructor <;> linarith [show (0 : ℝ) ≤ 1 / g by positivity]
  have gc : (1 : ℝ) / g ≤ 1 / (c₀ * N) := one_div_le_one_div_of_le (mul_pos hc NR) hdense
  have nRc : ‖Rc‖ ≤ β := norm_map_le R hβ.le hnorm
  have tr1 : Rc.trace = -1 := by
    have : ∀ a, Rc a a = ((-(1 / N) : ℝ) : ℂ) := fun a => by
      simp only [hRc, Matrix.map_apply, Rv, G.irrefl, if_false, zero_div, zero_sub]
    simp only [Matrix.trace, Matrix.diag_apply, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_neg, mul_one_div_cancel (Nat.cast_ne_zero.2 N0.ne')]
  have tr2 : (Rc * Rc).trace = ((1 / p - 1 : ℝ) : ℂ) := by
    have h : ∑ a, ∑ b, R a b * R b a = 1 / p - 1 := by
      have : ∀ a, ∑ b, R a b * R b a = 1 / g - 1 / N := fun a => by
        rw [← Rsq a]; exact sum_congr rfl fun b _ => by rw [Rsym b a, sq]
      simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hp]
      field_simp
    rw [← h]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hRc, Matrix.map_apply]
    push_cast
    rfl
  -- the determinant factor
  set D : ℂ → ℂ := fun z => ClusterExpansion.mom (fun a b => z * Rc a b) gs 0 with hDd
  set h : ℂ → ℂ := fun z => -(∑ i, Complex.log (1 + z * (hherm.eigenvalues i : ℂ))) / 2 with hhd
  have hD : ∀ z : ℂ, ‖z‖ < 9 → D z = Complex.exp (h z) := fun z hz =>
    mom_gs_eigen Rc hherm hsymm β nRc hβ (by linarith) z hz
  have hh : ∀ z : ℂ, ‖z‖ ≤ 8 → ‖h z + z * Rc.trace / 2 - z ^ 2 * (Rc * Rc).trace / 4‖ ≤
      ‖z‖ ^ 3 * β * (1 / p - 1) / 2 := by
    intro z hz
    have h1 := log_expand Rc hherm β nRc z
      ((mul_le_mul_of_nonneg_right hz hβ.le).trans (by linarith))
    have h2 : (∑ i, hherm.eigenvalues i ^ 2) = 1 / p - 1 := by
      have := h1.2.symm.trans tr2
      exact_mod_cast this
    have := h1.1
    rwa [h2] at this
  have p10 : (0 : ℝ) ≤ 1 / p - 1 := by
    rw [sub_nonneg, le_div_iff₀ p0, one_mul]; exact p1
  have p1c : 1 / p - 1 ≤ 1 / c₀ := by
    have := one_div_le_one_div_of_le hc cp; linarith
  -- the factor `S`
  set W : ℂ → Fin N → Fin N → ℂ := fun z a b => z / k * Rc a b with hW
  set X : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => Ring.inverse (1 + z • Rc) * (z • Rc) with hX
  set Γ : ℂ → Fin N → Fin N → ℂ := fun z a b => X z a b / k with hΓ
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have kc : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have sβ : Real.sqrt β ≤ 1 / 100000 := by
    refine le_trans ?_ hkβ
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) k1
  have es : ∀ c : ℝ, 0 ≤ c → c ≤ 16 → Real.sqrt (Real.exp 1 * (c * β)) ≤ 7 * Real.sqrt β := by
    intro c c0 c16
    have h7 : (7 : ℝ) * Real.sqrt β = Real.sqrt (49 * β) := by
      rw [Real.sqrt_mul (by norm_num), show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h7]
    refine Real.sqrt_le_sqrt ?_
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 1 * (c * β) ≤ 3 * (16 * β) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right c16 hβ.le) (mul_nonneg c0 hβ.le) (by norm_num)
    linarith
  set F : ℕ → ℂ := fun j => cj Rc k j with hF
  have key : ∀ z : ℂ, ‖z‖ ≤ 8 → ∑ j ∈ range (N * k / 2 + 1), F j * (z / k) ^ j =
      D z * E (Γ z) (fun _ => uk k) ∧ ‖E (Γ z) (fun _ => uk k) - 1‖ ≤ 2 * q := by
    intro z hz
    have hz9 : ‖z‖ < 9 := by linarith
    set A : Matrix (Fin N) (Fin N) ℂ := z • Rc with hA
    have nA : ‖A‖ ≤ 8 * β := by
      rw [hA, norm_smul]; exact mul_le_mul hz nRc (norm_nonneg _) (by norm_num)
    have nA2 : ‖A‖ ≤ 1 / 2 := nA.trans (by linarith)
    have Asym : ∀ a b, A a b = A b a := fun a b => by
      simp only [hA, Matrix.smul_apply, Rcsym a b]
    have hu : IsUnit (1 + A) := by
      have h1 : ‖-A‖ < 1 := by rw [norm_neg]; linarith
      have := isUnit_one_sub_of_norm_lt_one h1
      rwa [sub_neg_eq_add] at this
    have hXA : X z = Ring.inverse (1 + A) * A := rfl
    have hXe : (1 + A) * X z = A := by
      rw [hXA]; exact Ring.mul_inverse_cancel_left _ _ hu
    have hXsym : ∀ a b, X z a b = X z b a := by
      have h1 : (X z)ᵀ * (1 + A) = A := by
        have h2 := congrArg Matrix.transpose hXe
        have At : Aᵀ = A := by ext a b; exact Asym b a
        rwa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, At] at h2
      have h3 : X z * (1 + A) = A := by
        apply hu.mul_left_cancel
        rw [← mul_assoc, hXe, add_mul, mul_add, one_mul, mul_one]
      have h4 : (X z)ᵀ = X z := hu.mul_right_cancel (h1.trans h3.symm)
      intro a b
      exact congrFun (congrFun h4 b) a
    have Γsym : ∀ a b, Γ z a b = Γ z b a := fun a b => by simp only [hΓ, hXsym a b]
    have nX : ‖X z‖ ≤ 16 * β := by
      have h1 : X z = A - A * X z := by
        have := hXe
        rw [add_mul, one_mul] at this
        exact eq_sub_of_add_eq this
      have h2 : ‖X z‖ ≤ 8 * β + 1 / 2 * ‖X z‖ := by
        conv_lhs => rw [h1]
        exact (norm_sub_le _ _).trans (add_le_add nA
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right nA2 (norm_nonneg _))))
      linarith
    have nΓ : ‖X z‖ / k ≤ 16 * β := (div_le_self (norm_nonneg _) k1).trans nX
    have ent : ∀ a b, ‖X z a b‖ ≤ 136 / (c₀ * N) := by
      intro a b
      have h1 : ∀ a b, ‖A a b‖ ≤ 8 / g := by
        intro a b
        rw [hA, Matrix.smul_apply, smul_eq_mul, norm_mul, hRc, Matrix.map_apply, Complex.norm_real,
          Real.norm_eq_abs, show (8 : ℝ) / g = 8 * (1 / g) by ring]
        exact mul_le_mul hz (Rabs a b) (abs_nonneg _) (by norm_num)
      have h2 : ∀ a, ∑ b, ‖A a b‖ ^ 2 ≤ 64 / g := by
        intro a
        have e : ∀ b, ‖A a b‖ ^ 2 = ‖z‖ ^ 2 * R a b ^ 2 := fun b => by
          rw [hA, Matrix.smul_apply, smul_eq_mul, norm_mul, hRc, Matrix.map_apply, Complex.norm_real,
            Real.norm_eq_abs, mul_pow, sq_abs]
        simp only [e]
        rw [← mul_sum, Rsq, show (64 : ℝ) / g = 64 * (1 / g) by ring]
        refine mul_le_mul ?_ (sub_le_self _ (by positivity)) ?_ (by norm_num)
        · exact (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by norm_num)
        · rw [← Rsq a]; exact sum_nonneg fun _ _ => sq_nonneg _
      have h3 := resolvent_entry A (X z) Asym hXe nA2 (s := 64 / g) (by positivity) h1 h2 a b
      refine h3.trans ?_
      rw [show (8 : ℝ) / g + 2 * (64 / g) = 136 * (1 / g) by ring,
        show (136 : ℝ) / (c₀ * N) = 136 * (1 / (c₀ * N)) by ring]
      exact mul_le_mul_of_nonneg_left gc (by norm_num)
    -- the norm of the restrictions
    set m : ℕ → ℝ := fun t => min (16 * β) (136 * t / (c₀ * N)) with hm
    set μ : ℕ → ℝ := fun t => m t / k with hμ
    have m0 : ∀ t : ℕ, 1 ≤ t → 0 < m t := fun t ht => by
      have : (0 : ℝ) < t := by exact_mod_cast ht
      exact lt_min (by positivity) (by positivity)
    have μpos : ∀ t, 1 ≤ t → t ≤ N → 0 < μ t := fun t ht _ => div_pos (m0 t ht) k0
    have m16 : ∀ t, m t ≤ 16 * β := fun t => min_le_left _ _
    have μ16 : ∀ t : ℕ, 1 ≤ t → μ t ≤ 16 * β := fun t ht =>
      (div_le_self (m0 t ht).le k1).trans (m16 t)
    have hbdX : Bd (fun a b => X z a b) (16 * β) := bd_of_norm _ nX
    have hbd : ∀ J : Finset (Fin N), J.Nonempty →
        Bd (fun a b => if a ∈ J ∧ b ∈ J then Γ z a b else 0) (μ J.card) := by
      intro J hJ t
      set t' : Fin N → ℂ := fun a => if a ∈ J then t a else 0 with ht'
      have e : ∑ a, ∑ b, (if a ∈ J ∧ b ∈ J then Γ z a b else 0) * (t a * t b) =
          (∑ a, ∑ b, X z a b * (t' a * t' b)) / k := by
        rw [sum_div]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_div]
        refine sum_congr rfl fun b _ => ?_
        simp only [ht', hΓ]
        by_cases ha : a ∈ J <;> by_cases hb : b ∈ J <;> simp [ha, hb]
        ring
      have n1 : ∑ a, ‖t' a‖ ^ 2 = ∑ a ∈ J, ‖t a‖ ^ 2 := by
        have : ∀ a, ‖t' a‖ ^ 2 = if a ∈ J then ‖t a‖ ^ 2 else 0 := fun a => by
          simp only [ht']; split_ifs <;> simp
        simp only [this, sum_ite_mem, univ_inter]
      have n2 : ∑ a ∈ J, ‖t a‖ ^ 2 ≤ ∑ a, ‖t a‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      have b1 : ‖∑ a, ∑ b, X z a b * (t' a * t' b)‖ ≤ 16 * β * ∑ a, ‖t a‖ ^ 2 := by
        refine (hbdX t').trans ?_
        rw [n1]; exact mul_le_mul_of_nonneg_left n2 (by positivity)
      have b2 : ‖∑ a, ∑ b, X z a b * (t' a * t' b)‖ ≤ 136 * J.card / (c₀ * N) * ∑ a, ‖t a‖ ^ 2 := by
        have h1 : ‖∑ a, ∑ b, X z a b * (t' a * t' b)‖ ≤ 136 / (c₀ * N) * (∑ a, ‖t' a‖) ^ 2 := by
          rw [sq, sum_mul_sum, mul_sum]
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
          rw [mul_sum]
          refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (ent a b) (by positivity)
        have h2 : ∑ a, ‖t' a‖ = ∑ a ∈ J, ‖t a‖ := by
          have : ∀ a, ‖t' a‖ = if a ∈ J then ‖t a‖ else 0 := fun a => by
            simp only [ht']; split_ifs <;> simp
          simp only [this, sum_ite_mem, univ_inter]
        have h3 : (∑ a ∈ J, ‖t a‖) ^ 2 ≤ J.card * ∑ a, ‖t a‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left n2 (Nat.cast_nonneg _))
        refine h1.trans ?_
        rw [h2]
        refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
        ring
      change ‖∑ a, ∑ b, (if a ∈ J ∧ b ∈ J then Γ z a b else 0) * (t a * t b)‖ ≤ μ J.card * ∑ a, ‖t a‖ ^ 2
      rw [e, norm_div, Complex.norm_natCast, hμ]
      simp only
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ k0.le
      rw [hm]
      simp only
      rw [min_mul_of_nonneg _ _ (sum_nonneg fun _ _ => sq_nonneg _)]
      exact le_min b1 b2
    -- the weights
    have hr : ∀ t : ℕ, 1 ≤ t → Real.sqrt (Real.exp 1 * μ t) * Real.sqrt k = Real.sqrt (Real.exp 1 * m t) := by
      intro t ht
      rw [← Real.sqrt_mul (mul_nonneg (Real.exp_nonneg _) (div_pos (m0 t ht) k0).le)]
      congr 1
      field_simp
    have hr8 : ∀ t : ℕ, 1 ≤ t → 8 * Real.sqrt (Real.exp 1 * m t) ≤ 56 * Real.sqrt β := by
      intro t ht
      have h1 : Real.sqrt (Real.exp 1 * m t) ≤ Real.sqrt (Real.exp 1 * (16 * β)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (m16 t) (Real.exp_nonneg _))
      linarith [es 16 (by norm_num) le_rfl]
    set b : ℕ → ℝ := fun t => 4 * k * (8 * Real.sqrt (Real.exp 1 * m t)) ^ 3 with hb
    have b0 : ∀ t, 0 ≤ b t := fun t => by rw [hb]; positivity
    have htail : ∀ t, 1 ≤ t → t ≤ N → ∀ M, ∑ j ∈ Ico 1 M, ‖uk k j‖ * beta (Real.sqrt (Real.exp 1 * μ t)) j ≤ b t := by
      intro t ht _ M
      have h8 := hr8 t ht
      have h9 := hr t ht
      have h10 : 8 * Real.sqrt (Real.exp 1 * m t) ≤ 1 / 2 := by linarith
      refine (uk_tail hk (Real.sqrt_nonneg _) (by rw [h9]; exact h10) ?_ M).trans_eq (by rw [h9])
      rw [h9]
      set y := 8 * Real.sqrt (Real.exp 1 * m t) with hy
      have y0 : 0 ≤ y := by positivity
      have y2 : y ^ 3 ≤ y := by
        have := pow_le_pow_of_le_one y0 (by linarith : y ≤ 1) (show 1 ≤ 3 by norm_num)
        rwa [pow_one] at this
      have h11 : 2 * (k : ℝ) * y ^ 3 ≤ 2 * k * (56 * Real.sqrt β) :=
        mul_le_mul_of_nonneg_left (y2.trans h8) (by positivity)
      nlinarith
    have hbq : ∀ t, 1 ≤ t → t ≤ N → Real.exp 1 * N * b t / t ≤ q := by
      intro t ht _
      have tR : (0 : ℝ) < t := by exact_mod_cast ht
      have mt := m0 t ht
      have h1 : m t ≤ 136 * t / (c₀ * N) := min_le_right _ _
      have h2 : N * m t / t ≤ 136 / c₀ := by
        rw [div_le_iff₀ tR]
        refine (mul_le_mul_of_nonneg_left h1 NR.le).trans_eq ?_
        field_simp
      have h3 : Real.sqrt (m t) ≤ Real.sqrt (16 * β) := Real.sqrt_le_sqrt (m16 t)
      have h4 : Real.sqrt (Real.exp 1 * m t) ^ 3 =
          Real.exp 1 * Real.sqrt (Real.exp 1) * (m t * Real.sqrt (m t)) := by
        rw [pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_mul (Real.exp_nonneg _)]
        ring
      have h5 : Real.sqrt (Real.exp 1) ≤ Real.exp 1 := by
        rw [Real.sqrt_le_left (Real.exp_nonneg _)]
        exact le_self_pow₀ (Real.one_le_exp zero_le_one) two_ne_zero
      have h6 : Real.sqrt (16 * β) ≤ 2 * Real.sqrt (10 * β) := by
        have e : (2 : ℝ) * Real.sqrt (10 * β) = Real.sqrt (40 * β) := by
          rw [show (40 : ℝ) * β = 2 ^ 2 * (10 * β) by ring, Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num), Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
        rw [e]; exact Real.sqrt_le_sqrt (by linarith)
      have e : Real.exp 1 * N * b t / t = 2048 * k * (Real.exp 1 * Real.exp 1 * Real.sqrt (Real.exp 1)) *
          (N * m t / t) * Real.sqrt (m t) := by
        rw [hb]
        simp only
        rw [mul_pow, h4]
        ring
      rw [e]
      refine le_trans ?_ hq
      have h7 : 2048 * (k : ℝ) * (Real.exp 1 * Real.exp 1 * Real.sqrt (Real.exp 1)) * (N * m t / t) *
          Real.sqrt (m t) ≤ 2048 * k * (Real.exp 1 * Real.exp 1 * Real.exp 1) * (136 / c₀) *
          (2 * Real.sqrt (10 * β)) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity)) h2 (by positivity) (by positivity))
          (h3.trans h6) (Real.sqrt_nonneg _) (by positivity)
      refine h7.trans ?_
      exact le_of_eq (by ring) |>.trans (le_refl _)
    have hsumm : Summable fun n' : Fin N → ℕ => (∏ a, uk k (n' a)) * haf (Γ z) n' := by
      set r := 7 * Real.sqrt β with hrd
      have r0 : 0 ≤ r := by positivity
      have hΓbd : Bd (Γ z) (16 * β) := by
        intro t
        have e : ∑ a, ∑ b, Γ z a b * (t a * t b) = (∑ a, ∑ b, X z a b * (t a * t b)) / k := by
          rw [sum_div]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_div]
          exact sum_congr rfl fun b _ => by simp only [hΓ]; ring
        rw [e, norm_div, Complex.norm_natCast]
        exact (div_le_self (norm_nonneg _) k1).trans (hbdX t)
      have guk : Good (k * 3) (uk k) := good_pow (by norm_num) good_us k
      have hadm : Adm r (uk k) := by
        have h2 : Adm2 r (uk k) := adm2_of_good (by positivity) r0 (by
          rw [hrd]
          have : (k : ℝ) * 3 * Real.sqrt β ≤ 3 / 100000 := by linarith
          nlinarith) guk
        exact Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (beta_nonneg r0 _))
          (fun j => le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (beta_nonneg r0 _))
            (one_le_pow₀ one_le_two)) h2
      exact E_summable (by positivity) hΓbd (es 16 (by norm_num) le_rfl) (fun _ => hadm)
    have hS := E_near_one (Γ z) Γsym (uk k) (by
        rw [uk, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, us, one_pow])
      μ μpos hbd b b0 htail q ((by positivity : (0 : ℝ) ≤
        2048 * Real.exp 1 * k * (272 / c₀) * Real.sqrt (10 * β) * Real.exp 1 ^ 2).trans hq) hq1 hbq hsumm
    refine ⟨?_, hS⟩
    -- the change of covariance
    have Wsym : ∀ a b, W z a b = W z b a := fun a b => by simp only [hW, Rcsym a b]
    have hrow : ∀ d, ∑ c, W z c d = 0 := by
      intro d
      have h1 : ∑ c, Rc c d = 0 := by
        have : ∑ c, R c d = 0 := by simp only [fun c => Rsym c d]; exact Rrow d
        simp only [hRc, Matrix.map_apply]
        exact_mod_cast this
      simp only [hW, ← mul_sum, h1, mul_zero]
    have eA : (fun a b => (k : ℂ) * W z a b) = fun a b => z * Rc a b := by
      funext a b; simp only [hW]; field_simp
    have nW : Bd (W z) (16 * β) := by
      have e : W z = fun a b => (((z / k) • Rc : Matrix (Fin N) (Fin N) ℂ)) a b := rfl
      rw [e]
      refine bd_of_norm _ ?_
      rw [norm_smul, norm_div, Complex.norm_natCast]
      refine mul_le_mul ((div_le_self (norm_nonneg _) k1).trans (hz.trans (by norm_num))) nRc
        (norm_nonneg _) (by norm_num)
    have nkW : Bd (fun a b => (k : ℂ) * W z a b) (16 * β) := by
      rw [eA]
      exact bd_of_norm A (nA.trans (by linarith))
    have hsolve : ∀ y v : Fin N → ℂ, (∀ c, y c = ∑ d, (k : ℂ) * W z c d * (v d - y d)) →
        ∀ c, y c = ∑ d, (k : ℂ) * Γ z c d * v d := by
      intro y v hyv c
      have h4 : (1 + A) *ᵥ y = A *ᵥ v := by
        funext a
        rw [add_mulVec, one_mulVec, Pi.add_apply]
        have h5 : (A *ᵥ v) a - (A *ᵥ y) a = y a := by
          conv_rhs => rw [hyv a]
          simp only [mulVec, dotProduct, ← sum_sub_distrib]
          refine sum_congr rfl fun d _ => ?_
          have := congrFun (congrFun eA a) d
          rw [this, hA, Matrix.smul_apply, smul_eq_mul]
          ring
        linear_combination -h5
      have h6 : y = X z *ᵥ v := by
        have h7 : (1 + A) *ᵥ y = (1 + A) *ᵥ (X z *ᵥ v) := by
          rw [h4, mulVec_mulVec, hXe]
        obtain ⟨u, hu'⟩ := hu
        have h8 := congrArg (fun t => (↑u⁻¹ : Matrix (Fin N) (Fin N) ℂ) *ᵥ t) h7
        simp only [mulVec_mulVec, ← mul_assoc] at h8 ⊢
        rw [← hu'] at h8
        simpa only [Units.inv_mul, one_mul, one_mulVec] using h8
      have e : ∀ d, (k : ℂ) * Γ z c d * v d = X z c d * v d := fun d => by
        simp only [hΓ]; rw [mul_div_cancel₀ _ kc]
      simp only [e]
      exact congrFun h6 c
    have hr1 : Real.sqrt (Real.exp 1 * (16 * β)) ≤ 7 * Real.sqrt β := es 16 (by norm_num) le_rfl
    have sβ0 : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
    have hw := E_weight (N := N) (k := k) (r := 7 * Real.sqrt β) (δ := 16 * β) (W := W z) (Γ := Γ z) hk Wsym Γsym
      hrow (by positivity) nW nkW hr1 (by positivity) (by nlinarith) hsolve
    rw [eA] at hw
    have h1 := E_ck_smul (k := k) Rc (z / k)
    exact h1.symm.trans hw
  -- the bound for the coefficients
  set C0 : ℝ := 2 * Real.exp (4 + 17 / c₀) with hC0
  have C00 : 0 ≤ C0 := by positivity
  have hDn : ∀ z : ℂ, ‖z‖ ≤ 8 → ‖D z‖ ≤ Real.exp (4 + 17 / c₀) := by
    intro z hz
    rw [hD z (by linarith), Complex.norm_exp]
    have h1 := hh z hz
    rw [tr1, tr2] at h1
    have h3 : ‖h z‖ ≤ ‖z‖ ^ 3 * β * (1 / p - 1) / 2 + ‖z‖ / 2 + ‖z‖ ^ 2 * (1 / p - 1) / 4 := by
      have e : h z = (h z + z * (-1) / 2 - z ^ 2 * ((1 / p - 1 : ℝ) : ℂ) / 4) + z / 2 +
          z ^ 2 * ((1 / p - 1 : ℝ) : ℂ) / 4 := by ring
      conv_lhs => rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 ?_)) (le_of_eq ?_))
      · rw [norm_div, Complex.norm_two]
      · rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg p10]
        norm_num
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (h3.trans ?_))
    have a1 : ‖z‖ ^ 3 * β * (1 / p - 1) ≤ 512 * (1 / 100000) * (1 / c₀) :=
      mul_le_mul (mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hz 3).trans (by norm_num)) hβ1 hβ.le
        (by norm_num)) p1c p10 (by norm_num)
    have a2 : ‖z‖ ^ 2 * (1 / p - 1) ≤ 64 * (1 / c₀) :=
      mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by norm_num)) p1c p10 (by norm_num)
    have ic : 0 ≤ 1 / c₀ := by positivity
    rw [show (17 : ℝ) / c₀ = 17 * (1 / c₀) by ring]
    linarith
  set m := n * k with hmd
  have hMm : N * k = 2 * m := by rw [hNdef, hmd]; ring
  have hm1 : 1 ≤ m := by rw [hmd]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hcoef : ∀ j ∈ range (m + 1), ‖F j / (k : ℂ) ^ j‖ ≤ C0 / 8 ^ j := by
    intro j hj
    set P : ℂ[X] := ∑ i ∈ range (m + 1), monomial i (F i / (k : ℂ) ^ i) with hP
    have hev : ∀ z : ℂ, P.eval z = ∑ i ∈ range (N * k / 2 + 1), F i * (z / k) ^ i := by
      intro z
      rw [hP, eval_finsetSum, hMm, Nat.mul_div_cancel_left _ two_pos]
      exact sum_congr rfl fun i _ => by rw [eval_monomial, div_pow]; ring
    have hco : P.coeff j = F j / (k : ℂ) ^ j := by
      rw [hP, finsetSum_coeff]
      simp only [coeff_monomial, Finsupp.single_apply]
      rw [sum_ite_eq' (range (m + 1)) j, if_pos hj]
    have h1 := OneFactorizations.norm_coeff_le P j 8 C0 (by norm_num) fun z hz => by
      have hz8 : ‖z‖ ≤ 8 := (mem_sphere_zero_iff_norm.1 hz).le
      obtain ⟨e1, e2⟩ := key z hz8
      rw [hev, e1, norm_mul, hC0, mul_comm 2]
      refine mul_le_mul (hDn z hz8) ?_ (norm_nonneg _) (Real.exp_nonneg _)
      have h3 := norm_le_norm_add_norm_sub' (E (Γ z) fun _ => uk k) 1
      rw [norm_one] at h3
      linarith
    rwa [hco] at h1
  -- the number of matchings
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
  have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast g0.ne'
  have hseries := card_pms_series (k := k) G N0.ne' Rc Rcsym (g : ℂ) (fun a b => by
    rw [hRc, Matrix.map_apply, Rv]
    push_cast [apply_ite Complex.ofReal]
    field_simp
    ring) (hMm ▸ even_two_mul m)
  rw [hMm, Nat.mul_div_cancel_left _ two_pos] at hseries
  set E0 : ℝ := 1 / 4 + 1 / (4 * p) with hE0
  set bj : ℕ → ℝ := fun j => ((2 * m : ℕ) : ℝ) ^ j * (2 * m - 2 * j - 1).doubleFactorial /
    (2 * m - 1).doubleFactorial with hbj
  have df0 : ((2 * m - 1).doubleFactorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have ratio : ((((pms (k := k) G fun _ => ()).card : ℝ) /
      (((2 * n * k - 1).doubleFactorial : ℝ) * p ^ (n * k) * Real.exp E0) : ℝ) : ℂ) =
      (∑ j ∈ range (m + 1), F j / (k : ℂ) ^ j * (bj j : ℂ)) * Complex.exp (-(E0 : ℂ)) := by
    have e2 : 2 * n * k = 2 * m := by rw [hmd]; ring
    rw [e2, ← hmd]
    push_cast
    rw [hseries, Complex.exp_neg]
    have epC : (p : ℂ) = (g : ℂ) / N := by rw [hp]; push_cast; rfl
    have gp : (g : ℂ) / N ≠ 0 := div_ne_zero hgC hNC
    rw [epC]
    have hs : ∑ j ∈ range (m + 1), (N : ℂ) ^ j * ((2 * m - 2 * j - 1).doubleFactorial : ℂ) * cj Rc k j =
        (∑ j ∈ range (m + 1), F j / (k : ℂ) ^ j * (bj j : ℂ)) * ((2 * m - 1).doubleFactorial : ℂ) := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      have dfC : ((2 * m - 1).doubleFactorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
      have e3 : ((2 * m : ℕ) : ℂ) = (N : ℂ) * k := by
        rw [← hMm]; push_cast; ring
      have e4 : (bj j : ℂ) = ((N : ℂ) * k) ^ j * (2 * m - 2 * j - 1).doubleFactorial /
          (2 * m - 1).doubleFactorial := by
        rw [hbj, ← e3]; push_cast; rfl
      rw [e4, mul_pow, hF]
      field_simp
    rw [hs]
    have dfC : ((2 * m - 1).doubleFactorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    field_simp
  obtain ⟨e1, e2⟩ := key 1 (by norm_num)
  have hP1 : ∑ j ∈ range (m + 1), F j / (k : ℂ) ^ j = D 1 * E (Γ 1) (fun _ => uk k) := by
    rw [← e1, hMm, Nat.mul_div_cancel_left _ two_pos]
    exact sum_congr rfl fun j _ => by rw [div_pow, one_pow]; ring
  set S := E (Γ 1) (fun _ => uk k) with hS
  have hmain : ‖D 1 * Complex.exp (-(E0 : ℂ)) * S - 1‖ ≤ 2 * β / c₀ + 2 * q := by
    have h1 := hh 1 (by norm_num)
    rw [tr1, tr2, norm_one, one_pow, one_mul, one_mul, one_pow, one_mul] at h1
    have e3 : h 1 + -1 / 2 - ((1 / p - 1 : ℝ) : ℂ) / 4 = h 1 - (E0 : ℂ) := by
      rw [hE0]
      have pc : (p : ℂ) ≠ 0 := by exact_mod_cast p0.ne'
      push_cast
      field_simp
      ring
    rw [e3] at h1
    have h2 : ‖h 1 - (E0 : ℂ)‖ ≤ β / (2 * c₀) := by
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left p1c hβ.le
      rw [show β / (2 * c₀) = β * (1 / c₀) / 2 by ring]
      linarith
    have h3 : β / (2 * c₀) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h4 := Complex.norm_exp_sub_one_le (x := h 1 - (E0 : ℂ)) (h2.trans (h3.trans (by norm_num)))
    have h5 : D 1 * Complex.exp (-(E0 : ℂ)) = Complex.exp (h 1 - E0) := by
      rw [hD 1 (by norm_num), ← Complex.exp_add, sub_eq_add_neg]
    have h6 : ‖S‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' S 1
      rw [norm_one] at this
      linarith
    rw [h5]
    have e4 : Complex.exp (h 1 - E0) * S - 1 = (Complex.exp (h 1 - E0) - 1) * S + (S - 1) := by ring
    rw [e4, show 2 * β / c₀ = 2 * (β / (2 * c₀)) * 2 by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ e2)
    rw [norm_mul]
    exact mul_le_mul (h4.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)) h6 (norm_nonneg _)
      (by positivity)
  have herr : ‖∑ j ∈ range (m + 1), F j / (k : ℂ) ^ j * ((bj j : ℂ) - 1)‖ ≤ C0 * S2 / N := by
    have h1 : ∀ j ∈ range (m + 1), ‖F j / (k : ℂ) ^ j * ((bj j : ℂ) - 1)‖ ≤
        C0 / (2 * m : ℕ) * ((j : ℝ) ^ 2 * (3 / 4) ^ j) := by
      intro j hj
      have h2 := bj_bound m j hm1 (Nat.lt_succ_iff.1 (mem_range.1 hj))
      rw [norm_mul, show ((bj j : ℂ) - 1) = ((bj j - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs]
      refine (mul_le_mul (hcoef j hj) h2 (abs_nonneg _) (div_nonneg C00 (by positivity))).trans_eq ?_
      rw [show (3 / 4 : ℝ) = 6 / 8 by norm_num, div_pow]
      ring
    refine (norm_sum_le _ _).trans ((sum_le_sum h1).trans ?_)
    rw [← mul_sum]
    have h3 : ∑ j ∈ range (m + 1), (j : ℝ) ^ 2 * (3 / 4) ^ j ≤ S2 :=
      S2_summable.sum_le_tsum _ fun _ _ => by positivity
    have h4 : C0 / (2 * m : ℕ) ≤ C0 / N := by
      refine div_le_div_of_nonneg_left C00 NR ?_
      rw [← hMm]
      exact_mod_cast Nat.le_mul_of_pos_right N hk
    rw [show C0 * S2 / (N : ℝ) = C0 / N * S2 by ring]
    exact mul_le_mul h4 h3 (sum_nonneg fun _ _ => by positivity) (div_nonneg C00 NR.le)
  have eabs : ∀ x : ℝ, |x - 1| = ‖(x : ℂ) - 1‖ := fun x => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [eabs, ratio]
  have esplit : (∑ j ∈ range (m + 1), F j / (k : ℂ) ^ j * (bj j : ℂ)) * Complex.exp (-(E0 : ℂ)) - 1 =
      (D 1 * Complex.exp (-(E0 : ℂ)) * S - 1) +
      (∑ j ∈ range (m + 1), F j / (k : ℂ) ^ j * ((bj j : ℂ) - 1)) * Complex.exp (-(E0 : ℂ)) := by
    have : ∑ j ∈ range (m + 1), F j / (k : ℂ) ^ j * (bj j : ℂ) =
        D 1 * S + ∑ j ∈ range (m + 1), F j / (k : ℂ) ^ j * ((bj j : ℂ) - 1) := by
      rw [← hP1, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [this]; ring
  rw [esplit]
  refine (norm_add_le _ _).trans (add_le_add hmain ?_)
  have h1 : ‖Complex.exp (-(E0 : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_le_one_iff, neg_nonpos, hE0]
    positivity
  rw [norm_mul]
  refine (mul_le_mul herr h1 (norm_nonneg _) (div_nonneg (mul_nonneg C00 S2_nonneg) NR.le)).trans_eq ?_
  rw [mul_one, hC0]

set_option maxHeartbeats 2000000 in
/-- **`StepOne`.** -/
theorem stepOne : StepOne := by
  intro c₀ hc δ hδ hδ1 ε hε
  set e : ℝ := δ / 2 - 2 * (δ / 10 ^ 6) with he
  have he0 : 0 < e := by rw [he]; linarith
  set K : ℝ := 2048 * Real.exp 1 * 2 * (272 / c₀) * 4 * Real.exp 1 ^ 2 with hK
  set C : ℝ := 2 / c₀ + 2 * K + 2 * Real.exp (4 + 17 / c₀) * S2 with hC
  have K0 : 0 < K := by positivity
  have C0' : 0 < C := by
    have := S2_nonneg
    positivity
  set τ : ℝ := min (min (1 / 1000000) c₀) (min (ε / C) (1 / (2 * K))) with hτ
  have τ0 : 0 < τ := lt_min (lt_min (by norm_num) hc) (lt_min (div_pos hε C0') (by positivity))
  have hτ1 : τ ≤ 1 / 1000000 := (min_le_left _ _).trans (min_le_left _ _)
  have hτc : τ ≤ c₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hτε : τ ≤ ε / C := (min_le_right _ _).trans (min_le_left _ _)
  have hτK : τ ≤ 1 / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  have ht : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) ^ (-e)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop he0).comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((ht.eventually_le_const τ0).and (eventually_ge_atTop 1))
  refine ⟨n₀, fun n hn g G hG k hk hkT => ?_⟩
  obtain ⟨hy, hn1⟩ := hn₀ n hn
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have N1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * n)
  have N0 : 0 < N := by linarith
  set T : ℝ := Tn δ n with hT
  have eT : T = N ^ (δ / 10 ^ 6) := rfl
  have T1 : 1 ≤ T := by rw [eT]; exact Real.one_le_rpow N1 (by positivity)
  set β : ℝ := N ^ (-δ) with hβd
  have β0 : 0 < β := Real.rpow_pos_of_pos N0 _
  set y : ℝ := N ^ (-e) with hyd
  have y0 : 0 < y := Real.rpow_pos_of_pos N0 _
  have sβ : Real.sqrt β = N ^ (-(δ / 2)) := by
    rw [hβd, Real.sqrt_eq_rpow, ← Real.rpow_mul N0.le]; ring_nf
  have ey : T ^ 2 * Real.sqrt β = y := by
    rw [sβ, eT, hyd, sq, ← Real.rpow_add N0, ← Real.rpow_add N0, he]; ring_nf
  have sβ0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg _
  have TsT : T * Real.sqrt β ≤ y := by
    rw [← ey]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ T1 two_ne_zero) sβ0
  have sy : Real.sqrt β ≤ y := (le_mul_of_one_le_left sβ0 T1).trans TsT
  have y1 : y ≤ 1 := hy.trans (hτ1.trans (by norm_num))
  have βy : β ≤ y := by
    have h1 : β = Real.sqrt β * Real.sqrt β := (Real.mul_self_sqrt β0.le).symm
    rw [h1]
    exact (mul_le_mul_of_nonneg_left (sy.trans y1) sβ0).trans (by rw [mul_one]; exact sy)
  have hNβ : 1 / N ≤ β := by
    rw [one_div, ← Real.rpow_neg_one, hβd]
    exact Real.rpow_le_rpow_of_exponent_le N1 (by linarith)
  have hkβ : (k : ℝ) * Real.sqrt β ≤ 2 * y := by
    refine (mul_le_mul_of_nonneg_right hkT sβ0).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left TsT zero_le_two
  set q : ℝ := K * ((k : ℝ) * Real.sqrt β) / 2 with hq
  have hqle : 2048 * Real.exp 1 * k * (272 / c₀) * Real.sqrt (10 * β) * Real.exp 1 ^ 2 ≤ q := by
    have h1 : Real.sqrt (10 * β) ≤ 4 * Real.sqrt β := by
      have e4 : (4 : ℝ) * Real.sqrt β = Real.sqrt (16 * β) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (show (0 : ℝ) ≤ 4 ^ 2 by norm_num), Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num)]
      rw [e4]; exact Real.sqrt_le_sqrt (by linarith)
    have e5 : q = 2048 * Real.exp 1 * k * (272 / c₀) * (4 * Real.sqrt β) * Real.exp 1 ^ 2 := by
      rw [hq, hK]; ring
    rw [e5]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (sq_nonneg _)
  have hqy : q ≤ K * y := by
    rw [hq, div_le_iff₀ two_pos]
    have := mul_le_mul_of_nonneg_left hkβ K0.le
    linarith
  have hq1 : q ≤ 1 / 2 := by
    refine hqy.trans ((mul_le_mul_of_nonneg_left (hy.trans hτK) K0.le).trans_eq ?_)
    field_simp
  have h := one_bound (N := 2 * n) (n := n) (g := g) (k := k) (c₀ := c₀) (β := β) hc G rfl hn1 hG.regular hG.dense
    hG.norm_le hk β0 hNβ (βy.trans (hy.trans (hτ1.trans (by norm_num)))) (βy.trans (hy.trans hτc))
    (hkβ.trans (by linarith)) hqle hq1
  refine h.trans ?_
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < T), ← hN]
  have h1 : 2 * β / c₀ + 2 * q + 2 * Real.exp (4 + 17 / c₀) * S2 / N ≤
      2 / c₀ * β + 2 * q + 2 * Real.exp (4 + 17 / c₀) * S2 * β := by
    refine add_le_add (le_of_eq (by ring)) ?_
    rw [div_eq_mul_one_div]
    have := S2_nonneg
    exact mul_le_mul_of_nonneg_left hNβ (by positivity)
  -- every term times `T` is at most a constant times `y`
  have βT : β * T ≤ y := by
    have h2 : β ≤ Real.sqrt β := by
      have h3 : Real.sqrt β ≤ 1 := sy.trans y1
      nlinarith [Real.mul_self_sqrt β0.le]
    refine (mul_le_mul_of_nonneg_right h2 (by linarith)).trans ?_
    rw [mul_comm]; exact TsT
  have qT : q * T ≤ K * y := by
    have h2 : (k : ℝ) * Real.sqrt β * T ≤ 2 * y := by
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkT sβ0) (show 0 ≤ T by linarith)
      refine h3.trans (le_of_eq ?_)
      rw [← ey]; ring
    have h4 := mul_le_mul_of_nonneg_left h2 K0.le
    rw [hq]
    nlinarith
  refine (mul_le_mul_of_nonneg_right h1 (by linarith)).trans ?_
  have e6 : (2 / c₀ * β + 2 * q + 2 * Real.exp (4 + 17 / c₀) * S2 * β) * T =
      2 / c₀ * (β * T) + 2 * (q * T) + 2 * Real.exp (4 + 17 / c₀) * S2 * (β * T) := by ring
  rw [e6]
  have h5 : 2 / c₀ * (β * T) + 2 * (q * T) + 2 * Real.exp (4 + 17 / c₀) * S2 * (β * T) ≤ C * y := by
    have := S2_nonneg
    have a := mul_le_mul_of_nonneg_left βT (show 0 ≤ 2 / c₀ by positivity)
    have b := mul_le_mul_of_nonneg_left βT (show 0 ≤ 2 * Real.exp (4 + 17 / c₀) * S2 by positivity)
    rw [hC]
    linarith
  refine h5.trans ((mul_le_mul_of_nonneg_left (hy.trans hτε) C0'.le).trans_eq ?_)
  field_simp

end

end DenseHost.Blocks
