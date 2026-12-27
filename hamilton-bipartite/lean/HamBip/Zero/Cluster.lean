module

public import HamBip.Zero.Rep
public import HamBip.Steps
public import LatinSeq.ZeroFree.Main

/-!
# The two-coloured polynomial has no zero

* `Lac_ne_zero`: `Lac Ω ≠ 0` for a matrix with zero row and column sums, small norm and moderate row and column sums of the absolute
  values. The cluster estimate is `HSetup.X_ne_zero` of `HamiltonDecompositions`; `K` needs not be symmetric.
* `twoColour`: for a `j`-regular graph with the norm bound, `Lac (Om B t₁ t₂) ≠ 0` if `|t₁|, |t₂| ≤ 2 j^(2 η)`. Here the arcs from the
  columns to the symbols have the weight `t₁ B`, the arcs from the symbols to the columns the weight `t₂ B`, `B = Y / n`.

Only the absence of zeros is needed for the sequel: the logarithms of polynomials without zeros are bounded by their degrees.
-/

@[expose] public section

namespace HamBip.Zero

open Finset Matrix Filter
open OneFactorizations.ClusterExpansion (mom gs hs us beta beta_nonneg Bd bd_of_norm mkSetup)
open HamiltonDecompositions HamiltonDecompositions.HamZero
open LatinSeq (Bip regs bsize NormBound)
open LatinSeq.ZeroFree (lft rgt Ad Bm Bmat norm_Bmat Ad_rows side_cases)
open scoped Classical Topology Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

/-- **No zero**, abstract form. -/
theorem Lac_ne_zero (Ω : Matrix (Fin N) (Fin N) ℂ) (hd : ∀ v, Ω v v = 0) (hr : ∀ a, ∑ b, Ω a b = 0) (hc : ∀ b, ∑ a, Ω a b = 0)
    {w T : ℝ} (hw0 : 0 < w) (hw12 : w ≤ 1 / 12) (hΩn : ‖Ω‖ ≤ w) (hT1 : 1 ≤ T) (hrow : ∀ a, ∑ b, ‖Ω a b‖ ≤ T)
    (hcol : ∀ b, ∑ a, ‖Ω a b‖ ≤ T) (hρ64 : Real.sqrt (6 * w) ≤ 1 / 64)
    (htail : ∀ d : ℕ, d ≤ N + N → Real.sqrt d * (2 * w ^ (1000 + 1)) ≤ 1)
    (hLρ : 540 * (1000 * T ^ 1000 + 1) * Real.sqrt (6 * w) ≤ 1) : Lac Ω ≠ 0 := by
  set ρ : ℝ := Real.sqrt (6 * w) with hρ
  set Lb : ℝ := 1000 * T ^ 1000 + 1 with hLb
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hρsq : ρ ^ 2 = 6 * w := Real.sq_sqrt (by linarith)
  have hLb0 : 0 ≤ Lb := by positivity
  have hw2 : w ≤ 1 / 2 := by linarith
  set A : Matrix (Fin (N + N)) (Fin (N + N)) ℂ := Wn Ω with hA
  have hAt : Aᵀ = A := by ext a b; exact Wn_symm Ω b a
  have hAn : ‖(1 : ℂ) • A‖ ≤ w := by rw [one_smul]; exact (norm_Wn Ω).trans hΩn
  have hΩn' : ‖(1 : ℂ) • (-Ω)‖ ≤ w := by rw [one_smul, norm_neg]; exact hΩn
  have hrowA : ∀ a, ∑ b, ‖gz A 1 a b‖ ≤ Lb := by
    intro a
    refine (row_gz A hAn hw2 hT1 (fun a => by rw [one_smul]; exact Wn_row hrow hcol a) 1000 a).trans ?_
    rw [hLb]
    exact add_le_add (by push_cast; exact le_rfl) (htail _ le_rfl)
  have hrowK : ∀ a, ∑ b, ‖gz (-Ω) 1 a b‖ ≤ Lb := by
    intro a
    refine (row_gz (-Ω) hΩn' hw2 hT1 (fun a => by rw [one_smul]; simpa using hrow a) 1000 a).trans ?_
    rw [hLb]
    exact add_le_add (by push_cast; exact le_rfl) (htail _ (Nat.le_add_right _ _))
  set Γ : Fin (N + N) → Fin (N + N) → ℂ := fun a b => gz A 1 a b with hΓ
  set K : Matrix (Fin N) (Fin N) ℂ := -gz (-Ω) 1 with hK
  have hΓs : ∀ a b, Γ a b = Γ b a := fun a b => congrFun (congrFun (gz_symm A hAt hAn hw2) b) a
  set δ2 : ℝ := 2 * w with hδ2
  have hδ20 : 0 < δ2 := by positivity
  have hρδ : Real.sqrt (Real.exp 1 * δ2) ≤ ρ := by
    rw [hρ]
    refine Real.sqrt_le_sqrt ?_
    have h := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hδ20.le
    rw [hδ2] at h ⊢
    linarith
  have hΓbd : Bd Γ δ2 := bd_of_norm _ (norm_gz A hAn hw2)
  have hLρ0 : 0 ≤ Lb * ρ := mul_nonneg hLb0 hρ0.le
  have hLρ' : 540 * (Lb * ρ) ≤ 1 := by rw [← mul_assoc]; exact hLρ
  have hρsmall : 256 * ρ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hρ0.le hρ64 2
    norm_num at this
    linarith
  have hρ3 : ρ ^ 3 ≤ (1 / 64) ^ 3 := pow_le_pow_left₀ hρ0.le hρ64 3
  have hwρ : δ2 = ρ ^ 2 / 3 := by rw [hδ2, hρsq]; ring
  -- the data of the cluster estimate
  have hS : ∃ S : HSetup N, S.Γ = Γ ∧ S.K = (fun a b => K a b) ∧ S.u = us ∧ S.h = hs := by
    set S0 := mkSetup Γ hΓs δ2 ρ Lb hΓbd hδ20 hρδ hρ0 (by linarith) hrowA (by linarith) with hS0
    have hKle : ∀ a b, ‖K a b‖ ≤ δ2 := fun a b => by
      refine (entry_le_norm _ a b).trans ?_
      rw [hK, norm_neg]
      exact norm_gz (-Ω) hΩn' hw2
    have hKrow : ∀ a, ∑ b, ‖K a b‖ ≤ Lb := fun a => by
      refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (hrowK a)
      rw [hK, Matrix.neg_apply, norm_neg]
    have hdl : Summable fun m => ‖us m - (Pi.single 0 1 : ℕ → ℂ) m‖ * beta ρ m * 2 ^ m := by
      have h0 : Summable fun m => ‖(Pi.single 0 1 : ℕ → ℂ) m‖ * beta ρ m * 2 ^ m :=
        summable_of_ne_finset_zero (s := {0}) fun m hm => by
          rw [Pi.single_eq_of_ne (by simpa using hm), norm_zero, zero_mul, zero_mul]
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (mul_nonneg (norm_nonneg _)
        (beta_nonneg hρ0.le _)) (by positivity)) (fun m => ?_) (S0.u_sum.add h0)
      change _ ≤ ‖us m‖ * beta ρ m * 2 ^ m + ‖(Pi.single 0 1 : ℕ → ℂ) m‖ * beta ρ m * 2 ^ m
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
        (beta_nonneg hρ0.le _)) (by positivity)
    have hone : Nb ρ (fun m => us m - (Pi.single 0 1 : ℕ → ℂ) m) (256 * ρ ^ 3) := ⟨hdl, S0.u_small⟩
    have hu2 : Nb ρ us 2 := by
      refine ⟨S0.u_sum, ?_⟩
      set d : ℕ → ℂ := Pi.single 0 1 with hd'
      have hd0 : ∀ m ∉ ({0} : Finset ℕ), tm ρ d m = 0 := fun m hm => by
        unfold tm
        rw [hd', Pi.single_eq_of_ne (by simpa using hm), norm_zero, zero_mul, zero_mul]
      have hds : Summable (tm ρ d) := summable_of_ne_finset_zero hd0
      have hdt : ∑' m, tm ρ d m = 1 := by
        rw [tsum_eq_sum hd0, sum_singleton]
        simp [tm, hd', OneFactorizations.ClusterExpansion.beta_zero]
      have hle : ∀ m, tm ρ us m ≤ tm ρ (fun m => us m - d m) m + tm ρ d m := fun m => by
        unfold tm
        rw [← add_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (beta_nonneg hρ0.le _)) (by positivity)
        have := norm_add_le (us m - d m) (d m)
        rwa [sub_add_cancel] at this
      have h1 : ∑' m, tm ρ us m ≤ ∑' m, tm ρ (fun m => us m - d m) m + ∑' m, tm ρ d m := by
        rw [← hone.1.tsum_add hds]
        exact Summable.tsum_le_tsum hle S0.u_sum (hone.1.add hds)
      have h2 := hone.2
      rw [hdt] at h1
      change ∑' m, tm ρ us m ≤ 2
      linarith [show 256 * ρ ^ 3 ≤ 1 by linarith [hρ3]]
    exact ⟨{ S0 with
      h := hs
      K := fun a b => K a b
      κ := δ2
      LK := Lb
      U := 2
      Hh := 2
      Dh := 4
      V := 4 * ρ
      H := 16 * ρ
      u_nb := hu2
      h_nb := nb_hs hρ0.le hρ64
      du_nb := ⟨S0.b_sum, S0.b_small⟩
      dh_nb := nb_dhs hρ0.le hρ64
      dh_adm := adm_ddhs hρ0.le hρ64
      v_nb := nb_v hρ0.le hρ64
      one_nb := hone
      K_sup := hKle
      K_row := hKrow
      κ_nonneg := hδ20.le
      LK_nonneg := hLb0
      H_eq := by ring
      small_H := by linarith
      small := by
        change 256 * ρ ^ 3 * 2 + 256 * ρ ^ 3 + 2 * (16 * ρ) * δ2 ≤ 1 / 2
        rw [hwρ]
        linarith [hρ3]
      small' := by
        change 2 * Lb * (128 * ρ ^ 2 * 2 + 2 * (128 * ρ ^ 2 * 2 + 4 * 2) * δ2) ≤ ρ
        rw [hwρ]
        have h1 : 128 * ρ ^ 2 * 2 + 2 * (128 * ρ ^ 2 * 2 + 4 * 2) * (ρ ^ 2 / 3) ≤ 262 * ρ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hρsmall (sq_nonneg ρ)
          linear_combination (2 / 3 : ℝ) * this
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
        have h2 := mul_le_mul_of_nonneg_right hLρ' hρ0.le
        have h3 : 0 ≤ Lb * ρ ^ 2 := mul_nonneg hLb0 (sq_nonneg _)
        linear_combination h2 + 16 * h3 }, rfl, rfl, rfl, rfl⟩
  have hX : Xf Γ (fun a b => K a b) univ ≠ 0 := by
    obtain ⟨S, h1, h2, h3, h4⟩ := hS
    have e : S.X univ = Xf Γ (fun a b => K a b) univ := by
      simp only [HSetup.X, HSetup.F, HSetup.G, h1, h2, h3, h4, Xf]
    rw [← e]; exact S.X_ne_zero univ
  have hKeq : (1 - Ω) * (1 + K) = 1 := by
    have h := gz_eq (-Ω) hΩn' hw2
    rw [one_smul, ← sub_eq_add_neg] at h
    rw [hK, ← sub_eq_add_neg, mul_sub, mul_one, h]
    abel
  have hsolve : ∀ y v : Fin (N + N) → ℂ, (∀ c, y c = ∑ d, Wn Ω c d * (v d - y d)) → ∀ c, y c = ∑ d, Γ c d * v d := by
    intro y v h c
    change y c = (gz A 1 *ᵥ v) c
    refine congrFun ?_ c
    have h1 : (1 + (1 : ℂ) • A) *ᵥ y = ((1 : ℂ) • A) *ᵥ v := by
      funext a
      rw [add_mulVec, one_mulVec, Pi.add_apply, one_smul]
      have h2 : (A *ᵥ v) a - (A *ᵥ y) a = y a := by
        conv_rhs => rw [h a]
        simp only [hA, mulVec, dotProduct, mul_sub, sum_sub_distrib]
      linear_combination -h2
    have h3 : (1 + (1 : ℂ) • A) *ᵥ y = (1 + (1 : ℂ) • A) *ᵥ (gz A 1 *ᵥ v) := by
      rw [h1, mulVec_mulVec, gz_eq A hAn hw2]
    obtain ⟨q, hq⟩ := unit_one_add A hAn hw2
    have h4 := congrArg (fun t => (↑q⁻¹ : Matrix (Fin (N + N)) (Fin (N + N)) ℂ) *ᵥ t) h3
    simp only [mulVec_mulVec, ← mul_assoc] at h4 ⊢
    rw [← hq] at h4
    simpa only [Units.inv_mul, one_mul, one_mulVec] using h4
  have hWbd : Bd (Wn Ω) δ2 := bd_of_norm _ ((norm_Wn Ω).trans (hΩn.trans (by linarith)))
  have hρ16 : ρ ≤ 1 / 16 := by linarith
  rw [repn Ω K Γ hd hr hc hΓs hδ20 hWbd hρδ hρ0 hρ16 hsolve hKeq]
  have hdet : (1 - Ω).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hKeq
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  exact mul_ne_zero (mul_ne_zero hdet (mom_ne_zero Ω Γ hd hr hc hΓs hδ20 hWbd hρδ hρ0 hρ16 hsolve)) hX

/-! ## Two colours -/

variable {n j : ℕ}

/-- The colour of the arcs which leave a site: `t₁` for a column, `t₂` for a symbol. -/
def col (t₁ t₂ : ℂ) (u : Fin (n + n)) : ℂ := Fin.addCases (fun _ => t₁) (fun _ => t₂) u

@[simp] lemma col_l (t₁ t₂ : ℂ) (c : Fin n) : col t₁ t₂ (lft c) = t₁ := by simp [col, lft]
@[simp] lemma col_r (t₁ t₂ : ℂ) (s : Fin n) : col t₁ t₂ (rgt s) = t₂ := by
  unfold col rgt; exact Fin.addCases_right _

/-- `t₁ B` from the columns to the symbols, `t₂ B` from the symbols to the columns. -/
def Om (B : Fin n → Fin n → ℝ) (t₁ t₂ : ℂ) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  Matrix.of fun u v => col t₁ t₂ u * ((Ad B u v : ℝ) : ℂ)

lemma norm_col_le {t₁ t₂ : ℂ} {r : ℝ} (h1 : ‖t₁‖ ≤ r) (h2 : ‖t₂‖ ≤ r) (u : Fin (n + n)) : ‖col t₁ t₂ u‖ ≤ r := by
  induction u using side_cases <;> simpa

/-- the two-coloured polynomial does not vanish for `|t₁|, |t₂| ≤ 2 j^(2 η)`. -/
theorem twoColour : ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs n j, NormBound 2 n j G →
    ∀ t₁ t₂ : ℂ, ‖t₁‖ ≤ 2 * (j : ℝ) ^ (2 * etaZ) → ‖t₂‖ ≤ 2 * (j : ℝ) ^ (2 * etaZ) → Lac (Om (Bm n j G) t₁ t₂) ≠ 0 := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (smallness 1 one_pos)
  filter_upwards [LatinSeq.tendsto_bsize.eventually_ge_atTop (max J 1), eventually_ge_atTop 1] with n hbn hn1 j hj hjn G hG hNB t₁ t₂ h1 h2
  obtain ⟨hj1, hw12, hρ64, htl, hLρ, -⟩ := hJ j ((le_max_left _ _).trans (hbn.trans hj))
  have hj0 : (0 : ℝ) < j := by linarith
  have hjpos : 0 < j := by exact_mod_cast hj0
  set R : ℝ := 2 * (j : ℝ) ^ (2 * etaZ) with hR
  have hR0 : 0 < R := by positivity
  set w : ℝ := 4 * (j : ℝ) ^ (2 * etaZ - 1 / 3) with hw
  have hRβ : R * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ))) = w := by
    rw [hR, hw, sub_eq_add_neg, Real.rpow_add hj0]; ring
  have ent : ∀ u v, Om (Bm n j G) t₁ t₂ u v = col t₁ t₂ u * Bmat n j G u v := fun u v => rfl
  have rows := Ad_rows hjpos hjn hG
  have symm : ∀ u v, Ad (Bm n j G) u v = Ad (Bm n j G) v u := LatinSeq.ZeroFree.Ad_symm _
  -- in a column of the matrix only one colour occurs
  have one : ∀ v : Fin (n + n), ∃ t : ℂ, ∀ u, Om (Bm n j G) t₁ t₂ u v = t * ((Ad (Bm n j G) v u : ℝ) : ℂ) ∧
      ‖Om (Bm n j G) t₁ t₂ u v‖ ≤ R * |Ad (Bm n j G) v u| := by
    intro v
    have bound : ∀ u, ‖Om (Bm n j G) t₁ t₂ u v‖ ≤ R * |Ad (Bm n j G) v u| := by
      intro u
      rw [ent, norm_mul, symm v u]
      refine mul_le_mul (norm_col_le h1 h2 u) (le_of_eq ?_) (norm_nonneg _) hR0.le
      exact (Complex.norm_real _).trans (Real.norm_eq_abs _)
    induction v using side_cases with
    | hl c =>
      refine ⟨t₂, fun u => ⟨?_, bound u⟩⟩
      rw [ent, symm (lft c) u]
      induction u using side_cases with
      | hl d => simp [Bmat, LatinSeq.ZeroFree.Ad_ll]
      | hr s => rw [col_r]; rfl
    | hr s =>
      refine ⟨t₁, fun u => ⟨?_, bound u⟩⟩
      rw [ent, symm (rgt s) u]
      induction u using side_cases with
      | hl d => rw [col_l]; rfl
      | hr s' => simp [Bmat, LatinSeq.ZeroFree.Ad_rr]
  refine Lac_ne_zero _ (fun v => ?_) (fun a => ?_) (fun b => ?_) (w := w) (T := 4 * (j : ℝ) ^ (2 * etaZ)) (by positivity) hw12 ?_ ?_
    (fun a => ?_) (fun b => ?_) hρ64 (fun d hd => ?_) hLρ
  · rw [ent]
    induction v using side_cases <;> simp [Bmat, LatinSeq.ZeroFree.Ad_ll, LatinSeq.ZeroFree.Ad_rr]
  · simp only [ent, ← mul_sum]
    have : ∑ v, Bmat n j G a v = ((∑ v, Ad (Bm n j G) a v : ℝ) : ℂ) := by rw [Complex.ofReal_sum]; rfl
    rw [this, (rows a).1, Complex.ofReal_zero, mul_zero]
  · obtain ⟨t, ht⟩ := one b
    rw [sum_congr rfl fun u _ => (ht u).1, ← mul_sum, ← Complex.ofReal_sum, (rows b).1, Complex.ofReal_zero, mul_zero]
  · -- the norm
    have e : Om (Bm n j G) t₁ t₂ = Matrix.diagonal (col t₁ t₂) * Bmat n j G := by
      ext u v; rw [Matrix.diagonal_mul]; rfl
    rw [e, ← hRβ]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_Bmat hNB) (norm_nonneg _) hR0.le)
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hR0.le).2 (norm_col_le h1 h2)
  · have : (1 : ℝ) ≤ (j : ℝ) ^ (2 * etaZ) := Real.one_le_rpow hj1 (by norm_num [etaZ])
    linarith
  · have : ∀ b, ‖Om (Bm n j G) t₁ t₂ a b‖ ≤ R * |Ad (Bm n j G) a b| := fun b => by
      rw [ent, norm_mul]
      refine mul_le_mul (norm_col_le h1 h2 a) (le_of_eq ?_) (norm_nonneg _) hR0.le
      exact (Complex.norm_real _).trans (Real.norm_eq_abs _)
    refine (sum_le_sum fun b _ => this b).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (rows a).2 hR0.le).trans (le_of_eq ?_)
    rw [hR]; ring
  · obtain ⟨t, ht⟩ := one b
    refine (sum_le_sum fun u _ => (ht u).2).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (rows b).2 hR0.le).trans (le_of_eq ?_)
    rw [hR]; ring
  · -- `√d ≤ 2^201 j^200`
    have hn : (n : ℝ) ≤ 2 ^ 200 * (j : ℝ) ^ 200 := by
      have h8 : (n : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * j := by
        have h9 : (n : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := Nat.lt_floor_add_one _
        have h10 : (bsize n : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      have h12 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) h8 200
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)] at h12
      norm_num only at h12
      rw [Real.rpow_one] at h12
      have e : (2 * (j : ℝ)) ^ 200 = 2 ^ 200 * (j : ℝ) ^ 200 := mul_pow _ _ _
      exact h12.trans_eq e
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hd' : (d : ℝ) ≤ 4 * n := by
      have : (d : ℝ) ≤ ((n + n + (n + n) : ℕ) : ℝ) := by exact_mod_cast hd
      push_cast at this; linarith
    have hs : Real.sqrt d ≤ 2 ^ 201 * (j : ℝ) ^ 200 := by
      have a1 : Real.sqrt d ≤ 2 * n := by
        rw [Real.sqrt_le_left (by positivity)]
        have sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1' two_ne_zero
        calc (d : ℝ) ≤ 4 * n := hd'
          _ ≤ 4 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left sq (by norm_num)
          _ = (2 * (n : ℝ)) ^ 2 := by ring
      have e : (2 : ℝ) ^ 201 = 2 * 2 ^ 200 := by rw [pow_succ']
      rw [e, mul_assoc]
      exact a1.trans (mul_le_mul_of_nonneg_left hn zero_le_two)
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans htl

end

end HamBip.Zero
