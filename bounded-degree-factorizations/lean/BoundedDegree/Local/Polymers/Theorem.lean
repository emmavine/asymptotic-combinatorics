module

public import BoundedDegree.Local.Polymers.Identity

@[expose] public section

/-!
# `polymerStep : PolymerStep Δ` and `zStep : ZStep Δ`
-/

namespace BoundedDegree.Local.Polymers

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree.Local Filter Matrix
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ} {G : SimpleGraph (Fin N)} {j a Δ : ℕ} {x : ℝ}

/-! ## The values `Z ∅` and `Z` at `t = 0` -/

lemma int_prod_rho (h : Loc0 Δ j a x) :
    ∫ y : Fin N → ℝ × ℝ, ∏ v, rho j a x (y v).1 ∂(Measure.pi fun _ => arc.prod γ) = 1 := by
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin N) (s : ℝ × ℝ) => rho j a x s.1)
    (μ := fun _ => arc.prod γ)]
  refine prod_eq_one fun _ _ => ?_
  rw [integral_fun_fst (μ := arc) (ν := γ) (rho j a x), int_rho h]
  simp

lemma Zf_empty (h : Loc0 Δ j a x) (t : ℂ) : Zf G j a x t ∅ = 1 := by
  unfold Zf
  have e : G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ (∅ : Finset (Fin N))) = ∅ := by
    refine filter_eq_empty_iff.2 fun e _ c => ?_
    induction e using Sym2.ind with
    | _ p q => exact Finset.notMem_empty p (c p (Sym2.mem_mk_left _ _))
  simp only [e, sum_empty, mul_zero, Complex.exp_zero, mul_one, prod_empty]
  exact int_prod_rho h

lemma Zf_zero (h : Loc0 Δ j a x) (A : Finset (Fin N)) : Zf G j a x 0 A = 1 := by
  unfold Zf
  have s0 : ∀ u v, Sm G j a x 0 u v = 0 := fun u v => by
    unfold Sm specMat lamt
    exact sum_eq_zero fun k _ => by simp
  have r0 : ∀ e φ, Rf G j a 0 e φ = 0 := fun e φ => by
    unfold Rf yy
    split_ifs <;> simp
  simp only [s0, r0, zero_mul, sum_const_zero, mul_zero, Complex.exp_zero, mul_one, add_zero, prod_const_one]
  exact int_prod_rho h

/-! ## Spectral bounds -/

lemma specMat_symm (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (l : Fin N → ℂ) (u v : Fin N) :
    specMat b l u v = specMat b l v u := by
  unfold specMat
  exact sum_congr rfl fun k _ => by ring

lemma theta_le (h : Loc0 Δ j a x) (hn : SmallNorm j rho0 G univ) {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T) (k : Fin N) :
    ‖t * VV j a x * muu G j k‖ ≤ T * K0 Δ * (j:ℝ) ^ (-rho0) := by
  have T0 : 0 ≤ T := le_trans (norm_nonneg _) ht
  have K00 : 0 ≤ K0 Δ := le_trans zero_le_one (K0_ge Δ)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul ht (VV_le h) (norm_nonneg _) T0) (muu_le hn k) (abs_nonneg _)
    (mul_nonneg T0 K00)

lemma one_sub_ne {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 - z ≠ 0 := by
  intro c
  have : z = 1 := by linear_combination -c
  rw [this, norm_one] at hz
  norm_num at hz

lemma lamt_le (hn : SmallNorm j rho0 G univ) {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T) (k : Fin N)
    (hz : ‖t * VV j a x * muu G j k‖ ≤ 1 / 2) : ‖lamt G j a x t k‖ ≤ 2 * T * (j:ℝ) ^ (-rho0) := by
  have T0 : 0 ≤ T := le_trans (norm_nonneg _) ht
  have d : 1 / 2 ≤ ‖1 - t * VV j a x * muu G j k‖ := by
    have := norm_sub_norm_le (1:ℂ) (t * VV j a x * muu G j k)
    rw [norm_one] at this
    linarith
  have nu : ‖t * muu G j k‖ ≤ T * (j:ℝ) ^ (-rho0) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ht (muu_le hn k) (abs_nonneg _) T0
  unfold lamt
  rw [norm_div, div_le_iff₀ (by linarith)]
  have p : 0 ≤ T * (j:ℝ) ^ (-rho0) := mul_nonneg T0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have := mul_le_mul_of_nonneg_left d (show 0 ≤ 2 * T * (j:ℝ) ^ (-rho0) by linarith)
  linarith

lemma bb_abs_le (u v : Fin N) : ∑ k, |bb G j k u * bb G j k v| ≤ 1 := by
  have s : ∀ u : Fin N, ∑ k, bb G j k u ^ 2 = 1 := fun u => by
    have := completeness (bb G j) u u
    simpa only [sq, if_true] using this
  have : ∀ k, |bb G j k u * bb G j k v| ≤ (bb G j k u ^ 2 + bb G j k v ^ 2) / 2 := fun k => by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (bb G j k u - bb G j k v), sq_nonneg (bb G j k u + bb G j k v)]
  refine (sum_le_sum fun k _ => this k).trans (le_of_eq ?_)
  rw [← sum_div, sum_add_distrib, s, s]
  norm_num

/-- The rows of the covariance. -/
lemma Sm_row (h : Loc0 Δ j a x) (hG : IsRegular G j) (hN : 0 < N) (hn : SmallNorm j rho0 G univ)
    {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T) (T1 : 1 ≤ T) (K : ℕ) {θ : ℝ} (θ0 : 0 ≤ θ)
    (hθ : ∀ k, ‖t * VV j a x * muu G j k‖ ≤ θ) (hθ2 : θ ≤ 1 / 2) (u : Fin N) :
    ∑ v, ‖Sm G j a x t u v‖ ≤ K * (2 * T * K0 Δ) ^ K + N * (θ ^ K * (2 * T * (j:ℝ) ^ (-rho0))) := by
  have T0 : 0 ≤ T := by linarith
  have hj := j_pos h
  have K01 := K0_ge Δ
  have K00 : 0 ≤ K0 Δ := by linarith
  set z : Fin N → ℂ := fun k => t * VV j a x * muu G j k with hz
  have dec : ∀ k, lamt G j a x t k
      = (∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (muu G j k : ℂ) ^ (i + 1)) + z k ^ K * lamt G j a x t k := by
    intro k
    have ne := one_sub_ne ((hθ k).trans hθ2)
    have e : ∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (muu G j k : ℂ) ^ (i + 1)
        = t * muu G j k * ∑ i ∈ range K, z k ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [hz]; ring
    have gs : (∑ i ∈ range K, z k ^ i) * (1 - z k) = 1 - z k ^ K := geom_sum_mul_neg (z k) K
    have l : lamt G j a x t k * (1 - z k) = t * muu G j k := by
      unfold lamt
      exact div_mul_cancel₀ _ ne
    rw [e]
    refine mul_right_cancel₀ (show 1 - z k ≠ 0 from ne) ?_
    rw [add_mul, mul_assoc (t * muu G j k), gs, mul_assoc (z k ^ K), l]
    ring
  have sm : ∀ v, Sm G j a x t u v
      = (∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (Pw G j (i + 1) u v : ℂ))
        + ∑ k, z k ^ K * lamt G j a x t k * ((bb G j k u * bb G j k v : ℝ) : ℂ) := by
    intro v
    have s1 : Sm G j a x t u v = ∑ k, lamt G j a x t k * ((bb G j k u * bb G j k v : ℝ) : ℂ) := by
      unfold Sm specMat
      exact sum_congr rfl fun k _ => by push_cast; ring
    have s2 : ∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (Pw G j (i + 1) u v : ℂ)
        = ∑ k, (∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (muu G j k : ℂ) ^ (i + 1))
            * ((bb G j k u * bb G j k v : ℝ) : ℂ) := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      unfold Pw
      push_cast
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [s1, s2, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← add_mul, ← dec k]
  set δ := 2 * T * (j:ℝ) ^ (-rho0) with hδ
  have δ0 : 0 ≤ δ := by
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) (-rho0)
    positivity
  have b1 : ∀ v, ‖Sm G j a x t u v‖
      ≤ (∑ i ∈ range K, T ^ (i + 1) * K0 Δ ^ i * |Pw G j (i + 1) u v|) + θ ^ K * δ := by
    intro v
    rw [sm v]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht _)
        (pow_le_pow_left₀ (norm_nonneg _) (VV_le h) _) (by positivity) (by positivity)) (abs_nonneg _)
    · refine (norm_sum_le _ _).trans ?_
      have e : ∀ k, ‖z k ^ K * lamt G j a x t k * ((bb G j k u * bb G j k v : ℝ) : ℂ)‖
          ≤ θ ^ K * δ * |bb G j k u * bb G j k v| := by
        intro k
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hθ k) _)
          (lamt_le hn ht k ((hθ k).trans hθ2)) (norm_nonneg _) (pow_nonneg θ0 _)) (abs_nonneg _)
      refine (sum_le_sum fun k _ => e k).trans ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg θ0 _) δ0) (bb_abs_le u v)
  refine (sum_le_sum fun v _ => b1 v).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  rw [sum_comm]
  have one : (1:ℝ) ≤ 2 * T * K0 Δ := by
    have := mul_le_mul T1 K01 zero_le_one T0
    linarith
  have each : ∀ i ∈ range K, ∑ v, T ^ (i + 1) * K0 Δ ^ i * |Pw G j (i + 1) u v| ≤ (2 * T * K0 Δ) ^ K := by
    intro i hi
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Pw_row hG hj hN i u) (by positivity)).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ one (mem_range.1 hi))
    rw [mul_pow, mul_pow, Nat.succ_eq_add_one, pow_succ (K0 Δ)]
    have : T ^ (i + 1) * K0 Δ ^ i * 2 ^ (i + 1) * 1 ≤ T ^ (i + 1) * K0 Δ ^ i * 2 ^ (i + 1) * K0 Δ :=
      mul_le_mul_of_nonneg_left K01 (by positivity)
    nlinarith
  refine (sum_le_sum each).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

/-! ## Smallness of the weights -/

section
variable {S : Type*} [MeasurableSpace S] (D : Sys (Fin N) S)

lemma small_wz (hloc : Loc D) {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) {Sm : Fin N → Fin N → ℂ}
    (sym : ∀ u v, Sm u v = Sm v u) (op : Op δ Sm) (Z : Finset (Fin N) → ℂ) (hZ : ∀ A, D.Z Sm A = Z A)
    (Z0 : Z ∅ = 1) {Φ : ℕ → ℝ} {av q β : ℝ} {jj : ℕ} (hb : Bounds D Sm δ Φ av q β jj)
    (h1 : ∀ y : Fin N, ‖D.T {y} 0 Sm 1 ∅ - 1‖ ≤ Φ 0)
    (hs : 2 * Φ 0 + 4 * (q * av * Φ 1 * Φ 0 * Real.exp 4 + jj * β * Φ 0 ^ 2 * Real.exp 2) ≤ 1 / 10) :
    Small (wz Z) univ := by
  intro y _
  set KK : Finset (Fin N) → Fin N → ℂ := fun B y => D.K B {y} 0 Sm 1 ∅ with hKK
  have valid : ∀ y : Fin N, Valid Sm δ {y} 0 Sm 1 ∅ 1 := fun y =>
    { sym := sym, op := op, out := fun _ _ _ _ => rfl
      cross := fun _ _ _ _ => by simp
      lam01 := fun _ _ => by simp
      n0 := fun _ _ => rfl
      th := fun _ => by simp
      thout := fun _ _ _ _ => rfl
      thcross := fun _ _ _ _ => rfl
      hH := fun _ h => by simp at h }
  have wze : ∀ A, y ∈ A → wz Z A = KK A y - if A = {y} then 1 else 0 := by
    refine fun A => wz_unique Z Z0 KK (fun A z hz => ?_) A y
    have d := D.decomposition hloc hδ hδκ Sm A {z} (singleton_subset_iff.2 hz) 0 Sm 1 ∅ 1 (valid z)
    rw [← hZ A]
    refine (show D.Z Sm A = D.T A 0 Sm 1 ∅ from rfl).trans (d.trans (sum_congr rfl fun B _ => ?_))
    rw [hZ]
  set F := univ.powerset.filter (fun B : Finset (Fin N) => y ∈ B) with hF
  have yF : ({y} : Finset (Fin N)) ∈ F :=
    mem_filter.2 ⟨mem_powerset.2 (subset_univ _), mem_singleton_self _⟩
  have FF' : F = univ.powerset.filter (fun B : Finset (Fin N) => {y} ⊆ B) := by
    rw [hF]; exact filter_congr fun B _ => singleton_subset_iff.symm
  have Φ00 := hb.Φ0 0
  have Φ10 := hb.Φ0 1
  have a0 := hb.a0
  have β0 := hb.β0
  -- clusters with at least two points
  set c1 : ℝ := av * Φ 1 * Real.exp 3 * Φ 0 with hc1
  set c2 : ℝ := β * Φ 0 ^ 2 * Real.exp 1 with hc2
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  have ie : ∫ s in (0:ℝ)..1, Real.exp s ≤ Real.exp 1 := by
    rw [integral_exp, Real.exp_zero]; linarith
  have grow : ∀ v, v ≠ y → ∑ B ∈ univ.powerset.filter (fun B => insert v {y} ⊆ B),
        (2:ℝ) ^ (B \ insert v {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖
      ≤ Real.exp 1 * (‖Sm y v‖ * c1 + if D.G.Adj y v then c2 else 0) := by
    intro v hv
    have vy : v ∉ ({y} : Finset (Fin N)) := by simpa using hv
    have yy' : y ∈ ({y} : Finset (Fin N)) := mem_singleton_self _
    have inv0 : ∀ w ∈ ({y} : Finset (Fin N)), w ≠ y → 1 ≤ (0 : Fin N → ℕ) w ∨ ∃ e ∈ (∅ : Finset (Sym2 (Fin N))), w ∈ e :=
      fun w hw c => absurd (mem_singleton.1 hw) c
    have g := D.grow_le hδ hδκ (valid y) (u := y) (v := v) yy' vy (fun s => c1 * Real.exp s)
      (fun s => c2 * Real.exp s) (by fun_prop) (by fun_prop) (fun s hs => by
        have o := (valid y).cov yy' vy hs.1 hs.2
        refine (D.majorant hδ hδκ hb _ _ _ _ _ _ o (inv_cov inv0)).trans ?_
        rw [card_empty, pow_zero, one_mul]
        refine (weight_cov hb yy' vy (lam := 1) rfl ⟨zero_le_one, le_rfl⟩ hs).trans (le_of_eq ?_)
        simp [hc1]) (fun _ s hs => by
        have o := (valid y).edge yy' vy hs.1 hs.2
        refine (D.majorant hδ hδκ hb _ _ _ _ _ _ o (inv_edge inv0)).trans ?_
        rw [insert_empty, card_singleton, pow_one]
        refine le_of_eq ?_
        rw [weight_edge hb (lam := 1) vy rfl]
        simp [hc2]
        ring)
    refine g.trans ?_
    rw [Pi.one_apply, one_mul]
    have e : ∀ s : ℝ, (‖Sm y v‖ * (c1 * Real.exp s) + if D.G.Adj y v then c2 * Real.exp s else 0)
        = (‖Sm y v‖ * c1 + if D.G.Adj y v then c2 else 0) * Real.exp s := by
      intro s; split_ifs <;> ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, mul_comm (Real.exp 1)]
    refine mul_le_mul_of_nonneg_left ie (add_nonneg (mul_nonneg (norm_nonneg _) c10) ?_)
    split_ifs
    · exact c20
    · exact le_rfl
  have big : ∑ B ∈ F.erase {y}, (2:ℝ) ^ (B \ {y}).card * ‖KK B y‖
      ≤ 2 * Real.exp 1 * (q * c1 + jj * c2) := by
    have s1 : ∑ B ∈ F.erase {y}, (2:ℝ) ^ (B \ {y}).card * ‖KK B y‖
        ≤ ∑ B ∈ F, ∑ v ∈ B \ {y},
            (2:ℝ) ^ (B \ {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖ := by
      refine le_trans (sum_le_sum fun B hB => ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        fun _ _ _ => sum_nonneg fun _ _ => by positivity)
      have h' := mem_erase.1 hB
      have yB := (mem_filter.1 h'.2).2
      have nb : ¬B ⊆ {y} := fun c => h'.1 (Subset.antisymm c (singleton_subset_iff.2 yB))
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((norm_K_le nb _ _ _ _).trans (le_of_eq ?_)) (by positivity)
      rw [sum_singleton]
    refine s1.trans ?_
    rw [FF', sum_growth' {y} univ fun B v =>
      (2:ℝ) ^ (B \ {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖]
    have s2 : ∀ v ∈ univ \ ({y} : Finset (Fin N)),
        ∑ B ∈ univ.powerset.filter (fun B => insert v {y} ⊆ B),
          (2:ℝ) ^ (B \ {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖
        ≤ 2 * Real.exp 1 * (‖Sm y v‖ * c1 + if D.G.Adj y v then c2 else 0) := by
      intro v hv
      have vy := (mem_sdiff.1 hv).2
      have e : ∑ B ∈ univ.powerset.filter (fun B => insert v {y} ⊆ B),
            (2:ℝ) ^ (B \ {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖
          = 2 * ∑ B ∈ univ.powerset.filter (fun B => insert v {y} ⊆ B),
            (2:ℝ) ^ (B \ insert v {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖ := by
        rw [mul_sum]
        refine sum_congr rfl fun B hB => ?_
        rw [two_pow_sdiff vy (mem_filter.1 hB).2, mul_assoc]
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left (grow v (by simpa using vy)) zero_le_two
    refine (sum_le_sum s2).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => ?_).trans ?_
    · refine add_nonneg (mul_nonneg (norm_nonneg _) c10) ?_
      split_ifs
      · exact c20
      · exact le_rfl
    rw [sum_add_distrib, ← sum_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (hb.row y) c10) ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb.deg y) c20
  -- assembling
  rw [← add_sum_erase F _ yF]
  have one : ‖wz Z {y}‖ * 2 ^ ({y} : Finset (Fin N)).card ≤ 2 * Φ 0 := by
    rw [wze {y} (mem_singleton_self _), if_pos rfl, card_singleton, pow_one, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have : KK {y} y = D.T {y} 0 Sm 1 ∅ := D.K_base Subset.rfl _ _ _ _
    rw [this]
    exact h1 y
  have rest : ∑ B ∈ F.erase {y}, ‖wz Z B‖ * 2 ^ B.card
      = 2 * ∑ B ∈ F.erase {y}, (2:ℝ) ^ (B \ {y}).card * ‖KK B y‖ := by
    rw [mul_sum]
    refine sum_congr rfl fun B hB => ?_
    have h' := mem_erase.1 hB
    have yB := (mem_filter.1 h'.2).2
    have c : B.card = (B \ {y}).card + 1 := by
      rw [sdiff_singleton_eq_erase, card_erase_add_one yB]
    rw [wze B yB, if_neg h'.1, sub_zero, c, pow_succ]
    ring
  rw [rest]
  refine (add_le_add one (mul_le_mul_of_nonneg_left big zero_le_two)).trans (le_trans (le_of_eq ?_) hs)
  have e4 : Real.exp 4 = Real.exp 1 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [hc1, hc2, e4, e2]
  ring

end

/-! ## Large `j` -/

lemma ev_le (C : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, C * (j:ℝ) ^ (-c) ≤ ε := by
  have h : Tendsto (fun j : ℕ => C * (j:ℝ) ^ (-c)) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  exact h.eventually_le_const hε

/-- The numerical conditions on `j`. -/
structure Large (Δ K : ℕ) (ε : ℝ) (j : ℕ) : Prop where
  big : (2:ℝ) ^ 200 ≤ j
  four : 4 * Δ + 1 ≤ j
  kap : 4 * (j:ℝ) ^ (-(rho0 - tau0)) ≤ Polymers.kap Δ / 8
  du : 18 * (j:ℝ) ^ (-(rho0 - tau0 - 1 / 2000)) ≤ 1
  c2 : 4 * C2 Δ * (j:ℝ) ^ (-(1 / 2000 : ℝ)) ≤ 1
  TR : 2 * R0 Δ ^ 2 * (j:ℝ) ^ (-(1 - tau0)) ≤ 1
  jβ : 12 * R0 Δ ^ 4 * (j:ℝ) ^ (-(1 - 2 * tau0 - 3 / 2000)) ≤ 1
  th : 2 * K0 Δ * (j:ℝ) ^ (-(rho0 / 2 - tau0)) ≤ 1
  th2 : (j:ℝ) ^ (-(rho0 / 2)) ≤ 1 / 2
  qu : (K:ℝ) * (4 * K0 Δ) ^ K * (j:ℝ) ^ (-(1 / 4000 - tau0 * K)) ≤ ε / 2
  u : (j:ℝ) ^ (-(1 / 4000 : ℝ)) ≤ ε / 2

lemma large (Δ K : ℕ) (hK : tau0 * K < 1 / 4000) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ j : ℕ in atTop, Large Δ K ε j := by
  have k0 := kap_pos Δ
  have e1 : ∀ᶠ j : ℕ in atTop, (2:ℝ) ^ 200 ≤ j := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e2 : ∀ᶠ j : ℕ in atTop, 4 * Δ + 1 ≤ j := eventually_ge_atTop _
  have e3 := ev_le 4 (c := rho0 - tau0) (ε := Polymers.kap Δ / 8) (by norm_num [rho0, tau0]) (by positivity)
  have e4 := ev_le 18 (c := rho0 - tau0 - 1 / 2000) (ε := 1) (by norm_num [rho0, tau0]) one_pos
  have e5 := ev_le (4 * C2 Δ) (c := 1 / 2000) (ε := 1) (by norm_num) one_pos
  have e6 := ev_le (2 * R0 Δ ^ 2) (c := 1 - tau0) (ε := 1) (by norm_num [tau0]) one_pos
  have e7 := ev_le (12 * R0 Δ ^ 4) (c := 1 - 2 * tau0 - 3 / 2000) (ε := 1) (by norm_num [tau0]) one_pos
  have e8 := ev_le (2 * K0 Δ) (c := rho0 / 2 - tau0) (ε := 1) (by norm_num [rho0, tau0]) one_pos
  have e9 := ev_le 1 (c := rho0 / 2) (ε := 1 / 2) (by norm_num [rho0]) (by norm_num)
  have e10 := ev_le ((K:ℝ) * (4 * K0 Δ) ^ K) (c := 1 / 4000 - tau0 * K) (ε := ε / 2) (by linarith) (by positivity)
  have e11 := ev_le 1 (c := 1 / 4000) (ε := ε / 2) (by norm_num) (by positivity)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] with j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rw [one_mul] at h9 h11
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

lemma N_le {j : ℕ} (hj : (2:ℝ) ^ 200 ≤ j) (h : bN N ≤ j) : (N:ℝ) ≤ (j:ℝ) ^ 201 := by
  have h1 : (N:ℝ) ^ ((1:ℝ) / 200) < bN N + 1 := Nat.lt_floor_add_one _
  have h2 : ((bN N : ℕ) : ℝ) ≤ j := by exact_mod_cast h
  have j1 : (1:ℝ) ≤ j := (one_le_pow₀ one_le_two).trans hj
  have h3 : (N:ℝ) ^ ((1:ℝ) / 200) ≤ 2 * j := by linarith
  have h4 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h3 200
  have e : ((N:ℝ) ^ ((1:ℝ) / 200)) ^ 200 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [e, mul_pow] at h4
  refine h4.trans ?_
  rw [pow_succ' (j:ℝ) 200]
  exact mul_le_mul_of_nonneg_right hj (by positivity)

lemma tail_le {J θ δ c : ℝ} (J1 : 1 ≤ J) {N K m n : ℕ} (hN : (N:ℝ) ≤ J ^ n) (nm : n ≤ m)
    (e : c * (K:ℝ) = (m:ℝ)) (θ0 : 0 ≤ θ) (hθ : θ ≤ J ^ (-c)) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) :
    (N:ℝ) * (θ ^ K * δ) ≤ 1 := by
  have J0 : 0 < J := by linarith
  have P0 : 0 < J ^ m := pow_pos J0 _
  have θK : θ ^ K ≤ (J ^ m)⁻¹ := by
    refine (pow_le_pow_left₀ θ0 hθ K).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast (J ^ (-c)), ← Real.rpow_mul J0.le, neg_mul, e, Real.rpow_neg J0.le,
      Real.rpow_natCast]
  have NJ : (N:ℝ) ≤ J ^ m := hN.trans (pow_le_pow_right₀ J1 nm)
  refine (mul_le_mul NJ (mul_le_mul θK δ1 δ0 (inv_nonneg.2 P0.le)) (mul_nonneg (pow_nonneg θ0 _) δ0)
    P0.le).trans (le_of_eq ?_)
  rw [mul_one, mul_inv_cancel₀ P0.ne']

/-! ## Holomorphy of the partition functions -/

lemma Dt_bound (h : Loc0 Δ j a x) {T : ℝ} (hTR : T * R0 Δ ^ 2 ≤ j) {t s : ℂ} (ht : ‖t‖ ≤ T) (hs : ‖s‖ ≤ T)
    (A : Finset (Fin N)) (y : Fin N → ℝ × ℝ) :
    (Dt G j a h t T ht hTR).Cst A 0 ∅ * (Dt G j a h t T ht hTR).dom y
      = (Dt G j a h s T hs hTR).Cst A 0 ∅ * (Dt G j a h s T hs hTR).dom y := by
  unfold Sys.Cst Sys.dom Sys.E Dt
  rfl

lemma Zf_diff (h : Loc0 Δ j a x) {T : ℝ} (T0 : 0 ≤ T) (hTR : T * R0 Δ ^ 2 ≤ j) {δ : ℝ} (hδ : 0 ≤ δ)
    (δk : δ ≤ kap Δ) (small_t : ∀ t ∈ Metric.ball (0:ℂ) T, ∀ k, ‖t * VV j a x * muu G j k‖ ≤ 1 / 2)
    (opS : ∀ t ∈ Metric.ball (0:ℂ) T, Op δ (Sm G j a x t)) (A : Finset (Fin N)) :
    DifferentiableOn ℂ (fun t => Zf G j a x t A) (Metric.ball 0 T) := by
  have nb : ∀ t ∈ Metric.ball (0:ℂ) T, ‖t‖ ≤ T := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right] at ht; exact ht.le
  have dlin : ∀ k : Fin N, Differentiable ℂ fun t : ℂ => 1 - t * VV j a x * muu G j k := fun k =>
    ((differentiable_id.mul_const _).mul_const _).const_sub _
  have n0T : ‖(0:ℂ)‖ ≤ T := by rw [norm_zero]; exact T0
  set D0 := Dt G j a h 0 T n0T hTR with hD0
  set F : ℂ → (Fin N → ℝ × ℝ) → ℂ := fun t y =>
    (∏ v, rho j a x (y v).1)
      * cexp ((1 / 2) * ∑ u ∈ A, ∑ v ∈ A, Sm G j a x t u v * zet j a x (y u).1 (y u).2 * zet j a x (y v).1 (y v).2)
      * ∏ e ∈ G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ A), (1 + Rf G j a t e fun v => (y v).1) with hF
  have Ff : ∀ t (ht : ‖t‖ ≤ T), F t = (Dt G j a h t T ht hTR).f A 0 (Sm G j a x t) 1 ∅ := by
    intro t ht
    funext y
    simp only [hF, Sys.f, Dt, Sys.E, Pi.zero_apply, pow_zero, prod_const_one, mul_one, prod_empty,
      Pi.one_apply, Complex.ofReal_one, one_mul]
    congr!
  change DifferentiableOn ℂ (fun t => ∫ y, F t y ∂(Measure.pi fun _ => arc.prod γ)) (Metric.ball 0 T)
  refine differentiableOn_integral _ (fun y => D0.Cst A 0 ∅ * D0.dom y) (D0.dom_int.const_mul _)
    (fun t ht => ?_) (fun y => ?_) (fun t ht y => ?_)
  · rw [Ff t (nb t ht)]
    exact ((Dt G j a h t T (nb t ht) hTR).meas_f ..).aestronglyMeasurable
  · have dS : ∀ u v, DifferentiableOn ℂ (fun t => Sm G j a x t u v) (Metric.ball 0 T) := by
      intro u v
      unfold Sm specMat
      refine DifferentiableOn.fun_sum fun k _ => (DifferentiableOn.mul_const ?_ _).mul_const _
      unfold lamt
      exact (differentiable_id.mul_const _).differentiableOn.fun_div (dlin k).differentiableOn
        fun t ht => one_sub_ne (small_t t ht k)
    have dR : ∀ e, Differentiable ℂ fun t => Rf G j a t e fun v => (y v).1 := by
      intro e
      unfold Rf yy
      split_ifs
      · fun_prop
      · exact differentiable_const _
    simp only [hF]
    refine (DifferentiableOn.mul (differentiableOn_const _) (DifferentiableOn.cexp
      (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun u _ => DifferentiableOn.fun_sum
        fun v _ => ((dS u v).mul_const _).mul_const _) _))).mul ?_
    exact DifferentiableOn.fun_finsetProd fun e _ => ((dR e).const_add _).differentiableOn
  · rw [Ff t (nb t ht)]
    refine ((Dt G j a h t T (nb t ht) hTR).norm_f_le' hδ δk A 0 ∅ _ _ (opS t ht)
      (fun _ => ⟨zero_le_one, le_rfl⟩) y).trans (le_of_eq ?_)
    exact Dt_bound h hTR (nb t ht) n0T A y

/-! ## The theorem -/

set_option maxHeartbeats 1600000 in
theorem polymerStep (Δ : ℕ) : PolymerStep Δ := by
  obtain ⟨cψ, cψ0, hψ⟩ := norm_psi_sub_one_le Δ
  refine ⟨min cψ 1, lt_min cψ0 one_pos, fun c0 hc0 hc => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 500000 := ⟨_, rfl⟩
  have hτK : tau0 * K < 1 / 4000 := by rw [hK]; norm_num [tau0]
  set C4 : ℝ := 4 * Real.exp 1 * C3 Δ with hC4
  have C30 := C3_pos Δ
  have C40 : 0 ≤ C4 := by positivity
  set M : ℝ := 10 * (4 * C4 * Real.exp 3 + 2 * C4 + 4 * C4 ^ 2 * (Real.exp 4 + Real.exp 2) + 1) with hM
  have M0 : 0 < M := by positivity
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 (large Δ K hτK (ε := 1 / M) (by positivity))
  obtain ⟨N0, hN0⟩ := bN_large J0
  refine ⟨1, N0, fun N hN j a hR G hG hnorm x hx => ?_⟩
  obtain ⟨hbj, hjN, ha1, haΔ, -, -⟩ := hR
  have L : Large Δ K (1 / M) j := hJ0 j (by exact_mod_cast hN0 N hN j hbj)
  have hreg : IsRegular G j := (mem_filter.1 hG).2
  have x1 : |x| ≤ 1 := hx.trans (hc.trans (min_le_right _ _))
  have h : Loc0 Δ j a x :=
    { a1 := ha1
      aΔ := haΔ
      aj := by have := L.four; omega
      x1 := x1
      ψ := hψ j a ha1 haΔ (by have := L.four; omega) x (by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans (hc.trans (min_le_left _ _))) }
  have hj := j_pos h
  have hN1 : 0 < N := by omega
  set J : ℝ := (j:ℝ) with hJ
  have J0' : 0 < J := by rw [hJ]; exact_mod_cast hj
  have J1 : 1 ≤ J := by rw [hJ]; exact_mod_cast hj
  have K01 := K0_ge Δ
  have K00 : 0 ≤ K0 Δ := by linarith
  have tp : 0 ≤ tau0 := by norm_num [tau0]
  set r : ℝ := J ^ tau0 with hr
  have r1 : 1 ≤ r := Real.one_le_rpow J1 tp
  set T : ℝ := 2 * r with hT
  have T1 : 1 ≤ T := by linarith
  set δ : ℝ := 4 * J ^ (-(rho0 - tau0)) with hδ
  have δ0 : 0 < δ := by have := Real.rpow_pos_of_pos J0' (-(rho0 - tau0)); positivity
  have δk : δ ≤ kap Δ / 8 := L.kap
  have δk' : δ ≤ kap Δ := by have := kap_pos Δ; linarith
  have δT : 2 * T * J ^ (-rho0) = δ := by
    have e : J ^ (-(rho0 - tau0)) = r * J ^ (-rho0) := by
      rw [hr, ← Real.rpow_add J0']; congr 1; ring
    rw [hδ, hT, e]; ring
  set u : ℝ := J ^ (-(1 / 4000 : ℝ)) with hu
  have u0 : 0 < u := Real.rpow_pos_of_pos J0' _
  have u1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos J1 (by norm_num)
  have upow : ∀ n : ℕ, u ^ n = J ^ (-(1 / 4000 : ℝ) * n) := fun n => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul J0'.le]
  have u2 : u ^ 2 = J ^ (-(1 / 2000 : ℝ)) := by rw [upow]; norm_num
  have hu2 : 4 * C2 Δ * u ^ 2 ≤ 1 := by rw [u2]; exact L.c2
  have δu : 9 * δ ≤ 2 * u ^ 2 := by
    have e : J ^ (-(rho0 - tau0)) = J ^ (-(rho0 - tau0 - 1 / 2000)) * u ^ 2 := by
      rw [u2, ← Real.rpow_add J0']; congr 1; ring
    have := mul_le_mul_of_nonneg_right L.du (sq_nonneg u)
    rw [hδ, e]
    linarith
  have hTR : T * R0 Δ ^ 2 ≤ J := by
    have e : r = J ^ (-(1 - tau0)) * J := by
      conv_rhs => arg 2; rw [← Real.rpow_one J]
      rw [hr, ← Real.rpow_add J0']; congr 1; ring
    have := mul_le_mul_of_nonneg_right L.TR J0'.le
    rw [hT, e]
    linarith
  set β : ℝ := 3 * (T * R0 Δ ^ 2 / J) ^ 2 * (u ^ 6)⁻¹ with hβ
  have β0 : 0 ≤ β := by positivity
  have jβ : J * β ≤ 1 := by
    have e : J * β = 12 * R0 Δ ^ 4 * J ^ (-(1 - 2 * tau0 - 3 / 2000)) := by
      have u6 : (u ^ 6)⁻¹ = J ^ (3 / 2000 : ℝ) := by
        rw [upow, ← Real.rpow_neg J0'.le]; norm_num
      have r2 : r ^ 2 = J ^ (2 * tau0) := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul J0'.le]; congr 1; push_cast; ring
      have e2 : J ^ (-(1 - 2 * tau0 - 3 / 2000)) = J ^ (2 * tau0) * J ^ (3 / 2000 : ℝ) * J⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add J0', ← Real.rpow_add J0']; congr 1; ring
      have J0'' := J0'.ne'
      rw [hβ, u6, e2, ← r2, hT]
      field_simp
      ring
    rw [e]; exact L.jβ
  set θ : ℝ := T * K0 Δ * J ^ (-rho0) with hθ
  have θ0 : 0 ≤ θ := by have := Real.rpow_nonneg J0'.le (-rho0); positivity
  have θρ : θ ≤ J ^ (-(rho0 / 2)) := by
    have e : r * J ^ (-rho0) = J ^ (-(rho0 / 2 - tau0)) * J ^ (-(rho0 / 2)) := by
      rw [hr, ← Real.rpow_add J0', ← Real.rpow_add J0']; congr 1; ring
    have := mul_le_mul_of_nonneg_right L.th (Real.rpow_nonneg J0'.le (-(rho0 / 2)))
    have e' : θ = 2 * K0 Δ * (r * J ^ (-rho0)) := by rw [hθ, hT]; ring
    rw [e', e]
    linarith
  have θ2 : θ ≤ 1 / 2 := θρ.trans L.th2
  have small_t : ∀ t : ℂ, ‖t‖ ≤ T → ∀ k, ‖t * VV j a x * muu G j k‖ ≤ 1 / 2 := fun t ht k =>
    (theta_le h hnorm ht k).trans θ2
  have opS : ∀ t : ℂ, ‖t‖ ≤ T → Op δ (Sm G j a x t) := fun t ht =>
    op_spec _ _ fun k => (lamt_le hnorm ht k (small_t t ht k)).trans (le_of_eq δT)
  have T0 : 0 ≤ T := by linarith
  have n0T : ‖(0:ℂ)‖ ≤ T := by rw [norm_zero]; exact T0
  -- holomorphy
  have sub : Metric.closedBall (0:ℂ) r ⊆ Metric.ball 0 T := Metric.closedBall_subset_ball (by linarith)
  have nb : ∀ t ∈ Metric.ball (0:ℂ) T, ‖t‖ ≤ T := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right] at ht; exact ht.le
  have r0 : r ≠ 0 := by linarith
  have dcl : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 T) → DiffContOnCl ℂ f (Metric.ball 0 r) := by
    intro f hf
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ r0]
    exact hf.mono sub
  have dlin : ∀ k : Fin N, Differentiable ℂ fun t : ℂ => 1 - t * VV j a x * muu G j k := fun k =>
    ((differentiable_id.mul_const _).mul_const _).const_sub _
  have dZ : ∀ A, DifferentiableOn ℂ (fun t => Zf G j a x t A) (Metric.ball 0 T) := fun A =>
    Zf_diff h T0 hTR δ0.le δk' (fun t ht => small_t t (nb t ht)) (fun t ht => opS t (nb t ht)) A
  refine ⟨fun t => -(∑ k, Complex.log (1 - t * VV j a x * muu G j k)) / 2,
    fun t B => wz (Zf G j a x t) B, ?_, ?_, ?_, ?_, ?_⟩
  · refine dcl _ ((DifferentiableOn.fun_sum fun k _ => ?_).fun_neg.div_const _)
    refine (dlin k).differentiableOn.clog fun t ht => Or.inl ?_
    have := (Complex.abs_re_le_norm _).trans (small_t t (nb t ht) k)
    rw [abs_le] at this
    rw [Complex.sub_re, Complex.one_re]
    linarith [this.2]
  · exact fun B => dcl _ (wz_diff (fun t A => Zf G j a x t A) dZ B)
  · simp
  · exact fun B _ => wz_zero _ (Zf_zero h) B
  intro t ht
  have htT : ‖t‖ ≤ T := nb t (sub ht)
  refine ⟨?_, ?_, ?_⟩
  · set D := Dt G j a h t T htT hTR with hD
    have loc : Loc D := fun e y z hyz =>
      Rf_dep G j a t e _ _ fun v hv => by rw [hyz v hv]
    set q : ℝ := (K:ℝ) * (4 * K0 Δ) ^ K * J ^ (tau0 * K) + 1 with hq
    have q0 : 0 ≤ q := by have := Real.rpow_nonneg J0'.le (tau0 * K); positivity
    have row : ∀ y, ∑ v, ‖Sm G j a x t y v‖ ≤ q := by
      intro y
      refine (Sm_row h hreg hN1 hnorm htT T1 K θ0 (fun k => theta_le h hnorm htT k) θ2 y).trans ?_
      rw [← hJ, δT]
      refine add_le_add (le_of_eq ?_) ?_
      · have e : 2 * T * K0 Δ = 4 * K0 Δ * r := by rw [hT]; ring
        have rK : r ^ K = J ^ (tau0 * K) := by
          rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul J0'.le]
        rw [e, mul_pow, rK, mul_assoc]
      · have δ1 : δ ≤ 1 := by
          have k1 : kap Δ ≤ 1 := by
            unfold kap
            rw [div_le_one (by positivity)]
            nlinarith [sq_nonneg (K0 Δ)]
          linarith
        have m1 : 201 ≤ 250 := by norm_num
        have m2 : rho0 / 2 * (K:ℝ) = ((250:ℕ) : ℝ) := by rw [hK]; norm_num [rho0]
        exact tail_le J1 (N_le L.big hbj) m1 m2 θ0 θρ δ0.le δ1
    set Φ : ℕ → ℝ := fun n => C4 * n.factorial * u ^ (3 - n) with hΦ
    have Φ0' : ∀ n, 0 ≤ Φ n := fun n => by simp only [hΦ]; positivity
    have Φ00 : Φ 0 = C4 * u ^ 3 := by simp [hΦ]
    have Φ11 : Φ 1 = C4 * u ^ 2 := by simp [hΦ]
    have qu : q * u ≤ 1 / M := by
      have e : J ^ (tau0 * K) * u = J ^ (-(1 / 4000 - tau0 * K)) := by
        rw [hu, ← Real.rpow_add J0']; congr 1; ring
      have e' : q * u = (K:ℝ) * (4 * K0 Δ) ^ K * J ^ (-(1 / 4000 - tau0 * K)) + u := by
        rw [hq, ← e]; ring
      rw [e']
      have a1 := L.qu
      have a2 : u ≤ 1 / M / 2 := L.u
      linarith
    have uM : u ≤ 1 / M := by
      have a2 : u ≤ 1 / M / 2 := L.u
      have : (0:ℝ) ≤ 1 / M := by positivity
      linarith
    have qu0 : 0 ≤ q * u := mul_nonneg q0 u0.le
    have u3 : u ^ 3 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
    have bnd : ∀ c : ℝ, 0 ≤ c → 10 * c ≤ M → c * (1 / M) ≤ 1 / 10 := by
      intro c _ hc'
      rw [mul_one_div, div_le_iff₀ M0]
      linarith
    have e3 : (0:ℝ) < Real.exp 3 := Real.exp_pos _
    have P1' : 0 ≤ 4 * C4 * Real.exp 3 := by positivity
    have P2' : 0 ≤ 4 * C4 ^ 2 * (Real.exp 4 + Real.exp 2) := by positivity
    have hb : Bounds D (Sm G j a x t) δ Φ u⁻¹ q β j := by
      refine { Φ0 := Φ0', a0 := inv_nonneg.2 u0.le, q0 := q0, β0 := β0, step := ?_, row := row,
               deg := ?_, base := ?_, small := ?_ }
      · intro n
        have key : u ^ (3 - (n + 1)) ≤ u⁻¹ * u ^ (3 - n) := by
          rw [inv_mul_eq_div, le_div_iff₀ u0, ← pow_succ]
          exact pow_le_pow_of_le_one u0.le u1 (by omega)
        have := mul_le_mul_of_nonneg_left key
          (show 0 ≤ C4 * ((n:ℝ) + 1) * n.factorial by positivity)
        simp only [hΦ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        linarith
      · intro y
        have d : G.degree y = j := by
          simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using hreg y
        show (univ.filter fun v => G.Adj y v).card ≤ j
        refine le_trans (le_of_eq ?_) d.le
        rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      · intro X n Q θ' H lam hv hi
        exact base_le h htT hTR δ0 δk u0 u1 hu2 δu hreg jβ X n hv.n0 Q hv.sym hv.op θ' hv.th H hv.hH hi
      · have e1 : 2 * q * u⁻¹ * Φ 1 * Real.exp 3 = 2 * C4 * Real.exp 3 * (q * u) := by
          rw [Φ11]
          have := u0.ne'
          field_simp
        have e2 : 2 * (j:ℝ) * β * Φ 0 * Real.exp 1 = 2 * C4 * Real.exp 1 * ((J * β) * u ^ 3) := by
          rw [Φ00, ← hJ]; ring
        rw [e1, e2]
        have a1 := mul_le_mul_of_nonneg_left qu (show 0 ≤ 2 * C4 * Real.exp 3 by positivity)
        have a2 : (J * β) * u ^ 3 ≤ 1 / M := by
          have := mul_le_mul jβ (u3.trans uM) (by positivity) zero_le_one
          rwa [one_mul] at this
        have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 * C4 * Real.exp 1 by positivity)
        have e13 : Real.exp 1 ≤ Real.exp 3 := Real.exp_le_exp.2 (by norm_num)
        have a4 := mul_le_mul_of_nonneg_left e13 (show 0 ≤ 2 * C4 by positivity)
        have := bnd (2 * C4 * Real.exp 3 + 2 * C4 * Real.exp 1) (by positivity) (by rw [hM]; linarith)
        rw [add_mul] at this
        linarith
    refine small_wz D loc δ0.le δk' (fun y z => specMat_symm _ _ y z) (opS t htT) (fun A => Zf G j a x t A)
      (fun A => Zf_eq G j a h t T htT hTR A) (Zf_empty h t) hb (fun y => ?_) ?_
    · refine (single_le h htT hTR δ0 δk u0 u1 hu2 δu _ (fun y z => specMat_symm _ _ y z) (opS t htT) y).trans ?_
      rw [Φ00, hC4]
      have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have := mul_le_mul_of_nonneg_right this (mul_nonneg C30.le (pow_nonneg u0.le 3))
      linarith
    · have e1 : q * u⁻¹ * Φ 1 * Φ 0 * Real.exp 4 = C4 ^ 2 * Real.exp 4 * ((q * u) * u ^ 3) := by
        rw [Φ11, Φ00]
        have := u0.ne'
        field_simp
      have e2 : (j:ℝ) * β * Φ 0 ^ 2 * Real.exp 2 = C4 ^ 2 * Real.exp 2 * ((J * β) * u ^ 6) := by
        rw [Φ00, ← hJ]; ring
      rw [e1, e2, Φ00]
      have q1 : q * u ≤ 1 := qu.trans (by
        rw [div_le_one M0, hM]; linarith)
      have a1 : (q * u) * u ^ 3 ≤ u := by
        have := mul_le_mul q1 u3 (by positivity) zero_le_one
        rwa [one_mul] at this
      have a2 : (J * β) * u ^ 6 ≤ u := by
        have := mul_le_mul jβ (pow_le_of_le_one u0.le u1 (show 6 ≠ 0 by norm_num)) (by positivity) zero_le_one
        rwa [one_mul] at this
      have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ C4 ^ 2 * Real.exp 4 by positivity)
      have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ C4 ^ 2 * Real.exp 2 by positivity)
      have b3 := mul_le_mul_of_nonneg_left u3 (show 0 ≤ 2 * C4 by positivity)
      have c0' : 0 ≤ 2 * C4 + 4 * C4 ^ 2 * (Real.exp 4 + Real.exp 2) := by positivity
      have b4 := mul_le_mul_of_nonneg_left uM c0'
      have := bnd _ c0' (by rw [hM]; linarith)
      linarith
  · have each : ∀ k, ‖Complex.log (1 - t * VV j a x * muu G j k)‖ ≤ 1 := by
      intro k
      have z := small_t t htT k
      have := Complex.norm_log_one_add_half_le_self (z := -(t * VV j a x * muu G j k)) (by rwa [norm_neg])
      rw [← sub_eq_add_neg, norm_neg] at this
      linarith
    rw [norm_div, norm_neg, one_mul]
    have s := (norm_sum_le univ fun k => Complex.log (1 - t * VV j a x * muu G j k)).trans
      (sum_le_sum fun k _ => each k)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at s
    rw [show ‖(2:ℂ)‖ = 2 by norm_num, div_le_iff₀ two_pos]
    have := Nat.cast_nonneg (α := ℝ) N
    linarith
  · rw [gas_wz _ (Zf_empty h t)]
    exact What_eq h hreg hN1 t T htT hTR δ0.le δk' (opS t htT) (small_t t htT)

theorem zStep (Δ : ℕ) : ZStep Δ := zStep_of_polymer Δ (polymerStep Δ)

end

end BoundedDegree.Local.Polymers
