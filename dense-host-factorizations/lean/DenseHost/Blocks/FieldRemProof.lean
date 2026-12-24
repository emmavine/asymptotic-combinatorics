module

public import DenseHost.Blocks.FieldPoly
public import DenseHost.Blocks.OneBound

@[expose] public section

/-!
# `FieldRem`, part 3: the tilted covariance, the interchange with the integral, and the bound over supports
-/

namespace DenseHost.Blocks

open Finset Filter Equiv MeasureTheory Matrix MvPolynomial DenseHost.Blocks.Series OneFactorizations
open OneFactorizations.Common OneFactorizations.Sequential
open OneFactorizations.ClusterExpansion OneFactorizations.GaussEstimate
open scoped Nat Topology Classical

noncomputable section

/-- Real matrices with orthonormal rows preserve the norm of complex vectors. -/
lemma orth_norm {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℝ)
    (h : ∀ a b, ∑ r, A a r * A b r = if a = b then 1 else 0) (t : ι → ℂ) :
    ∑ r, ‖∑ a, (A a r : ℂ) * t a‖ ^ 2 = ∑ a, ‖t a‖ ^ 2 := by
  have key : ∑ r, (∑ a, (A a r : ℂ) * t a) * (starRingEnd ℂ) (∑ a, (A a r : ℂ) * t a) =
      ∑ a, t a * (starRingEnd ℂ) (t a) := by
    have h1 : ∀ r, (∑ a, (A a r : ℂ) * t a) * (starRingEnd ℂ) (∑ a, (A a r : ℂ) * t a) =
        ∑ a, ∑ b, (t a * (starRingEnd ℂ) (t b)) * ((A a r : ℂ) * (A b r : ℂ)) := by
      intro r
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [map_mul, Complex.conj_ofReal]; ring
    rw [sum_congr rfl fun r _ => h1 r, Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ b, ∑ r, (t a * (starRingEnd ℂ) (t b)) * ((A a r : ℂ) * (A b r : ℂ)) =
        if a = b then t a * (starRingEnd ℂ) (t b) else 0 := by
      intro b
      rw [← mul_sum]
      have : ∑ r, (A a r : ℂ) * (A b r : ℂ) = if a = b then 1 else 0 := by
        have := congrArg (fun x : ℝ => (x : ℂ)) (h a b)
        push_cast at this
        rw [this]
        split_ifs <;> simp
      rw [this]; split_ifs <;> simp
    simp only [h2, sum_ite_eq, mem_univ, if_true]
  simp only [Complex.mul_conj'] at key
  exact_mod_cast key

/-- Sums over the supports, for variables with values in an arbitrary type. -/
lemma sum_le_supports' {N : ℕ} {A : Type} [Zero A] (F : (Fin N → A) → ℝ) (h : ℕ → A → ℝ) (b : ℕ → ℝ)
    (h0 : ∀ t a, 0 ≤ h t a) (hF : ∀ (f : Fin N → A) (J : Finset (Fin N)), (∀ v, v ∈ J ↔ f v ≠ 0) → F f ≤ ∏ v ∈ J, h J.card (f v))
    (hb : ∀ t, 1 ≤ t → t ≤ N → ∀ S : Finset A, (0 : A) ∉ S → ∑ a ∈ S, h t a ≤ b t)
    (s : Finset (Fin N → A)) (hs : (0 : Fin N → A) ∉ s) :
    ∑ f ∈ s, F f ≤ ∑ J ∈ (univ : Finset (Fin N)).powerset.erase ∅, b J.card ^ J.card := by
  set spt : (Fin N → A) → Finset (Fin N) := fun f => univ.filter (fun v => f v ≠ 0) with hspt
  have hm : ∀ f ∈ s, spt f ∈ (univ : Finset (Fin N)).powerset.erase ∅ := by
    intro f hf
    refine mem_erase.2 ⟨fun he => hs ?_, mem_powerset.2 (subset_univ _)⟩
    have : f = 0 := by
      funext v
      by_contra hv
      have : v ∈ spt f := mem_filter.2 ⟨mem_univ _, hv⟩
      rw [he] at this
      exact absurd this (notMem_empty _)
    exact this ▸ hf
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun J hJ => ?_
  have hJ1 : 1 ≤ J.card := card_pos.2 (nonempty_iff_ne_empty.2 (mem_erase.1 hJ).1)
  have hJN : J.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
  set S : Finset A := (s.biUnion fun f => univ.image f).erase 0 with hS
  set H : Fin N → A → ℝ := fun v a => if v ∈ J then h J.card a else 1 with hH
  set T : Fin N → Finset A := fun v => if v ∈ J then S else {0} with hT
  have hsub : s.filter (fun f => spt f = J) ⊆ Fintype.piFinset T := by
    intro f hf
    rw [mem_filter] at hf
    refine Fintype.mem_piFinset.2 fun v => ?_
    have hiff : v ∈ J ↔ f v ≠ 0 := by rw [← hf.2]; simp [hspt]
    simp only [hT]
    split_ifs with hv
    · exact mem_erase.2 ⟨hiff.1 hv, mem_biUnion.2 ⟨f, hf.1, mem_image_of_mem _ (mem_univ _)⟩⟩
    · rw [mem_singleton]
      by_contra h'
      exact hv (hiff.2 h')
  have hH0 : ∀ v a, 0 ≤ H v a := fun v a => by
    simp only [hH]; split_ifs
    exacts [h0 _ _, zero_le_one]
  have h1 : ∀ f ∈ s.filter (fun f => spt f = J), F f ≤ ∏ v, H v (f v) := by
    intro f hf
    have e := (mem_filter.1 hf).2
    refine (hF f J fun v => by rw [← e]; simp [hspt]).trans_eq ?_
    rw [hH, prod_ite_mem, univ_inter]
  refine (sum_le_sum h1).trans ((sum_le_sum_of_subset_of_nonneg hsub fun f _ _ =>
    prod_nonneg fun v _ => hH0 _ _).trans ?_)
  rw [← prod_univ_sum T H]
  have h2 : ∀ v, ∑ a ∈ T v, H v a ≤ if v ∈ J then b J.card else 1 := by
    intro v
    simp only [hT, hH]
    split_ifs
    · exact hb _ hJ1 hJN S (notMem_erase _ _)
    · simp
  refine (prod_le_prod₀ (fun v _ => sum_nonneg fun a _ => hH0 v a) fun v _ => h2 v).trans_eq ?_
  rw [prod_ite_mem, univ_inter, prod_const]

/-- A product of absolutely convergent series. -/
lemma hasSum_pi {A : Type} : ∀ (N : ℕ) (g : Fin N → A → ℂ), (∀ v, Summable fun a => ‖g v a‖) →
    (Summable fun f : Fin N → A => ‖∏ v, g v (f v)‖) ∧
      HasSum (fun f : Fin N → A => ∏ v, g v (f v)) (∏ v, ∑' a, g v a) := by
  intro N
  induction N with
  | zero =>
    intro g _
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    have := hasSum_fintype (fun f : Fin 0 → A => ∏ v, g v (f v))
    simpa using this
  | succ N ih =>
    intro g hg
    obtain ⟨s1, h1⟩ := ih (fun v => g v.succ) (fun v => hg v.succ)
    set e := Fin.consEquiv (fun _ : Fin (N + 1) => A) with he
    have pt : ∀ x : A × (Fin N → A), ∏ v, g v (e x v) = g 0 x.1 * ∏ v : Fin N, g v.succ (x.2 v) := by
      intro x
      rw [Fin.prod_univ_succ]
      simp [he, Fin.consEquiv]
    have s2 : Summable fun x : A × (Fin N → A) => ‖g 0 x.1 * ∏ v : Fin N, g v.succ (x.2 v)‖ := by
      simp only [norm_mul]
      exact (hg 0).mul_of_nonneg s1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    constructor
    · rw [← e.summable_iff]
      refine s2.congr fun x => ?_
      simp only [Function.comp_apply, pt]
    · rw [← e.hasSum_iff, Fin.prod_univ_succ]
      have h3 := ((hg 0).of_norm.hasSum).mul h1 s2.of_norm
      refine h3.congr_fun fun x => ?_
      simp only [Function.comp_apply, pt]

variable {N k M : ℕ}

set_option maxHeartbeats 1000000 in
/-- The interchange of the series and the Gaussian integral, and the bound over supports. -/
lemma rem_bound (e : Fin N × (Fin k × Fin k) ≃ Fin M) (B Γ : Fin M → Fin M → ℂ)
    (hΓB : ∀ c d, Γ c d = ∑ r, B c r * B d r) (y : Mat k) (hy : NearY y) (hk : 1 ≤ k)
    (L : ℝ) (hL : 0 ≤ L) (hLs : ((k : ℝ) ^ 2 + 1) * L ≤ 1 / 4)
    (hpars : ∀ g : Fin M → ℝ, ∑ i, ‖∑ j, B i j * (g j : ℂ)‖ ^ 2 ≤ L * ∑ j, g j ^ 2)
    (μ : ℕ → ℝ) (hμ : ∀ t, 1 ≤ t → t ≤ N → 0 < μ t)
    (hbd : ∀ J : Finset (Fin N), J.Nonempty →
      Bd (fun a b => if (e.symm a).1 ∈ J ∧ (e.symm b).1 ∈ J then Γ a b else 0) (μ J.card))
    (hx : ∀ t, 1 ≤ t → t ≤ N → 2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * Real.sqrt (Real.exp 1 * μ t)) ≤ 1)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (hbq : ∀ t, 1 ≤ t → t ≤ N → Real.exp 1 * N *
      (3 * (2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * Real.sqrt (Real.exp 1 * μ t))) ^ 3) / t ≤ q) :
    ‖gint (I := Fin M) (fun g => ∏ v, uu y (fun p => ∑ j, B (e (v, p)) j * (g j : ℂ))) - 1‖ ≤ 2 * q := by
  set Z : (Fin M → ℝ) → Fin N → Fin k × Fin k → ℂ := fun g v p => ∑ j, B (e (v, p)) j * (g j : ℂ) with hZ
  set nof : (Fin N → (Fin k × Fin k) →₀ ℕ) → Fin M → ℕ := fun f i => f (e.symm i).1 (e.symm i).2 with hnof
  set F : (Fin N → (Fin k × Fin k) →₀ ℕ) → ℂ := fun f => (∏ v, co y (f v)) * haf Γ (nof f) with hF
  set w : (Fin M → ℝ) → ℝ := fun g => ∏ i, Real.exp (-(1 / 2) * g i ^ 2) with hw
  have w0 : ∀ g, 0 ≤ w g := fun g => prod_nonneg fun _ _ => Real.exp_nonneg _
  set c : ℝ := (Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin M) with hc
  have hgi : ∀ f : (Fin M → ℝ) → ℂ, gint (I := Fin M) f = c⁻¹ • ∫ g, w g • f g := fun f => rfl
  -- the monomials
  set P : (Fin N → (Fin k × Fin k) →₀ ℕ) → MvPolynomial (Fin M) ℂ :=
    fun f => sub B (monomial (Finsupp.equivFunOnFinite.symm (nof f)) 1) with hP
  have evP : ∀ f g, eval (fun i => (g i : ℂ)) (P f) = ∏ v, mon (Z g v) (f v) := by
    intro f g
    have h1 : P f = ∏ i, (∑ r, C (B i r) * X r) ^ nof f i := by
      simp only [hP]
      unfold sub
      rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
      exact prod_congr rfl fun i _ => by rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [h1, map_prod]
    unfold mon
    rw [← Fintype.prod_prod_type', ← e.prod_comp]
    refine prod_congr rfl fun x _ => ?_
    simp only [hnof, e.symm_apply_apply, map_pow, map_sum, map_mul, eval_C, eval_X, hZ, Prod.mk.eta]
  have hafP : ∀ f, gint (I := Fin M) (fun g => eval (fun i => (g i : ℂ)) (P f)) = haf Γ (nof f) := by
    intro f
    rw [gint_eval]
    simp only [hP]
    rw [← Lw_sub Γ B hΓB, Lw_monomial, one_mul]
    rfl
  set T : (Fin N → (Fin k × Fin k) →₀ ℕ) → (Fin M → ℝ) → ℂ :=
    fun f g => (∏ v, co y (f v)) * (w g • eval (fun i => (g i : ℂ)) (P f)) with hT
  have iT : ∀ f, Integrable (T f) := fun f => (integrable_gauss_eval (P f)).const_mul _
  have intT : ∀ f, c⁻¹ • ∫ g, T f g = F f := by
    intro f
    simp only [hT, hF]
    rw [integral_const_mul, ← hafP f, hgi, mul_smul_comm]
  have Tprod : ∀ f g, T f g = w g • ∏ v, (co y (f v) * mon (Z g v) (f v)) := by
    intro f g
    simp only [hT]
    rw [evP, prod_mul_distrib, mul_smul_comm]
  -- the series of the weights
  have sn : ∀ (g : Fin M → ℝ) (v : Fin N), Summable fun α => ‖co y α * mon (Z g v) α‖ := fun g v =>
    summable_norm_cf (maj_P hy) (maj_W y) (low_W' y) (Z g v)
  have pt : ∀ g, w g • ∏ v, uu y (Z g v) = ∑' f, T f g := by
    intro g
    have h := (hasSum_pi N (fun v α => co y α * mon (Z g v) α) (sn g)).2
    have e1 : ∏ v, uu y (Z g v) = ∏ v, ∑' α, co y α * mon (Z g v) α :=
      prod_congr rfl fun v _ => (hasSum_uu hy (Z g v)).tsum_eq.symm
    rw [e1, ← h.tsum_eq, ← tsum_const_smul'']
    exact tsum_congr fun f => (Tprod f g).symm
  -- domination
  set D : ℝ := Real.exp (N * (9 * (k : ℝ) ^ 2 / 4)) with hD
  set G : (Fin M → ℝ) → ℝ := fun g => D * ∏ i, Real.exp (-(1 / 4) * g i ^ 2) with hG
  have iG : Integrable G :=
    (Integrable.fintype_prod (f := fun _ (t : ℝ) => Real.exp (-(1 / 4) * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq (by norm_num)).const_mul D
  have one_v : ∀ (g : Fin M → ℝ) (v : Fin N), ∑' α, ‖co y α * mon (Z g v) α‖ ≤
      Real.exp (9 * (k : ℝ) ^ 2 / 4 + ((k : ℝ) ^ 2 + 1) * ∑ p, ‖Z g v p‖ ^ 2) := by
    intro g v
    set t : Fin k × Fin k → ℝ := fun p => ‖Z g v p‖ with ht
    have t0 : ∀ p, 0 ≤ t p := fun p => norm_nonneg _
    have h1 : ∑' α, ‖co y α * mon (Z g v) α‖ ≤ eval t (PP' y) * Real.exp (eval t (WW' y)) := by
      refine Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun S => ?_
      refine le_trans (sum_le_sum fun α _ => ?_) (sum_cf_le (maj_P hy) (maj_W y) (low_W' y) t t0 S)
      rw [norm_mul, norm_mon]
      exact mul_le_mul_of_nonneg_right (norm_cf (maj_P hy) (maj_W y) (low_W' y) α)
        (prod_nonneg fun p _ => pow_nonneg (t0 p) _)
    refine h1.trans ((major_le hy t t0).trans (Real.exp_le_exp.2 ?_))
    have card : (univ : Finset (Fin k × Fin k)).card = k * k := by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k × Fin k))) (f := t)
    rw [card, Nat.cast_mul] at h2
    have h3 : 3 * ∑ p, t p ≤ 9 * (k : ℝ) ^ 2 / 4 + ∑ p, t p ^ 2 := by
      have h4 : ∑ p, 3 * t p ≤ ∑ p : Fin k × Fin k, (9 / 4 + t p ^ 2) :=
        sum_le_sum fun p _ => by nlinarith [sq_nonneg (t p - 3 / 2)]
      rw [← mul_sum, sum_add_distrib, sum_const, card, nsmul_eq_mul] at h4
      refine h4.trans_eq ?_
      push_cast; ring
    have h5 : 0 ≤ ∑ p, t p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h6 : (k : ℝ) * k * ∑ p, t p ^ 2 = (k : ℝ) ^ 2 * ∑ p, t p ^ 2 := by ring
    have h7 : 0 ≤ (k : ℝ) ^ 2 * ∑ p, t p ^ 2 := mul_nonneg (sq_nonneg _) h5
    change 3 * ∑ p, t p + (∑ p, t p) ^ 2 / 2 ≤ 9 * (k : ℝ) ^ 2 / 4 + ((k : ℝ) ^ 2 + 1) * ∑ p, t p ^ 2
    rw [add_mul, one_mul]
    linarith
  have dom : ∀ (g : Fin M → ℝ) (S : Finset (Fin N → (Fin k × Fin k) →₀ ℕ)), ∑ f ∈ S, ‖T f g‖ ≤ G g := by
    intro g S
    have h := hasSum_pi N (fun v α => ((‖co y α * mon (Z g v) α‖ : ℝ) : ℂ)) fun v => by
      simpa only [Complex.norm_real, norm_norm] using sn g v
    have s1 : Summable fun f : Fin N → (Fin k × Fin k) →₀ ℕ => ∏ v, ‖co y (f v) * mon (Z g v) (f v)‖ := by
      refine h.1.congr fun f => ?_
      rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (prod_nonneg fun v _ => norm_nonneg _)]
    have v1 : ∑' f : Fin N → (Fin k × Fin k) →₀ ℕ, ∏ v, ‖co y (f v) * mon (Z g v) (f v)‖ =
        ∏ v, ∑' α, ‖co y α * mon (Z g v) α‖ := by
      have h2 := h.2.tsum_eq
      simp only [← Complex.ofReal_prod, ← Complex.ofReal_tsum] at h2
      exact_mod_cast h2
    have h3 : ∑ f ∈ S, ∏ v, ‖co y (f v) * mon (Z g v) (f v)‖ ≤
        Real.exp (N * (9 * (k : ℝ) ^ 2 / 4) + ((k : ℝ) ^ 2 + 1) * (L * ∑ j, g j ^ 2)) := by
      refine (s1.sum_le_tsum S fun _ _ => prod_nonneg fun v _ => norm_nonneg _).trans ?_
      rw [v1]
      refine (prod_le_prod₀ (fun v _ => tsum_nonneg fun _ => norm_nonneg _) fun v _ => one_v g v).trans ?_
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.2 ?_
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine le_trans (le_of_eq ?_) (hpars g)
      rw [← Fintype.sum_prod_type', ← e.sum_comp]
    have e2 : ∀ f, ‖T f g‖ = w g * ∏ v, ‖co y (f v) * mon (Z g v) (f v)‖ := by
      intro f
      rw [Tprod, norm_smul, Real.norm_eq_abs, abs_of_nonneg (w0 g), norm_prod]
    simp only [e2]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left h3 (w0 g)).trans ?_
    have h4 : ((k : ℝ) ^ 2 + 1) * (L * ∑ j, g j ^ 2) ≤ ∑ j, g j ^ 2 / 4 := by
      rw [← mul_assoc, ← sum_div]
      have := mul_le_mul_of_nonneg_right hLs (sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (g j))
      linarith
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add le_rfl h4)) (w0 g)).trans_eq ?_
    simp only [hG, hD, hw]
    rw [Real.exp_add, mul_left_comm]
    congr 1
    rw [Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
    congr 1; ring
  have sT : Summable fun f => ∫ g, ‖T f g‖ := by
    refine summable_of_sum_le (c := ∫ g, G g) (fun f => integral_nonneg fun _ => norm_nonneg _) fun S => ?_
    rw [← integral_finsetSum S fun f _ => (iT f).norm]
    exact integral_mono (integrable_finsetSum S fun f _ => (iT f).norm) iG fun g => dom g S
  have series : gint (I := Fin M) (fun g => ∏ v, uu y (Z g v)) = ∑' f, F f ∧ Summable F := by
    have h := hasSum_integral_of_summable_integral_norm iT sT
    have h2 := h.const_smul (c⁻¹)
    simp only [intT] at h2
    refine ⟨?_, h2.summable⟩
    rw [hgi, h2.tsum_eq]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall pt))
  -- the bound over supports
  set h : ℕ → ((Fin k × Fin k) →₀ ℕ) → ℝ := fun t α => ‖co y α‖ * ∏ p, beta (Real.sqrt (Real.exp 1 * μ t)) (α p) with hh
  have co0 : co y (0 : (Fin k × Fin k) →₀ ℕ) = 1 := by
    rw [co_low hy.per0.ne' 0 (by simp [Series.dg]), if_pos rfl]
  have F0 : F 0 = 1 := by
    have n0 : nof 0 = 0 := by funext i; simp [hnof]
    simp only [hF, n0, haf_zero, mul_one]
    exact prod_eq_one fun v _ => co0
  have hterm : ∀ (f : Fin N → (Fin k × Fin k) →₀ ℕ) (J : Finset (Fin N)), (∀ v, v ∈ J ↔ f v ≠ 0) →
      ‖F f‖ ≤ ∏ v ∈ J, h J.card (f v) := by
    intro f J hJ
    rcases J.eq_empty_or_nonempty with he | hne
    · have : f = 0 := by
        funext v
        by_contra hv
        have := (hJ v).2 hv
        rw [he] at this
        exact absurd this (notMem_empty _)
      rw [he, this, F0, prod_empty, norm_one]
    have hJ1 : 1 ≤ J.card := card_pos.2 hne
    have hJN : J.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
    set ΓJ : Fin M → Fin M → ℂ := fun a b => if (e.symm a).1 ∈ J ∧ (e.symm b).1 ∈ J then Γ a b else 0 with hΓJ
    have Γs : ∀ a b, Γ a b = Γ b a := fun a b => by
      rw [hΓB, hΓB]; exact sum_congr rfl fun r _ => mul_comm _ _
    have hsymJ : ∀ a b, ΓJ a b = ΓJ b a := fun a b => by
      simp only [hΓJ, and_comm, Γs a b]
    have fz : ∀ v ∉ J, f v = 0 := fun v hv => by
      by_contra h'
      exact hv ((hJ v).2 h')
    have hn0 : ∀ a ∉ univ.filter (fun a => (e.symm a).1 ∈ J), nof f a = 0 := fun a ha => by
      have : (e.symm a).1 ∉ J := fun c => ha (mem_filter.2 ⟨mem_univ _, c⟩)
      simp only [hnof, fz _ this, Finsupp.zero_apply]
    have hhaf : haf Γ (nof f) = haf ΓJ (nof f) :=
      haf_congr Γ ΓJ Γs hsymJ (univ.filter fun a => (e.symm a).1 ∈ J)
        (fun a ha b hb => by
          rw [mem_filter] at ha hb
          simp only [hΓJ, ha.2, hb.2, and_self, if_true]) (nof f) hn0
    have h1 := haf_bound (W := ΓJ) (hμ _ hJ1 hJN) (hbd J hne) le_rfl (nof f)
    have h2 : ∏ a, beta (Real.sqrt (Real.exp 1 * μ J.card)) (nof f a) =
        ∏ v ∈ J, ∏ p, beta (Real.sqrt (Real.exp 1 * μ J.card)) (f v p) := by
      rw [← e.prod_comp, Fintype.prod_prod_type]
      simp only [hnof, e.symm_apply_apply]
      refine (prod_subset (subset_univ J) fun v _ hv => ?_).symm
      simp only [fz v hv, Finsupp.zero_apply, beta_zero, prod_const_one]
    have h3 : ∏ v, co y (f v) = ∏ v ∈ J, co y (f v) :=
      (prod_subset (subset_univ J) fun v _ hv => by rw [fz v hv, co0]).symm
    simp only [hF, norm_mul, hhaf, h3, norm_prod, hh]
    rw [h2] at h1
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left h1 (prod_nonneg fun v _ => norm_nonneg _)
  set b : ℕ → ℝ := fun t => 3 * (2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * Real.sqrt (Real.exp 1 * μ t))) ^ 3 with hbdef
  have b0 : ∀ t, 0 ≤ b t := fun t => by positivity
  have h0 : ∀ t α, 0 ≤ h t α := fun t α => mul_nonneg (norm_nonneg _)
    (prod_nonneg fun p _ => beta_nonneg (Real.sqrt_nonneg _) _)
  have hbb : ∀ t, 1 ≤ t → t ≤ N → ∀ S : Finset ((Fin k × Fin k) →₀ ℕ), 0 ∉ S → ∑ α ∈ S, h t α ≤ b t :=
    fun t ht htN S hS => vertex_sum_le hy hk (Real.sqrt_nonneg _) (hx t ht htN) S hS
  clear_value F h b
  have hfin : ∀ s : Finset (Fin N → (Fin k × Fin k) →₀ ℕ), ∑ f ∈ s, ‖if f = 0 then 0 else F f‖ ≤
      ∑ J ∈ (univ : Finset (Fin N)).powerset.erase ∅, b J.card ^ J.card := by
    intro s
    have e1 : ∑ f ∈ s, ‖if f = 0 then 0 else F f‖ = ∑ f ∈ s.erase 0, ‖F f‖ := by
      rw [← sum_erase s (a := 0) (by simp)]
      exact sum_congr rfl fun f hf => by rw [if_neg (ne_of_mem_erase hf)]
    rw [e1]
    exact sum_le_supports' (fun f => ‖F f‖) h b h0 hterm hbb (s.erase 0) (notMem_erase _ _)
  have hs2 : Summable fun f => ‖if f = 0 then 0 else F f‖ := summable_of_sum_le (fun _ => norm_nonneg _) hfin
  have hE : (∑' f, F f) - 1 = ∑' f, if f = 0 then 0 else F f := by
    rw [series.2.tsum_eq_add_tsum_ite 0, F0, add_sub_cancel_left]
  change ‖gint (I := Fin M) (fun g => ∏ v, uu y (Z g v)) - 1‖ ≤ 2 * q
  rw [series.1, hE]
  refine (norm_tsum_le_tsum_norm hs2).trans ?_
  exact (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfin).trans (supports_le hq hq1 b0 fun t ht htN => by rw [hbdef]; exact hbq t ht htN)

end

end DenseHost.Blocks
