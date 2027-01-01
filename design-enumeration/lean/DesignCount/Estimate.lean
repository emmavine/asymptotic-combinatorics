module

public import DesignCount.Integral

@[expose] public section

/-!
# The complete estimate of the integral

The part outside the peaks is a sum over the nonempty sets of large coordinates. Together with the
central part this gives `integral_estimate`: an explicit relative error for every scale.
-/

namespace DesignCount

open MeasureTheory Set Filter Topology Metric

noncomputable section

variable {t q n k lam : ℕ} {p z ρ C₀ : ℝ} {χ : ℝ → ℝ}

/-- A common multiple of the numbers `C(q-i, t-i)`. -/
def period' (t q : ℕ) : ℕ := ∏ i ∈ Finset.range (t + 1), (q - i).choose (t - i)

theorem period'_pos (htq : t < q) : 0 < period' t q :=
  Finset.prod_pos fun i hi => Nat.choose_pos (by have := Finset.mem_range.mp hi; omega)

theorem period'_dvd (t q : ℕ) : ∀ i ≤ t, (q - i).choose (t - i) ∣ period' t q := fun i hi =>
  Finset.dvd_prod_of_mem (fun i => (q - i).choose (t - i)) (Finset.mem_range.mpr (by omega))

theorem card_peaks_complex {h : ℕ} (htq : t < q) (hn : 2 * q ≤ n) [NeZero h]
    (hh : ∀ i ≤ t, (q - i).choose (t - i) ∣ h) :
    (Fintype.card (Peaks t q n h) : ℂ) = ((kernelSize t q n : ℝ) : ℂ) := by
  rw [← card_peaks_real htq hn hh, Complex.ofReal_natCast]

/-- The sum over the sets of large coordinates. -/
theorem outer_mass (S : Scheme t q n k p z ρ C₀) {K KE Y : ℝ} (hK : 1 ≤ K) (hKE : 0 ≤ KE)
    (hg1 : 1 ≤ p * (1 - p) * topIndex t q n)
    (hgap : ∀ x : Blocks t n → ℝ,
      p * (1 - p) * topIndex t q n / K * ∑ a, x a ^ 2 ≤ quad (gramMat t q n p) x)
    (P : Finset (Blocks t n) → Finset (Blocks t n))
    (hP : ∀ F, ((P F).card : ℝ) ≤ KE * F.card)
    (hz : ∀ F, ∀ a ∉ P F, (meets q (P F) a : ℝ) ≤ 1 / (4 * q.choose t * K) * topIndex t q n) :
    ∃ G : (Blocks t n → ℝ) → ℝ, Continuous G ∧ (∀ x, 0 ≤ G x) ∧
      (∀ F ≠ ∅, ∀ x, Real.exp (F.card * Y + 5 * (P F).card) * Real.exp (-(quad (reduced
        (gramMat t q n p) (P F) (influence q p (P F)) 1) x) / 2) ≤ G x) ∧
      ∫ x in cube (Blocks t n), G x ≤ mass t q n p *
        (Real.exp (n.choose t * Real.exp (Y + KE * (5 + 2 * (q.choose t : ℝ) ^ 2 * K +
          Real.log (p * (1 - p) * topIndex t q n) / 2))) - 1) := by
  classical
  have hg := S.g_pos
  have hv := S.v_pos
  have hb := S.b_pos
  have hK0 : 0 < K := by linarith
  set g := p * (1 - p) * topIndex t q n with hgdef
  set κ := g / K with hκdef
  have hκ : 0 < κ := div_pos hg hK0
  have hκg : κ ≤ g := div_le_self hg.le hK
  set M := gramMat t q n p with hM
  set b : ℝ := (q.choose t : ℝ) with hbdef
  have he₀ : ∀ F, ∀ a ∉ P F, 0 ≤ influence q p (P F) a := fun F a _ => by
    unfold influence; positivity
  have he₁ : ∀ F, ∀ a ∉ P F, influence q p (P F) a ≤ κ / 2 := fun F a ha => by
    have h₁ := hz F a ha
    unfold influence
    calc 2 * b * (p * (1 - p)) * (meets q (P F) a : ℝ)
        ≤ 2 * b * (p * (1 - p)) * (1 / (4 * b * K) * topIndex t q n) := by gcongr
      _ = κ / 2 := by rw [hκdef, hgdef]; field_simp; ring
  have cmp := fun F => gauss_compare (S := P F) (e := influence q p (P F)) gram_symm hgap hκ
    (he₁ F) (he₀ F) hκg (fun a => (gram_diag S.htq.le a).le)
  let term : Finset (Blocks t n) → (Blocks t n → ℝ) → ℝ := fun F x =>
    Real.exp (F.card * Y + 5 * (P F).card) *
      Real.exp (-(quad (reduced M (P F) (influence q p (P F)) 1) x) / 2)
  have hterm0 : ∀ F x, 0 ≤ term F x := fun F x => by positivity
  have hti : ∀ F, Integrable (term F) := fun F => (cmp F).1.const_mul _
  refine ⟨fun x => ∑ F ∈ (Finset.univ : Finset (Finset (Blocks t n))).erase ∅, term F x, ?_,
    fun x => Finset.sum_nonneg fun F _ => hterm0 F x, fun F hF x => ?_, ?_⟩
  · refine continuous_finsetSum _ fun F _ => continuous_const.mul ?_
    exact Real.continuous_exp.comp ((quad_continuous _).neg.div_const 2)
  · exact Finset.single_le_sum (f := fun F => term F x) (fun F _ => hterm0 F x)
      (Finset.mem_erase.mpr ⟨hF, Finset.mem_univ F⟩)
  · have hZ : 0 < mass t q n p := gauss_pos (gram_posDef hκ hgap)
    have hlog : 0 ≤ Real.log g := Real.log_nonneg hg1
    set X := Y + KE * (5 + 2 * b ^ 2 * K + Real.log g / 2) with hX
    have hone : ∀ F, ∫ x, term F x ≤ mass t q n p * Real.exp (F.card * X) := by
      intro F
      have h₁ : ∑ a ∈ (P F)ᶜ, influence q p (P F) a ≤ 2 * b ^ 2 * g * (P F).card := by
        calc ∑ a ∈ (P F)ᶜ, influence q p (P F) a
            ≤ ∑ a : Blocks t n, influence q p (P F) a :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => by
                unfold influence; positivity
          _ = 2 * b * (p * (1 - p)) * ∑ a : Blocks t n, (meets q (P F) a : ℝ) := by
              simp only [influence, ← Finset.mul_sum, ← hbdef]
          _ ≤ 2 * b * (p * (1 - p)) * (b * topIndex t q n * (P F).card) := by
              have := sum_meets S.htq.le (P F)
              gcongr
          _ = _ := by rw [hgdef]; ring
      have h₂ : Real.sqrt g ^ (P F).card = Real.exp ((P F).card * (Real.log g / 2)) := by
        rw [Real.exp_nat_mul, ← Real.log_sqrt hg.le, Real.exp_log (Real.sqrt_pos.mpr hg)]
      calc ∫ x, term F x = Real.exp (F.card * Y + 5 * (P F).card) *
            ∫ x, Real.exp (-(quad (reduced M (P F) (influence q p (P F)) 1) x) / 2) :=
            integral_const_mul _ _
        _ ≤ Real.exp (F.card * Y + 5 * (P F).card) * (Real.exp ((P F).card * (Real.log g / 2)) *
            Real.exp (1 / κ * (2 * b ^ 2 * g * (P F).card)) * mass t q n p) := by
            refine mul_le_mul_of_nonneg_left ((cmp F).2.trans ?_) (Real.exp_pos _).le
            rw [h₂]
            change _ ≤ _ * ∫ x, Real.exp (-(quad M x) / 2)
            have h₃ : 0 ≤ ∫ x, Real.exp (-(quad M x) / 2) := hZ.le
            gcongr
        _ = mass t q n p * Real.exp (F.card * Y + (P F).card *
            (5 + 2 * b ^ 2 * K + Real.log g / 2)) := by
            have : 1 / κ * (2 * b ^ 2 * g * (P F).card) = (P F).card * (2 * b ^ 2 * K) := by
              rw [hκdef]; field_simp
            rw [this, ← Real.exp_add, ← mul_assoc, ← Real.exp_add, mul_comm]
            congr 2; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hZ.le
            have h₄ : 0 ≤ 5 + 2 * b ^ 2 * K + Real.log g / 2 := by positivity
            have h₅ := mul_le_mul_of_nonneg_right (hP F) h₄
            rw [hX]; linarith
    have hsum := sum_sets (ι := Blocks t n) X
    rw [card_blocks] at hsum
    calc ∫ x in cube (Blocks t n), ∑ F ∈ (Finset.univ : Finset (Finset (Blocks t n))).erase ∅, term F x
        ≤ ∫ x, ∑ F ∈ (Finset.univ : Finset (Finset (Blocks t n))).erase ∅, term F x :=
          setIntegral_le_integral (integrable_finsetSum _ fun F _ => hti F)
            (Eventually.of_forall fun x => Finset.sum_nonneg fun F _ => hterm0 F x)
      _ = ∑ F ∈ (Finset.univ : Finset (Finset (Blocks t n))).erase ∅, ∫ x, term F x :=
          integral_finsetSum _ fun F _ => hti F
      _ ≤ ∑ F ∈ (Finset.univ : Finset (Finset (Blocks t n))).erase ∅,
            mass t q n p * Real.exp (F.card * X) := Finset.sum_le_sum fun F _ => hone F
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum hZ.le

/-- **The integral, with an explicit error.** -/
theorem integral_estimate (htq : t < q) : ∃ K A : ℝ, 1 ≤ K ∧ 1 ≤ A ∧
    ∀ (n k lam : ℕ) (z ρ C₀ : ℝ) (χ : ℝ → ℝ), Scheme t q n k (density t q n lam) z ρ C₀ →
      Cutoff (period' t q) (z * ρ / 8) C₀ χ → 2 * period' t q * (z * ρ / 8) < 1 →
      Divisible t q n lam →
      1 ≤ variance t q n lam * topIndex t q n →
      rest t q n k z ρ ≤ 1 →
      ‖(∫ x in period (Blocks t n), integrand t q n (density t q n lam) fun a => x a) -
          kernelSize t q n * (Complex.exp (logConst t q n k (density t q n lam) z) *
            mass t q n (density t q n lam))‖ ≤
        kernelSize t q n * (Real.exp (logConst t q n k (density t q n lam) z).re *
          mass t q n (density t q n lam) * relError t q n k (density t q n lam) z ρ K A) := by
  classical
  have hh := period'_pos htq
  have : NeZero (period' t q) := ⟨hh.ne'⟩
  obtain ⟨K₁, hK₁, H₁⟩ := gram_gap htq
  obtain ⟨K₂, hK₂, H₂⟩ := energy_lower htq (period'_dvd t q)
  set K := max K₁ K₂ with hKdef
  have hK : 1 ≤ K := hK₁.trans (le_max_left _ _)
  have hK0 : 0 < K := by linarith
  have hb : (0 : ℝ) < q.choose t := by exact_mod_cast Nat.choose_pos htq.le
  obtain ⟨KE, hKE, H₃⟩ := exists_enlarged htq (η := 1 / (4 * q.choose t * K)) (by positivity)
  refine ⟨K, KE * (5 + 2 * (q.choose t : ℝ) ^ 2 * K + 1) + 1, hK, by
    have : 0 ≤ KE * (5 + 2 * (q.choose t : ℝ) ^ 2 * K + 1) := by positivity
    linarith, ?_⟩
  intro n k lam z ρ C₀ χ S hχ hr hdiv hg1 hrest
  set p := density t q n lam with hp
  have hg1' : 1 ≤ p * (1 - p) * topIndex t q n := hg1
  have hn := S.hn
  have hz := S.z_pos
  have hρ := S.ρ_pos
  have hg := S.g_pos
  have hn2 : 2 * q ≤ n := by omega
  have hgap : ∀ x : Blocks t n → ℝ,
      p * (1 - p) * topIndex t q n / K * ∑ a, x a ^ 2 ≤ quad (gramMat t q n p) x := fun x => by
    refine le_trans ?_ (H₁ n hn2 p S.v_pos.le x)
    have h₁ : 0 ≤ ∑ a, x a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h₂ : p * (1 - p) * topIndex t q n / K ≤ p * (1 - p) * topIndex t q n / K₁ :=
      div_le_div_of_nonneg_left hg.le (by linarith) (le_max_left _ _)
    gcongr
  choose P hP₁ hP₂ hP₃ using H₃ n hn
  set r := z * ρ / 8 with hrdef
  have hr0 : 0 < r := by positivity
  set g := p * (1 - p) * topIndex t q n with hgdef
  set R := rest t q n k z ρ
  set C := logConst t q n k p z
  set Y := Real.log 2 + g * loss (q.choose t) (z * ρ / 4) (z * drift t q k z ρ) -
    ρ ^ 2 / (7680 * K) with hY
  obtain ⟨G, hGc, hG0, hGF, hGi⟩ := outer_mass S hK hKE.le hg1' hgap P hP₂ hP₃ (Y := Y)
  set f := moved (normalMap t q n k p z ρ) χ z (integrand t q n p) with hf
  have hI := integrand_differentiable t q n p
  have hsmall : z⁻¹ * (2 * r) < ρ / 2 := by
    have : z⁻¹ * (2 * r) = ρ / 4 := by rw [hrdef]; field_simp; norm_num
    rw [this]; linarith
  have hhR : (1 : ℝ) ≤ period' t q := by exact_mod_cast hh
  have hχ2 : ∀ x (m : ℤ), χ (x + m * (2 * Real.pi)) = χ x := fun x m => by
    have := hχ.period x (m * period' t q)
    have e : ((m * period' t q : ℤ) : ℝ) * (2 * Real.pi / period' t q) = m * (2 * Real.pi) := by
      push_cast; field_simp
    rwa [e] at this
  have e₁ : ∫ x in period (Blocks t n), f x =
      ∫ x in period (Blocks t n), integrand t q n p fun a => x a :=
    integral_moved hI (integrand_periodic htq hn2) hz (by positivity) hχ.smooth hχ.small hsmall
      hχ2 S.C_nonneg hχ.deriv_le S.normal.diff
  have hfc : Continuous f := moved_continuous hI hz (by positivity) hχ.smooth hχ.small hsmall
    S.normal.diff
  have key := integral_cut (h := period' t q) (r := r) (q := q)
    (f := f) (G := fun x => Real.exp (C.re + R) * G x)
    (moved_periodic _ hh hχ htq hn2) (moved_peak _ hχ htq hn2 hdiv) hfc (continuous_const.mul hGc)
    (by linarith) (fun x => mul_nonneg (Real.exp_pos _).le (hG0 x)) (fun x hx hmin hne => by
      have h₁ := H₂ n hn2 x r hr0.le (by nlinarith) hmin _ (hP₁ (large r x))
      have h₂ := moved_gauss S hχ hx hK₂ (hP₁ (large r x)) h₁
      refine h₂.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hGF _ hne x)) (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have h₃ : ρ ^ 2 / (7680 * K) ≤ ρ ^ 2 / (7680 * K₂) := by
        gcongr; exact le_max_right _ _
      have h₄ : (0 : ℝ) ≤ (large r x).card := Nat.cast_nonneg _
      have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
      rw [hY]
      nlinarith)
  rw [card_peaks_real htq hn2 (period'_dvd t q), e₁] at key
  have hks : (0 : ℝ) ≤ kernelSize t q n :=
    Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
  have hrπ : r < Real.pi := by nlinarith [Real.pi_gt_three]
  have cen := center_estimate S hχ hK hgap hrπ hrest
  rw [card_peaks_complex htq hn2 (period'_dvd t q)] at key
  rw [integral_const_mul] at key
  set Z := mass t q n p
  set B := ∫ x in cube (Blocks t n), (if large r x = ∅ then f x else 0)
  set I₀ := ∫ x in period (Blocks t n), integrand t q n p fun a => x a
  have hZ : 0 < Z := gauss_pos (gram_posDef (div_pos hg hK0) hgap)
  have split : I₀ - kernelSize t q n * (Complex.exp C * Z) =
      (I₀ - kernelSize t q n * B) + kernelSize t q n * (B - Complex.exp C * Z) := by ring
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hks]
  have hcost : Y + KE * (5 + 2 * (q.choose t : ℝ) ^ 2 * K + Real.log g / 2) ≤
      cost t q n k p z ρ K (KE * (5 + 2 * (q.choose t : ℝ) ^ 2 * K + 1) + 1) := by
    have hlog : 0 ≤ Real.log g := Real.log_nonneg hg1'
    rw [cost, hY]
    have h₁ : 0 ≤ KE * (5 + 2 * (q.choose t : ℝ) ^ 2 * K) * Real.log g := by positivity
    have h₂ : 0 ≤ KE * Real.log g := by positivity
    nlinarith
  calc _ ≤ kernelSize t q n * (Real.exp (C.re + R) * ∫ x in cube (Blocks t n), G x) +
        kernelSize t q n * (Real.exp C.re * Z * (2 * R + n.choose t *
          Real.exp (1 / 2 - ρ ^ 2 / (256 * K)))) := by gcongr
    _ ≤ kernelSize t q n * (Real.exp (C.re + R) * (Z * (Real.exp (n.choose t * Real.exp
          (cost t q n k p z ρ K (KE * (5 + 2 * (q.choose t : ℝ) ^ 2 * K + 1) + 1))) - 1))) +
        kernelSize t q n * (Real.exp C.re * Z * (2 * R + n.choose t *
          Real.exp (1 / 2 - ρ ^ 2 / (256 * K)))) := by
        gcongr
        refine hGi.trans ?_
        gcongr
    _ = _ := by rw [relError, Real.exp_add]; ring

end

end DesignCount
