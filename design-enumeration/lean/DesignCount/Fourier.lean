module

public import DesignCount.Gram

@[expose] public section

/-!
# The number of designs as an integral

Choose every block independently with probability `p = lam / d`. All designs of index `lam`
have the same probability, and the probability that all degrees are `lam` is an integral over
a torus. The result is the exact identity `fourier`.
-/

namespace DesignCount

open Finset MeasureTheory

noncomputable section

variable {t q n lam : ℕ}

/-- One period in every coordinate. -/
def period (ι : Type*) : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ico 0 (2 * Real.pi)

/-- The characteristic function of a centred Bernoulli variable of mean `p`. -/
def phi (p : ℝ) (u : ℂ) : ℂ :=
  p * Complex.exp (Complex.I * ((1 - p) * u)) + (1 - p) * Complex.exp (Complex.I * (-p * u))

/-- The sum of the coordinates of the `t`-sets inside a block. -/
def lineSum (z : Blocks t n → ℂ) (B : Blocks q n) : ℂ := ∑ a, if a.1 ⊆ B.1 then z a else 0

/-- The integrand. -/
def integrand (t q n : ℕ) (p : ℝ) (z : Blocks t n → ℂ) : ℂ :=
  ∏ B : Blocks q n, phi p (lineSum z B)

/-- Degree of a `t`-set in a family of blocks. -/
def degree (F : Finset (Blocks q n)) (a : Blocks t n) : ℕ := (F.filter fun B => a.1 ⊆ B.1).card

theorem count_blocks (t q n lam : ℕ) : count t q n lam =
    ((univ : Finset (Finset (Blocks q n))).filter fun F =>
      ∀ a : Blocks t n, degree F a = lam).card := by
  classical
  rw [count, Fintype.card_subtype]
  symm
  refine card_bij (fun F _ => F.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro F hF
    have hF := (mem_filter.mp hF).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro B hB
      obtain ⟨C, -, rfl⟩ := mem_map.mp hB
      exact C.2
    · intro T hT
      rw [filter_map, card_map]
      exact hF ⟨T, hT⟩
  · exact fun F _ F' _ h => map_injective _ h
  · intro F hF
    obtain ⟨hq, ht⟩ := (mem_filter.mp hF).2
    have he : (univ.filter fun B : Blocks q n => B.1 ∈ F).map (Function.Embedding.subtype _) =
        F := by
      ext B
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
      exact ⟨fun ⟨C, hC, h⟩ => h ▸ hC, fun h => ⟨⟨B, hq B h⟩, h, rfl⟩⟩
    refine ⟨univ.filter fun B : Blocks q n => B.1 ∈ F, ?_, he⟩
    refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
    have h := ht a.1 a.2
    rw [← he, filter_map, card_map] at h
    exact h

/-- Every `t`-set lies in `d` blocks. -/
theorem degree_univ (htq : t ≤ q) (a : Blocks t n) :
    degree (univ : Finset (Blocks q n)) a = topIndex t q n := by
  have h := card_between (subset_univ a.1) (t := q) (by rw [a.2]; exact htq)
  rw [card_univ, Fintype.card_fin, a.2] at h
  rw [topIndex, ← h, degree]
  refine card_bij (fun B _ => B.1) ?_ (fun B _ C _ h => Subtype.ext h) ?_
  · intro B hB
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, B.2⟩, (mem_filter.mp hB).2⟩
  · intro B hB
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hB
    exact ⟨⟨B, (mem_powersetCard.mp h₁).2⟩, mem_filter.mpr ⟨mem_univ _, h₂⟩, rfl⟩

/-- Double counting of pairs. -/
theorem sum_degree (F : Finset (Blocks q n)) :
    ∑ a : Blocks t n, degree F a = F.card * q.choose t := by
  simp only [degree, card_filter]
  rw [sum_comm, sum_const_nat]
  intro B _
  rw [← card_filter]
  have h := card_powersetCard t B.1
  rw [B.2] at h
  rw [← h]
  refine card_bij (fun a _ => a.1) ?_ (fun a _ c _ h => Subtype.ext h) ?_
  · exact fun a ha => mem_powersetCard.mpr ⟨(mem_filter.mp ha).2, a.2⟩
  · intro a ha
    obtain ⟨h₁, h₂⟩ := mem_powersetCard.mp ha
    exact ⟨⟨a, h₂⟩, mem_filter.mpr ⟨mem_univ _, h₁⟩, rfl⟩

/-- Integral of a character over one period. -/
theorem integral_wave (k : ℤ) :
    (∫ x in Set.Ico 0 (2 * Real.pi), Complex.exp (Complex.I * (k * x))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity)]
  split_ifs with h
  · subst h; simp
  · have hc : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    simp_rw [← mul_assoc]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * k * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; ring⟩
    rw [this]
    simp

/-- Integral of a character over the torus. -/
theorem integral_waves {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    (∫ x in period ι, Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (x a : ℂ))) =
      if ∀ a, k a = 0 then (2 * Real.pi : ℂ) ^ Fintype.card ι else 0 := by
  have h : ∀ x : ι → ℝ, Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (x a : ℂ)) =
      ∏ a, Complex.exp (Complex.I * ((k a : ℂ) * (x a : ℂ))) := fun x => by
    rw [mul_sum, Complex.exp_sum]
  simp_rw [h]
  rw [period, volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun (a : ι) (x : ℝ) => Complex.exp (Complex.I * (k a * x)))]
  simp_rw [integral_wave]
  split_ifs with h
  · rw [prod_congr rfl fun a _ => if_pos (h a), prod_const, card_univ]
  · push Not at h
    obtain ⟨a, ha⟩ := h
    exact prod_eq_zero (mem_univ a) (if_neg ha)

/-- Expansion of the integrand over all families of blocks. -/
theorem integrand_expand (htq : t ≤ q) (hd : 0 < topIndex t q n) (z : Blocks t n → ℂ) :
    integrand t q n (density t q n lam) z =
      ∑ F : Finset (Blocks q n), (density t q n lam : ℂ) ^ F.card *
        (1 - density t q n lam : ℂ) ^ (Fintype.card (Blocks q n) - F.card) *
        Complex.exp (Complex.I * ∑ a, (((degree F a : ℤ) - lam : ℤ) : ℂ) * z a) := by
  classical
  set p := density t q n lam with hp
  have hpd : (p : ℂ) * topIndex t q n = lam := by
    rw [hp, density]
    push_cast
    exact div_mul_cancel₀ _ (by exact_mod_cast hd.ne')
  simp only [integrand, phi]
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun F _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, ← Complex.exp_sum,
    ← Complex.exp_sum, card_sdiff_of_subset (subset_univ F), card_univ]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  rw [← mul_sum (s := F), ← mul_sum (s := univ \ F), ← mul_add]
  congr 1
  have h₁ : ∑ B ∈ F, (1 - (p : ℂ)) * lineSum z B + ∑ B ∈ univ \ F, -(p : ℂ) * lineSum z B =
      ∑ B ∈ F, lineSum z B - p * ∑ B : Blocks q n, lineSum z B := by
    rw [← sum_sdiff (subset_univ F), mul_add, mul_sum, mul_sum]
    simp only [neg_mul, sum_neg_distrib, sub_mul, one_mul, sum_sub_distrib]
    ring
  have h₂ : ∀ F : Finset (Blocks q n), ∑ B ∈ F, lineSum z B =
      ∑ a : Blocks t n, (degree F a : ℂ) * z a := fun F => by
    simp only [lineSum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, degree]
  rw [h₁, h₂, h₂, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [degree_univ htq, ← mul_assoc, hpd]
  push_cast
  ring

/-- All designs have the same weight. -/
theorem weight_design (htq : t ≤ q) (hq : q ≤ n) (h₀ : 0 < lam) (h₁ : lam < topIndex t q n)
    {F : Finset (Blocks q n)} (hF : ∀ a : Blocks t n, degree F a = lam) :
    density t q n lam ^ F.card *
        (1 - density t q n lam) ^ (Fintype.card (Blocks q n) - F.card) =
      Real.exp (-(n.choose q * Real.binEntropy (density t q n lam))) := by
  have hd : (0 : ℝ) < topIndex t q n := by exact_mod_cast h₀.trans h₁
  have hp : 0 < density t q n lam := div_pos (by exact_mod_cast h₀) hd
  have hp' : 0 < 1 - density t q n lam := by
    rw [sub_pos, density, div_lt_one hd]
    exact_mod_cast h₁
  have e₁ := sum_degree (t := t) F
  have e₂ := sum_degree (t := t) (univ : Finset (Blocks q n))
  simp only [hF, degree_univ htq, sum_const, smul_eq_mul, card_univ] at e₁ e₂
  rw [card_blocks q n] at e₂ ⊢
  have hb : (0 : ℝ) < q.choose t := by exact_mod_cast Nat.choose_pos htq
  have hc : (F.card : ℝ) = density t q n lam * n.choose q := by
    have e₁' : (Fintype.card (Blocks t n) : ℝ) * lam = F.card * q.choose t := by
      exact_mod_cast e₁
    have e₂' : (Fintype.card (Blocks t n) : ℝ) * topIndex t q n =
        n.choose q * q.choose t := by exact_mod_cast e₂
    rw [density, div_mul_eq_mul_div, eq_div_iff hd.ne']
    apply mul_right_cancel₀ hb.ne'
    linear_combination (-(topIndex t q n : ℝ)) * e₁' + (lam : ℝ) * e₂'
  have hle : F.card ≤ n.choose q := by
    have := card_le_univ F
    rwa [card_blocks] at this
  rw [← Real.exp_log (pow_pos hp _), ← Real.exp_log (pow_pos hp' _), ← Real.exp_add,
    Real.log_pow, Real.log_pow, Nat.cast_sub hle, hc,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  congr 1
  ring

theorem wave_integrable {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    IntegrableOn (fun x : ι → ℝ => Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (x a : ℂ))) (period ι) := by
  have hc : Continuous fun x : ι → ℝ => Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (x a : ℂ)) := by
    fun_prop
  refine (hc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).mono_set ?_
  exact Set.pi_mono fun _ _ => Set.Ico_subset_Icc_self

/-- **Fourier inversion.** -/
theorem fourier (htq : t ≤ q) (hq : q ≤ n) (h₀ : 0 < lam) (h₁ : lam < topIndex t q n) :
    (∫ x in period (Blocks t n), integrand t q n (density t q n lam) fun a => x a) =
      ((2 * Real.pi) ^ n.choose t * count t q n lam *
        Real.exp (-(n.choose q * Real.binEntropy (density t q n lam))) : ℝ) := by
  classical
  simp_rw [integrand_expand htq (h₀.trans h₁)]
  rw [integral_finsetSum _ fun F _ => (wave_integrable _).const_mul _]
  simp_rw [integral_const_mul, integral_waves]
  simp only [mul_ite, mul_zero]
  rw [← sum_filter]
  have h : ∀ F ∈ (univ : Finset (Finset (Blocks q n))).filter (fun F =>
      ∀ a : Blocks t n, (degree F a : ℤ) - lam = 0),
      (density t q n lam : ℂ) ^ F.card *
        (1 - density t q n lam : ℂ) ^ (Fintype.card (Blocks q n) - F.card) *
        (2 * Real.pi : ℂ) ^ Fintype.card (Blocks t n) =
      ((Real.exp (-(n.choose q * Real.binEntropy (density t q n lam))) *
        (2 * Real.pi) ^ n.choose t : ℝ) : ℂ) := fun F hF => by
    have hF' : ∀ a : Blocks t n, degree F a = lam := fun a => by
      have := (mem_filter.mp hF).2 a
      omega
    rw [← weight_design htq hq h₀ h₁ hF', card_blocks t n]
    push_cast
    ring
  rw [sum_congr rfl h, sum_const, count_blocks, nsmul_eq_mul]
  have hs : (univ : Finset (Finset (Blocks q n))).filter (fun F =>
      ∀ a : Blocks t n, (degree F a : ℤ) - lam = 0) =
      univ.filter fun F => ∀ a : Blocks t n, degree F a = lam := by
    refine filter_congr fun F _ => forall_congr' fun a => ?_
    omega
  rw [hs]
  push_cast
  ring

end

end DesignCount
