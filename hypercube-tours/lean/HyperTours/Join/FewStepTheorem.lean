module

public import HyperTours.Join.FewStepMain

/-!
# `FewStep` (article, Lemma 7.2)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace HyperTours
namespace Join

open Tours

/-- Few words have a level below a third of the length. -/
lemma card_low (b : ℕ) :
    (#(univ.filter fun y : Cube b => 3 * level y < b) : ℝ) ≤ (19 / 10) ^ b := by
  set c : ℝ := 5 / 4 with hc
  have h1 : ∑ y : Cube b, (1 / 2 : ℝ) ^ level y = (3 / 2) ^ b := by
    have h := Fintype.prod_sum (κ := fun _ : Fin b => Bool)
      (fun (_ : Fin b) (v : Bool) => if v then (1 / 2 : ℝ) else 1)
    have e1 : ∑ v : Bool, (if v then (1 / 2 : ℝ) else 1) = 3 / 2 := by
      rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true]; norm_num
    rw [prod_const, card_univ, Fintype.card_fin, e1] at h
    rw [h]
    refine sum_congr rfl fun y _ => ?_
    unfold level
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  have hc3 : (2:ℝ) ≤ c ^ 3 + 1 / 16 := by rw [hc]; norm_num
  have two13 : ∃ t : ℝ, 1 ≤ t ∧ t ^ 3 = 2 ∧ t * (3 / 2) ≤ 19 / 10 := by
    refine ⟨(2:ℝ) ^ ((3:ℝ)⁻¹), Real.one_le_rpow one_le_two (by norm_num), ?_, ?_⟩
    · exact_mod_cast Real.rpow_inv_natCast_pow (n := 3) zero_le_two three_ne_zero
    · have h3 : ((2:ℝ) ^ ((3:ℝ)⁻¹)) ^ 3 = 2 := by
        exact_mod_cast Real.rpow_inv_natCast_pow (n := 3) zero_le_two three_ne_zero
      have h0 : (0:ℝ) ≤ (2:ℝ) ^ ((3:ℝ)⁻¹) := by positivity
      by_contra h
      have h4 : (19 / 15 : ℝ) < (2:ℝ) ^ ((3:ℝ)⁻¹) := by linarith [not_le.1 h]
      have h5 := pow_lt_pow_left₀ h4 (by norm_num) three_ne_zero
      rw [h3] at h5
      norm_num at h5
  obtain ⟨t, t1, t3, t32⟩ := two13
  have each : ∀ y ∈ univ.filter (fun y : Cube b => 3 * level y < b),
      (1:ℝ) ≤ t ^ b * (1 / 2) ^ level y := by
    intro y hy
    have h := (mem_filter.1 hy).2
    have h2 : t ^ (3 * level y) = 2 ^ level y := by rw [pow_mul, t3]
    have h4 : (2:ℝ) ^ level y ≤ t ^ b := h2 ▸ pow_le_pow_right₀ t1 h.le
    have h5 := mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ (1 / 2) ^ level y by positivity)
    rwa [← mul_pow, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_pow] at h5
  have h2 := card_nsmul_le_sum (univ.filter fun y : Cube b => 3 * level y < b)
    (fun y => t ^ b * (1 / 2 : ℝ) ^ level y) 1 each
  rw [nsmul_eq_mul, mul_one] at h2
  refine h2.trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
  rw [← mul_sum, h1, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) t32 b

theorem fewStep : FewStep := by
  intro layers contacts' _ s μ hs hμ ε hε
  obtain ⟨P, hP⟩ := exists_params hs
  have hρ0 := hP.ρ0
  have hρ1 := hP.ρ1
  have hτ := hP.τ1
  have ha := hP.a1
  obtain ⟨CL, hCL⟩ := layers s μ P hs hP hμ (ε / 2) (half_pos hε)
  set C0 := max CL 0 with hC0
  set β := beta s μ + ε / 2 with hβ
  set bD : ℕ → ℕ := fun D => ⌊(D : ℝ) ^ (1 - P.ρ)⌋₊ with hbD
  set dD : ℕ → ℕ := fun D => D - bD D with hdD
  set w : ℕ → ℝ := fun d => (d : ℝ) ^ (1 / s) * P.h1 d ^ (1 / s) / P.ℓ d with hw
  set η : ℕ → ℝ := fun D => (C0 * (dD D : ℝ) ^ (-(P.a / s))
    + 2 * P.h1 (dD D) ^ (P.a / s) / P.ℓ (dD D)) * (D : ℝ) ^ (1 / s) with hη
  -- the sizes
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have half : ∀ᶠ D : ℕ in atTop, bD D ≤ D ∧ (D : ℝ) / 2 ≤ dD D ∧ (dD D : ℝ) ≤ D := by
    filter_upwards [cast.eventually (ev_neg (e := -P.ρ) (C := 2) (by linarith)),
      eventually_ge_atTop 1] with D h1 h2
    have D0 : (0:ℝ) < D := by exact_mod_cast h2
    have h3 : (bD D : ℝ) ≤ (D : ℝ) ^ (1 - P.ρ) := Nat.floor_le (by positivity)
    have h4 : (D : ℝ) ^ (1 - P.ρ) = D * (D : ℝ) ^ (-P.ρ) := by
      rw [sub_eq_add_neg, Real.rpow_add D0, Real.rpow_one]
    have h5 : (bD D : ℝ) ≤ D / 2 := by
      have := mul_le_mul_of_nonneg_left h1 D0.le
      rw [mul_one] at this
      nlinarith
    have h6 : bD D ≤ D := by
      have : (bD D : ℝ) ≤ D := by linarith
      exact_mod_cast this
    have h7 : (dD D : ℝ) = D - bD D := by simp only [hdD]; rw [Nat.cast_sub h6]
    have : (0:ℝ) ≤ bD D := Nat.cast_nonneg _
    exact ⟨h6, by linarith, by linarith⟩
  have dtop : Tendsto dD atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    refine tendsto_atTop_mono' atTop (f₁ := fun D : ℕ => (D : ℝ) / 2) ?_
      (cast.atTop_div_const two_pos)
    filter_upwards [half] with D h using h.2.1
  have ratio : Tendsto (fun D : ℕ => (D : ℝ) / dD D) atTop (𝓝 1) := by
    have h1 : Tendsto (fun D : ℕ => (bD D : ℝ) / D) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun D => by positivity) ?_
        ((tendsto_rpow_neg_atTop hρ0).comp cast)
      filter_upwards [eventually_ge_atTop 1] with D hD
      have D0 : (0:ℝ) < D := by exact_mod_cast hD
      have h3 : (bD D : ℝ) ≤ (D : ℝ) ^ (1 - P.ρ) := Nat.floor_le (by positivity)
      have h4 : (D : ℝ) ^ (1 - P.ρ) = (D : ℝ) ^ (-P.ρ) * D := by
        rw [sub_eq_neg_add, Real.rpow_add D0, Real.rpow_one]
      simp only [Function.comp_apply]
      rw [div_le_iff₀ D0, ← h4]; exact h3
    have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub h1
    rw [sub_zero] at h2
    have h3 := h2.inv₀ one_ne_zero
    rw [inv_one] at h3
    refine h3.congr' ?_
    filter_upwards [half, eventually_ge_atTop 1] with D h hD
    have D0 : (D : ℝ) ≠ 0 := by
      have : (0:ℝ) < D := by exact_mod_cast hD
      exact this.ne'
    have h7 : (dD D : ℝ) = D - bD D := by simp only [hdD]; rw [Nat.cast_sub h.1]
    rw [h7, one_sub_div D0, inv_div]
  have rs : Tendsto (fun D : ℕ => ((D : ℝ) / dD D) ^ (1 / s)) atTop (𝓝 1) := by
    have := ratio.rpow_const (p := 1 / s) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at this
  have big : ∀ᶠ d : ℕ in atTop, 1 ≤ (d:ℝ) ∧ 2 ≤ (d:ℝ) ^ (1 - P.ρ) := by
    filter_upwards [cast.eventually (ev_pos (e := 1 - P.ρ) (C := 2) (by linarith)),
      eventually_ge_atTop 1] with d h1 h2
    exact ⟨by exact_mod_cast h2, h1⟩
  have lbig : ∀ d : ℕ, 2 ≤ (d:ℝ) ^ (1 - P.ρ) → (d:ℝ) ^ (1 - P.ρ) / 2 ≤ P.ℓ d ∧ 0 < P.ℓ d := by
    intro d h
    have h1 : (d:ℝ) ^ (1 - P.ρ) < P.ℓ d + 1 := Nat.lt_floor_add_one _
    have h2 : (d:ℝ) ^ (1 - P.ρ) / 2 ≤ P.ℓ d := by linarith
    refine ⟨h2, ?_⟩
    have : (0:ℝ) < P.ℓ d := by linarith
    exact_mod_cast this
  have h1nn : ∀ d : ℕ, 0 ≤ P.h1 d := fun d => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have wt0 : Tendsto w atTop (𝓝 0) := by
    have he : 2 * P.ρ / s - 1 + P.ρ < 0 := by
      have h1 := hP.ρs
      rw [lt_div_iff₀ (by positivity)] at h1
      have h2 : P.ρ / s < 1 / 8 := by
        rw [div_lt_iff₀ hs]; nlinarith
      have e : 2 * P.ρ / s = 2 * (P.ρ / s) := by ring
      linarith
    have lim : Tendsto (fun d : ℕ => 2 * (d:ℝ) ^ (2 * P.ρ / s - 1 + P.ρ)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (neg_pos.2 he)).comp cast).const_mul (2:ℝ)
      simpa only [neg_neg, mul_zero, Function.comp_def] using this
    refine squeeze_zero' (Eventually.of_forall fun d => ?_) ?_ lim
    · simp only [hw]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (h1nn d) _)) (Nat.cast_nonneg _)
    filter_upwards [big] with d hd
    have x0 : (0:ℝ) < d := by linarith [hd.1]
    have h2 := (lbig d hd.2).1
    have h3 : (d:ℝ) ^ (1 / s) * P.h1 d ^ (1 / s) = (d:ℝ) ^ (2 * P.ρ / s) := by
      unfold Params.h1
      rw [← Real.rpow_mul x0.le, ← Real.rpow_add x0]; ring_nf
    simp only [hw]
    rw [h3]
    have h4 : (0:ℝ) < (d:ℝ) ^ (1 - P.ρ) := Real.rpow_pos_of_pos x0 _
    refine (div_le_div_of_nonneg_left (Real.rpow_nonneg x0.le _) (half_pos h4) h2).trans
      (le_of_eq ?_)
    have h5 : (d:ℝ) ^ (2 * P.ρ / s - 1 + P.ρ) * (d:ℝ) ^ (1 - P.ρ) = (d:ℝ) ^ (2 * P.ρ / s) := by
      rw [← Real.rpow_add x0]; ring_nf
    rw [div_eq_iff (half_pos h4).ne', ← h5]; ring
  have η0 : Tendsto η atTop (𝓝 0) := by
    have lim : Tendsto (fun D : ℕ => ((D : ℝ) / dD D) ^ (1 / s)
        * (C0 * (dD D : ℝ) ^ (-((P.a - 1) / s)) + 2 * w (dD D))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ => (d:ℝ) ^ (-((P.a - 1) / s))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (div_pos (by linarith) hs)).comp cast
      have := rs.mul (((h1.comp dtop).const_mul C0).add ((wt0.comp dtop).const_mul 2))
      simpa only [mul_zero, add_zero, one_mul, Function.comp_def] using this
    refine squeeze_zero' (Eventually.of_forall fun D => ?_) ?_ lim
    · simp only [hη]
      refine mul_nonneg (add_nonneg (mul_nonneg (le_max_right _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (div_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg (h1nn _) _)) (Nat.cast_nonneg _)))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    filter_upwards [dtop.eventually big, half, eventually_ge_atTop 1] with D hd h hD
    set x : ℝ := (dD D : ℝ) with hx
    have x0 : (0:ℝ) < x := by linarith [hd.1]
    have D0 : (0:ℝ) < D := by exact_mod_cast hD
    have hsplit : (D:ℝ) ^ (1 / s) = ((D:ℝ) / x) ^ (1 / s) * x ^ (1 / s) := by
      rw [← Real.mul_rpow (div_nonneg D0.le x0.le) x0.le, div_mul_cancel₀ _ x0.ne']
    have e1 : x ^ (-(P.a / s)) * x ^ (1 / s) = x ^ (-((P.a - 1) / s)) := by
      rw [← Real.rpow_add x0]; ring_nf
    have hh1 : P.h1 (dD D) ≤ 1 := by
      unfold Params.h1
      exact Real.rpow_le_one_of_one_le_of_nonpos hd.1 (by linarith)
    have hh0 : 0 < P.h1 (dD D) := Real.rpow_pos_of_pos x0 _
    have e2 : P.h1 (dD D) ^ (P.a / s) ≤ P.h1 (dD D) ^ (1 / s) :=
      Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (div_le_div_of_nonneg_right ha.le hs.le)
    have e3 : 2 * P.h1 (dD D) ^ (P.a / s) / P.ℓ (dD D) * x ^ (1 / s) ≤ 2 * w (dD D) := by
      have : 2 * w (dD D)
          = 2 * P.h1 (dD D) ^ (1 / s) / P.ℓ (dD D) * x ^ (1 / s) := by
        simp only [hw, ← hx]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left e2 zero_le_two) (Nat.cast_nonneg _))
        (Real.rpow_nonneg x0.le _)
    simp only [hη, ← hx]
    rw [hsplit, ← e1]
    have e4 : (C0 * x ^ (-(P.a / s)) + 2 * P.h1 (dD D) ^ (P.a / s) / P.ℓ (dD D))
          * (((D:ℝ) / x) ^ (1 / s) * x ^ (1 / s))
        = ((D:ℝ) / x) ^ (1 / s) * (C0 * (x ^ (-(P.a / s)) * x ^ (1 / s))
          + 2 * P.h1 (dD D) ^ (P.a / s) / P.ℓ (dD D) * x ^ (1 / s)) := by ring
    rw [e4]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl e3)
      (Real.rpow_nonneg (div_nonneg D0.le x0.le) _)
  refine ⟨P.τ, P.a, 10, η, hτ, hP.τs, ha, by norm_num, η0, ?_⟩
  -- the eventual conditions
  have weights : ∀ᶠ D : ℕ in atTop,
      ((D : ℝ) / dD D) ^ (1 / s) * (β + 2 * w (dD D)) ≤ beta s μ + 2 * ε := by
    have := rs.mul (((wt0.comp dtop).const_mul 2).const_add β)
    simp only [mul_zero, add_zero, one_mul, Function.comp_def] at this
    exact this.eventually_le_const (by rw [hβ]; linarith)
  have E3 : ∀ᶠ d : ℕ in atTop, ∀ R, Admissible P d R →
      (1:ℝ) / 2 ≤ (marks d).real {Z | (gset P s β C0 R Z).Nonempty} := by
    filter_upwards [hCL (1 / 2) (by norm_num)] with d hd R hR
    have h1 := hd R hR
    set bad := {Y : Sym2 (Cube d) → ℝ | ¬∃ M, GoodFactor P d R Y M ∧
      ∑ e ∈ M \ R, wt s d Y e ≤ (beta s μ + ε / 2) * 2 ^ d ∧
      ∑ e ∈ M \ R, wt s d Y e ^ P.a ≤ CL * 2 ^ d} with hbad
    have h2 : Set.univ ⊆ bad ∪ {Z | (gset P s β C0 R Z).Nonempty} := by
      intro Z _
      by_cases h : Z ∈ bad
      · exact Or.inl h
      · obtain ⟨M, m1, m2, m3⟩ := not_not.1 h
        refine Or.inr ⟨M, (mem_gset P s β C0).2 ⟨m1, m2, m3.trans ?_⟩⟩
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h3 := (measureReal_mono (μ := marks d) h2).trans (measureReal_union_le _ _)
    rw [probReal_univ] at h3
    linarith
  have E5 : ∀ᶠ d : ℕ in atTop, (d:ℝ) ^ (P.τ + 2) * Real.exp (-(1/40) * (d:ℝ) ^ (1 - P.ρ)) ≤ 1 := by
    filter_upwards [cast.eventually (ev_exp (k := P.τ + 2) (c := 1/40) (e := 1 - P.ρ) (C := 1)
      (by norm_num) (by linarith))] with d h
    rwa [one_mul] at h
  have E6 : ∀ᶠ d : ℕ in atTop, (2:ℝ) ^ P.τ ≤ (d:ℝ) ^ 2 ∧ (2 * (d:ℝ)) ^ P.τ ≤ 2 ^ d := by
    filter_upwards [cast.eventually (ev_pos (e := 1) (C := (2:ℝ) ^ P.τ) one_pos),
      cast.eventually (ev_exp (k := P.τ) (c := Real.log 2) (e := 1) (C := (2:ℝ) ^ P.τ)
        (Real.log_pos one_lt_two) one_pos), eventually_ge_atTop 1] with d h1 h2 h3
    have x1 : (1:ℝ) ≤ d := by exact_mod_cast h3
    rw [Real.rpow_one] at h1 h2
    refine ⟨h1.trans (le_self_pow₀ x1 two_ne_zero), ?_⟩
    have h4 : Real.exp (-Real.log 2 * d) = ((2:ℝ) ^ d)⁻¹ := by
      rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
    rw [h4, ← Real.mul_rpow zero_le_two (Nat.cast_nonneg _), ← div_eq_mul_inv,
      div_le_one (by positivity)] at h2
    exact h2
  filter_upwards [half, weights, dtop.eventually big, dtop.eventually (hasSel_eventually P hs hP),
    dtop.eventually E3, dtop.eventually E5, dtop.eventually E6, eventually_ge_atTop 1]
    with D h hwt hbig hsel hgood h5 h6 hD
  set d := dD D with hd
  set b := bD D with hb
  have e : d + b = D := by
    have : d = D - b := rfl
    have := h.1
    omega
  set x : ℝ := (d : ℝ) with hx
  have x0 : (0:ℝ) < x := by linarith [hbig.1]
  have D0 : (0:ℝ) < D := by exact_mod_cast hD
  have bup : (b:ℝ) ≤ (D:ℝ) ^ (1 - P.ρ) := Nat.floor_le (by positivity)
  have blo : (D:ℝ) ^ (1 - P.ρ) < b + 1 := Nat.lt_floor_add_one _
  have Dx : (D:ℝ) ≤ 2 * x := by linarith [h.2.1]
  have b1 : x ^ (1 - P.ρ) / 2 ≤ b := by
    have := Real.rpow_le_rpow x0.le h.2.2 (show 0 ≤ 1 - P.ρ by linarith)
    linarith [hbig.2]
  have b2 : (b:ℝ) ≤ 2 * x ^ (1 - P.ρ) := by
    refine bup.trans ((Real.rpow_le_rpow D0.le Dx (by linarith)).trans ?_)
    rw [Real.mul_rpow zero_le_two x0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg x0.le _)
    have := Real.rpow_le_rpow_of_exponent_le one_le_two (show 1 - P.ρ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hℓ := (lbig d hbig.2).2
  set F : ℕ → Prop := fun n => ENNReal.ofReal (Real.exp (-10 * 2 ^ D * (D : ℝ) ^ (-P.τ))) ≤
    marks n {Y | ∃ M, IsTwoFactor (Q n) M ∧
      (numCycles M : ℝ) ≤ 10 * 2 ^ D * (D : ℝ) ^ (-P.τ) ∧
      ∑ e ∈ M, max (Y e) 0 ^ (1 / s) ≤ (beta s μ + 2 * ε) * 2 ^ D * (D : ℝ) ^ (-(1 / s)) ∧
      ∑ e ∈ M, max (Y e) 0 ^ (P.a / s) ≤ η D * 2 ^ D * (D : ℝ) ^ (-(1 / s))} with hF
  suffices F (d + b) by
    rw [e] at this; simpa only [hF] using this
  simp only [hF]
  have U : (2:ℝ) ^ D = 2 ^ b * 2 ^ d := by rw [← e, pow_add, mul_comm]
  refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 ?_
  change _ ≤ (marks (d + b)).real _
  have prob := Ev_prob (d := d) (b := b) P s β C0 (hsel b b1 b2) hgood
  have pexp : Real.exp (-10 * 2 ^ D * (D : ℝ) ^ (-P.τ)) ≤ (1 / 2 : ℝ) ^ (2 ^ b + (b + 1)) := by
    have h1 : (1 / 2 : ℝ) ^ (2 ^ b + (b + 1))
        = Real.exp (-(((2 ^ b + (b + 1) : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
    rw [h1]
    refine Real.exp_le_exp.2 ?_
    have h2 : ((2 ^ b + (b + 1) : ℕ) : ℝ) ≤ 3 * 2 ^ b := by
      have h3 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
      have h4 : 2 ^ b + (b + 1) ≤ 3 * 2 ^ b := by omega
      exact_mod_cast h4
    have h3 : (2:ℝ) ^ b ≤ 2 ^ D * (D : ℝ) ^ (-P.τ) := by
      rw [U, Real.rpow_neg D0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos D0 _)]
      exact mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow D0.le Dx (by linarith)).trans h6.2) (by positivity)
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos two_pos
      linarith
    have h5' : ((2 ^ b + (b + 1) : ℕ) : ℝ) * Real.log 2 ≤ 3 * 2 ^ b := by
      have := mul_le_mul h2 h4 (Real.log_nonneg one_le_two) (by positivity)
      rwa [mul_one] at this
    have h6' : (0:ℝ) ≤ 2 ^ b := by positivity
    have e1 : -10 * 2 ^ D * (D : ℝ) ^ (-P.τ) = -(10 * (2 ^ D * (D : ℝ) ^ (-P.τ))) := by ring
    rw [e1]
    linarith
  refine pexp.trans (prob.trans (measureReal_mono fun Y hY => ?_))
  obtain ⟨M, m1, m2, m3⟩ := factor_of_Ev P s β C0 hℓ hY
  refine ⟨M, m1, ?_, ?_, ?_⟩
  · -- the number of cycles
    refine m2.trans ?_
    set z := x ^ (-P.τ - 2) with hz
    have z0 : 0 ≤ z := Real.rpow_nonneg x0.le _
    have low : (#(univ.filter fun y : Cube b => 3 * level y < b) : ℝ) ≤ 2 ^ b * z := by
      refine (card_low b).trans ?_
      have h1 : (19 / 10 : ℝ) ^ b = 2 ^ b * (19 / 20) ^ b := by
        rw [← mul_pow]; norm_num
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : (19 / 20 : ℝ) ^ b ≤ Real.exp (-(1/20)) ^ b :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1/20 : ℝ))]) b
      rw [← Real.exp_nat_mul] at h2
      refine h2.trans ?_
      have h3 : Real.exp ((b:ℝ) * (-(1/20))) ≤ Real.exp (-(1/40) * x ^ (1 - P.ρ)) :=
        Real.exp_le_exp.2 (by linarith)
      refine h3.trans ?_
      have h4 : x ^ (P.τ + 2) * z = 1 := by
        rw [hz, ← Real.rpow_add x0]; ring_nf; exact Real.rpow_zero _
      have h7 := mul_le_mul_of_nonneg_right h5 z0
      rwa [mul_right_comm, h4, one_mul, one_mul] at h7
    have h8 : z ≤ (D:ℝ) ^ (-P.τ) := by
      rw [hz, show -P.τ - 2 = -(P.τ + 2) by ring, Real.rpow_neg x0.le, Real.rpow_neg D0.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos D0 _) ?_
      refine (Real.rpow_le_rpow D0.le Dx (by linarith)).trans ?_
      rw [Real.mul_rpow zero_le_two x0.le, Real.rpow_add x0, Real.rpow_two,
        mul_comm (x ^ P.τ)]
      exact mul_le_mul_of_nonneg_right h6.1 (Real.rpow_nonneg x0.le _)
    have V0 : (0:ℝ) ≤ 2 ^ d := by positivity
    have W0 : (0:ℝ) ≤ 2 ^ b := by positivity
    have h9 := mul_le_mul_of_nonneg_right low V0
    have h10 : 2 ^ b * 2 ^ d * z ≤ 2 ^ b * 2 ^ d * (D:ℝ) ^ (-P.τ) :=
      mul_le_mul_of_nonneg_left h8 (mul_nonneg W0 V0)
    have h11 : 0 ≤ 2 ^ b * 2 ^ d * (D:ℝ) ^ (-P.τ) :=
      mul_nonneg (mul_nonneg W0 V0) (Real.rpow_nonneg D0.le _)
    have e1 : 8 * 2 ^ b * (2 ^ d * z) = 8 * (2 ^ b * 2 ^ d * z) := by ring
    have e2 : 2 ^ b * z * 2 ^ d = 2 ^ b * 2 ^ d * z := by ring
    have e3 : 10 * 2 ^ D * (D:ℝ) ^ (-P.τ) = 10 * (2 ^ b * 2 ^ d * (D:ℝ) ^ (-P.τ)) := by
      rw [U]; ring
    rw [e1, e3]
    rw [e2] at h9
    linarith
  · -- the first sum
    have mono : Monotone fun t : ℝ => max t 0 ^ (1 / s) := fun u v huv =>
      Real.rpow_le_rpow (le_max_right _ _) (max_le_max huv le_rfl) (by positivity)
    have key := m3 (fun t => max t 0 ^ (1 / s)) (β * 2 ^ d / x ^ (1 / s)) mono
      (fun t => Real.rpow_nonneg (le_max_right _ _) _) (fun y R N hG => by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos x0 _), sum_mul]
        refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) hG.2.1
        unfold wt
        rw [Real.mul_rpow (Nat.cast_nonneg _) (le_max_right _ _), mul_comm])
    refine key.trans ?_
    have hh : max (P.h1 d) 0 = P.h1 d := max_eq_left (h1nn d)
    have xs : x ^ (-(1 / s)) = ((D:ℝ) / x) ^ (1 / s) * (D:ℝ) ^ (-(1 / s)) := by
      rw [Real.div_rpow D0.le x0.le, Real.rpow_neg x0.le, Real.rpow_neg D0.le]
      have : (D:ℝ) ^ (1 / s) ≠ 0 := (Real.rpow_pos_of_pos D0 _).ne'
      field_simp
    have e1 : 2 ^ b * (β * 2 ^ d / x ^ (1 / s))
          + 2 * (2 ^ b * 2 ^ d / (P.ℓ d : ℝ)) * max (P.h1 d) 0 ^ (1 / s)
        = 2 ^ D * x ^ (-(1 / s)) * (β + 2 * w d) := by
      have : x ^ (1 / s) ≠ 0 := (Real.rpow_pos_of_pos x0 _).ne'
      have : (P.ℓ d : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
      rw [hh, U, Real.rpow_neg x0.le]
      simp only [hw, ← hx]
      field_simp
    rw [e1, xs]
    have e2 : 2 ^ D * (((D:ℝ) / x) ^ (1 / s) * (D:ℝ) ^ (-(1 / s))) * (β + 2 * w d)
        = (((D:ℝ) / x) ^ (1 / s) * (β + 2 * w d)) * (2 ^ D * (D:ℝ) ^ (-(1 / s))) := by ring
    rw [e2, mul_assoc (beta s μ + 2 * ε)]
    exact mul_le_mul_of_nonneg_right hwt
      (mul_nonneg (by positivity) (Real.rpow_nonneg D0.le _))
  · -- the second sum
    have mono : Monotone fun t : ℝ => max t 0 ^ (P.a / s) := fun u v huv =>
      Real.rpow_le_rpow (le_max_right _ _) (max_le_max huv le_rfl)
        (div_nonneg (by linarith) hs.le)
    have key := m3 (fun t => max t 0 ^ (P.a / s)) (C0 * 2 ^ d / x ^ (P.a / s)) mono
      (fun t => Real.rpow_nonneg (le_max_right _ _) _) (fun y R N hG => by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos x0 _), sum_mul]
        refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) hG.2.2
        unfold wt
        rw [← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)),
          show 1 / s * P.a = P.a / s by ring,
          Real.mul_rpow (Nat.cast_nonneg _) (le_max_right _ _), mul_comm])
    refine key.trans (le_of_eq ?_)
    have hh : max (P.h1 d) 0 = P.h1 d := max_eq_left (h1nn d)
    have c1 : x ^ (P.a / s) ≠ 0 := (Real.rpow_pos_of_pos x0 _).ne'
    have c2 : (P.ℓ d : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    have c3 : (D:ℝ) ^ (1 / s) ≠ 0 := (Real.rpow_pos_of_pos D0 _).ne'
    simp only [hη, ← hd, ← hx]
    rw [hh, U, Real.rpow_neg x0.le, Real.rpow_neg D0.le]
    field_simp

end Join
end HyperTours
