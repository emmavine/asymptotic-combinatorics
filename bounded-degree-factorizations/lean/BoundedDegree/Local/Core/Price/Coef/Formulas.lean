module

public import BoundedDegree.Local.Core.Price.Coef.Coeffs

@[expose] public section

/-!
# `coef_free` and `coef_mark`
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary BoundedDegree.Local.Polymers BoundedDegree.Local.Core.Price Filter
open BoundedDegree.Local.Boundary (GC)
open BoundedDegree.Local.Core.Poly (BC ic)
open scoped Real Classical Topology

noncomputable section

variable {N L Δ j a : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
  (b : Base Δ G S j a) {x : ℝ} (x1 : |x| ≤ 1)
  (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2) {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d)

local notation "s" => sys G S j a b x1 hx hd L
local notation "m" => mV S j a x d

/-- The coefficient of order `q` with `n` items. -/
def Af (s0 : Sys N (Al N L)) (c : Al N L → ℂ) (n q : ℕ) : ℂ :=
  ∑ f : Fin n → Al N L, if ∑ i, Kd (f i) = q then (∏ i, c (f i)) * cum (Mf s0.Mm f) univ else 0

/-- The same with one mark at `u`. -/
def Bf (s0 : Sys N (Al N L)) (c : Al N L → ℂ) (u : Fin N) (n q : ℕ) : ℂ :=
  ∑ f : Fin n → Al N L, ∑ i0 : Fin n,
    if f i0 = Sum.inr u ∧ ∑ i ∈ univ.erase i0, Kd (f i) = q
      then (∏ i ∈ univ.erase i0, c (f i)) * cum (Mf s0.Mm f) univ else 0

/-- The product of the weights vanishes if its order is too small. -/
lemma prod_c_zero {ι : Type*} (T : Finset ι) (m0 : Fin N → ℂ) (f : ι → Al N L)
    (h : ∑ i ∈ T, Kd (f i) < T.card) : ∏ i ∈ T, c1 G S j a m0 (f i) = 0 := by
  obtain ⟨i, hi, hk⟩ : ∃ i ∈ T, Kd (f i) = 0 := by
    by_contra hc
    push Not at hc
    have : ∑ _i ∈ T, 1 ≤ ∑ i ∈ T, Kd (f i) :=
      sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (hc i hi)
    rw [sum_const, smul_eq_mul, mul_one] at this
    omega
  exact prod_eq_zero hi (c1_Kd m0 (f i) hk)

set_option maxHeartbeats 1000000 in
theorem coef_free (hL : 1 ≤ L) (q : ℕ) (hq : q ≤ L) :
    iteratedDeriv q (fun t => log (Hc G S j a x d t 0)) 0
      = q.factorial * ∑ n ∈ range (q + 1),
          Af s (c1 G S j a m) n q / n.factorial := by
  set c := c1 (L := L) G S j a m with hc
  obtain ⟨δ, δ0, hδ⟩ := (s).EE_near
  obtain ⟨r1, r10, r11, hy⟩ := small (S := S) b
  obtain ⟨r2, r20, C, C0, htr⟩ := trunc b x1 hx hd hL (fun _ => (1 : ℂ)) continuous_const
  set H : ℂ → ℂ := fun t => ∫ φ, Fint s G S j a m t φ ∂(Measure.pi fun _ => arc) with hH
  have eH : (fun t => log (Hc G S j a x d t 0)) = fun t => log (H t) := by
    funext t
    rw [Hc_zero_eq b x1 hx hd t]
  have dH : Differentiable ℂ H := by
    have := diff_Fint (L := L) b x1 hx hd (fun _ => (1 : ℂ)) continuous_const
    simp only [mul_one] at this
    exact this
  set Cw : ℝ := ∑ i, ‖c i‖ with hCw
  have Cw0 : 0 ≤ Cw := sum_nonneg fun _ _ => norm_nonneg _
  have hw : ∀ t : ℂ, ‖t‖ ≤ 1 → ‖t‖ ≤ δ / (Cw + 1) → ∑ i, ‖Wt (L := L) G S j m t 0 i‖ ≤ δ := by
    intro t t1 t2
    have h1 : ∀ i ∈ (univ : Finset (Al N L)), ‖Wt (L := L) G S j m t 0 i‖ ≤ ‖c i‖ * ‖t‖ := by
      intro i _
      rw [Wt_zero (a := a), norm_mul, norm_pow]
      rcases Nat.eq_zero_or_pos (Kd i) with h | h
      · rw [c1_Kd (G := G) (S := S) (j := j) (a := a) m i h]
        simp [hc, c1_Kd (G := G) (S := S) (j := j) (a := a) m i h]
      · exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) t1 h.ne') (norm_nonneg _)
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul, ← hCw]
    rw [le_div_iff₀ (by positivity)] at t2
    nlinarith only [t2, norm_nonneg t, Cw0]
  have H0 : H 0 = 1 := by
    have h1 : ∀ φ, Fint s G S j a m 0 φ = (s).P φ := by
      intro φ
      unfold Fint
      rw [rf_eq]
      simp
    simp only [hH, h1]
    have := (s).integral_mono (n := 0) Fin.elim0
    simp only [univ_eq_empty, prod_empty, mul_one] at this
    rw [this, Mf_empty (s).Mm_zero]
  have near : ∀ᶠ t in 𝓝 (0 : ℂ), ‖H t - 1‖ ≤ 1 / 2 := by
    have := (dH 0).continuousAt.tendsto
    rw [H0] at this
    have := this (Metric.closedBall_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    exact Filter.Eventually.mono this fun t ht => by
      rwa [Metric.mem_closedBall, dist_eq_norm] at ht
  obtain ⟨r3, r30, h3⟩ := Metric.eventually_nhds_iff.1 near
  set r : ℝ := min (min r1 r2) (min r3 (δ / (Cw + 1))) with hr
  have r0 : 0 < r := lt_min (lt_min r10 r20) (lt_min r30 (by positivity))
  have rr : ∀ t : ℂ, ‖t‖ < r → ‖t‖ < r1 ∧ ‖t‖ < r2 ∧ ‖H t - 1‖ ≤ 1 / 2
      ∧ ∑ i, ‖Wt (L := L) G S j m t 0 i‖ ≤ δ := by
    intro t ht
    have h1 : ‖t‖ < r1 := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    refine ⟨h1, ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      h3 (by rw [dist_zero_right]; exact ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      hw t (h1.le.trans r11) (ht.le.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  set F : ℕ → ℂ → ℂ := fun n t => ∑ f : Fin n → Al N L,
    ((∏ i, c (f i)) * cum (Mf (s).Mm f) univ / n.factorial) * t ^ (∑ i, Kd (f i)) with hF
  have eF : ∀ n t, Kcoef (s).Mm (Wt (L := L) G S j m t 0) n / n.factorial = F n t := by
    intro n t
    rw [hF, Kcoef, sum_div]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_congr rfl fun i _ => Wt_zero (a := a) (G := G) (S := S) (j := j) m t (f i),
      prod_mul_distrib, prod_pow_eq_pow_sum]
    ring
  set LT : ℂ → ℂ := fun t => ∑' n, F n t with hLT
  have dF : ∀ n, Differentiable ℂ (F n) := fun n => poly_diff _ _ _
  have ser : ∀ t ∈ Metric.ball (0 : ℂ) r, HasSum (fun n => F n t) (LT t)
      ∧ LT t = log ((s).EE (Wt (L := L) G S j m t 0) 1) ∧ ∀ n, ‖F n t‖ ≤ (2 / 3 : ℝ) ^ n := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    obtain ⟨h1, h2⟩ := (s).hasSum_log _ (hδ _ (rr t ht).2.2.2)
    simp only [eF] at h1 h2
    exact ⟨h1.summable.hasSum, h1.tsum_eq, h2⟩
  have hu : Summable fun n : ℕ => (2 / 3 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have dLT : DifferentiableOn ℂ LT (Metric.ball 0 r) :=
    differentiableOn_tsum_of_summable_norm hu (fun n => (dF n).differentiableOn) Metric.isOpen_ball
      fun n t ht => (ser t ht).2.2 n
  have dlogH : DifferentiableOn ℂ (fun t => log (H t)) (Metric.ball 0 r) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have h1 : H t ∈ slitPlane := by
      have := Complex.mem_slitPlane_of_norm_lt_one (z := H t - 1)
        (lt_of_le_of_lt (rr t ht).2.2.1 (by norm_num))
      rwa [add_sub_cancel] at this
    exact ((dH t).clog h1).differentiableWithinAt
  have close : ∀ t : ℂ, ‖t‖ < r → ‖log (H t) - LT t‖ ≤ (2 * C) * ‖t‖ ^ (L + 1) := by
    intro t ht
    have h1 := (ser t (by rwa [Metric.mem_ball, dist_zero_right])).2.1
    have h2 := (rr t ht).2.2.2
    have h3' := hδ _ h2 1 (by norm_num)
    rw [h1]
    refine (log_lip (rr t ht).2.2.1 h3').trans ?_
    have h4 := (htr t (rr t ht).2.1).1
    have e : (s).EE (Wt (L := L) G S j m t 0) 1
        = ∫ φ, (s).P φ * cexp (Xl G S j m s t φ) * 1 ∂(Measure.pi fun _ => arc) := by
      rw [EE_W G S j s rfl]
      simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero, mul_one]
    simp only [mul_one] at h4 e
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 zero_le_two
  rw [eH, jet_eq _ _ r0 dlogH dLT close hq]
  have van : ∀ n, q + 1 ≤ n → iteratedDeriv q (F n) 0 = 0 := by
    intro n hn
    rw [hF, iteratedDeriv_poly, sum_eq_zero, mul_zero]
    intro f _
    split_ifs with h
    · rw [hc, prod_c_zero univ m f (by rw [h, card_univ, Fintype.card_fin]; omega), zero_mul,
        zero_div]
    · rfl
  rw [iteratedDeriv_series F LT r0 (fun n => (2 / 3 : ℝ) ^ n) hu dF (fun n t ht => (ser t ht).2.2 n)
    (fun t ht => (ser t ht).1) q (q + 1) van, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [hF, iteratedDeriv_poly, Af, sum_div]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

set_option maxHeartbeats 1000000 in
theorem coef_mark (hL : 1 ≤ L) (u : Fin N) (q : ℕ) (hq : q ≤ L) :
    iteratedDeriv q (fun t => deriv (fun z : ℂ => Hc G S j a x d t (Pi.single u z)) 0
        / Hc G S j a x d t 0) 0
      = q.factorial * ∑ n ∈ range (q + 2),
          Bf s (c1 G S j a m) u n q / n.factorial := by
  set c := c1 (L := L) G S j a m with hc
  obtain ⟨δ, δ0, hδ⟩ := (s).EE_near
  obtain ⟨r1, r10, r11, hy⟩ := small (S := S) b
  set g : (Fin N → ℝ) → ℂ := fun φ => obs S j a u (φ u) - m u with hg
  have cg : Continuous g := ((b.ocont u).comp (continuous_apply u)).sub continuous_const
  obtain ⟨r2, r20, C, C0, htr⟩ := trunc b x1 hx hd hL (fun _ => (1 : ℂ)) continuous_const
  obtain ⟨r4, r40, C', C'0, htr'⟩ := trunc b x1 hx hd hL g cg
  set H : ℂ → ℂ := fun t => ∫ φ, Fint s G S j a m t φ ∂(Measure.pi fun _ => arc) with hH
  set Nt : ℂ → ℂ := fun t => ∫ φ, Fint s G S j a m t φ * g φ ∂(Measure.pi fun _ => arc) with hNt
  set NL : ℂ → ℂ := fun t => ∫ φ, (s).P φ * cexp (Xl G S j m s t φ) * g φ
    ∂(Measure.pi fun _ => arc) with hNL
  have eΦ : (fun t => deriv (fun z : ℂ => Hc G S j a x d t (Pi.single u z)) 0
      / Hc G S j a x d t 0) = fun t => Nt t / H t := by
    funext t
    have e1 : (fun z : ℂ => Hc G S j a x d t (Pi.single u z))
        = fun z => ∫ φ, Fint s G S j a m t φ * cexp (z * g φ) ∂(Measure.pi fun _ => arc) := by
      funext z
      rw [Hc_single (L := L) b x1 hx hd t u z]
    rw [e1, Hc_zero_eq b x1 hx hd t,
      (hasDerivAt_intExp (N := N) (cFint b x1 hx hd t) cg 0).deriv]
    congr 1
    simp only [zero_mul, Complex.exp_zero, mul_one, hNt]
  have dH : Differentiable ℂ H := by
    have := diff_Fint (L := L) b x1 hx hd (fun _ => (1 : ℂ)) continuous_const
    simp only [mul_one] at this
    exact this
  have dN : Differentiable ℂ Nt := diff_Fint (L := L) b x1 hx hd g cg
  set Cw : ℝ := ∑ i, ‖c i‖ with hCw
  have Cw0 : 0 ≤ Cw := sum_nonneg fun _ _ => norm_nonneg _
  set ρ : ℝ := δ / 2 with hρ
  have ρ0 : 0 < ρ := by positivity
  have hw : ∀ t z : ℂ, ‖t‖ ≤ 1 → ‖t‖ ≤ ρ / (Cw + 1) → ‖z‖ ≤ ρ →
      ∑ i, ‖Wt (L := L) G S j m t (Pi.single u z) i‖ ≤ δ := by
    intro t z t1 t2 hz
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : It N L, ‖Wt (L := L) G S j m t (Pi.single u z) (Sum.inl i)‖ ≤ Cw * ‖t‖ := by
      have h2 : ∀ i ∈ (univ : Finset (It N L)), ‖Wt (L := L) G S j m t (Pi.single u z) (Sum.inl i)‖
          ≤ ‖c (Sum.inl i)‖ * ‖t‖ := by
        intro i _
        have e : Wt (L := L) G S j m t (Pi.single u z) (Sum.inl i) = c (Sum.inl i) * t ^ Kd (Sum.inl i : Al N L) := by
          simp [Wt, hc, c1, Kd]
        rw [e, norm_mul, norm_pow]
        rcases Nat.eq_zero_or_pos (Kd (Sum.inl i : Al N L)) with h | h
        · rw [hc, c1_Kd (G := G) (S := S) (j := j) (a := a) m _ h]
          simp
        · exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) t1 h.ne') (norm_nonneg _)
      refine (sum_le_sum h2).trans ?_
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hCw, Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
    have h3 : ∑ v : Fin N, ‖Wt (L := L) G S j m t (Pi.single u z) (Sum.inr v : Al N L)‖ = ‖z‖ := by
      simp only [Wt, Sum.elim_inr]
      rw [sum_eq_single u (fun v _ hv => by rw [Pi.single_eq_of_ne hv, norm_zero]) (by simp),
        Pi.single_eq_same]
    rw [h3]
    rw [le_div_iff₀ (by positivity)] at t2
    have : Cw * ‖t‖ ≤ ρ := by nlinarith only [t2, norm_nonneg t, Cw0]
    rw [hρ] at this hz
    linarith
  have H0 : H 0 = 1 := by
    have h1 : ∀ φ, Fint s G S j a m 0 φ = (s).P φ := by
      intro φ
      unfold Fint
      rw [rf_eq]
      simp
    simp only [hH, h1]
    have := (s).integral_mono (n := 0) Fin.elim0
    simp only [univ_eq_empty, prod_empty, mul_one] at this
    rw [this, Mf_empty (s).Mm_zero]
  have near : ∀ᶠ t in 𝓝 (0 : ℂ), ‖H t - 1‖ ≤ 1 / 2 := by
    have := (dH 0).continuousAt.tendsto
    rw [H0] at this
    have := this (Metric.closedBall_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    exact Filter.Eventually.mono this fun t ht => by
      rwa [Metric.mem_closedBall, dist_eq_norm] at ht
  obtain ⟨r3, r30, h3⟩ := Metric.eventually_nhds_iff.1 near
  set r : ℝ := min (min r1 (min r2 r4)) (min r3 (ρ / (Cw + 1))) with hr
  have r0 : 0 < r := lt_min (lt_min r10 (lt_min r20 r40)) (lt_min r30 (by positivity))
  have rr : ∀ t : ℂ, ‖t‖ < r → ‖t‖ < r1 ∧ ‖t‖ < r2 ∧ ‖t‖ < r4 ∧ ‖H t - 1‖ ≤ 1 / 2
      ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∑ i, ‖Wt (L := L) G S j m t (Pi.single u z) i‖ ≤ δ := by
    intro t ht
    have h1 : ‖t‖ < r1 := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    refine ⟨h1, ht.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      ht.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      h3 (by rw [dist_zero_right]; exact ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      fun z hz => hw t z (h1.le.trans r11) (ht.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hz⟩
  -- the terms
  set F : ℕ → ℂ → ℂ → ℂ := fun n t z => Kcoef (s).Mm (Wt (L := L) G S j m t (Pi.single u z)) n / n.factorial with hF
  set T : ℕ → ℂ → ℂ := fun n t => ∑ p ∈ (univ : Finset ((Fin n → Al N L) × Fin n)),
    ((if p.1 p.2 = Sum.inr u then
        (∏ i ∈ univ.erase p.2, c (p.1 i)) * cum (Mf (s).Mm p.1) univ else 0) / n.factorial)
      * t ^ (∑ i ∈ univ.erase p.2, Kd (p.1 i)) with hT
  have eW : ∀ (t z : ℂ) (i : Al N L), Wt (L := L) G S j m t (Pi.single u z) i
      = c i * t ^ Kd i + z * (if i = Sum.inr u then 1 else 0) := by
    intro t z i
    rcases i with i | v
    · simp [Wt, hc, c1, Kd]
    · have h1 : c (Sum.inr v) = 0 := by simp [hc, c1, Wt]
      rw [h1, zero_mul, zero_add]
      simp only [Wt, Sum.elim_inr, Sum.inr.injEq, Pi.single_apply]
      split_ifs <;> simp
  have dF0 : ∀ n t, HasDerivAt (F n t) (T n t) 0 := by
    intro n t
    have e : F n t = fun z => ∑ f : Fin n → Al N L,
        (∏ i, (c (f i) * t ^ Kd (f i) + z * (if f i = Sum.inr u then 1 else 0)))
          * cum (Mf (s).Mm f) univ / n.factorial := by
      funext z
      rw [hF]
      dsimp only
      rw [Kcoef, sum_div]
      exact sum_congr rfl fun f _ => by rw [prod_congr rfl fun i _ => eW t z (f i)]
    rw [e]
    have key : ∀ f : Fin n → Al N L, HasDerivAt
        (fun z : ℂ => (∏ i, (c (f i) * t ^ Kd (f i) + z * (if f i = Sum.inr u then 1 else 0)))
          * cum (Mf (s).Mm f) univ / n.factorial)
        ((∑ i0, (∏ i ∈ univ.erase i0, (c (f i) * t ^ Kd (f i)))
          * (if f i0 = Sum.inr u then 1 else 0)) * cum (Mf (s).Mm f) univ / n.factorial) 0 := by
      intro f
      refine HasDerivAt.div_const (HasDerivAt.mul_const ?_ _) _
      have h1 := HasDerivAt.fun_finsetProd (u := univ) (x := (0 : ℂ))
        (f := fun i (z : ℂ) => c (f i) * t ^ Kd (f i) + z * (if f i = Sum.inr u then 1 else 0))
        (f' := fun i => if f i = Sum.inr u then 1 else 0) fun i _ => by
          have := ((hasDerivAt_id (0 : ℂ)).mul_const
            (if f i = Sum.inr u then (1 : ℂ) else 0)).const_add (c (f i) * t ^ Kd (f i))
          simpa using this
      refine h1.congr_deriv (sum_congr rfl fun i0 _ => ?_)
      simp only [zero_mul, add_zero, smul_eq_mul]
    refine (HasDerivAt.fun_sum fun f _ => key f).congr_deriv ?_
    rw [hT]
    dsimp only
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_mul, sum_div]
    refine sum_congr rfl fun i0 _ => ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    split_ifs <;> ring
  have diffF : ∀ n t, Differentiable ℂ (F n t) := by
    intro n t
    have e : F n t = fun z => ∑ f : Fin n → Al N L,
        (∏ i, (c (f i) * t ^ Kd (f i) + z * (if f i = Sum.inr u then 1 else 0)))
          * cum (Mf (s).Mm f) univ / n.factorial := by
      funext z
      rw [hF]
      dsimp only
      rw [Kcoef, sum_div]
      exact sum_congr rfl fun f _ => by rw [prod_congr rfl fun i _ => eW t z (f i)]
    rw [e]
    refine Differentiable.fun_sum fun f _ => Differentiable.div_const (Differentiable.mul_const ?_ _) _
    exact Differentiable.fun_finsetProd fun i _ =>
      (differentiable_const _).add (differentiable_id.mul_const _)
  have hu : Summable fun n : ℕ => (2 / 3 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have serz : ∀ t : ℂ, ‖t‖ < r → ∀ z : ℂ, ‖z‖ ≤ ρ →
      HasSum (fun n => F n t z) (log ((s).EE (Wt (L := L) G S j m t (Pi.single u z)) 1))
        ∧ ∀ n, ‖F n t z‖ ≤ (2 / 3 : ℝ) ^ n := fun t ht z hz =>
    (s).hasSum_log _ (hδ _ ((rr t ht).2.2.2.2 z hz))
  have eEE : ∀ t z : ℂ, (s).EE (Wt (L := L) G S j m t (Pi.single u z)) 1
      = ∫ φ, ((s).P φ * cexp (Xl G S j m s t φ)) * cexp (z * g φ) ∂(Measure.pi fun _ => arc) := by
    intro t z
    rw [EE_W G S j s rfl]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    dsimp only
    have h1 : ∑ v, (Pi.single u z : Fin N → ℂ) v * (s).η v (φ v) = z * g φ := by
      rw [sum_eq_single u (fun v _ hv => by rw [Pi.single_eq_of_ne hv, zero_mul]) (by simp),
        Pi.single_eq_same]
      rfl
    rw [h1, Complex.exp_add, mul_assoc]
  have nearL : ∀ t : ℂ, ‖t‖ < r → ‖(s).EE (Wt (L := L) G S j m t (Pi.single u 0)) 1 - 1‖ ≤ 1 / 2 := by
    intro t ht
    exact hδ _ ((rr t ht).2.2.2.2 0 (by simpa using ρ0.le)) 1 (by norm_num)
  set HL : ℂ → ℂ := fun t => (s).EE (Wt (L := L) G S j m t (Pi.single u 0)) 1 with hHL
  have ser : ∀ t ∈ Metric.ball (0 : ℂ) r, HasSum (fun n => T n t) (NL t / HL t)
      ∧ ∀ n, ‖T n t‖ ≤ (2 / 3 : ℝ) ^ n / (ρ / 2) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self ρ0
    have hb : ∀ n, ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖F n t z‖ ≤ (2 / 3 : ℝ) ^ n := by
      intro n z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact (serz t ht z hz.le).2 n
    have h1 := Complex.hasSum_deriv_of_summable_norm hu
      (fun n => (diffF n t).differentiableOn) Metric.isOpen_ball hb h0
    constructor
    swap
    · intro n
      have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := F n t) (c := 0)
        (R := ρ / 2) (C := (2 / 3 : ℝ) ^ n) (by positivity) (diffF n t).diffContOnCl fun z hz => by
          rw [mem_sphere_zero_iff_norm] at hz
          exact (serz t ht z (by rw [hz]; linarith)).2 n
      rwa [(dF0 n t).deriv] at h2
    have h3' : (fun w => ∑' n, F n t w) =ᶠ[𝓝 0]
        fun z => log (∫ φ, ((s).P φ * cexp (Xl G S j m s t φ)) * cexp (z * g φ)
          ∂(Measure.pi fun _ => arc)) := by
      refine eventuallyEq_of_mem (Metric.ball_mem_nhds 0 ρ0) fun z hz => ?_
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [(serz t ht z hz.le).1.tsum_eq, eEE]
    have cX : Continuous fun φ => (s).P φ * cexp (Xl G S j m s t φ) := by
      refine (s).cP.mul (Continuous.cexp ?_)
      unfold Xl
      exact continuous_finsetSum _ fun i _ => continuous_const.mul ((s).cobs (Sum.inl i))
    have e0 : ∫ φ, ((s).P φ * cexp (Xl G S j m s t φ)) * cexp (0 * g φ) ∂(Measure.pi fun _ => arc)
        = HL t := (eEE t 0).symm
    have hslit : HL t ∈ slitPlane := by
      have := Complex.mem_slitPlane_of_norm_lt_one (z := HL t - 1)
        (lt_of_le_of_lt (nearL t ht) (by norm_num))
      rwa [add_sub_cancel] at this
    have h4 := (hasDerivAt_intExp (N := N) cX cg 0).clog (by rw [e0]; exact hslit)
    rw [e0] at h4
    have e5 : ∫ φ, ((s).P φ * cexp (Xl G S j m s t φ)) * (g φ * cexp (0 * g φ))
        ∂(Measure.pi fun _ => arc) = NL t := by
      simp only [zero_mul, Complex.exp_zero, mul_one, hNL]
    rw [e5] at h4
    rw [h3'.deriv_eq, h4.deriv] at h1
    exact h1.congr_fun fun n => (dF0 n t).deriv.symm
  have hu' : Summable fun n : ℕ => (2 / 3 : ℝ) ^ n / (ρ / 2) := hu.div_const _
  have dT : ∀ n, Differentiable ℂ (T n) := fun n => poly_diff _ _ _
  set LT : ℂ → ℂ := fun t => NL t / HL t with hLT
  have dLT : DifferentiableOn ℂ LT (Metric.ball 0 r) := by
    have h1 : DifferentiableOn ℂ (fun t => ∑' n, T n t) (Metric.ball 0 r) :=
      differentiableOn_tsum_of_summable_norm hu' (fun n => (dT n).differentiableOn)
        Metric.isOpen_ball fun n t ht => (ser t ht).2 n
    exact h1.congr fun t ht => (ser t ht).1.tsum_eq.symm
  have Hne : ∀ t : ℂ, ‖t‖ < r → 1 / 2 ≤ ‖H t‖ := by
    intro t ht
    have := norm_sub_norm_le (1 : ℂ) (H t)
    rw [norm_one, norm_sub_rev] at this
    have := (rr t ht).2.2.2.1
    linarith
  have dΦ : DifferentiableOn ℂ (fun t => Nt t / H t) (Metric.ball 0 r) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have h1 : H t ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (Hne t ht))
    exact ((dN t).div (dH t) h1).differentiableWithinAt
  have close : ∀ t : ℂ, ‖t‖ < r → ‖Nt t / H t - LT t‖ ≤ (2 * C' + 4 * C' * C) * ‖t‖ ^ (L + 1) := by
    intro t ht
    have h1 := htr t (rr t ht).2.1
    have h2 := htr' t (rr t ht).2.2.1
    have e : HL t = ∫ φ, (s).P φ * cexp (Xl G S j m s t φ) * 1 ∂(Measure.pi fun _ => arc) := by
      rw [hHL]
      dsimp only
      rw [eEE]
      simp only [zero_mul, Complex.exp_zero]
    have a1 : ‖H t - HL t‖ ≤ C * ‖t‖ ^ (L + 1) := by
      have := h1.1
      simp only [mul_one] at this e
      rw [e]
      exact this
    have a2 : ‖Nt t - NL t‖ ≤ C' * ‖t‖ ^ (L + 1) := h2.1
    have a3 : ‖NL t‖ ≤ C' := h2.2
    have a4 := Hne t ht
    have a5 : 1 / 2 ≤ ‖HL t‖ := by
      have := norm_sub_norm_le (1 : ℂ) (HL t)
      rw [norm_one, norm_sub_rev] at this
      have := nearL t ht
      simp only [hHL]
      linarith
    have n1 : H t ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) a4)
    have n2 : HL t ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) a5)
    have i1 : ‖(H t)⁻¹‖ ≤ 2 := by
      rw [norm_inv]; exact (inv_anti₀ (by norm_num) a4).trans (by norm_num)
    have i2 : ‖(HL t)⁻¹‖ ≤ 2 := by
      rw [norm_inv]; exact (inv_anti₀ (by norm_num) a5).trans (by norm_num)
    have e2 : Nt t / H t - LT t = (Nt t - NL t) * (H t)⁻¹
        + NL t * (HL t - H t) * ((H t)⁻¹ * (HL t)⁻¹) := by
      simp only [hLT]
      field_simp
      ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    have b1 : ‖(Nt t - NL t) * (H t)⁻¹‖ ≤ (C' * ‖t‖ ^ (L + 1)) * 2 := by
      rw [norm_mul]
      exact mul_le_mul a2 i1 (norm_nonneg _) (by positivity)
    have b2 : ‖NL t * (HL t - H t) * ((H t)⁻¹ * (HL t)⁻¹)‖ ≤ (C' * (C * ‖t‖ ^ (L + 1))) * (2 * 2) := by
      rw [norm_mul, norm_mul, norm_mul, norm_sub_rev]
      refine mul_le_mul (mul_le_mul a3 a1 (norm_nonneg _) C'0)
        (mul_le_mul i1 i2 (norm_nonneg _) zero_le_two) (by positivity) ?_
      exact mul_nonneg C'0 (by positivity)
    exact (add_le_add b1 b2).trans (le_of_eq (by ring))
  rw [eΦ, jet_eq _ _ r0 dΦ dLT close hq]
  have van : ∀ n, q + 2 ≤ n → iteratedDeriv q (T n) 0 = 0 := by
    intro n hn
    rw [hT, iteratedDeriv_poly, sum_eq_zero, mul_zero]
    intro p _
    split_ifs with h h'
    · rw [hc, prod_c_zero (univ.erase p.2) m p.1 (by
        rw [h, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega), zero_mul,
        zero_div]
    · rw [zero_div]
    · rfl
  rw [iteratedDeriv_series T LT r0 (fun n => (2 / 3 : ℝ) ^ n / (ρ / 2)) hu' dT
    (fun n t ht => (ser t ht).2 n) (fun t ht => (ser t ht).1) q (q + 2) van, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [hT, iteratedDeriv_poly, Bf]
  congr 1
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun i0 _ => ?_
  dsimp only
  by_cases h1 : f i0 = Sum.inr u <;> by_cases h2 : ∑ i ∈ univ.erase i0, Kd (f i) = q <;> simp [h1, h2]

end

end BoundedDegree.Local.Core.Coef
