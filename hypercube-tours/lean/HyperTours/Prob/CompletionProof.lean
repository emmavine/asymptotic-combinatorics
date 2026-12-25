module

public import HyperTours.Prob.CompletionAux
public import HyperTours.Prob.Matching
public import HyperTours.Prob.Centres
public import HyperTours.Prob.Borrowed
public import HyperTours.Prob.Cond
public import HyperTours.Skeleton

/-!
# Lemma 6.2: completing the reserved edges
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace HyperTours

open Tours Cyc

/-! ## `α_λ → 2` -/

lemma tendsto_alpha {s : ℝ} (hs : 0 < s) : Tendsto (fun lam => alphaL s lam) atTop (𝓝 2) := by
  have hr1 : (1:ℕ) ≤ 2 := one_le_two
  have hprob := isProb_gam hr1
  obtain ⟨c₀, hc₀, hA⟩ := A_L_ge (r := 2) hr1 hs
  have h2 : Tendsto (fun L : ℝ => ((2:ℕ):ℝ) * hr (2+1) (c₀ * L ^ s)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun y : ℝ => Real.exp (-(c₀/2) * y)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c₀/2) (by positivity))
      simpa using h
    have h3 := (hexp.comp (tendsto_rpow_atTop hs)).const_mul
      (((2:ℕ):ℝ) * ((2+1 : ℕ) * 2 ^ (2+1)))
    rw [mul_zero] at h3
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [eventually_ge_atTop 0] with L hL
      have := hr_pos (r := 2+1) (by omega) (show 0 ≤ c₀ * L ^ s by positivity)
      positivity
    · filter_upwards [eventually_ge_atTop 0] with L hL
      have h4 := hr_le_exp (2+1) (show 0 ≤ c₀ * L ^ s by positivity)
      simp only [Function.comp_apply]
      rw [show -(c₀ / 2) * L ^ s = -(c₀ * L ^ s / 2) by ring]
      refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans_eq ?_
      ring
  have hL : Tendsto (fun L : ℝ => ∫ x, ppow s (Ulim 2 s L x.1 + Ulim 2 s L x.2)
      ∂(gam 2).prod (gam 2)) atTop (𝓝 2) := by
    have hb : ∀ L : ℝ, 0 ≤ L → |(2:ℝ) - ∫ x, ppow s (Ulim 2 s L x.1 + Ulim 2 s L x.2)
        ∂(gam 2).prod (gam 2)| ≤ ((2:ℕ):ℝ) * hr (2+1) (c₀ * L ^ s) := by
      intro L hL
      have hg := good_U (r := 2) hr1 hs hL
      have hi : Integrable (fun x : ℝ × ℝ =>
          ppow s (Ulim 2 s L x.1 + Ulim 2 s L x.2)) ((gam 2).prod (gam 2)) :=
        Integrable.of_bound (((continuous_ppow hs).measurable.comp
          ((hg.meas.comp measurable_fst).add (hg.meas.comp measurable_snd))).aestronglyMeasurable)
          (ppow s (L + L)) (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (ppow_nonneg _ _)]
            exact ppow_mono hs (add_le_add (hg.hi _) (hg.hi _)))
      set I₁ := ∫ x, ppow s (Ulim 2 s L x.1 + Ulim 2 s L x.2) ∂(gam 2).prod (gam 2) with hI₁
      have e2 : I₁ = ∫ t, min t (Au 2 s (Ulim 2 s L) L) ∂gam 2 := by
        rw [hI₁, integral_prod _ hi]
        exact integral_congr_ae (U_eq hr1 hs hL)
      set a := Au 2 s (Ulim 2 s L) L with ha
      have ha0 : 0 ≤ a := Au_nonneg _ _
      have e3 : ((2:ℕ):ℝ) - I₁ = ∫ t, max (t - a) 0 ∂gam 2 := by
        rw [e2, ← integral_id_gam hr1, ← integral_sub (integrable_id_gam hr1)
          (integrable_min hr1 a)]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        rcases le_total t a with h | h
        · simp only [min_eq_left h, sub_self]; rw [max_eq_right (by linarith)]
        · simp only [min_eq_right h]; rw [max_eq_left (by linarith)]
      have e4 : ((2:ℕ):ℝ) - I₁ ≤ ((2:ℕ):ℝ) * hr (2+1) (c₀ * L ^ s) := by
        rw [e3]
        refine (integral_excess_gam hr1 ha0).trans ?_
        gcongr
        exact hr_anti (by omega) (by positivity) (hA L hL)
      have e5 : 0 ≤ ((2:ℕ):ℝ) - I₁ := by rw [e3]; exact integral_nonneg fun t => le_max_right _ _
      rw [Nat.cast_ofNat] at e4 e5 ⊢
      rw [abs_of_nonneg e5]; exact e4
    have h5 : Tendsto (fun L : ℝ => (2:ℝ) - ∫ x, ppow s (Ulim 2 s L x.1 + Ulim 2 s L x.2)
        ∂(gam 2).prod (gam 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_ge_atTop 0] with L hL
      rw [Real.norm_eq_abs]; exact hb L hL
    have h6 := h5.const_sub 2
    simpa using h6
  exact hL.comp (tendsto_id.atTop_div_const two_pos)

lemma tendsto_bL {s : ℝ} {μ : Measure ℝ} (hs : 0 < s) (hμ : IsSolution 2 s μ) :
    Tendsto (fun lam => bL s lam) atTop (𝓝 (beta s μ)) := by
  have h := (tendsto_gLim (r := 2) one_le_two hs hμ).comp
    (tendsto_id.atTop_div_const (two_pos (α := ℝ)))
  refine h.congr fun lam => ?_
  simp only [Function.comp_apply, id_eq, bL, Nat.cast_ofNat]
  ring

/-! ## Truncation and patterns -/

noncomputable def clipR (T x : ℝ) : ℝ := max (-T) (min T x)

lemma clip_abs {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : |clipR T x| ≤ T :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Two numbers above the same thresholds have close truncations. -/
lemma clip_close {K γ : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) {N : ℕ} (hN : 8 * K ≤ N * γ) {x y : ℝ}
    (h : ∀ j : Fin (N+1), (-(4*K) + j.val * γ ≤ x ↔ -(4*K) + j.val * γ ≤ y)) :
    |clipR (4*K) x - clipR (4*K) y| ≤ γ := by
  have key : ∀ x y : ℝ, (∀ j : Fin (N+1), (-(4*K) + j.val * γ ≤ y → -(4*K) + j.val * γ ≤ x)) →
      clipR (4*K) y - clipR (4*K) x ≤ γ := by
    intro x y h
    by_contra hc
    push Not at hc
    set cx := clipR (4*K) x with hcx
    set cy := clipR (4*K) y with hcy
    have hx1 : -(4*K) ≤ cx := le_max_left _ _
    have hy2 : cy ≤ 4*K := (abs_le.1 (clip_abs (by linarith) y)).2
    set q := (cx + 4*K) / γ with hq
    have hq0 : 0 ≤ q := div_nonneg (by linarith) hγ.le
    set j : ℕ := ⌊q⌋₊ + 1 with hj
    have h1 : q < j := by rw [hj]; push_cast; exact Nat.lt_floor_add_one q
    have h2 : (j:ℝ) ≤ q + 1 := by
      rw [hj]; push_cast; linarith [Nat.floor_le hq0]
    have hqγ : q * γ = cx + 4*K := by rw [hq]; exact div_mul_cancel₀ _ hγ.ne'
    have h3 : cx < -(4*K) + j * γ := by
      have := mul_lt_mul_of_pos_right h1 hγ; linarith
    have h4 : -(4*K) + j * γ ≤ cx + γ := by
      have := mul_le_mul_of_nonneg_right h2 hγ.le; linarith
    have hjN : j < N + 1 := by
      have : (j:ℝ) * γ < N * γ + γ := by linarith
      have h5 : (j:ℝ) * γ < ((N:ℝ)+1) * γ := by linarith
      have := lt_of_mul_lt_mul_right h5 hγ.le
      exact_mod_cast this
    have h6 : -(4*K) + j * γ ≤ cy := by linarith
    have h7 : -(4*K) + j * γ ≤ y := by
      have hgt : -(4*K) < -(4*K) + j * γ := by linarith
      have : -(4*K) + j * γ ≤ max (-(4*K)) (min (4*K) y) := h6
      rcases le_max_iff.1 this with c | c
      · linarith
      · exact c.trans (min_le_right _ _)
    have h8 := h ⟨j, hjN⟩ h7
    have h9 : -(4*K) + j * γ ≤ cx := by
      refine le_max_of_le_right (le_min ?_ h8)
      linarith
    linarith
  rw [abs_le]
  constructor
  · have := key x y fun j => (h j).2
    linarith
  · exact key y x fun j => (h j).1

/-! ## The tests -/

section tests

variable {d : ℕ}

/-- The weight of the direction `a` in the tests. -/
noncomputable def dens (M : Finset (Sym2 (Cube d))) (a : Ed d) : ℝ :=
  (if a.ed ∈ M then 1 else 0) - 2 / d

/-- The test (5.4) of the article for the set `M`. -/
def Test (π : Cube d → Cube d) (H u : ℝ) (J0 : ℕ) (M : Finset (Sym2 (Cube d))) : Prop :=
  ∀ z : Cube d → ℝ, ∀ i < J0,
    |∑ a : Ed d, dens M a * clipR (4 * (H * 2 ^ i)) (z (π a.src) - z (π a.tgt))|
      ≤ u * (2 ^ d / 2)

end tests

/-- Events about a measurable random set of edges are measurable. -/
lemma measurableSet_of_finset {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (M : Ω → Finset ι) (hM : ∀ e, MeasurableSet {ω | e ∈ M ω}) (p : Finset ι → Prop) :
    MeasurableSet {ω | p (M ω)} := by
  classical
  have h : {ω | p (M ω)} = ⋃ S ∈ (univ.filter p), {ω | M ω = S} := by
    ext ω
    simp
  rw [h]
  refine Finset.measurableSet_biUnion _ fun S _ => ?_
  have h2 : {ω | M ω = S} = ⋂ e, if e ∈ S then {ω | e ∈ M ω} else {ω | e ∈ M ω}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h e
      subst h
      split_ifs with c
      exacts [c, c]
    · intro h
      ext e
      have := h e
      split_ifs at this with c
      · exact iff_of_true this c
      · exact iff_of_false this c
  rw [h2]
  refine MeasurableSet.iInter fun e => ?_
  split_ifs
  exacts [hM e, (hM e).compl]

/-! ## The completion for good marks -/

section det

variable {d : ℕ}

lemma completion_det {P : Params} {s L0 lam B u H0 H b bet η : ℝ} {J0 : ℕ}
    {R M0 : Finset (Sym2 (Cube d))} (hR : Admissible P d R) {ψ : Sym2 (Cube d) → ℝ}
    (hψ : IsFlow P d R ψ) (Y : Sym2 (Cube d) → ℝ)
    (hs : 0 < s) (ha : 1 < P.a)
    (hd1 : 1 ≤ d) (hdJ : 3 * P.J + 5 ≤ d) (hdJ' : 2 + 2 * P.J ≤ d)
    (hB : 0 < B) (hu : 0 < u) (hH : 0 < H) (hH0 : H0 ≤ H) (hJ0 : 64 * (48 * B) / u ≤ J0)
    (hlam : 2 * (H * 2 ^ J0) ≤ lam) (hL0 : lam ≤ L0) (hL01 : 1 ≤ L0)
    (hM0 : ∀ e ∈ M0, e ∈ (Q d).edgeSet ∧ wt s d Y e ≤ lam) (hM0d : ∀ v, #{e ∈ M0 | v ∈ e} ≤ 2)
    (hPr : ∀ f : Cube d → ℝ,
      esum d (fun x y => ψ s(x, y) * |f x - f y|)
          ≤ 2 * esum d (fun x y => ψ s(x, y) * max (f x - f y) 0) →
      esum d (fun x y => if s(x, y) ∈ R then 0
          else max (f x - f y - dcost P s L0 d Y s(x, y)) 0)
        ≤ esum d (fun x y => ψ s(x, y) * max (f x - f y) 0) →
      esum d (fun x y => ψ s(x, y) * max (f x - f y) 0) ≤ B * (2 ^ d / 2) ∧
      esum d (fun x y => ψ s(x, y) * max (f x - f y - H0) 0) ≤ u * (2 ^ d / 2))
    (hmap : ∀ f : Cube d → ℝ, ∑ a : Ed d, |f a.src - f a.tgt| ≤ 6 * d * B * (2 ^ d / 2) →
      ∃ π : Cube d → Cube d, ∑ v, |f v - f (π v)| ≤ 48 * B * (2 ^ d / 2) ∧ Test π H u J0 M0)
    (hb : phi s lam d Y M0 ≤ (b + η) * 2 ^ d) (hbb : b ≤ bet + u) (hη : η ≤ u)
    (hRs : (4 * lam + 32 * (H * 2 ^ J0)) * #R ≤ u * 2 ^ d) :
    ∃ M : Finset (Sym2 (Cube d)), Disjoint M R ∧ IsTwoFactor (Q d) (M ∪ R) ∧
      ∑ e ∈ M, dcost P s L0 d Y e ≤ (bet + 5 * u) * 2 ^ d := by
  classical
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set m : ℝ := 2 ^ d / 2 with hm
  have hm0 : 0 < m := by positivity
  -- the degrees to be realised
  set r : Cube d → ℝ := fun v => 2 - if v ∈ vertsOf R then 1 else 0 with hr
  have hψ0 : ∀ a : Ed d, 0 ≤ ψ a.ed := flow_nonneg hψ
  set D : Ed d → ℝ := fun a => dcost P s L0 d Y a.ed with hD
  have hD0 : ∀ a, 0 ≤ D a := fun a => le_max_of_le_left (Real.rpow_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) _)
  -- the optimal completion and its prices
  set E := {a : Ed d // a.ed ∉ R} with hE
  set src : E → Ev d := fun a => a.1.1 with hsrc
  set tgt : E → {x : Cube d // ¬ isEvenV x} := fun a =>
    ⟨a.1.tgt, by unfold Ed.tgt; rw [isEvenV_flipAt, not_not]; exact a.1.1.2⟩ with htgt
  have hinj : Function.Injective fun a : E => (src a, tgt a) := by
    intro a c h
    simp only [Prod.mk.injEq, hsrc, htgt, Subtype.mk.injEq] at h
    refine Subtype.ext (ed_injective ?_)
    unfold Ed.ed Ed.src
    rw [h.1, h.2]
  have hsumE : ∀ (p : Ed d → Prop) [DecidablePred p] (F : Ed d → ℝ),
      (∀ a : Ed d, a.ed ∈ R → F a = 0) →
      ∑ e ∈ univ.filter (fun e : E => p e.1), F e.1 = ∑ a ∈ univ.filter p, F a := by
    intro p _ F hF
    rw [sum_filter, sum_filter]
    rw [← sum_subtype (univ.filter fun a : Ed d => a.ed ∉ R) (fun a => by simp)
      (fun a => if p a then F a else 0), sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases c : a.ed ∈ R
    · rw [if_neg (not_not_intro c), hF a c, ite_self]
    · rw [if_pos c]
  set rA : Ev d → ℕ := fun x => if x.1 ∈ vertsOf R then 1 else 2 with hrA
  set rB : {x : Cube d // ¬ isEvenV x} → ℕ := fun x => if x.1 ∈ vertsOf R then 1 else 2 with hrB
  have hrr : ∀ v : Cube d, (((if v ∈ vertsOf R then 1 else 2 : ℕ)) : ℝ) = r v := by
    intro v
    simp only [hr]
    split_ifs <;> norm_num
  have hdegψ : ∀ v, ∑ i, ψ s(v, flipAt i v) = r v := hψ.deg
  have hfeas : Bip.Feasible src tgt rA rB (fun a => ψ a.1.ed) := by
    refine ⟨fun a => ⟨hψ0 _, ?_⟩, fun x => ?_, fun y => ?_⟩
    · refine (hψ.bounds _ (ed_mem _) a.2).2.trans ?_
      rw [div_le_one hd0]; exact_mod_cast hdJ'
    · rw [hsumE (fun a => a.1 = x) (fun a => ψ a.ed) (fun a h => hψ.zero _ h), hrA]
      simp only
      rw [hrr, ← hdegψ]
      refine sum_bij' (fun a _ => a.2) (fun i _ => (x, i)) (fun _ _ => mem_univ _)
        (fun _ _ => by simp) (fun a h => ?_) (fun _ _ => rfl) (fun a h => ?_)
      · rw [mem_filter] at h; rw [← h.2]
      · rw [mem_filter] at h; rw [← h.2]; rfl
    · have hp : ∀ a : E, (tgt a = y) = (a.1.tgt = y.1) := fun a => by
        simp only [htgt, Subtype.ext_iff]
      simp only [hp]
      rw [hsumE (fun a => a.tgt = y.1) (fun a => ψ a.ed) (fun a h => hψ.zero _ h), hrB]
      simp only
      rw [hrr, ← hdegψ]
      have hy : ∀ i, isEvenV (flipAt i y.1) := fun i => by
        rw [isEvenV_flipAt]; exact y.2
      refine sum_bij' (fun a _ => a.2) (fun i _ => (⟨flipAt i y.1, hy i⟩, i))
        (fun _ _ => mem_univ _) (fun i _ => ?_) (fun a h => ?_) (fun _ _ => rfl) (fun a h => ?_)
      · rw [mem_filter]; exact ⟨mem_univ _, flipAt_flipAt _ _⟩
      · rw [mem_filter] at h
        have h2 : flipAt a.2 y.1 = a.1.1 := by
          rw [← h.2]; exact flipAt_flipAt _ _
        exact Prod.ext (Subtype.ext h2) rfl
      · rw [mem_filter] at h
        change ψ s(a.1.1, flipAt a.2 a.1.1) = ψ s(y.1, flipAt a.2 y.1)
        have h2 : flipAt a.2 a.1.1 = y.1 := h.2
        have h3 : flipAt a.2 y.1 = a.1.1 := by rw [← h2, flipAt_flipAt]
        rw [h2, h3, Sym2.eq_swap]
  obtain ⟨Ms, hMf, p, q, hp1, hp2⟩ := Bip.exists_prices hinj hfeas (fun a : E => D a.1)
  set M : Finset (Sym2 (Cube d)) := Ms.image fun a => a.1.ed with hM
  have hMR : Disjoint M R := by
    rw [disjoint_left]
    intro e he
    obtain ⟨a, -, rfl⟩ := mem_image.1 he
    exact a.2
  have hMe : ∀ e ∈ M, e ∈ (Q d).edgeSet := fun e he => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 he
    exact ed_mem _
  have hMmem : ∀ a : E, a.1.ed ∈ M ↔ a ∈ Ms := by
    intro a
    constructor
    · intro h
      obtain ⟨c, hc, h2⟩ := mem_image.1 h
      have : c = a := Subtype.ext (ed_injective h2)
      exact this ▸ hc
    · exact fun h => mem_image_of_mem _ h
  set x : Ed d → ℝ := fun a => if a.ed ∈ M then 1 else 0 with hx
  -- the degrees of `M`
  set f : Cube d → ℝ := fun v =>
    if h : isEvenV v then p ⟨v, h⟩ else q ⟨v, h⟩ with hf
  have hfs : ∀ a : E, f a.1.src = p (src a) := by
    intro a
    have h : isEvenV a.1.src := a.1.1.2
    simp only [hf, dif_pos h]
    rfl
  have hft : ∀ a : E, f a.1.tgt = q (tgt a) := by
    intro a
    have h : ¬ isEvenV a.1.tgt := (tgt a).2
    simp only [hf, dif_neg h]
    rfl
  have hdegM : ∀ v : Cube d, (#{e ∈ M | v ∈ e} : ℝ) = r v := by
    intro v
    have hcount : ∀ (p' : E → Prop) [DecidablePred p'], (∀ a ∈ Ms, (v ∈ a.1.ed ↔ p' a)) →
        (#{e ∈ M | v ∈ e} : ℝ)
          = ∑ e ∈ univ.filter p', if e ∈ Ms then (1:ℝ) else 0 := by
      intro p' _ h
      rw [sum_boole]
      congr 1
      have e1 : M.filter (fun e => v ∈ e)
          = ((univ.filter p').filter fun e => e ∈ Ms).image fun a => a.1.ed := by
        rw [hM, filter_image]
        congr 1
        ext a
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun c => ⟨(h a c.1).1 c.2, c.1⟩, fun c => ⟨c.2, (h a c.2).2 c.1⟩⟩
      rw [e1, card_image_of_injective]
      intro a c hac
      exact Subtype.ext (ed_injective hac)
    by_cases hv : isEvenV v
    · rw [hcount (fun a => src a = ⟨v, hv⟩) fun a _ => ?_, hMf.degA, hrA]
      · simp only
        exact hrr v
      · unfold Ed.ed
        rw [Sym2.mem_iff]
        simp only [hsrc, Subtype.ext_iff, Ed.src]
        constructor
        · rintro (c | c)
          · exact c.symm
          · exfalso
            have := (tgt a).2
            simp only [htgt] at this
            exact this (c ▸ hv)
        · exact fun c => Or.inl c.symm
    · rw [hcount (fun a => tgt a = ⟨v, hv⟩) fun a _ => ?_, hMf.degB, hrB]
      · simp only
        exact hrr v
      · unfold Ed.ed
        rw [Sym2.mem_iff]
        simp only [htgt, Subtype.ext_iff]
        constructor
        · rintro (c | c)
          · exact absurd (c ▸ a.1.1.2) hv
          · exact c.symm
        · exact fun c => Or.inr c.symm
  have htwo : IsTwoFactor (Q d) (M ∪ R) := by
    refine ⟨fun e he => ?_, fun v => ?_⟩
    · rcases mem_union.1 he with h | h
      exacts [hMe e h, hR.edges e h]
    · rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hMR), deg_adm hR v]
      have h := hdegM v
      simp only [hr] at h
      split_ifs at h ⊢ with c
      · have : #{e ∈ M | v ∈ e} = 1 := by
          have h' : (#{e ∈ M | v ∈ e} : ℝ) = 1 := by rw [h]; norm_num
          exact_mod_cast h'
        omega
      · have : #{e ∈ M | v ∈ e} = 2 := by
          have h' : (#{e ∈ M | v ∈ e} : ℝ) = 2 := by rw [h]; norm_num
          exact_mod_cast h'
        omega
  refine ⟨M, hMR, htwo, ?_⟩
  set g : Ed d → ℝ := fun a => f a.src - f a.tgt with hg
  have hxR : ∀ a : Ed d, a.ed ∈ R → x a = 0 := fun a h => by
    simp only [hx]
    rw [if_neg (disjoint_right.1 hMR h)]
  -- complementary slackness
  have hcs1 : ∀ a : Ed d, a.ed ∈ M → D a ≤ g a := by
    intro a h
    have haR : a.ed ∉ R := disjoint_left.1 hMR h
    have h2 := hp1 ⟨a, haR⟩ ((hMmem ⟨a, haR⟩).1 h)
    rw [← hfs, ← hft] at h2
    exact h2
  have hcs2 : ∀ a : Ed d, a.ed ∉ M → a.ed ∉ R → g a ≤ D a := by
    intro a h haR
    have h2 := hp2 ⟨a, haR⟩ (fun c => h ((hMmem ⟨a, haR⟩).2 c))
    rw [← hfs, ← hft] at h2
    exact h2
  have hdegx : ∀ v, ∑ i, (if s(v, flipAt i v) ∈ M then (1:ℝ) else 0) = r v := fun v => by
    rw [← card_incident hMe, hdegM]
  have hxg : ∑ a, x a * g a = ∑ a, ψ a.ed * g a := by
    have h1 := sum_diff (fun e => if e ∈ M then (1:ℝ) else 0) f
    have h2 := sum_diff ψ f
    simp only [hdegx] at h1
    simp only [hdegψ] at h2
    exact h1.trans h2.symm
  set C := ∑ a, x a * D a with hC
  set Ex : ℝ := ∑ a : Ed d, (if a.ed ∈ R then 0 else max (g a - D a) 0) with hEx
  have hsplit : ∑ a, x a * g a = C + Ex := by
    rw [hC, hEx, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [hx]
    by_cases c : a.ed ∈ M
    · have h1 := hcs1 a c
      rw [if_pos c, if_neg (disjoint_left.1 hMR c), max_eq_left (by linarith)]
      ring
    · rw [if_neg c, zero_mul, zero_mul, zero_add]
      split_ifs with cR
      · rfl
      · rw [max_eq_right (by linarith [hcs2 a c cR])]
  have hC0 : 0 ≤ C := sum_nonneg fun a _ => mul_nonneg
    (by simp only [hx]; split_ifs <;> norm_num) (hD0 a)
  have hEx0 : 0 ≤ Ex := sum_nonneg fun a _ => by
    split_ifs
    exacts [le_rfl, le_max_right _ _]
  -- the prices
  set Mp : ℝ := ∑ a, ψ a.ed * max (g a) 0 with hMp
  have hMpg : ∑ a, ψ a.ed * g a ≤ Mp :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hψ0 a)
  have hgpsi : 0 ≤ ∑ a, ψ a.ed * g a := by
    rw [← hxg, hsplit]; linarith
  have habs : ∑ a, ψ a.ed * |g a| ≤ 2 * Mp := by
    have h : ∑ a, ψ a.ed * |g a| = 2 * Mp - ∑ a, ψ a.ed * g a := by
      rw [hMp, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rcases le_total (g a) 0 with c | c
      · rw [abs_of_nonpos c, max_eq_right c]; ring
      · rw [abs_of_nonneg c, max_eq_left c]; ring
    linarith
  have h1 : esum d (fun y z => ψ s(y, z) * |f y - f z|)
      ≤ 2 * esum d (fun y z => ψ s(y, z) * max (f y - f z) 0) := by
    rw [esum_eq, esum_eq]; exact habs
  have h2 : esum d (fun y z => if s(y, z) ∈ R then 0
        else max (f y - f z - dcost P s L0 d Y s(y, z)) 0)
      ≤ esum d (fun y z => ψ s(y, z) * max (f y - f z) 0) := by
    rw [esum_eq, esum_eq]
    change Ex ≤ Mp
    have := hsplit
    rw [hxg] at this
    linarith
  obtain ⟨hMpB, hMpH⟩ := hPr f h1 h2
  rw [esum_eq] at hMpB hMpH
  change Mp ≤ B * m at hMpB
  change ∑ a, ψ a.ed * max (g a - H0) 0 ≤ u * m at hMpH
  have hnorm : ∑ a : Ed d, |f a.src - f a.tgt| ≤ 6 * d * B * m := by
    refine (norm_le_flow hR hψ hdJ f).trans ?_
    have h3 := habs.trans (mul_le_mul_of_nonneg_left hMpB zero_le_two)
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 3 * d by positivity)
    exact h4.trans_eq (by ring)
  obtain ⟨π, hδsum, htest⟩ := hmap f hnorm
  -- the choice of the level
  set δ : Cube d → ℝ := fun v => f v - f (π v) with hδ
  set K : ℕ → ℝ := fun i => H * 2 ^ i with hK
  set X : ℕ → Finset (Cube d) := fun i => univ.filter fun v => K i < |δ v| with hX
  have hJ00 : (0:ℝ) < J0 := lt_of_lt_of_le (by positivity) hJ0
  have hJ0n : 0 < J0 := by exact_mod_cast hJ00
  have hsumK : ∑ i ∈ range J0, K i * #(X i) ≤ 2 * (48 * B * m) := by
    have h3 : ∑ i ∈ range J0, K i * #(X i)
        = ∑ v, ∑ i ∈ range J0, (if K i < |δ v| then K i else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [h3]
    refine (sum_le_sum fun v _ => sum_dyadic_lt hH.le (abs_nonneg (δ v)) J0).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hδsum zero_le_two
  obtain ⟨i, hiJ, hi⟩ : ∃ i < J0, K i * #(X i) ≤ 2 * (48 * B * m) / J0 := by
    by_contra hc
    push Not at hc
    have h3 := sum_lt_sum_of_nonempty (nonempty_range_iff.2 hJ0n.ne')
      (fun i hi => hc i (mem_range.1 hi))
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hJ00.ne'] at h3
    linarith
  set k0 := K i with hk0
  set Xs := X i with hXs
  have hKH : H ≤ k0 := by
    rw [hk0]; exact le_mul_of_one_le_right hH.le (one_le_pow₀ one_le_two)
  have hk00 : 0 < k0 := lt_of_lt_of_le hH hKH
  have hKmax : k0 ≤ H * 2 ^ J0 := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one_le_two hiJ.le) hH.le
  have hKX : 32 * (k0 * #Xs) ≤ u * m := by
    refine (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 32)).trans ?_
    have h3 : 64 * (48 * B) ≤ J0 * u := (div_le_iff₀ hu).1 hJ0
    have h4 := mul_le_mul_of_nonneg_right h3 hm0.le
    rw [mul_div_assoc', div_le_iff₀ hJ00]
    linarith
  set z : Cube d → ℝ := fun v => if v ∈ Xs then 0 else δ v with hz
  have hzK : ∀ v, |z v| ≤ k0 := by
    intro v
    simp only [hz]
    split_ifs with c
    · rw [abs_zero]; exact hk00.le
    · exact not_lt.1 fun h => c (mem_filter.2 ⟨mem_univ _, h⟩)
  set h : Ed d → ℝ := fun a => z a.src - z a.tgt with hh
  set k : Ed d → ℝ := fun a => g a - h a with hk
  set qq : Ed d → ℝ := fun a => clipR (4 * k0) (k a) with hqq
  set q' : Ed d → ℝ := fun a => clipR (4 * k0) (f (π a.src) - f (π a.tgt)) with hq'
  have h4k : (0:ℝ) ≤ 4 * k0 := by positivity
  have hqabs : ∀ a, |qq a| ≤ 4 * k0 := fun a => clip_abs h4k _
  have hhabs : ∀ a, |h a| ≤ 2 * k0 := fun a => by
    refine (abs_sub _ _).trans ?_
    linarith [hzK a.src, hzK a.tgt]
  set x0 : Ed d → ℝ := fun a => if a.ed ∈ M0 then 1 else 0 with hx0
  have hx00 : ∀ a, 0 ≤ x0 a := fun a => by simp only [hx0]; split_ifs <;> norm_num
  -- the test
  have hT : |∑ a, (x0 a - 2 / d) * q' a| ≤ u * m := htest f i hiJ
  have hdiff : ∀ a : Ed d, |(x0 a - 2 / d) * qq a - (x0 a - 2 / d) * q' a|
      ≤ 8 * k0 * ((x0 a + 2 / d) * ((if a.src ∈ Xs then 1 else 0)
          + (if a.tgt ∈ Xs then 1 else 0))) := by
    intro a
    have h2d : (0:ℝ) ≤ 2 / d := by positivity
    by_cases c : a.src ∈ Xs ∨ a.tgt ∈ Xs
    · have h1 : (1:ℝ) ≤ (if a.src ∈ Xs then 1 else 0) + (if a.tgt ∈ Xs then 1 else 0) := by
        rcases c with c | c
        · rw [if_pos c]; split_ifs <;> norm_num
        · rw [if_pos c]; split_ifs <;> norm_num
      have h2 : |x0 a - 2 / d| ≤ x0 a + 2 / d := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (hx00 a), abs_of_nonneg h2d]
      have h3 : |qq a - q' a| ≤ 8 * k0 := by
        refine (abs_sub _ _).trans ?_
        have := clip_abs h4k (f (π a.src) - f (π a.tgt))
        change |q' a| ≤ 4 * k0 at this
        linarith [hqabs a]
      rw [← mul_sub, abs_mul]
      refine (mul_le_mul h2 h3 (abs_nonneg _) (add_nonneg (hx00 a) h2d)).trans ?_
      have h4 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (show (0:ℝ) ≤ 8 * k0 by positivity) (add_nonneg (hx00 a) h2d))
      linarith
    · rw [not_or] at c
      have e : k a = f (π a.src) - f (π a.tgt) := by
        simp only [hk, hh, hg, hz, hδ, if_neg c.1, if_neg c.2]; ring
      have : qq a = q' a := by simp only [hqq, hq', e]
      rw [this, sub_self, abs_zero, if_neg c.1, if_neg c.2, add_zero, mul_zero, mul_zero]
  have hdeg0 : ∀ v, ∑ i, (if s(v, flipAt i v) ∈ M0 then (1:ℝ) else 0) ≤ 2 := fun v => by
    rw [← card_incident fun e he => (hM0 e he).1]
    exact_mod_cast hM0d v
  have hXsum : ∑ a : Ed d, (x0 a + 2 / d) * ((if a.src ∈ Xs then 1 else 0)
      + (if a.tgt ∈ Xs then 1 else 0)) ≤ 4 * #Xs := by
    have h3 := sum_ends (fun e => (if e ∈ M0 then (1:ℝ) else 0) + 2 / d)
      (fun v => if v ∈ Xs then 1 else 0)
    refine h3.trans_le ?_
    have h5 : ∀ v : Cube d, ∑ i, ((if s(v, flipAt i v) ∈ M0 then (1:ℝ) else 0) + 2 / d) ≤ 4 := by
      intro v
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hd0.ne']
      linarith [hdeg0 v]
    refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h5 v)
      (show (0:ℝ) ≤ if v ∈ Xs then 1 else 0 by split_ifs <;> norm_num)).trans_eq ?_
    rw [← sum_mul, sum_boole, filter_univ_mem, mul_comm]
  have hT2 : |∑ a, (x0 a - 2 / d) * qq a| ≤ 2 * (u * m) := by
    have h3 : |∑ a, (x0 a - 2 / d) * qq a - ∑ a, (x0 a - 2 / d) * q' a|
        ≤ 8 * k0 * (4 * #Xs) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hdiff a).trans ?_)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hXsum (by positivity)
    have h4 := abs_sub_abs_le_abs_sub (∑ a, (x0 a - 2 / d) * qq a)
      (∑ a, (x0 a - 2 / d) * q' a)
    linarith
  -- the set `M1`
  set M1 := M0.filter fun e => ∀ v ∈ e, v ∉ vertsOf R with hM1
  have hM1sub : M1 ⊆ M0 := filter_subset _ _
  have hM1e : ∀ e ∈ M1, e ∈ (Q d).edgeSet := fun e he => (hM0 e (hM1sub he)).1
  have hrem : #(M0 \ M1) ≤ 4 * #R := by
    have hsub : M0 \ M1 ⊆ (vertsOf R).biUnion fun v => M0.filter fun e => v ∈ e := by
      intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
      rw [hM1, mem_filter, not_and] at h2
      have h3 := h2 h1
      push Not at h3
      obtain ⟨v, hv, hvR⟩ := h3
      exact mem_biUnion.2 ⟨v, hvR, mem_filter.2 ⟨h1, hv⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ 2 fun v _ => hM0d v).trans_eq ?_
    rw [card_verts_eq hR, smul_eq_mul]; ring
  set x1 : Ed d → ℝ := fun a => if a.ed ∈ M1 then 1 else 0 with hx1
  have hx1R : ∀ a : Ed d, a.ed ∈ R → x1 a = 0 := by
    intro a haR
    simp only [hx1]
    refine if_neg fun c => ?_
    have h2 := (mem_filter.1 c).2
    have hmem : a.src ∈ a.ed := Sym2.mem_mk_left _ _
    exact h2 _ hmem (mem_filter.2 ⟨mem_univ _, _, haR, hmem⟩)
  have hx10 : ∀ a : Ed d, |x1 a - x0 a| = if a.ed ∈ M0 \ M1 then (1:ℝ) else 0 := by
    intro a
    simp only [hx1, hx0, Finset.mem_sdiff]
    by_cases c1 : a.ed ∈ M1
    · rw [if_pos c1, if_pos (hM1sub c1), sub_self, abs_zero, if_neg fun c => c.2 c1]
    · by_cases c0 : a.ed ∈ M0
      · rw [if_neg c1, if_pos c0, if_pos ⟨c0, c1⟩]; norm_num
      · rw [if_neg c1, if_neg c0, sub_self, abs_zero, if_neg fun c => c0 c.1]
  have hsum10 : ∑ a : Ed d, |x1 a - x0 a| ≤ 4 * #R := by
    simp only [hx10]
    have h3 := sum_ed_mem (S := M0 \ M1) (fun e he => (hM0 e (Finset.mem_sdiff.1 he).1).1)
      (fun _ => (1:ℝ))
    rw [h3, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hrem
  have hsumψ : ∑ a : Ed d, |2 / d - ψ a.ed| ≤ 4 * #R := by
    have h3 := hψ.close
    rw [esum_eq] at h3
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) h3
    rw [abs_sub_comm]; rfl
  have c1 : |∑ a, (x1 a - ψ a.ed) * qq a| ≤ 2 * (u * m) + 32 * k0 * #R := by
    have h3 : |∑ a, (x1 a - ψ a.ed) * qq a - ∑ a, (x0 a - 2 / d) * qq a|
        ≤ 4 * k0 * (8 * #R) := by
      rw [← sum_sub_distrib]
      have h4 : ∀ a : Ed d, |(x1 a - ψ a.ed) * qq a - (x0 a - 2 / d) * qq a|
          ≤ 4 * k0 * (|x1 a - x0 a| + |2 / d - ψ a.ed|) := by
        intro a
        rw [← sub_mul, abs_mul, mul_comm (4 * k0)]
        refine mul_le_mul ?_ (hqabs a) (abs_nonneg _) (by positivity)
        have e : x1 a - ψ a.ed - (x0 a - 2 / d) = (x1 a - x0 a) + (2 / d - ψ a.ed) := by ring
        rw [e]; exact abs_add_le _ _
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => h4 a).trans ?_)
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 := abs_sub_abs_le_abs_sub (∑ a, (x1 a - ψ a.ed) * qq a)
      (∑ a, (x0 a - 2 / d) * qq a)
    linarith
  have c2 : ∑ a, ψ a.ed * (k a - qq a) ≤ u * m := by
    refine le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hψ0 a)) hMpH
    have h1 := (abs_le.1 (hhabs a)).1
    have h2 : k a - qq a ≤ max (k a - 4 * k0) 0 := by
      simp only [hqq, clipR]
      rcases le_total (k a) (4 * k0) with c | c
      · rw [min_eq_right c]
        have := le_max_right (-(4 * k0)) (k a)
        exact le_max_of_le_right (by linarith)
      · rw [min_eq_left c, max_eq_right (by linarith)]
        exact le_max_left _ _
    refine h2.trans (max_le_max ?_ le_rfl)
    simp only [hk]
    linarith
  set d1 : Cube d → ℝ := fun v => ∑ i, if s(v, flipAt i v) ∈ M1 then (1:ℝ) else 0 with hd1'
  have hd1c : ∀ v, d1 v = (#{e ∈ M1 | v ∈ e} : ℝ) := fun v => (card_incident hM1e v).symm
  have hd1r : ∀ v, d1 v ≤ r v := by
    intro v
    rw [hd1c]
    simp only [hr]
    split_ifs with c
    · have : M1.filter (fun e => v ∈ e) = ∅ :=
        filter_eq_empty_iff.2 fun e he hv => (mem_filter.1 he).2 v hv c
      rw [this, card_empty, Nat.cast_zero]; norm_num
    · rw [sub_zero]
      exact_mod_cast (card_le_card (filter_subset_filter _ hM1sub)).trans (hM0d v)
  have hsumd1 : ∑ v, d1 v = 2 * #M1 := by
    have h3 := sum_ends (fun e => if e ∈ M1 then (1:ℝ) else 0) (fun _ => (1:ℝ))
    simp only [one_mul] at h3
    rw [← h3, ← sum_mul]
    have h4 := sum_ed_mem hM1e (fun _ => (1:ℝ))
    rw [h4, sum_const, nsmul_eq_mul, mul_one, mul_comm]
    norm_num
  have hsumr : ∑ v, r v = 2 * 2 ^ d - 2 * #R := by
    simp only [hr]
    rw [sum_sub_distrib, sum_const, card_univ, sum_boole, filter_univ_mem, card_verts_eq hR,
      nsmul_eq_mul]
    have : Fintype.card (Cube d) = 2 ^ d := by
      change Fintype.card (Fin d → Bool) = 2 ^ d
      rw [Fintype.card_fun]; simp
    rw [this]; push_cast; ring
  set slack : ℝ := 2 ^ d - #R - #M1 with hslack
  have hslack2 : ∑ v, (r v - d1 v) = 2 * slack := by
    rw [sum_sub_distrib, hsumr, hsumd1, hslack]; ring
  have hslack0 : 0 ≤ slack := by
    have : 0 ≤ ∑ v, (r v - d1 v) := sum_nonneg fun v _ => by linarith [hd1r v]
    linarith
  have c3 : -(2 * k0 * slack) ≤ ∑ a, (x1 a - ψ a.ed) * h a := by
    have h3 : ∑ a, (x1 a - ψ a.ed) * h a = ∑ v, sg v * z v * (d1 v - r v) := by
      have h4 := sum_diff (fun e => (if e ∈ M1 then (1:ℝ) else 0) - ψ e) z
      refine h4.trans (sum_congr rfl fun v _ => ?_)
      rw [sum_sub_distrib, hdegψ]
    have h5 : ∀ v, -(k0 * (r v - d1 v)) ≤ sg v * z v * (d1 v - r v) := by
      intro v
      have h6 : |sg v * z v| ≤ k0 := by
        have : |sg v| = 1 := by unfold sg; split_ifs <;> norm_num
        rw [abs_mul, this, one_mul]; exact hzK v
      have h7 : |sg v * z v * (d1 v - r v)| ≤ k0 * (r v - d1 v) := by
        rw [abs_mul, abs_sub_comm, abs_of_nonneg (show 0 ≤ r v - d1 v by linarith [hd1r v])]
        exact mul_le_mul_of_nonneg_right h6 (by linarith [hd1r v])
      exact (abs_le.1 h7).1
    rw [h3]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => h5 v)
    rw [sum_neg_distrib, ← mul_sum, hslack2]; ring
  -- assembling
  have hpt : ∀ a : Ed d, x1 a * (h a + qq a)
      ≤ x1 a * D a + (if a.ed ∈ R then 0 else max (g a - D a) 0) := by
    intro a
    by_cases cR : a.ed ∈ R
    · rw [hx1R a cR, if_pos cR]; simp
    rw [if_neg cR]
    have h1 := abs_le.1 (hhabs a)
    have h2 : h a + qq a ≤ D a + max (g a - D a) 0 := by
      have h3 : h a + qq a ≤ max (g a) 0 := by
        have hg' : g a = h a + k a := by simp only [hk]; ring
        simp only [hqq, clipR]
        rcases le_total (-(4 * k0)) (k a) with c | c
        · have : min (4 * k0) (k a) ≤ k a := min_le_right _ _
          have h4 : -(4 * k0) ≤ min (4 * k0) (k a) := le_min (by linarith) c
          rw [max_eq_right h4]
          exact le_max_of_le_left (by linarith)
        · rw [min_eq_right (by linarith), max_eq_left c]
          exact le_max_of_le_right (by linarith [h1.2])
      refine h3.trans (max_le ?_ ?_)
      · linarith [le_max_left (g a - D a) 0]
      · linarith [le_max_right (g a - D a) 0, hD0 a]
    simp only [hx1]
    split_ifs
    · rw [one_mul, one_mul]; exact h2
    · rw [zero_mul, zero_mul, zero_add]; exact le_max_right _ _
  have htot : ∑ a, x1 a * (h a + qq a) ≤ ∑ a, x1 a * D a + Ex := by
    rw [hEx, ← sum_add_distrib]
    exact sum_le_sum fun a _ => hpt a
  have hdecomp : ∑ a, x1 a * (h a + qq a)
      = ∑ a, (x1 a - ψ a.ed) * h a + ∑ a, (x1 a - ψ a.ed) * qq a
        + (∑ a, ψ a.ed * g a - ∑ a, ψ a.ed * (k a - qq a)) := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [hk]; ring
  have hCle : C ≤ ∑ a, x1 a * D a + 2 * k0 * slack + 3 * (u * m) + 32 * k0 * #R := by
    have h3 := (abs_le.1 c1).1
    have h4 : C = ∑ a, ψ a.ed * g a - Ex := by
      rw [← hxg, hsplit]; ring
    linarith
  -- the cost of `M1`
  have hDW : ∑ a, x1 a * D a = ∑ e ∈ M1, wt s d Y e := by
    have h3 := sum_ed_mem hM1e (wt s d Y)
    rw [← h3]
    refine sum_congr rfl fun a _ => ?_
    simp only [hx1]
    split_ifs with c
    swap
    · exact zero_mul _
    rw [one_mul]
    have hW := (hM0 _ (hM1sub c)).2
    have hW0 : 0 ≤ wt s d Y a.ed :=
      Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) _
    simp only [hD, dcost]
    refine max_eq_left ?_
    set w := wt s d Y a.ed with hw
    rcases hW0.lt_or_eq with hw0 | hw0
    swap
    · rw [← hw0, Real.zero_rpow (by linarith), mul_zero]
    have hL00 : 0 < L0 := lt_of_lt_of_le one_pos hL01
    have e : L0 ^ (1 - P.a) * w ^ P.a = w * (w / L0) ^ (P.a - 1) := by
      rw [Real.div_rpow hw0.le hL00.le, show (1:ℝ) - P.a = -(P.a - 1) by ring,
        Real.rpow_neg hL00.le, Real.rpow_sub_one hw0.ne']
      field_simp
    rw [e]
    refine mul_le_of_le_one_right hw0.le (Real.rpow_le_one (div_nonneg hw0.le hL00.le) ?_
      (by linarith))
    rw [div_le_one hL00]
    exact hW.trans hL0
  have hphi : ∑ e ∈ M1, wt s d Y e + lam * slack ≤ phi s lam d Y M0 + 4 * lam * #R := by
    have hlam0 : 0 ≤ lam := le_trans (by positivity) hlam
    have h3 : ∑ e ∈ M1, wt s d Y e ≤ ∑ e ∈ M0, wt s d Y e :=
      sum_le_sum_of_subset_of_nonneg hM1sub fun e _ _ =>
        Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) _
    have h4 : (#M0 : ℝ) ≤ #M1 + 4 * #R := by
      have h5 := card_sdiff_add_card_eq_card hM1sub
      have : #M0 ≤ #M1 + 4 * #R := by omega
      exact_mod_cast this
    unfold phi
    have h6 := mul_le_mul_of_nonneg_left
      (show slack ≤ 2 ^ d - #M0 + 4 * #R by
        have : (0:ℝ) ≤ #R := Nat.cast_nonneg _
        rw [hslack]; linarith) hlam0
    linarith
  have hfinal : ∑ e ∈ M, dcost P s L0 d Y e = C := by
    have h3 := sum_ed_mem hMe (fun e => dcost P s L0 d Y e)
    rw [← h3, hC]
    refine sum_congr rfl fun a _ => ?_
    simp only [hx, hD]
    split_ifs
    exacts [(one_mul _).symm, (zero_mul _).symm]
  rw [hfinal]
  have h7 : 2 * k0 * slack ≤ lam * slack :=
    mul_le_mul_of_nonneg_right (by linarith) hslack0
  have h8 : 32 * k0 * #R ≤ 32 * (H * 2 ^ J0) * #R :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h9 : (b + η) * 2 ^ d ≤ (bet + 2 * u) * 2 ^ d :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hum : u * m = u * 2 ^ d / 2 := by rw [hm]; ring
  have hfin : (0:ℝ) ≤ u * 2 ^ d := by positivity
  linarith

end det

end HyperTours
