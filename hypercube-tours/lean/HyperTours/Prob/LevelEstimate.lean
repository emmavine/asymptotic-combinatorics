module

public import HyperTours.Prob.Level

/-!
# The level estimate under the conditional law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace HyperTours

open Cyc

variable {d : ℕ}

/-- The price difference along the edge `e`. -/
def gdiff (f : Cube d → ℝ) (e : Ed d) : ℝ := f e.src - f e.tgt

/-- The right side of the level inequality. -/
noncomputable def Lam (Cl σ B t : ℝ) (κ d : ℕ) : ℝ :=
  Cl * (2 ^ d / 2) * d * (B * Real.log (Real.exp 1 + t / B) / t + (d:ℝ) ^ (-(κ:ℝ)) * Real.log d)
    / min (t ^ σ) d

/-- Some price vector violates the level inequality at `t`. -/
def levelBad (P : Params) (s L0 Cl B t : ℝ) (κ d : ℕ) (R : Finset (Sym2 (Cube d))) :
    Set (Sym2 (Cube d) → ℝ) :=
  {Y | ∃ f : Cube d → ℝ,
    ∑ e : Ed d, |gdiff f e| ≤ 6 * B * (2 ^ d / 2) * d ∧
    ∑ e ∈ ordE R, max (gdiff f e - dfun P s L0 d (Y e.ed)) 0 ≤ B * (2 ^ d / 2) ∧
    Lam Cl (s / P.a) B t κ d < #{e ∈ ordE R | t ≤ gdiff f e}}

theorem level_estimate (P : Params) {s : ℝ} (hs : 0 < s) (hP : P.Valid s) (κ : ℕ) :
    ∃ Cl : ℝ, 0 < Cl ∧ ∀ᶠ d : ℕ in atTop, ∀ R, Admissible P d R → ∀ L0 : ℝ, 1 ≤ L0 →
      ∀ B : ℝ, 0 < B → ∀ t : ℝ, 1 ≤ t →
        (condMarks P d R).real (levelBad P s L0 Cl B t κ d R)
          ≤ 2 * Real.exp (-((2 ^ d / 2) * (d:ℝ) ^ (-(κ:ℝ)))) := by
  classical
  obtain ⟨C, hC, hcen⟩ := exists_centres κ
  obtain ⟨Cc, hCc, hcond⟩ := cond_bounds P hP
  set c0 : ℝ := (4:ℝ) ^ (-s) / 2 with hc0
  have hc00 : 0 < c0 := half_pos (Real.rpow_pos_of_pos (by norm_num) _)
  set C2 : ℝ := 384 * κ + 8 with hC2
  set C3 : ℝ := 2 * C * (κ + 1) + 1 with hC3
  have hC20 : 0 < C2 := by positivity
  have hC30 : 1 ≤ C3 := by
    have : 0 ≤ 2 * C * (κ + 1) := by positivity
    linarith
  set Cl : ℝ := 16 * (C2 + C3 + 1) / c0 with hCl
  have hCl0 : 0 < Cl := div_pos (by linarith) hc00
  have hc0Cl : c0 * Cl = 16 * (C2 + C3 + 1) := by
    rw [hCl]; field_simp
  refine ⟨Cl, hCl0, ?_⟩
  have hsm : ∀ᶠ d : ℕ in atTop, 16 * Cc * (d:ℝ) ^ (-(1/2) : ℝ) ≤ c0 := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := h.const_mul (16 * Cc)
    rw [mul_zero] at h2
    exact h2.eventually (Iic_mem_nhds hc00)
  filter_upwards [hcen, hcond, hsm, eventually_ge_atTop 3] with d hcd hcondd hsmd hd3 R hR L0 hL
    B hB t ht
  obtain ⟨T, _, _, π, himg, havg⟩ := hcd
  obtain ⟨hpos, hDb⟩ := hcondd R hR
  have hd1 : 1 ≤ d := by omega
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hd0 : (0:ℝ) < d := one_pos.trans_le hdR
  have ht0 : 0 < t := one_pos.trans_le ht
  set m : ℝ := 2 ^ d / 2 with hm
  have hm0 : 0 < m := by positivity
  set σ : ℝ := s / P.a with hσ
  have hσ0 : 0 < σ := div_pos hs (one_pos.trans hP.a1)
  set δκ : ℝ := (d:ℝ) ^ (-(κ:ℝ)) with hδκ
  have hδ0 : 0 < δκ := Real.rpow_pos_of_pos hd0 _
  have hlogd : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le hd0]
    have h1 := Real.exp_one_lt_d9
    have h2 : (3:ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  set cc : ℝ := Real.exp 1 + t / B with hcc
  have htB : 0 < t / B := div_pos ht0 hB
  have hcc1 : Real.exp 1 ≤ cc := by linarith
  have hlc : 1 ≤ Real.log cc := by
    rw [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hcc1)]; exact hcc1
  set X : ℝ := B * Real.log cc / t + δκ * Real.log d with hX
  have hX1 : 0 ≤ B * Real.log cc / t := by
    exact div_nonneg (mul_nonneg hB.le (zero_le_one.trans hlc)) ht0.le
  have hX2 : δκ ≤ δκ * Real.log d := le_mul_of_one_le_right hδ0.le hlogd
  have hX0 : 0 < X := by linarith
  have htσ : 1 ≤ t ^ σ := Real.one_le_rpow ht hσ0.le
  have hmin : 0 < min (t ^ σ) (d:ℝ) := lt_min (one_pos.trans_le htσ) hd0
  set Λ : ℝ := Lam Cl σ B t κ d with hΛ
  set q : ℝ := c0 * min (t ^ σ / d) 1 with hq
  have hmin' : min (t ^ σ / d) 1 = min (t ^ σ) d / d := by
    rw [← min_div_div_right hd0.le, div_self hd0.ne']
  have hqlow : c0 / d ≤ q := by
    rw [hq, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hc00.le
    · exact div_le_div_of_nonneg_right htσ hd0.le
    · rw [div_le_one hd0]; exact hdR
  have hq0 : 0 < q := lt_of_lt_of_le (div_pos hc00 hd0) hqlow
  have hqΛ : q * Λ = c0 * Cl * m * X := by
    rw [hq, hΛ, hmin']
    unfold Lam
    rw [← hcc, ← hδκ, ← hX, ← hm]
    field_simp
  have hqc : 16 * Cc * (d:ℝ) ^ (-(3/2) : ℝ) ≤ q := by
    refine le_trans ?_ hqlow
    have e : (d:ℝ) ^ (-(3/2) : ℝ) = (d:ℝ) ^ (-(1/2) : ℝ) / d := by
      rw [show (-(3/2) : ℝ) = -(1/2) - 1 by norm_num, Real.rpow_sub hd0, Real.rpow_one]
    rw [e, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsmd hd0.le
  set Aset : Set ℝ := {y | dfun P s L0 d y ≤ t / 4} with hAset
  have hAm : MeasurableSet Aset := measurableSet_le (measurable_dfun _ _ _ _) measurable_const
  have hAp : q ≤ (expMeasure 1).real Aset := cheap_prob hs hP.a1 hL ht hd1
  -- the events attached to a set of edges
  set J : Finset (ordE R) → Finset (Sym2 (Cube d)) := fun I => I.image fun e => e.1.ed with hJ
  have hJinj : Function.Injective fun e : ordE R => e.1.ed := fun a b h =>
    Subtype.ext (ed_injective h)
  have hJcard : ∀ I, #(J I) = #I := fun I => card_image_of_injective _ hJinj
  set E : Finset (ordE R) → Set (Sym2 (Cube d) → ℝ) := fun I =>
    {Y | (#{e ∈ J I | Y e ∈ Aset} : ℝ) ≤ 4 * B * m / t} with hE
  have hNm : ∀ I : Finset (ordE R),
      Measurable fun Y : Sym2 (Cube d) → ℝ => (#{e ∈ J I | Y e ∈ Aset} : ℝ) := by
    intro I
    have e : (fun Y : Sym2 (Cube d) → ℝ => (#{e ∈ J I | Y e ∈ Aset} : ℝ))
        = fun Y => ∑ e ∈ J I, Aset.indicator (fun _ => (1:ℝ)) (Y e) := by
      funext Y
      simp only [Set.indicator_apply]
      rw [sum_boole]
    rw [e]
    exact Finset.measurable_sum _ fun e _ =>
      (measurable_const.indicator hAm).comp (measurable_pi_apply e)
  have hEm : ∀ I, MeasurableSet (E I) := fun I => measurableSet_le (hNm I) measurable_const
  haveI : IsProbabilityMeasure (condMarks P d R) := by
    unfold condMarks
    exact cond_isProbabilityMeasure fun h => by
      rw [measureReal_def, h] at hpos; simp at hpos
  have hEp : ∀ I : Finset (ordE R), Λ ≤ #I →
      (condMarks P d R).real (E I) ≤ Real.exp (-(c0 * Cl * m * X / 16)) := by
    intro I hI
    have h1 : c0 * Cl * m * X ≤ q * #I := hqΛ ▸ mul_le_mul_of_nonneg_left hI hq0.le
    have h2 : 8 * B * m / t ≤ q * #I := by
      refine le_trans ?_ h1
      have h3 : B * m / t ≤ m * X := by
        have h4 : B / t ≤ B * Real.log cc / t :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right hB.le hlc) ht0.le
        have h5 : B / t ≤ X := by
          have := mul_nonneg hδ0.le (zero_le_one.trans hlogd)
          linarith
        have h6 := mul_le_mul_of_nonneg_left h5 hm0.le
        refine le_trans (le_of_eq ?_) h6
        ring
      have h7 : 8 ≤ c0 * Cl := by rw [hc0Cl]; linarith
      have h8 := mul_le_mul h7 h3 (div_nonneg (mul_nonneg hB.le hm0.le) ht0.le)
        (mul_nonneg hc00.le hCl0.le)
      refine le_trans (le_of_eq ?_) (h8.trans_eq ?_) <;> ring
    have h9 : E I ⊆ {Y | (#{e ∈ J I | Y e ∈ Aset} : ℝ) ≤ q * #(J I) / 2} := by
      intro Y hY
      change (#{e ∈ J I | Y e ∈ Aset} : ℝ) ≤ q * #(J I) / 2
      rw [hJcard]
      refine le_trans hY ?_
      have : 4 * B * m / t = 8 * B * m / t / 2 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right h2 zero_le_two
    have h10 := lower_tail (J I) Aset hAm hq0.le hAp
    rw [hJcard] at h10 h9
    have h11 := hDb (J I) (E I) (hEm I) fun Y Y' hYY => by
      have : {e ∈ J I | Y e ∈ Aset} = {e ∈ J I | Y' e ∈ Aset} :=
        filter_congr fun e he => by rw [hYY e he]
      change (#{e ∈ J I | Y e ∈ Aset} : ℝ) ≤ 4 * B * m / t
        ↔ (#{e ∈ J I | Y' e ∈ Aset} : ℝ) ≤ 4 * B * m / t
      rw [this]
    rw [hJcard] at h11
    have h12 : (marks d).real (E I) ≤ Real.exp (-(q * #I / 8)) :=
      (measureReal_mono h9).trans h10
    refine h11.trans ((mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h13 := mul_le_mul_of_nonneg_right hqc (Nat.cast_nonneg (α := ℝ) #I)
    linear_combination (h13 + h1) / 16
  -- the union over the roundings and the patterns
  set L : ℝ := 384 * κ * B * m / t with hL'
  have hL0 : 0 ≤ L := div_nonneg (mul_nonneg (mul_nonneg (by positivity) hB.le) hm0.le) ht0.le
  obtain ⟨N, hNc, hNm'⟩ := vectors (d := d) L t B hL0 ht0.le hB
  set x : ℝ := (d:ℝ) ^ (-((κ:ℝ) + 1)) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hd0 _
  have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hdR
    (neg_nonpos.2 (by positivity))
  set th : (Cube d → ℤ) → Ed d → ℝ := fun n e =>
    3 * t / 4 - t / 8 * ((n e.src : ℝ) - n e.tgt) with hth
  have hpat : ∀ (τ : T) (n : Cube d → ℤ), ∃ A : Finset (Finset (ordE R)),
      (A.card : ℝ) ≤ Real.exp (C3 * m * (δκ * Real.log d)) ∧
      ∀ z : Cube d → ℝ, (univ.filter fun e : ordE R =>
        th n e.1 ≤ z (π τ e.1.src) - z (π τ e.1.tgt)) ∈ A := by
    intro τ n
    obtain ⟨A, hAc, hAm2⟩ := patterns R (univ.image (π τ)) (π τ)
      (fun v => mem_image_of_mem _ (mem_univ v)) (th n) x hx0 hx1
    refine ⟨A, hAc.trans (Real.exp_le_exp.2 ?_), hAm2⟩
    have hlx : -Real.log x = ((κ:ℝ) + 1) * Real.log d := by
      rw [hx, Real.log_rpow hd0]; ring
    have h1 : (#(univ.image (π τ)) : ℝ) * -Real.log x
        ≤ 2 * C * (κ + 1) * m * (δκ * Real.log d) := by
      rw [hlx]
      refine (mul_le_mul_of_nonneg_right (himg τ)
        (mul_nonneg (by positivity) (zero_le_one.trans hlogd))).trans_eq ?_
      rw [hm]; ring
    have h2 : (Fintype.card (ordE R) : ℝ) * x ≤ m * δκ := by
      have h3 : (Fintype.card (ordE R) : ℝ) ≤ m * d := by
        rw [Fintype.card_coe, hm, ← card_Ed hd1]
        exact_mod_cast card_le_univ _
      refine (mul_le_mul_of_nonneg_right h3 hx0.le).trans_eq ?_
      have e : (d:ℝ) * x = δκ := by
        rw [hx, hδκ]
        conv_lhs => arg 1; rw [← Real.rpow_one (d:ℝ)]
        rw [← Real.rpow_add hd0]; congr 1; ring
      rw [mul_assoc, e]
    have h4 := mul_le_mul_of_nonneg_left hX2 hm0.le
    rw [hC3]
    linear_combination h1 + h2 + h4
  choose A hAc hAm2 using hpat
  set U : T → Set (Sym2 (Cube d) → ℝ) := fun τ =>
    ⋃ n ∈ N, ⋃ I ∈ (A τ n).filter (fun I => Λ ≤ #I), E I with hU
  have hUm : ∀ τ, MeasurableSet (U τ) := fun τ =>
    N.measurableSet_biUnion fun n _ => Finset.measurableSet_biUnion _ fun I _ => hEm I
  have hUp : ∀ τ, (condMarks P d R).real (U τ) ≤ Real.exp (-(m * δκ)) := by
    intro τ
    set b := Real.exp (-(c0 * Cl * m * X / 16)) with hb
    have h1 : (condMarks P d R).real (U τ)
        ≤ ∑ _n ∈ N, Real.exp (C3 * m * (δκ * Real.log d)) * b := by
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun n _ => ?_)
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (sum_le_card_nsmul _ _ b fun I hI => hEp I (mem_filter.1 hI).2).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hAc τ n)) (Real.exp_pos _).le
      exact_mod_cast card_filter_le _ _
    rw [sum_const, nsmul_eq_mul] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right hNc (by positivity)).trans ?_)
    rw [hb, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← hcc]
    have h2 : Real.log cc * L + 4 * cc⁻¹ * 2 ^ d ≤ C2 * m * (B * Real.log cc / t) := by
      have h3 : cc⁻¹ ≤ B / t := by
        rw [← inv_div]
        exact inv_anti₀ htB (by linarith [Real.exp_pos 1])
      have h4 : B / t ≤ B * Real.log cc / t :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right hB.le hlc) ht0.le
      have h5 : (2:ℝ) ^ d = 2 * m := by rw [hm]; ring
      have h6 := mul_le_mul_of_nonneg_left (h3.trans h4) (show 0 ≤ 8 * m by positivity)
      have h7 : Real.log cc * L = 384 * κ * m * (B * Real.log cc / t) := by
        rw [hL']; ring
      rw [h5, h7, hC2]
      linear_combination h6
    have h8 : c0 * Cl * m * X / 16 = (C2 + C3 + 1) * m * X := by rw [hc0Cl]; ring
    have h9 : 0 ≤ C2 * m * (δκ * Real.log d) :=
      mul_nonneg (mul_nonneg hC20.le hm0.le) (hδ0.le.trans hX2)
    have h10 : 0 ≤ C3 * m * (B * Real.log cc / t) :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hC30) hm0.le) hX1
    have h11 := mul_le_mul_of_nonneg_left hX2 hm0.le
    have h12 : 0 ≤ m * (B * Real.log cc / t) := mul_nonneg hm0.le hX1
    rw [h8, hX]
    linear_combination h2 + h9 + h10 + h11 + h12
  -- every bad `Y` lies in half of the events
  refine measure_le_of_half _ U hUm _ (fun Y hY => ?_) _ hUp
  obtain ⟨f, hf1, hf2, hf3⟩ := hY
  set good : Finset T := univ.filter fun τ => ∑ v, |f v - f (π τ v)| ≤ 48 * κ * B * m with hgood
  have hhalf : (Fintype.card T : ℝ) / 2 ≤ #good := by
    have h1 : ∑ τ, ∑ v, |f v - f (π τ v)| ≤ Fintype.card T * (24 * κ * B * m) := by
      refine (havg f).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have h2 : esum d (fun x y => |f x - f y|) / d ≤ 6 * B * m := by
        rw [div_le_iff₀ hd0, esum_eq]; exact hf1
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      ring
    rcases Nat.eq_zero_or_pos κ with hκ | hκ
    · have : good = univ := by
        refine filter_true_of_mem fun τ _ => ?_
        have h3 : ∑ τ, ∑ v, |f v - f (π τ v)| ≤ 0 := by
          refine h1.trans_eq ?_
          rw [hκ]; simp
        have h4 := single_le_sum (f := fun τ => ∑ v, |f v - f (π τ v)|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ τ)
        refine (h4.trans h3).trans_eq ?_
        rw [hκ]; simp
      rw [this, card_univ]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card T)]
    have hK : (0:ℝ) < 48 * κ * B * m := by
      have : (0:ℝ) < κ := Nat.cast_pos.2 hκ
      positivity
    have h5 : (#(univ \ good) : ℝ) * (48 * κ * B * m) ≤ Fintype.card T * (24 * κ * B * m) := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum (univ \ good) (fun τ => ∑ v, |f v - f (π τ v)|) _
        fun τ hτ => ?_).trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset
          fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans h1)
      rw [Finset.mem_sdiff, hgood, mem_filter] at hτ
      exact le_of_lt (not_le.1 fun h => hτ.2 ⟨mem_univ _, h⟩)
    have h6 : (#(univ \ good) : ℝ) ≤ Fintype.card T / 2 :=
      le_of_mul_le_mul_right (h5.trans_eq (by ring)) hK
    have h7 := card_sdiff_add_card_eq_card (subset_univ good)
    rw [card_univ] at h7
    have h8 : (#(univ \ good) : ℝ) + #good = Fintype.card T := by exact_mod_cast h7
    linarith
  refine hhalf.trans (Nat.cast_le.2 (card_le_card fun τ hτ => ?_))
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  have hτ' : ∑ v, |f v - f (π τ v)| ≤ 48 * κ * B * m := (mem_filter.1 hτ).2
  set n : Cube d → ℤ := fun v => trunc0 ((f v - f (π τ v)) / (t / 8)) with hn
  have ht8 : (0:ℝ) < t / 8 := by positivity
  have hnN : n ∈ N := by
    refine hNm' n ?_
    have h1 : ∀ v, ((n v).natAbs : ℝ) ≤ |f v - f (π τ v)| / (t / 8) := by
      intro v
      refine (trunc0_spec _).2.trans_eq ?_
      rw [abs_div, abs_of_pos ht8]
    refine (sum_le_sum fun v _ => h1 v).trans ?_
    rw [← sum_div, div_le_iff₀ ht8]
    refine hτ'.trans_eq ?_
    rw [hL']; field_simp; ring
  have herr : ∀ v, |f v - f (π τ v) - t / 8 * n v| ≤ t / 8 := by
    intro v
    have h := (trunc0_spec ((f v - f (π τ v)) / (t / 8))).1
    have e : f v - f (π τ v) - t / 8 * n v
        = t / 8 * ((f v - f (π τ v)) / (t / 8) - trunc0 ((f v - f (π τ v)) / (t / 8))) := by
      simp only [hn]; field_simp
    rw [e, abs_mul, abs_of_pos ht8]
    exact mul_le_of_le_one_right ht8.le h
  set I : Finset (ordE R) := univ.filter fun e : ordE R =>
    th n e.1 ≤ f (π τ e.1.src) - f (π τ e.1.tgt) with hI
  have hIA : I ∈ A τ n := hAm2 τ n f
  have hIg : ∀ e : ordE R, t ≤ gdiff f e.1 → e ∈ I := by
    intro e he
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h1 := abs_le.1 (herr e.1.src)
    have h2 := abs_le.1 (herr e.1.tgt)
    simp only [hth]
    unfold gdiff at he
    linarith [h1.2, h2.1]
  have hIg' : ∀ e ∈ I, t / 2 ≤ gdiff f e.1 := by
    intro e he
    have h0 := (mem_filter.1 he).2
    have h1 := abs_le.1 (herr e.1.src)
    have h2 := abs_le.1 (herr e.1.tgt)
    simp only [hth] at h0
    unfold gdiff
    linarith [h1.1, h2.2]
  have hIΛ : Λ ≤ #I := by
    have h1 : #{e ∈ ordE R | t ≤ gdiff f e} ≤ #I := by
      have h2 : {e ∈ ordE R | t ≤ gdiff f e} ⊆ I.image Subtype.val := by
        intro e he
        rw [mem_filter] at he
        exact mem_image.2 ⟨⟨e, he.1⟩, hIg _ he.2, rfl⟩
      exact (card_le_card h2).trans card_image_le
    exact hf3.le.trans (Nat.cast_le.2 h1)
  have hNI : (#{e ∈ J I | Y e ∈ Aset} : ℝ) ≤ 4 * B * m / t := by
    set I' := I.filter fun e => Y e.1.ed ∈ Aset with hI'
    have e1 : #{e ∈ J I | Y e ∈ Aset} = #I' := by
      rw [hJ]
      beta_reduce
      rw [filter_image, card_image_of_injective _ hJinj]
    rw [e1, le_div_iff₀ ht0]
    have h1 : (#I' : ℝ) * (t / 4)
        ≤ ∑ e ∈ ordE R, max (gdiff f e - dfun P s L0 d (Y e.ed)) 0 := by
      have h2 : ∑ e ∈ I', max (gdiff f e.1 - dfun P s L0 d (Y e.1.ed)) 0
          ≤ ∑ e ∈ ordE R, max (gdiff f e - dfun P s L0 d (Y e.ed)) 0 := by
        rw [← sum_coe_sort (ordE R)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _
      refine le_trans ?_ h2
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun e he => ?_
      obtain ⟨heI, heA⟩ := mem_filter.1 he
      have h3 := hIg' e heI
      have h4 : dfun P s L0 d (Y e.1.ed) ≤ t / 4 := heA
      exact le_trans (by linarith) (le_max_left _ _)
    linear_combination 4 * (h1.trans hf2)
  rw [hU]
  exact Set.mem_iUnion₂.2 ⟨n, hnN, Set.mem_iUnion₂.2 ⟨I, mem_filter.2 ⟨hIA, hIΛ⟩, hNI⟩⟩

end HyperTours
