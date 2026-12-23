module

public import RuskeySavage.Flow.Obstruction

@[expose] public section

/-!
# The flow theorem: conclusion

In a state where the tests of the lemma on the cut tests hold, an obstruction is impossible.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Filter Topology

variable {n : ℕ} {B₀ C : ℝ} {M G : Finset (Sym2 (V n))} {T : Finset (V n)} {o : Option (Fin n)}
  {Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))} {I : Finset (V n)} {e : V n → ℝ}
  {Pj : (V n → ℝ) → V n → ℝ}

/-- The three estimates of the lemma on three estimates for the predictable set, hence the contradiction. The hypotheses
`a₁, a₂, a₃` are those of the lemma on three estimates. -/
lemma contradiction_of_estimates (hY : IsWeight (freeE M) Y) (hd : ∀ v, 0 ≤ dOf M G v)
    {J : Finset (Sym2 (V n))} (h : Obstruction M G J Y e I) (hn : 1 ≤ n) {A : Finset (V n)} {D : ℝ}
    (hD : 0 < D)
    (hΘ : ∀ S : Finset (V n), D / 2 < cutE Y S + ∑ v ∈ symmDiff I S, dOf M G v)
    (a₁ : muOf e A ≤ massIn Y A - massIn Y Aᶜ + 1 / 100 * D)
    (a₂ : ∑ v ∈ I \ A, dOf M G v ≤ 1 / 100 * (D + ∑ v ∈ A \ I, dOf M G v))
    (a₃ : massIn Y A ≤ (∑ v ∈ A \ I, dOf M G v) / 2 +
      1 / 100 * (D + ∑ v ∈ A \ I, dOf M G v + massIn (capOf M J (dOf M G)) I)) : False := by
  set d := dOf M G with hdd
  have hcap := capOf_isWeight (M := M) (J := J) hd hn
  have hap : 0 ≤ ∑ v ∈ A \ I, d v := sum_nonneg fun v _ => hd v
  have ham : 0 ≤ ∑ v ∈ I \ A, d v := sum_nonneg fun v _ => hd v
  have hloss : muOf e I ≤ muOf e A - (1 - 1 / 100) * ∑ v ∈ A \ I, d v + ∑ v ∈ I \ A, d v := by
    have h1 : muOf e I = muOf e A - ∑ v ∈ A \ I, e v + ∑ v ∈ I \ A, e v := by
      have h2 := sum_sdiff_sub_sum_sdiff (s₁ := I) (s₂ := A) (f := e)
      unfold muOf; linarith
    have h3 : ∑ v ∈ I \ A, e v ≤ ∑ v ∈ I \ A, d v := sum_le_sum fun v _ => h.e_high v
    have h4 : (1 - 1 / 100) * ∑ v ∈ A \ I, d v ≤ ∑ v ∈ A \ I, e v := by
      rw [mul_sum]
      exact sum_le_sum fun v _ => le_trans (le_of_eq (by ring)) (h.e_low v)
    linarith
  have htot := three_estimates_text (mI := muOf e I) (mA := muOf e A)
    (cI := massIn (capOf M J d) I) (yA := massIn Y A) (yAc := massIn Y Aᶜ)
    (ap := ∑ v ∈ A \ I, d v) (am := ∑ v ∈ I \ A, d v) hD.le (massIn_nonneg hcap.nonneg I)
    (massIn_nonneg hY.nonneg _) hap h.violates hloss a₁ a₂ a₃
  have hsymm : ∑ v ∈ symmDiff I A, d v = ∑ v ∈ A \ I, d v + ∑ v ∈ I \ A, d v := by
    rw [symmDiff_def, sup_eq_union, sum_union disjoint_sdiff_sdiff, add_comm]
  have := hΘ A
  rw [cutE_eq hY, hsymm] at this
  linarith

variable {M G : Finset (Sym2 (V n))}

/-- **Conclusion.** With the representatives and the tests of the lemma on the cut tests, no obstruction
exists. -/
theorem no_obstruction {C₀ L D : ℝ} (hL : Large B₀ C₀ C n) (hD : 0 < D)
    (hM : IsMaximalMatchingOf (Q n) M) (hY : IsWeight (freeE M) Y)
    (hdeg : Degrees M G Y)
    (hquot : QuotLe Y (qP n ^ 50))
    (hoff : ∀ u v, s(u, v) ∈ freeE M → s(u, v) ∉ BB →
      Y s(u, v) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (wdeg Y u * wdeg Y v))
    (hsp : ∀ (M : Finset (Sym2 (V n))) (d : V n → ℝ)
      (I A L' : Finset (V n)), IsMatchingOf (Q n) M → (∀ v, 10 * deltaP n ≤ d v ∧ d v ≤ 2) →
      (∀ v ∈ I, ∑ y ∈ I.filter (fun y => s(v, y) ∈ freeE M), d y ≤ (qP n)⁻¹ + 2) →
      L' ⊆ I \ A → (∀ v ∈ L', ∀ y, s(v, y) ∈ freeE M → y ∈ A) →
      (∀ x, ((L' ∩ ball x (⌈8 * ((4 : ℝ) + 2)⌉₊ + 2)).card : ℝ) ≤ (n : ℝ) ^ (4 : ℝ)) →
        (L'.card : ℝ) ≤ 4 * (n : ℝ) ^ (-(7 / 8 : ℝ)) * (A \ I).card)
    (he : e = fun v => dOf M G v - (n : ℝ) ^ (-20 : ℝ) * wdeg Y v)
    (h : Obstruction M G (chords M G T) Y e I) (hJ : ∀ v, deg (chords M G T) v ≤ 1)
    {FD : Finset (Finset (V n))} {WD : Finset (V n → ℝ)} (hN : Nets L D Y Pj FD WD)
    (hZ : ∀ z, (((univ.filter fun v : V n =>
        qP n / 8 < |iterP (walkOf Y) 1 (fun u => ellOf M G Y u - 1) v|) ∩
          ball z (⌈8 * ((4 : ℝ) + 2)⌉₊ + 2)).card : ℝ) ≤ (n : ℝ) ^ (4 : ℕ))
    (hT : ∀ ψ ∈ FD, ∀ w ∈ WD, CutTests C D M Y BB G T ψ w)
    (hDn : (n : ℝ) ^ (-(10 : ℝ)) * D ≤ D / 1000000)
    (hΘ : ∀ S : Finset (V n), D / 2 < cutE Y S + ∑ v ∈ symmDiff I S, dOf M G v)
    {S : Finset (V n)} (hS : cutE Y S + ∑ v ∈ symmDiff I S, dOf M G v ≤ D) : False := by
  classical
  have hn : 1 ≤ n := le_trans (by norm_num) hL.n1000
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ := deltaP_pos hn
  have hq0 := qP_pos n
  have hq := hL.qsmall
  set d := dOf M G with hdd
  set r : V n → ℝ := wdeg Y with hrr
  set ℓ : V n → ℝ := ellOf M G Y with hℓ
  set q := qP n with hqq
  have hr0 : ∀ v, 0 < r v := fun v => lt_of_lt_of_le (by positivity) (hdeg.r_low v)
  have hr2 : ∀ v, r v ≤ 2 := hdeg.r_high
  have hd0 : ∀ v, 0 < d v := fun v => lt_of_lt_of_le (by positivity) (hdeg.d_low v)
  have hℓd : ∀ v, ℓ v * r v = d v := fun v => div_mul_cancel₀ _ (hr0 v).ne'
  have hℓ0 : ∀ v, 0 ≤ ℓ v := fun v => div_nonneg (hd0 v).le (hr0 v).le
  have hℓ3 : ∀ v, ℓ v ≤ 3 / q := fun v => by
    show d v / r v ≤ 3 / q
    rw [div_le_iff₀ (hr0 v)]; exact hdeg.ell v
  have hdr : ∀ v, d v ≤ 3 / q * r v := hdeg.ell
  have hE0 : ∀ S : Finset (V n), 0 ≤ cutE Y S := fun S => by
    rw [cutE_eq hY]; exact add_nonneg (massIn_nonneg hY.nonneg _) (massIn_nonneg hY.nonneg _)
  have hsum0 : ∀ S : Finset (V n), 0 ≤ ∑ v ∈ S, d v := fun S => sum_nonneg fun v _ => (hd0 v).le
  have hES : cutE Y S ≤ D := by linarith [hsum0 (symmDiff I S)]
  -- the representatives `ψ` and `w`
  obtain ⟨ψ, hψ, hψS⟩ := hN.F_net S hES
  set g : V n → ℝ := fun v => ℓ v * (indV I v - indV ψ v) with hg
  have hIψ : ∑ v ∈ symmDiff I ψ, d v ≤ 60 * D / q := by
    have hsub : symmDiff I ψ ⊆ symmDiff I S ∪ symmDiff S ψ := by
      intro v hv
      simp only [mem_union, mem_symmDiff] at hv ⊢
      tauto
    have h1 : ∑ v ∈ symmDiff I ψ, d v ≤ ∑ v ∈ symmDiff I S, d v + ∑ v ∈ symmDiff S ψ, d v := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => (hd0 v).le) ?_
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (hsum0 _)
    have h2 : ∑ v ∈ symmDiff S ψ, d v ≤ 3 / q * (20 * cutE Y S) := by
      refine le_trans (sum_le_sum fun v _ => hdr v) ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hψS (by positivity)
    have h3 : ∑ v ∈ symmDiff I S, d v ≤ 60 / q * ∑ v ∈ symmDiff I S, d v :=
      le_mul_of_one_le_left (hsum0 _) (by rw [le_div_iff₀ hq0]; linarith)
    have h4 : 3 / q * (20 * cutE Y S) = 60 / q * cutE Y S := by ring
    have h5 : 60 / q * (cutE Y S + ∑ v ∈ symmDiff I S, d v) ≤ 60 / q * D :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have h6 : 60 * D / q = 60 / q * D := by ring
    rw [mul_add] at h5
    linarith
  have hgn : ∑ v, r v * g v ^ 2 ≤ 180 * D / q ^ 2 := by
    have h1 : ∀ v, r v * g v ^ 2 ≤ if v ∈ symmDiff I ψ then 3 / q * d v else 0 := by
      intro v
      have h2 : r v * ℓ v ^ 2 ≤ 3 / q * d v := by
        have e1 : r v * ℓ v ^ 2 = ℓ v * d v := by rw [← hℓd v]; ring
        rw [e1]; exact mul_le_mul_of_nonneg_right (hℓ3 v) (hd0 v).le
      have h3 : (indV I v - indV ψ v) ^ 2 = if v ∈ symmDiff I ψ then 1 else 0 := by
        unfold indV
        by_cases a : v ∈ I <;> by_cases b : v ∈ ψ <;> simp [a, b, mem_symmDiff]
      simp only [hg]
      rw [mul_pow, h3]
      split_ifs
      · rw [mul_one]; exact h2
      · simp
    refine le_trans (sum_le_sum fun v _ => h1 v) ?_
    rw [sum_ite_mem, univ_inter, ← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left hIψ (by positivity)) (le_of_eq ?_)
    field_simp
    ring
  have hgW : ∑ v, r v * g v ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 * D := by
    refine hgn.trans ?_
    have h1 : (180 : ℝ) ≤ q ^ 2 * ((n : ℝ) ^ 2) ^ 2 := by
      have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hL.n1000
      have hqn : 1 ≤ q * n := by
        have h2 := (qP_bounds hn).2
        have h3 : (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ (n : ℝ) ^ (-(1 / 100000) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h4 : 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.le_sqrt_of_sq_le (by linarith)
        have h5 : (n : ℝ) ^ (-(1 / 2) : ℝ) * n = (n : ℝ) ^ (1 / 2 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0]; norm_num
        have h6 := mul_le_mul_of_nonneg_right (h3.trans h2.le) hn0.le
        linarith
      have h7 : 1 ≤ (q * n) ^ 2 := one_le_pow₀ hqn
      have h8 : (180 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h9 := mul_le_mul h7 h8 (by norm_num) (sq_nonneg _)
      rw [one_mul] at h9
      exact h9.trans_eq (by ring)
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h1 hD.le
    linarith
  obtain ⟨w, hw, hwg⟩ := hN.W_net g hgW
  set A := predA Y ψ w with hA
  have hC := hT ψ hψ w hw
  have hmemA : ∀ v, v ∈ A ↔ pw Y (indV ψ) v + w v ≤ q := fun v => by
    rw [hA]; unfold predA
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨mem_univ _, h⟩⟩
  -- exceptional sets
  set ψX : V n → ℝ := fun u => if u ∈ ψ then ℓ u - 1 else 0 with hψX
  set F : Finset (V n) := univ.filter fun v => q / 4 < |pw Y (fun u => g u - Pj g u) v| with hF
  set E : Finset (V n) := univ.filter fun v =>
    (∃ u, s(u, v) ∈ freeE M ∧ (hatA A u ≠ hatA A v ∨ hatA ψ u ≠ hatA ψ v)) ∧
    (q / 8 < |pw Y ψX v| ∨ q / 8 < |pw Y (fun u => ℓ u - 1) v|) with hE
  set Z : Finset (V n) := univ.filter fun v => q / 8 < |pw Y (fun u => ℓ u - 1) v| with hZd
  set bd : Finset (V n) := univ.filter fun v => ∃ u, s(u, v) ∈ freeE M ∧ (u ∈ A ↔ v ∈ A) with hbd
  have hEcard : (E.card : ℝ) ≤ (n : ℝ) ^ (-10 : ℝ) * D := by
    refine le_trans (le_of_eq ?_) hC.lines
    congr 2
  have hFr : ∑ v ∈ F, r v ≤ 2880 * q ^ 4 * D := by
    have h1 : ∑ v ∈ F, r v * (q / 4) ^ 2 ≤
        ∑ v, r v * (pw Y (fun u => g u - Pj g u) v) ^ 2 := by
      refine le_trans (sum_le_sum fun v hv => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ F)
        fun v _ _ => mul_nonneg (hr0 v).le (sq_nonneg _))
      refine mul_le_mul_of_nonneg_left ?_ (hr0 v).le
      have := (Finset.mem_filter.1 hv).2
      rw [← sq_abs (pw Y _ v)]
      exact pow_le_pow_left₀ (by positivity) this.le 2
    have h2 : ∑ v, r v * (pw Y (fun u => g u - Pj g u) v) ^ 2 ≤ xiP n ^ 2 * ∑ v, r v * g v ^ 2 :=
      hN.proj₂ g
    have h3 := h2.trans (mul_le_mul_of_nonneg_left hgn (sq_nonneg _))
    rw [← sum_mul] at h1
    have e1 : xiP n ^ 2 * (180 * D / q ^ 2) = 2880 * q ^ 4 * D * (q / 4) ^ 2 := by
      unfold xiP; rw [← hqq]; field_simp; ring
    exact le_of_mul_le_mul_right (h1.trans (h3.trans_eq e1)) (by positivity)
  have hexc : 3 / q * ∑ v ∈ F ∪ E, d v ≤ D / 1000 := by
    have h1 : ∑ v ∈ E, r v ≤ 2 * ((n : ℝ) ^ (-10 : ℝ) * D) := by
      have := sum_le_card_nsmul E r 2 fun v _ => hr2 v
      rw [nsmul_eq_mul] at this; linarith
    have h2 : ∑ v ∈ F ∪ E, r v ≤ 2880 * q ^ 4 * D + 2 * ((n : ℝ) ^ (-10 : ℝ) * D) := by
      have := sum_union_inter (s₁ := F) (s₂ := E) (f := r)
      have : 0 ≤ ∑ v ∈ F ∩ E, r v := sum_nonneg fun v _ => (hr0 v).le
      linarith
    have h3 : ∑ v ∈ F ∪ E, d v ≤ 3 / q * ∑ v ∈ F ∪ E, r v := by
      rw [mul_sum]; exact sum_le_sum fun v _ => hdr v
    have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 3 / q by positivity)
    refine h5.trans ?_
    have h6 : (n : ℝ) ^ (-10 : ℝ) ≤ q ^ 2 / 1000000 := by
      have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hL.n1000
      have hqn : (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ q := by
        have h2' := (qP_bounds hn).2
        have h4' : 2 * (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ (n : ℝ) ^ (-(1 / 100000) : ℝ) := by
          have e2 : (n : ℝ) ^ (-(1 / 100000) : ℝ) =
              (n : ℝ) ^ (1 / 2 - 1 / 100000 : ℝ) * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
            rw [← Real.rpow_add hn0]; norm_num
          have h7 : 2 ≤ (n : ℝ) ^ (1 / 2 - 1 / 100000 : ℝ) := by
            have h8 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 - 1 / 100000 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            have h9 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
              have h10 : ((16 : ℝ)) ^ (1 / 4 : ℝ) = 2 := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                norm_num
              rw [← h10]
              exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
            linarith
          rw [e2]
          exact mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hn0.le _)
        rw [← hqq] at h2'
        linarith
      have h11 : (n : ℝ) ^ (-10 : ℝ) = (n : ℝ) ^ (-9 : ℝ) * ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2) : ℝ)) 2, ← Real.rpow_mul hn0.le,
          ← Real.rpow_add hn0]; norm_num
      rw [h11]
      have := mul_le_mul hL.small10 (pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) hqn 2)
        (sq_nonneg _) (by norm_num)
      refine this.trans_eq (by ring)
    have e2 : 3 / q * (3 / q * (2880 * q ^ 4 * D + 2 * ((n : ℝ) ^ (-10 : ℝ) * D))) =
        25920 * q ^ 2 * D + 18 * D * (n : ℝ) ^ (-10 : ℝ) / q ^ 2 := by
      field_simp; ring
    rw [e2]
    have h12 : 18 * D * (n : ℝ) ^ (-10 : ℝ) / q ^ 2 ≤ 18 * D / 1000000 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 18 * D by positivity)
      refine this.trans_eq (by ring)
    have h13 : 25920 * q ^ 2 * D ≤ 25920 * (1 / 10000) ^ 2 * D := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hD.le
      exact pow_le_pow_left₀ hq0.le hq 2
    linarith
  have hexc1 : ∑ v ∈ F ∪ E, d v ≤ D / 1000 := by
    refine le_trans (le_mul_of_one_le_left (hsum0 _) ?_) hexc
    rw [le_div_iff₀ hq0]; linarith
  -- the almost included side
  have hI1 : ∀ v ∈ I, pw Y (fun u => ℓ u * indV I u) v ≤ q / 2 := by
    intro v hv
    have h1 : pw Y (fun u => ℓ u * indV I u) v ≤
        ∑ u ∈ I.filter (fun u => s(v, u) ∈ freeE M), q ^ 50 * d u := by
      rw [pw_apply]
      have h2 : ∀ u, walkOf Y v u * (ℓ u * indV I u) ≤
          if u ∈ I.filter (fun u => s(v, u) ∈ freeE M) then q ^ 50 * d u else 0 := by
        intro u
        by_cases hu : u ∈ I
        swap
        · rw [indV, if_neg hu, mul_zero, mul_zero]
          split_ifs
          exacts [mul_nonneg (by positivity) (hd0 u).le, le_rfl]
        by_cases hf : s(v, u) ∈ freeE M
        swap
        · rw [walkOf, hY.off _ hf, zero_div, zero_mul]
          split_ifs
          exacts [mul_nonneg (by positivity) (hd0 u).le, le_rfl]
        rw [if_pos (Finset.mem_filter.2 ⟨hu, hf⟩), indV, if_pos hu, mul_one, walkOf]
        have h3 : Y s(v, u) / r v ≤ q ^ 50 * r u := by
          rw [div_le_iff₀ (hr0 v)]
          exact (hquot v u).trans_eq (by rw [← hrr]; ring)
        refine (mul_le_mul_of_nonneg_right h3 (hℓ0 u)).trans_eq ?_
        rw [← hℓd u]; ring
      refine le_trans (sum_le_sum fun u _ => h2 u) ?_
      rw [sum_ite_mem, univ_inter]
    have h4 := local_bound hn h hd0 hdeg.d_high hJ v hv
    rw [← mul_sum] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_)
    have h5 : q ^ 50 * (q⁻¹ + 2) = q ^ 49 * (1 + 2 * q) := by
      rw [pow_succ q 49, mul_assoc, mul_add q q⁻¹ 2, mul_inv_cancel₀ hq0.ne']; ring
    have h6 : q ^ 49 ≤ q * (1 / 10) := by
      have h7 : q ^ 48 ≤ 1 / 10 := by
        refine le_trans (pow_le_of_le_one hq0.le (by linarith) (by norm_num)) (by linarith)
      have e3 : q ^ 49 = q * q ^ 48 := by rw [← pow_succ']
      rw [e3]; exact mul_le_mul_of_nonneg_left h7 hq0.le
    rw [h5]
    have h8 := mul_le_mul h6 (show 1 + 2 * q ≤ 2 by linarith) (by positivity) (by positivity)
    linarith
  have hsplit : ∀ v, pw Y (fun u => ℓ u * indV I u) v =
      pw Y (indV ψ) v + pw Y ψX v + pw Y (Pj g) v + pw Y (fun u => g u - Pj g u) v := by
    intro v
    rw [← pw_add, ← pw_add, ← pw_add]
    congr 1
    funext u
    simp only [hψX, hg, indV]
    by_cases a : u ∈ ψ <;> by_cases b : u ∈ I <;> simp [a, b]
  have hgood : ∀ v, v ∉ F ∪ E → (v ∈ Z → v ∈ bd) →
      |pw Y (fun u => ℓ u * indV I u) v - (pw Y (indV ψ) v + w v)| ≤ q / 2 := by
    intro v hv hz
    rw [mem_union, not_or] at hv
    have h1 : |pw Y (fun u => g u - Pj g u) v| ≤ q / 4 := by
      by_contra hc
      exact hv.1 (Finset.mem_filter.2 ⟨mem_univ _, not_le.1 hc⟩)
    have h2 : |pw Y (Pj g) v - w v| ≤ q / 8 := hwg v
    have hZE : v ∈ bd → |pw Y ψX v| ≤ q / 8 ∧ v ∉ Z := by
      intro hb
      obtain ⟨u, hu, hiff⟩ := (Finset.mem_filter.1 hb).2
      have hne := (hatA_ne_iff hu A).2 hiff
      have hnot : ¬ (q / 8 < |pw Y ψX v| ∨ q / 8 < |pw Y (fun u => ℓ u - 1) v|) := fun hc =>
        hv.2 (Finset.mem_filter.2 ⟨mem_univ _, ⟨u, hu, Or.inl hne⟩, hc⟩)
      rw [not_or, not_lt, not_lt] at hnot
      exact ⟨hnot.1, fun hm => absurd (Finset.mem_filter.1 hm).2 (not_lt.2 hnot.2)⟩
    have h3 : |pw Y ψX v| ≤ q / 8 := by
      by_cases hb : v ∈ bd
      · exact (hZE hb).1
      have hvZ : v ∉ Z := fun h => hb (hz h)
      have hX : |pw Y (fun u => ℓ u - 1) v| ≤ q / 8 := by
        by_contra hc
        exact hvZ (Finset.mem_filter.2 ⟨mem_univ _, not_le.1 hc⟩)
      by_cases hψb : ∃ u, s(u, v) ∈ freeE M ∧ hatA ψ u ≠ hatA ψ v
      · obtain ⟨u, hu, hne⟩ := hψb
        by_contra hc
        exact hv.2 (Finset.mem_filter.2 ⟨mem_univ _, ⟨u, hu, Or.inr hne⟩, Or.inl (not_le.1 hc)⟩)
      · have hall : ∀ u, s(u, v) ∈ freeE M → ¬ (u ∈ ψ ↔ v ∈ ψ) := fun u hu hiff =>
          hψb ⟨u, hu, (hatA_ne_iff hu ψ).2 hiff⟩
        by_cases hvψ : v ∈ ψ
        · have : pw Y ψX v = pw Y (fun _ => 0) v := pw_congr hY fun u hu => by
            have : u ∉ ψ := fun h => hall u hu (iff_of_true h hvψ)
            simp [hψX, this]
          rw [this]
          simp [pw_apply]
          positivity
        · have : pw Y ψX v = pw Y (fun u => ℓ u - 1) v := pw_congr hY fun u hu => by
            have : u ∈ ψ := by
              by_contra h
              exact hall u hu (iff_of_false h hvψ)
            simp [hψX, this]
          rw [this]; exact hX
    have e1 : pw Y (fun u => ℓ u * indV I u) v - (pw Y (indV ψ) v + w v) =
        pw Y ψX v + (pw Y (Pj g) v - w v) + pw Y (fun u => g u - Pj g u) v := by
      rw [hsplit]; ring
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    linarith
  set ap := ∑ v ∈ A \ I, d v with hap
  set am := ∑ v ∈ I \ A, d v with ham
  have hap0 : 0 ≤ ap := hsum0 _
  -- `a₋`
  set L' : Finset (V n) := (I \ A).filter fun v => v ∈ Z ∧ v ∉ bd with hL'
  have hsub : I \ A ⊆ (F ∪ E) ∪ L' := by
    intro v hv
    obtain ⟨hvI, hvA⟩ := Finset.mem_sdiff.1 hv
    by_cases h1 : v ∈ F ∪ E
    · exact mem_union_left _ h1
    refine mem_union_right _ (Finset.mem_filter.2 ⟨hv, ?_⟩)
    by_contra hc
    have h2 := hgood v h1 fun hz => by
      by_contra hb; exact hc ⟨hz, hb⟩
    refine hvA ((hmemA v).2 ?_)
    have h3 := hI1 v hvI
    have h4 := (abs_le.1 h2).1
    linarith
  have hL'card := hsp M d I A L' hM.1 (fun v => ⟨hdeg.d_low v, hdeg.d_high v⟩)
    (local_bound hn h hd0 hdeg.d_high hJ) (filter_subset _ _) (fun v hv y hy => by
      obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hv
      have hvA := (Finset.mem_sdiff.1 h1).2
      by_contra hyA
      refine h3 (Finset.mem_filter.2 ⟨mem_univ _, y, ?_, iff_of_false hyA hvA⟩)
      rwa [Sym2.eq_swap])
    (fun x => by
      rw [show ((4:ℝ)) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      refine le_trans ?_ (hZ x)
      exact_mod_cast card_le_card (inter_subset_inter_right (show L' ⊆ Z from fun v hv => (Finset.mem_filter.1 hv).2.1)))
  have hcost := sparse_cost (I := I) hn hdeg.d_low hdeg.d_high hL.sparse hL'card
  have ham1 : am ≤ D / 1000 + ap / 100 := by
    have h1 : am ≤ ∑ v ∈ F ∪ E, d v + ∑ v ∈ L', d v := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => (hd0 v).le) ?_
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (hsum0 _)
    have h2 : ∑ v ∈ L', d v ≤ 1 / 100 * ap := hcost
    linarith
  -- half of the demand
  set Tw : Sym2 (V n) → ℝ := fun a => Y a * prodEnds ℓ a with hTw
  set Tc : Sym2 (V n) → ℝ := fun a =>
    if a ∈ chords M G T ∩ BB then 0 else Y a * prodEnds ℓ a with hTc
  have hTw0 : ∀ a, 0 ≤ Tw a := fun a => mul_nonneg (hY.nonneg _) (prodEnds_nonneg hℓ0 a)
  have hTcw : ∀ a, Tc a ≤ Tw a := fun a => by
    simp only [hTc]; split_ifs
    exacts [hTw0 a, le_rfl]
  have hkept : (1 - C * zetaP n) * massIn Y A - (n : ℝ) ^ (-10 : ℝ) * D ≤ massIn Tc A := hC.kept
  set K := A ∩ I with hK
  have hhalf : massIn Tc A - massIn Tc K ≤ massIn Tw A - massIn Tw K := by
    have h1 : massIn (fun a => Tw a - Tc a) K ≤ massIn (fun a => Tw a - Tc a) A :=
      massIn_subset (fun a => sub_nonneg.2 (hTcw a)) inter_subset_left
    have h2 : ∀ S : Finset (V n), massIn (fun a => Tw a - Tc a) S = massIn Tw S - massIn Tc S :=
      fun S => by
        rw [massIn_eq, massIn_eq, massIn_eq, ← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        unfold restrictTo
        split_ifs <;> simp
    rw [h2, h2] at h1
    linarith
  set U := A \ I with hU
  have hTdiag : ∀ v, Tw s(v, v) = 0 := fun v => by
    simp only [hTw, weight_diag hY, zero_mul]
  have hrow : ∀ (u : V n) (S : Finset (V n)),
      ∑ v ∈ S, Tw s(u, v) = d u * pw Y (fun v => ℓ v * indV S v) u := by
    intro u S
    rw [pw_apply, mul_sum]
    have h1 : ∀ v, d u * (walkOf Y u v * (ℓ v * indV S v)) = if v ∈ S then Tw s(u, v) else 0 := by
      intro v
      unfold indV
      split_ifs
      · rw [mul_one]
        simp only [hTw, prodEnds_mk, walkOf]
        rw [← hℓd u, ← hrr]
        have := (hr0 u).ne'
        field_simp
      · simp
    simp only [h1]
    rw [sum_ite_mem, univ_inter]
  have hTsplit : 2 * (massIn Tw A - massIn Tw K) =
      ∑ u ∈ U, d u * (pw Y (fun v => ℓ v * indV A v) u + pw Y (fun v => ℓ v * indV K v) u) := by
    have h1 := two_mul_massIn hTdiag A
    have h2 := two_mul_massIn hTdiag K
    have hAKU : ∀ f : V n → ℝ, ∑ v ∈ A, f v = ∑ v ∈ K, f v + ∑ v ∈ U, f v := fun f => by
      have h3 : U = A \ K := by
        ext v; simp only [hU, hK, Finset.mem_sdiff, mem_inter]; tauto
      rw [h3, add_comm, sum_sdiff (show K ⊆ A from inter_subset_left)]
    have h4 : ∑ u ∈ K, ∑ v ∈ U, Tw s(u, v) = ∑ u ∈ U, ∑ v ∈ K, Tw s(u, v) := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [Sym2.eq_swap]
    have h5 : ∑ u ∈ A, ∑ v ∈ A, Tw s(u, v) =
        ∑ u ∈ K, ∑ v ∈ K, Tw s(u, v) +
          (∑ u ∈ U, ∑ v ∈ A, Tw s(u, v) + ∑ u ∈ U, ∑ v ∈ K, Tw s(u, v)) := by
      rw [hAKU (fun u => ∑ v ∈ A, Tw s(u, v))]
      have h6 : ∑ u ∈ K, ∑ v ∈ A, Tw s(u, v) =
          ∑ u ∈ K, ∑ v ∈ K, Tw s(u, v) + ∑ u ∈ U, ∑ v ∈ K, Tw s(u, v) := by
        rw [← h4, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => hAKU _
      rw [h6]; ring
    have h7 : ∑ u ∈ U, d u * (pw Y (fun v => ℓ v * indV A v) u + pw Y (fun v => ℓ v * indV K v) u) =
        ∑ u ∈ U, ∑ v ∈ A, Tw s(u, v) + ∑ u ∈ U, ∑ v ∈ K, Tw s(u, v) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => by rw [mul_add, hrow, hrow]
    rw [h7]; linarith
  have hhalf2 : 2 * (massIn Tw A - massIn Tw K) ≤
      (1 + 3 * q) * ap + 6 / q * ∑ v ∈ F ∪ E, d v := by
    rw [hTsplit]
    have h1 : ∀ u ∈ U, d u * (pw Y (fun v => ℓ v * indV A v) u + pw Y (fun v => ℓ v * indV K v) u) ≤
        (1 + 3 * q) * d u + if u ∈ F ∪ E then 6 / q * d u else 0 := by
      intro u hu
      obtain ⟨huA, huI⟩ := Finset.mem_sdiff.1 hu
      have hle : ∀ S : Finset (V n), pw Y (fun v => ℓ v * indV S v) u ≤ pw Y ℓ u := fun S =>
        pw_mono hY (fun v => by
          unfold indV; split_ifs
          · rw [mul_one]
          · rw [mul_zero]; exact hℓ0 v) u
      have hrest : (0:ℝ) ≤ if u ∈ F ∪ E then 6 / q * d u else 0 := by
        split_ifs
        exacts [mul_nonneg (by positivity) (hd0 u).le, le_rfl]
      have hmain : 0 ≤ (1 + 3 * q) * d u := mul_nonneg (by positivity) (hd0 u).le
      by_cases hb : u ∈ bd
      swap
      · have h0 : ∀ S : Finset (V n), S ⊆ A → pw Y (fun v => ℓ v * indV S v) u = 0 := by
          intro S hS
          have : pw Y (fun v => ℓ v * indV S v) u = pw Y (fun _ => 0) u := pw_congr hY fun v hv => by
            have : v ∉ S := fun h => hb (Finset.mem_filter.2 ⟨mem_univ _, v, hv, iff_of_true (hS h) huA⟩)
            simp [indV, this]
          rw [this]; simp [pw_apply]
        rw [h0 A Subset.rfl, h0 K inter_subset_left, add_zero, mul_zero]
        exact add_nonneg hmain hrest
      have hℓ1 : pw Y ℓ u = 1 + pw Y (fun v => ℓ v - 1) u := by
        have h2 := pw_sub Y ℓ (fun _ => 1) u
        rw [pw_one (hr0 u)] at h2
        linarith
      by_cases hex : u ∈ F ∪ E
      · rw [if_pos hex]
        have h3 : pw Y ℓ u ≤ 3 / q := by
          have h4 := pw_mono hY (f := ℓ) (g := fun _ => 3 / q) hℓ3 u
          have h5 : pw Y (fun _ => 3 / q) u = 3 / q := by
            have h6 := pw_one (Y := Y) (v := u) (hr0 u)
            simp only [pw_apply, mul_one] at h6 ⊢
            rw [← sum_mul, h6, one_mul]
          linarith
        have h7 : pw Y (fun v => ℓ v * indV A v) u + pw Y (fun v => ℓ v * indV K v) u ≤ 6 / q := by
          have e1 : 6 / q = 3 / q + 3 / q := by ring
          rw [e1]
          exact add_le_add ((hle A).trans h3) ((hle K).trans h3)
        have h8 := mul_le_mul_of_nonneg_left h7 (hd0 u).le
        linarith
      · rw [if_neg hex, add_zero]
        obtain ⟨v, hv, hiff⟩ := (Finset.mem_filter.1 hb).2
        have hnE : u ∉ E := fun h => hex (mem_union_right _ h)
        have hZu : u ∉ Z := by
          intro h
          exact hnE (Finset.mem_filter.2 ⟨mem_univ _, ⟨v, hv, Or.inl ((hatA_ne_iff hv A).2 hiff)⟩,
            Or.inr (Finset.mem_filter.1 h).2⟩)
        have hX : |pw Y (fun v => ℓ v - 1) u| ≤ q / 8 := by
          by_contra hc
          exact hZu (Finset.mem_filter.2 ⟨mem_univ _, not_le.1 hc⟩)
        have h9 := hgood u hex fun h => absurd h hZu
        have h10 : pw Y (fun v => ℓ v * indV K v) u ≤ pw Y (fun v => ℓ v * indV I v) u :=
          pw_mono hY (fun v => by
            refine mul_le_mul_of_nonneg_left ?_ (hℓ0 v)
            unfold indV
            split_ifs with a b
            · exact le_rfl
            · exact absurd (mem_inter.1 a).2 b
            · exact zero_le_one
            · exact le_rfl) u
        have h11 : pw Y (fun v => ℓ v * indV I v) u ≤ 2 * q := by
          have h12 := (abs_le.1 h9).2
          have h13 := (hmemA u).1 huA
          linarith
        have h14 := (hle A).trans_eq hℓ1
        have h15 := (abs_le.1 hX).2
        rw [mul_comm (1 + 3 * q)]
        exact mul_le_mul_of_nonneg_left (by linarith) (hd0 u).le
    refine le_trans (sum_le_sum h1) ?_
    rw [sum_add_distrib, ← mul_sum, sum_ite_mem, mul_sum (s := F ∪ E)]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg inter_subset_right fun v _ _ => ?_)
    exact mul_nonneg (by positivity) (hd0 v).le
  set cI := massIn (capOf M (chords M G T) d) I with hcI
  have hcap := capOf_isWeight (M := M) (J := chords M G T) (fun v => (hd0 v).le) hn
  have hcI0 : 0 ≤ cI := massIn_nonneg hcap.nonneg I
  have hTK : massIn Tc K ≤ cI / 1000 := by
    have h1 : massIn Tc K ≤ massIn Tc I :=
      massIn_subset (fun a => by
        simp only [hTc]; split_ifs
        exacts [le_rfl, hTw0 a]) inter_subset_right
    have h2 : massIn Tc I ≤ massIn (fun a => 1 / 1000 * capOf M (chords M G T) d a) I := by
      refine massIn_mono (fun a => ?_) I
      induction a using Sym2.ind with
      | h u v =>
        have hc0 := hcap.nonneg s(u, v)
        by_cases hf : s(u, v) ∈ freeE M
        swap
        · have : Tc s(u, v) = 0 := by
            simp only [hTc, hY.off _ hf, zero_mul, ite_self]
          rw [this]; positivity
        have hdd0 : 0 ≤ d u * d v := mul_nonneg (hd0 u).le (hd0 v).le
        have hT : Tw s(u, v) = Y s(u, v) * (ℓ u * ℓ v) := rfl
        have hrr' : (r u * r v) * (ℓ u * ℓ v) = d u * d v := by
          rw [← hℓd u, ← hℓd v]; ring
        have hℓℓ : 0 ≤ ℓ u * ℓ v := mul_nonneg (hℓ0 u) (hℓ0 v)
        by_cases hJ' : s(u, v) ∈ chords M G T
        · by_cases hB : s(u, v) ∈ BB
          · have : Tc s(u, v) = 0 := if_pos (mem_inter.2 ⟨hJ', hB⟩)
            rw [this]; positivity
          have h3 := mul_le_mul_of_nonneg_right (hoff u v hf hB) hℓℓ
          rw [mul_assoc, hrr'] at h3
          refine (hTcw _).trans (hT.le.trans (h3.trans ?_))
          rw [capOf, if_pos hf, if_pos hJ', prodEnds_mk]
          have h4 := mul_le_mul_of_nonneg_right hL.half hdd0
          have h5 := mul_nonneg hδ.le hdd0
          linarith
        · have h3 := mul_le_mul_of_nonneg_right (hquot u v) hℓℓ
          rw [mul_assoc, hrr'] at h3
          refine (hTcw _).trans (hT.le.trans (h3.trans ?_))
          rw [capOf, if_pos hf, if_neg hJ', prodEnds_mk, ← hqq]
          have h4 : q ^ 49 ≤ 1 / 1000 := by
            refine le_trans (pow_le_of_le_one hq0.le (by linarith) (by norm_num)) (by linarith)
          have h5 : q ^ 50 = q ^ 49 * q := pow_succ q 49
          have h6 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hq0.le hdd0)
          rw [h5, mul_assoc]
          linarith
    have h7 : massIn (fun a => 1 / 1000 * capOf M (chords M G T) d a) I = cI / 1000 := by
      rw [hcI, massIn_eq, massIn_eq, sum_div]
      refine sum_congr rfl fun a _ => ?_
      unfold restrictTo
      split_ifs
      · ring
      · rw [zero_div]
    linarith
  have hYA : massIn Y A ≤ ap / 2 + 1 / 100 * (D + ap + cI) := by
    have h1 : 6 / q * ∑ v ∈ F ∪ E, d v ≤ D / 500 := by
      have e1 : 6 / q * ∑ v ∈ F ∪ E, d v = 2 * (3 / q * ∑ v ∈ F ∪ E, d v) := by ring
      linarith
    have h2 : (1 + 3 * q) * ap ≤ (1 + 3 / 10000) * ap :=
      mul_le_mul_of_nonneg_right (by linarith) hap0
    have h3 : massIn Tc A ≤ (1 / 2 + 3 / 20000) * ap + D / 1000 + cI / 1000 := by linarith
    have h4 : (1 - 1 / 1000) * massIn Y A ≤ (1 - C * zetaP n) * massIn Y A :=
      mul_le_mul_of_nonneg_right (by linarith [hL.zeta]) (massIn_nonneg hY.nonneg _)
    linarith
  refine contradiction_of_estimates hY (fun v => (hd0 v).le) h hn hD hΘ (A := A) ?_ ?_ hYA
  · have h1 := hC.balance
    rw [← he, ← hA] at h1
    have h4 := (abs_le.1 h1).2
    linarith
  · rw [← hap, ← ham]
    linarith

end Combined.Flow
