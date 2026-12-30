module

public import PerfectCovers.Full.Item

@[expose] public section

/-! Uniform convergence for one degree, splitting on the size of the total defect. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Reveal NearTransversals.Words Real Filter

namespace Full

variable {n j k : ℕ} {u a : Point n} {lam β R : ℝ} {w : Array3 n}
    {p : Parameters} {s : Savings}

open scoped Topology

theorem exp_room {C δ : ℝ} (hc : 0 < C) (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ C < exp t * δ := by
  refine ⟨C/δ,by positivity,?_⟩
  have he : C/δ < exp (C/δ) := by linarith [add_one_le_exp (C/δ)]
  exact (div_lt_iff₀ hd).mp he

theorem choose_rate (j : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ 2 * ((2^35:ℝ)^j * (j:ℝ)^j / exp (log R/6)) < δ := by
  let c := (2^35:ℝ)^j * (j:ℝ)^j
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨t,ht,he⟩ := exp_room (show 0 < 2*c+1 by positivity) hd
  refine ⟨exp (6*t),one_le_exp_iff.mpr (by positivity),?_⟩
  rw [log_exp,show 6*t/6 = t by ring, ← mul_div_assoc,div_lt_iff₀ (exp_pos _)]
  unfold c at he
  linarith

theorem choose_cut (s : Savings) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ 2*s.cost < exp (K/8) * δ := by
  obtain ⟨t,ht,he⟩ := exp_room (mul_pos (by norm_num : (0:ℝ) < 2) s.cost_pos) hd
  refine ⟨8*t,by positivity,?_⟩
  rwa [show 8*t/8=t by ring]

theorem root_ratio (x : ℝ) :
    Tendsto (fun n : ℕ => √(x/(n:ℝ))) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using (tendsto_const_div_atTop_nhds_zero_nat x).sqrt

theorem eventually_degree (hj : 0 < j) {K : ℝ} (hK : 0 < K) (hR : 1 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, 0 ≤ τ → τ ≤ K/n →
      AtDegree n j (√((j:ℝ)/n)) R τ := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hb := root_ratio (j:ℝ)
  have he := (hb.const_mul R)
  have ht := ((tendsto_const_div_atTop_nhds_zero_nat K).const_mul 2).const_mul (R^2)
  simp only [mul_zero] at he ht
  have hh : ∀ᶠ n : ℕ in atTop, (R*K)^2 ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1, hh, hb.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num)),
    he.eventually (gt_mem_nhds zero_lt_one), ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hh hb he ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j from hj)
  intro τ _ hτ
  refine ⟨⟨hn,hj,by positivity,hb.le,?_⟩,hR,he.le,?_,?_⟩
  · rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hn'.ne']
  · refine (mul_le_mul_of_nonneg_left hτ hr.le).trans (Real.le_sqrt_of_sq_le ?_)
    rw [← mul_div_assoc,div_pow,div_le_div_iff₀ (by positivity) hn']
    exact (mul_le_mul_of_nonneg_right hh hn'.le).trans (by nlinarith [mul_le_mul_of_nonneg_right hj' (sq_nonneg (n:ℝ))])
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ (by norm_num :
      (0:ℝ) ≤ 2)) (sq_nonneg R)).trans ht.le

theorem scale_limit (s : Savings) (j : ℕ) (R K : ℝ) :
    Tendsto (fun n : ℕ => rowError j R (√((j:ℝ)/n)) (loss (K/n)) + j*(K/n)*s.cost)
      atTop (𝓝 (2 * ((2^35:ℝ)^j * (j:ℝ)^j / exp (log R/6)))) := by
  have ht := tendsto_const_div_atTop_nhds_zero_nat K
  have he := ((ht.const_mul (30:ℝ)).sqrt).add (ht.const_mul 24)
  have hc := (((root_ratio (j:ℝ)).pow 2).const_mul 144).add (he.const_mul (4*(j:ℝ)))
  have hb := (hc.const_mul ((1+(j:ℝ))^j)).const_mul (budgetFactor j)
  have hh := (hb.const_add (2 * ((2^35:ℝ)^j * (j:ℝ)^j / exp (log R/6)))).add
    ((ht.const_mul (j:ℝ)).mul_const s.cost)
  simpa only [rowError,twinError,loss,mul_zero,Real.sqrt_zero,zero_mul,add_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0)] using hh

theorem eventual_item (hs : s.Fits p.α p.ε) (j : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Array3 n, Polystochastic w → ∀ u : Point n, UnitBlocks u →
      ∀ lam : ℝ, Frame w (scaled u) lam → 1-p.ε ≤ lam → j ≤ n →
      ∀ r : Fin j → Choice3, ‖itemDiff w u lam ⌊p.α*n⌋₊ j r‖ ≤ δ := by
  by_cases hj : j = 0
  · subst j
    exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ => by rw [itemDiff_zero,norm_zero]; exact hd.le
  have hj' := Nat.pos_of_ne_zero hj
  obtain ⟨K,hK,hcut⟩ := choose_cut s hd
  obtain ⟨R,hR,hrate⟩ := choose_rate j hd
  have hs' := scale_limit s j R K
  filter_upwards [eventually_degree hj' hK hR,hs'.eventually (gt_mem_nhds hrate)] with n he ht
  intro w hw u hu lam hf hl hjn r
  have hn : (0:ℝ) < n := by exact_mod_cast hf.size
  by_cases hx : 1-lam ≤ K/n
  · have hb := he _ (sub_nonneg.mpr hf.le) hx
    have hp : 0 < loss (K/n) := by unfold loss; positivity
    refine (difference_bound hf hw hu hs hl hjn hj' hb hp (loss_mono hx) r).trans ?_
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) s.cost_pos.le)).trans ht.le
  have hb : K < n*(1-lam) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hn).mp (lt_of_not_ge hx)
  have hm : exp (K/8) ≤ inflation n lam :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right hb.le (by norm_num))
  have hi := inflated_difference hf hw hu hs hl hjn r
  have hc := mul_pos (show (0:ℝ) < 2 by norm_num) s.cost_pos
  refine (le_of_mul_le_mul_left ?_ (show 0 < inflation n lam from exp_pos _))
  exact hi.trans ((mul_le_of_le_one_right hc.le (pow_le_one₀ (by norm_num) (by norm_num))).trans
    (hcut.le.trans (mul_le_mul_of_nonneg_right hm hd.le)))

end Full

end

end PerfectCovers
