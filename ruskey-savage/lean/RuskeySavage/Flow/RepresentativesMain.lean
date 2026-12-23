module

public import RuskeySavage.Flow.Representatives

@[expose] public section

/-!
# The representatives lemma
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Filter Topology Matrix

variable {n : ℕ} {M : Finset (Sym2 (V n))} {Y : Sym2 (V n) → ℝ} {o : Option (Fin n)}

/-- The evaluations of a function of the walk that vanishes on the small eigenvalues have a small norm. -/
lemma eval_small (hr : ∀ v, 0 < wdeg Y v) (hY : IsWeight (freeE M) Y)
    {U : Matrix (V n) (V n) ℝ} {lam : V n → ℝ} (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hA : symA Y = Mf U lam) {ξ m ε d : ℝ} (hξ : 0 < ξ) (hd : 0 < d) (hrd : ∀ v, d ≤ wdeg Y v)
    (j : ℕ) (hdisp : ∀ u v, iterP (walkOf Y) j (fun w => if w = v then 1 else 0) u ≤ ε) (hε : 0 ≤ ε)
    (hm : ((ξ⁻¹) ^ j) ^ 2 * (ε / d) ≤ m) (h : V n → ℝ) (h1 : ∀ i, h i ^ 2 ≤ 1)
    (h0 : ∀ i, |lam i| < ξ → h i = 0) (v : V n) :
    ∃ b : V n → ℝ, ∑ w, b w ^ 2 ≤ m ∧ ∀ x : V n → ℝ, (Mf U h *ᵥ x) v / sr Y v = ∑ w, b w * x w := by
  set G : V n → ℝ := fun i => if |lam i| < ξ then 0 else h i / lam i ^ j with hG
  have hfac : Mf U h = symA Y ^ j * Mf U G := by
    rw [hA, Mf_pow hU hU', Mf_mul hU]
    congr 1
    funext i
    simp only [hG]
    split_ifs with hi
    · rw [h0 i hi, mul_zero]
    · have : lam i ≠ 0 := fun e => hi (by rw [e, abs_zero]; exact hξ)
      rw [mul_div_cancel₀ _ (pow_ne_zero _ this)]
  have hG2 : ∀ i, G i ^ 2 ≤ ((ξ⁻¹) ^ j) ^ 2 := by
    intro i
    simp only [hG]
    split_ifs with hi
    · rw [zero_pow two_ne_zero]; positivity
    have hle : ξ ≤ |lam i| := not_lt.1 hi
    have h2 : ξ ^ j ≤ |lam i| ^ j := pow_le_pow_left₀ hξ.le hle j
    rw [div_pow, ← sq_abs (lam i ^ j), abs_pow, inv_pow, inv_pow, ← one_div]
    exact div_le_div₀ zero_le_one (h1 i) (by positivity) (pow_le_pow_left₀ (by positivity) h2 2)
  set a : V n → ℝ := fun w =>
    iterP (walkOf Y) j (fun z => if z = w then 1 else 0) v / sr Y w with ha
  have hP0 : ∀ w, 0 ≤ iterP (walkOf Y) j (fun z => if z = w then (1:ℝ) else 0) v := fun w =>
    iterP_nonneg (walkOf_nonneg hY) (fun z => by split_ifs <;> norm_num) j v
  have hPsum : ∑ w, iterP (walkOf Y) j (fun z => if z = w then (1:ℝ) else 0) v ≤ 1 := by
    have h2 := iterP_eq_sum (walkOf Y) j (fun _ => (1:ℝ)) v
    simp only [mul_one] at h2
    rw [← h2]
    have h3 := abs_iterP_le (walkOf_nonneg hY) (sum_walkOf_le hY) (f := fun _ => (1:ℝ)) (m := 1)
      zero_le_one (fun _ => by simp) j v
    exact (le_abs_self _).trans h3
  have hanorm : ∑ w, a w ^ 2 ≤ ε / d := by
    have h2 : ∀ w, a w ^ 2 ≤
        (ε / d) * iterP (walkOf Y) j (fun z => if z = w then (1:ℝ) else 0) v := by
      intro w
      set P := iterP (walkOf Y) j (fun z => if z = w then (1:ℝ) else 0) v with hP
      have e : a w ^ 2 = P * P / wdeg Y w := by
        simp only [ha]; rw [div_pow, sr_sq hr, sq]
      rw [e, div_mul_eq_mul_div]
      exact div_le_div₀ (mul_nonneg hε (hP0 w))
        (mul_le_mul_of_nonneg_right (hdisp v w) (hP0 w)) hd (hrd w)
    refine (sum_le_sum fun w _ => h2 w).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (div_nonneg hε hd.le) hPsum
  refine ⟨Mf U G *ᵥ a, ?_, fun x => ?_⟩
  · refine le_trans (sum_Mf_sq_le hU hU' G hG2 a) (le_trans ?_ hm)
    exact mul_le_mul_of_nonneg_left hanorm (sq_nonneg _)
  have h2 : (Mf U h *ᵥ x) v / sr Y v = ∑ w, (Mf U G *ᵥ x) w * a w := by
    rw [hfac, ← mulVec_mulVec]
    set z := Mf U G *ᵥ x
    rw [mulVec, dotProduct, sum_div]
    refine sum_congr rfl fun w _ => ?_
    rw [pow_entry hr]
    simp only [ha]
    have h1 := (sr_pos hr v).ne'
    have h2 := (sr_pos hr w).ne'
    field_simp
  rw [h2, sum_mulVec_mul, Mf_transpose]
  exact sum_congr rfl fun w _ => mul_comm _ _

/-- A set of small boundary is close to a function that is constant on each region. -/
lemma almost_const (hM : IsMaximalMatchingOf (Q n) M) (hc : InCase M o) (S : Finset (V n)) :
    ∃ g₀ : Bool → Bool, (univ.filter fun v =>
      hatA S v ≠ if g₀ (regBit o v) then 1 else 0).card ≤ 302 * innerCount M S := by
  classical
  set g : V n → Bool := fun v => decide (hatA S v = 1) with hg
  have h01 : ∀ w, hatA S w = 0 ∨ hatA S w = 1 := fun w => by
    unfold hatA; split_ifs <;> simp
  have hj : ((freeE M).filter fun e => Changes g e).card ≤ innerCount M S := by
    refine card_le_card fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    refine Finset.mem_filter.2 ⟨ha1, ?_⟩
    induction a using Sym2.ind with
    | h u v =>
      have hne : hatA S u ≠ hatA S v := fun h => (changes_mk.1 ha2) (by simp [hg, h])
      have hiff := (hatA_ne_iff ha1 S).1 hne
      by_cases hu : u ∈ S
      · refine Or.inl fun w hw => ?_
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        exacts [hu, hiff.1 hu]
      · refine Or.inr fun w hw => ?_
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        exacts [hu, fun hv => hu (hiff.2 hv)]
  obtain ⟨g₀, hg₀, -⟩ := two_values hM.1.2 hc g _ hj
  refine ⟨g₀, le_trans (card_le_card fun v hv => ?_) hg₀⟩
  refine Finset.mem_filter.2 ⟨mem_univ _, fun h => (Finset.mem_filter.1 hv).2 ?_⟩
  rw [← h]
  simp only [hg]
  rcases h01 v with e | e <;> simp [e]

lemma card_reach_exp (a : V n → V n → ℝ) (s : ℝ) (m : ℕ) {z : ℝ} (hz : (m : ℝ) * (n + 2) ≤ z) :
    ((reach a s m).card : ℝ) ≤ Real.exp z := by
  have h1 := card_reach a s m
  have h2 : 2 * Fintype.card (V n) + 1 ≤ 2 ^ (n + 2) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_add]
    have := Nat.one_le_two_pow (n := n)
    omega
  have h3 : ((reach a s m).card : ℝ) ≤ ((2:ℝ) ^ (n + 2)) ^ m := by
    exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 m)
  refine h3.trans ?_
  have h4 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  rw [← pow_mul]
  refine (pow_le_pow_left₀ (by norm_num) h4 _).trans ?_
  rw [← Real.exp_nat_mul, mul_one]
  refine Real.exp_le_exp.2 (le_trans (le_of_eq ?_) hz)
  push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **The representatives lemma.** -/
theorem stepNets : StepNets := by
  classical
  intro B₀ L hB hL
  set K : ℝ := 2 * B₀ + L + 15 with hK
  set p : ℝ := 2 * K + 4 with hp
  have hp0 : 0 < p := by rw [hp, hK]; linarith
  set j : ℕ := ⌊2 * (p + 1) / (1 / 2000)⌋₊ + 1 with hj
  have ev : ∀ᶠ n : ℕ in atTop, 100 ≤ n ∧ (8 * j * (2:ℝ)) ^ ((j : ℝ) / 2) ≤ n ∧
      qP n ≤ 1 / 100 ∧ (2:ℝ) ^ (8 * j) ≤ n := by
    filter_upwards [eventually_ge_atTop 100,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((8 * j * (2:ℝ)) ^ ((j : ℝ) / 2)),
      eventually_qP_le (ε := 1 / 100) (by norm_num),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2:ℝ) ^ (8 * j))] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨n₀, h₀⟩ := exists_forall_ge ev
  refine ⟨n₀, fun n hn M o k x Y BB hD => ?_⟩
  obtain ⟨hn100, hnj, hq, h2j⟩ := h₀ n hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn100
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1R : (1 : ℝ) ≤ n := by linarith
  have hδ := deltaP_pos hn1
  have hq0 := qP_pos n
  have hY := hD.Y_weight
  have hr : ∀ v, 0 < wdeg Y v := fun v => lt_of_lt_of_le (by positivity) (hD.Y_low v)
  obtain ⟨U, lam, hU, hU', hA⟩ := exists_diag (symA Y) symA_transpose
  have hlam := eig_le_one hr hY hU hA
  set ξ : ℝ := xiP n with hξ
  have hξ0 : 0 < ξ := pow_pos hq0 4
  have hξ2 : ξ ≤ 1 / 2 := by
    have h1 : ξ ≤ qP n := pow_le_of_le_one hq0.le (by linarith) (by norm_num)
    linarith
  set big : V n → ℝ := fun i => if ξ ≤ |lam i| then 1 else 0 with hbig
  -- dispersion of the walk
  have hqn : qP n ≤ (n : ℝ) ^ (-(1 / 100000 : ℝ)) := (qP_bounds hn1).1
  have hdisp : ∀ u v, iterP (walkOf Y) j (fun w => if w = v then 1 else 0) u ≤ (n : ℝ) ^ (-p) := by
    have hP2 : ∀ u v, walkOf Y u v ≤ 2 * (n : ℝ) ^ (-(1 / 2000) : ℝ) := by
      intro u v
      have h1 : walkOf Y u v ≤ qP n ^ 50 * wdeg Y v := by
        unfold walkOf
        rw [div_le_iff₀ (hr u)]
        exact (hD.Y_quot u v).trans_eq (by ring)
      have h2 : qP n ^ 50 ≤ (n : ℝ) ^ (-(1 / 2000) : ℝ) := by
        refine (pow_le_pow_left₀ hq0.le hqn 50).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      have h3 := mul_le_mul h2 (hD.Y_high v) (hr v).le (Real.rpow_nonneg hn0.le _)
      linarith
    have hadj : ∀ a b, walkOf Y a b ≠ 0 → (Q n).Adj (id a) (id b) := by
      intro a b h
      have : Y s(a, b) ≠ 0 := fun e => h (by simp [walkOf, e])
      exact adj_of_free (hY.mem_of_ne this)
    have hcol : ∀ a (z : V n), ∑ v ∈ univ.filter (fun v => id v = z), walkOf Y a v ≤
        2 * (n : ℝ) ^ (-(1 / 2000) : ℝ) := by
      intro a z
      simp only [id]
      rw [Finset.filter_eq' univ z, if_pos (mem_univ _), sum_singleton]
      exact hP2 a z
    intro u v
    have := toolDispersion (1 / 2000) p 2 (by norm_num) hp0 (by norm_num) j hj n hn1 hnj (V n)
      inferInstance id (walkOf Y) (walkOf_nonneg hY) (sum_walkOf_le hY) hadj hcol j le_rfl u v
    convert this
  set l2 : ℝ := (n : ℝ) ^ (-K) with hl2
  have hl20 : 0 < l2 := Real.rpow_pos_of_pos hn0 _
  have hm : ((ξ⁻¹) ^ j) ^ 2 * ((n : ℝ) ^ (-p) / (10 * deltaP n)) ≤ l2 := by
    have h1 : (ξ⁻¹) ≤ 2 ^ 4 * (n : ℝ) ^ (4 / 100000 : ℝ) := by
      have h2 : (qP n)⁻¹ ≤ 2 * (n : ℝ) ^ (1 / 100000 : ℝ) := by
        have := (KP_bounds hn1).2
        unfold qP; rw [one_div, inv_inv]; linarith
      rw [hξ, xiP, ← inv_pow]
      refine (pow_le_pow_left₀ (inv_nonneg.2 hq0.le) h2 4).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 100000 : ℝ)) 4, ← Real.rpow_mul hn0.le]
      norm_num
    have h3 : ((ξ⁻¹) ^ j) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ (8 * j / 100000 : ℝ) := by
      rw [← pow_mul]
      refine (pow_le_pow_left₀ (inv_nonneg.2 hξ0.le) h1 _).trans ?_
      rw [mul_pow, ← pow_mul, show 4 * (j * 2) = 8 * j by ring,
        ← Real.rpow_natCast ((n : ℝ) ^ (4 / 100000 : ℝ)) (j * 2), ← Real.rpow_mul hn0.le]
      refine mul_le_mul h2j (le_of_eq ?_) (Real.rpow_nonneg hn0.le _) hn0.le
      congr 1; push_cast; ring
    have h4 : (n : ℝ) ^ (-p) / (10 * deltaP n) ≤ (n : ℝ) ^ (-p) * (n : ℝ) ^ (6 / 1000 : ℝ) := by
      have e : (n : ℝ) ^ (6 / 1000 : ℝ) = (deltaP n)⁻¹ := by
        rw [deltaP_eq, Real.rpow_neg hn0.le, inv_inv]
      rw [e, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hn0.le _) hδ (by linarith)
    have h5 := mul_le_mul h3 h4 (div_nonneg (Real.rpow_nonneg hn0.le _) (by positivity))
      (mul_nonneg hn0.le (Real.rpow_nonneg hn0.le _))
    refine h5.trans ?_
    have e : (n : ℝ) * (n : ℝ) ^ (8 * j / 100000 : ℝ) * ((n : ℝ) ^ (-p) * (n : ℝ) ^ (6 / 1000 : ℝ)) =
        (n : ℝ) ^ (1 + 8 * j / 100000 + (-p + 6 / 1000) : ℝ) := by
      rw [Real.rpow_add hn0, Real.rpow_add hn0 1, Real.rpow_add hn0 (-p), Real.rpow_one]
    rw [e, hl2]
    refine Real.rpow_le_rpow_of_exponent_le hn1R ?_
    have hjp : (j : ℝ) ≤ 4000 * p + 4001 := by
      have h1 : (⌊2 * (p + 1) / (1 / 2000)⌋₊ : ℝ) ≤ 2 * (p + 1) / (1 / 2000) :=
        Nat.floor_le (by positivity)
      have h2 : 2 * (p + 1) / (1 / 2000) = 4000 * p + 4000 := by ring
      rw [hj]; push_cast; linarith
    have hK0 : 0 < K := by rw [hK]; linarith
    linarith
  have hsmall := fun h h1 h0 v => eval_small hr hY hU hU' hA (ξ := ξ) (m := l2)
    (ε := (n : ℝ) ^ (-p)) (d := 10 * deltaP n) hξ0 (by positivity) hD.Y_low j hdisp
    (Real.rpow_nonneg hn0.le _) hm h h1 h0 v
  -- the two families of evaluations
  have hbig1 : ∀ i, big i ^ 2 ≤ 1 := fun i => by simp only [hbig]; split_ifs <;> norm_num
  have hbig0 : ∀ i, |lam i| < ξ → big i = 0 := fun i h => if_neg (not_le.2 h)
  choose aF haF1 haF2 using fun v => hsmall big hbig1 hbig0 v
  have hlb : ∀ i, (lam i * big i) ^ 2 ≤ 1 := fun i => by
    have h1 : lam i ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hlam i)
    rw [mul_pow]
    exact mul_le_one₀ h1 (sq_nonneg _) (hbig1 i)
  choose aW haW1 haW2 using fun v => hsmall (fun i => lam i * big i) hlb
    (fun i h => by rw [hbig0 i h, mul_zero]) v
  set Pj : (V n → ℝ) → V n → ℝ := fun f v => (Mf U big *ᵥ fun u => sr Y u * f u) v / sr Y v with hPj
  have hsPj : ∀ f, (fun u => sr Y u * Pj f u) = Mf U big *ᵥ fun u => sr Y u * f u := fun f => by
    funext u
    simp only [hPj]
    rw [mul_div_cancel₀ _ (sr_pos hr u).ne']
  have hnorm : ∀ f : V n → ℝ, ∑ v, wdeg Y v * f v ^ 2 = ∑ v, (sr Y v * f v) ^ 2 := fun f =>
    sum_congr rfl fun v _ => by rw [mul_pow, sr_sq hr]
  have hPw : ∀ g v, iterP (walkOf Y) 1 (Pj g) v = ∑ w, aW v w * (sr Y w * g w) := by
    intro g v
    have e : iterP (walkOf Y) 1 (Pj g) v = pw Y (Pj g) v := rfl
    rw [e, pstep_eq hr, hsPj, mulVec_mulVec, hA, Mf_mul hU]
    exact haW2 v _
  have hproj1 : ∀ f, ∑ v, wdeg Y v * (f v - Pj f v) ^ 2 ≤ 2 * energy Y f := by
    intro f
    set x : V n → ℝ := fun u => sr Y u * f u with hx
    have h1 : ∑ v, wdeg Y v * (f v - Pj f v) ^ 2 = ∑ v, (x v - (Mf U big *ᵥ x) v) ^ 2 := by
      rw [hnorm]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sub, congrFun (hsPj f) v]
    have h2 : energy Y f = ∑ i, x i ^ 2 - ∑ i, x i * (Mf U lam *ᵥ x) i := by
      rw [energy_eq_inner hY, hnorm, ← hA]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      have e : Proofs.pstep (walkOf Y) f v = pw Y f v := rfl
      rw [e, pstep_eq hr, ← sr_sq hr v, ← hx]
      simp only [hx]
      have := (sr_pos hr v).ne'
      field_simp
    rw [h1, h2]
    exact proj_one hr hU hU' hlam hξ2 x
  have hproj2 : ∀ g, ∑ v, wdeg Y v * (iterP (walkOf Y) 1 (fun u => g u - Pj g u) v) ^ 2 ≤
      ξ ^ 2 * ∑ v, wdeg Y v * g v ^ 2 := by
    intro g
    set x : V n → ℝ := fun u => sr Y u * g u with hx
    set h : V n → ℝ := fun i => lam i * (1 - big i) with hh
    have h1 : ∀ v, sr Y v * iterP (walkOf Y) 1 (fun u => g u - Pj g u) v = (Mf U h *ᵥ x) v := by
      intro v
      have e : iterP (walkOf Y) 1 (fun u => g u - Pj g u) v = pw Y (fun u => g u - Pj g u) v := rfl
      have e2 : (fun u => sr Y u * (g u - Pj g u)) = x - Mf U big *ᵥ x := by
        funext u
        rw [Pi.sub_apply, mul_sub, congrFun (hsPj g) u]
      have e3 : Mf U h = symA Y - symA Y * Mf U big := by
        rw [hA, Mf_mul hU]
        unfold Mf
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
        congr 2
        congr 1
        funext i
        simp only [hh]; ring
      rw [e, pstep_eq hr, mul_div_cancel₀ _ (sr_pos hr v).ne', e2, e3, sub_mulVec, mulVec_sub,
        mulVec_mulVec]
    rw [hnorm, hnorm]
    simp only [h1]
    refine sum_Mf_sq_le hU hU' h (fun i => ?_) x
    simp only [hh, hbig]
    split_ifs with hi
    · rw [sub_self, mul_zero, zero_pow two_ne_zero]; positivity
    · rw [sub_zero, mul_one, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 hi).le 2
  refine ⟨Pj, fun D hD1 => ?_⟩
  have hD0 : (0 : ℝ) < D := by linarith
  set R2F : ℝ := (n : ℝ) ^ (2 * B₀ + 10) * D with hR2F
  set R2W : ℝ := ((n : ℝ) ^ 2) ^ 2 * D with hR2W
  have hR2F0 : 0 < R2F := mul_pos (Real.rpow_pos_of_pos hn0 _) hD0
  have hR2W0 : 0 < R2W := mul_pos (by positivity) hD0
  set εW : ℝ := qP n / 8 with hεW
  have hεW0 : 0 < εW := by positivity
  set mF : ℕ := ⌊R2F * l2 / (1 / 8) ^ 2⌋₊ with hmF
  set mW : ℕ := ⌊R2W * l2 / εW ^ 2⌋₊ with hmW
  set ΦF := reach aF ((1 / 8) / l2) mF with hΦF
  set ΦW := reach aW (εW / l2) mW with hΦW
  have hKe : (n : ℝ) ^ (-K) * (n : ℝ) ^ (2 * B₀ + 10) = (n : ℝ) ^ (-L) * ((n : ℝ) ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0,
      ← Real.rpow_add hn0]
    congr 1; rw [hK]; push_cast; ring
  have hcF : (ΦF.card : ℝ) ≤ Real.exp ((n : ℝ) ^ (-L) * D) := by
    refine card_reach_exp _ _ _ ?_
    have h1 : (mF : ℝ) ≤ R2F * l2 / (1 / 8) ^ 2 := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ n + 2 by positivity)
    refine h2.trans ?_
    have e : R2F * l2 / (1 / 8) ^ 2 * (n + 2) =
        ((n : ℝ) ^ (-L) * D) * (64 * (n + 2) * ((n : ℝ) ^ 5)⁻¹) := by
      have : R2F * l2 = D * ((n : ℝ) ^ (-L) * ((n : ℝ) ^ 5)⁻¹) := by
        rw [hR2F, hl2, ← hKe]; ring
      rw [this]; ring
    rw [e]
    refine mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hn0.le _) hD0.le) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have h3 : (100 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hnR 4
    have h4 := mul_le_mul_of_nonneg_right h3 hn0.le
    rw [pow_succ (n : ℝ) 4]
    linarith
  have hcW : (ΦW.card : ℝ) ≤ Real.exp ((n : ℝ) ^ (-L) * D) := by
    refine card_reach_exp _ _ _ ?_
    have h1 : (mW : ℝ) ≤ R2W * l2 / εW ^ 2 := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ n + 2 by positivity)
    refine h2.trans ?_
    have hq2 : (qP n ^ 2)⁻¹ ≤ 4 * n := by
      have h3 : (qP n)⁻¹ ≤ 2 * (n : ℝ) ^ (1 / 100000 : ℝ) := by
        have := (KP_bounds hn1).2
        unfold qP; rw [one_div, inv_inv]; linarith
      rw [← inv_pow]
      refine (pow_le_pow_left₀ (inv_nonneg.2 hq0.le) h3 2).trans ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 100000 : ℝ)) 2, ← Real.rpow_mul hn0.le]
      have h4 : (n : ℝ) ^ (1 / 100000 * ((2:ℕ):ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1R (by norm_num)
      rw [Real.rpow_one] at h4
      linarith
    have h5 : ((n : ℝ) ^ 2) ^ 2 * l2 ≤ (n : ℝ) ^ (-L) * ((n : ℝ) ^ 4)⁻¹ := by
      rw [← pow_mul, ← Real.rpow_natCast (n : ℝ) (2 * 2), hl2,
        ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0,
        ← Real.rpow_add hn0]
      refine Real.rpow_le_rpow_of_exponent_le hn1R ?_
      rw [hK]; push_cast; linarith
    have e : R2W * l2 / εW ^ 2 * (n + 2) =
        D * (((n : ℝ) ^ 2) ^ 2 * l2) * (64 * (qP n ^ 2)⁻¹ * (n + 2)) := by
      rw [hR2W, hεW]; field_simp; ring
    rw [e]
    have h6 : 64 * (qP n ^ 2)⁻¹ * (n + 2) ≤ (n : ℝ) ^ 4 := by
      have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 (show (0:ℝ) ≤ 64 by norm_num))
        (show (0:ℝ) ≤ n + 2 by positivity)
      have h8 : (100 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hnR 2
      have h9 := mul_le_mul_of_nonneg_right h8 (sq_nonneg (n : ℝ))
      have h10 : (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 := by ring
      nlinarith
    have h11 := mul_le_mul (mul_le_mul_of_nonneg_left h5 hD0.le) h6 (by positivity)
      (mul_nonneg hD0.le (mul_nonneg (Real.rpow_nonneg hn0.le _) (by positivity)))
    refine h11.trans_eq ?_
    have : (n : ℝ) ^ 4 ≠ 0 := by positivity
    field_simp
  set cst : (Bool → Bool) → V n → ℝ := fun g₀ v => if g₀ (regBit o v) then 1 else 0 with hcst
  set FD : Finset (Finset (V n)) := (((univ : Finset (Bool → Bool)) ×ˢ ΦF).image fun p =>
    unhat fun v => Pj (cst p.1) v + ∑ w, aF v w * p.2 w).filter fun ψ => cutE Y ψ ≤ 21 * D with hFD
  set WD : Finset (V n → ℝ) := (ΦW.filter fun φ => ∑ u, φ u ^ 2 ≤ 4 * R2W).image
    fun φ v => ∑ w, aW v w * φ w with hWD
  refine ⟨FD, WD, ⟨hproj1, hproj2, ?_, ?_, fun ψ hψ => (Finset.mem_filter.1 hψ).2, ?_, ?_, ?_⟩⟩
  · have h1 : FD.card ≤ 4 * ΦF.card := by
      refine (card_filter_le _ _).trans (card_image_le.trans ?_)
      rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool]
      norm_num
    have h2 : (FD.card : ℝ) ≤ 4 * ΦF.card := by exact_mod_cast h1
    linarith
  · have h1 : (WD.card : ℝ) ≤ ΦW.card := by
      exact_mod_cast card_image_le.trans (card_filter_le _ _)
    have h2 := Real.exp_pos ((n : ℝ) ^ (-L) * D)
    linarith
  · -- the net of sets
    intro S hS
    obtain ⟨g₀, hg₀⟩ := almost_const hD.maximal hD.inCase S
    set c := cst g₀ with hc
    set h : V n → ℝ := fun v => hatA S v - c v with hh
    have hE0 : 0 ≤ cutE Y S := by
      rw [cutE_eq hY]; exact add_nonneg (massIn_nonneg hY.nonneg _) (massIn_nonneg hY.nonneg _)
    have h01 : ∀ (T : Finset (V n)) w, hatA T w = 0 ∨ hatA T w = 1 := fun T w => by
      unfold hatA; split_ifs <;> simp
    have hhn : ∑ u, (sr Y u * h u) ^ 2 ≤ R2F := by
      set E := univ.filter fun v => hatA S v ≠ if g₀ (regBit o v) then 1 else 0 with hE
      have h1 : ∀ u, (sr Y u * h u) ^ 2 ≤ if u ∈ E then 2 else 0 := by
        intro u
        rw [mul_pow, sr_sq hr]
        split_ifs with hu
        · have h2 : h u ^ 2 ≤ 1 := by
            simp only [hh, hc, hcst]
            rcases h01 S u with a | a <;> rw [a] <;> split_ifs <;> norm_num
          exact (mul_le_mul (hD.Y_high u) h2 (sq_nonneg _) zero_le_two).trans_eq (mul_one 2)
        · have : h u = 0 := by
            simp only [hh, hc, hcst]
            rw [sub_eq_zero]
            by_contra hne
            exact hu (Finset.mem_filter.2 ⟨mem_univ _, hne⟩)
          rw [this, zero_pow two_ne_zero, mul_zero]
      refine (sum_le_sum fun u _ => h1 u).trans ?_
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      have h3 : (E.card : ℝ) ≤ 302 * innerCount M S := by exact_mod_cast hg₀
      have h4 := innerCount_le hY hD.Y_floor S
      have h5 : (innerCount M S : ℝ) ≤ (n : ℝ) ^ B₀ * D := by
        have h6 := mul_le_mul_of_nonneg_right (h4.trans hS) (Real.rpow_nonneg hn0.le B₀)
        rw [mul_assoc, ← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero, mul_one,
          mul_comm D] at h6
        exact h6
      have h7 : (604 : ℝ) * (n : ℝ) ^ B₀ ≤ (n : ℝ) ^ (2 * B₀ + 10) := by
        have h8 : (604 : ℝ) ≤ (n : ℝ) ^ (B₀ + 10) := by
          have h9 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (B₀ + 10) :=
            Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
          rw [Real.rpow_two] at h9
          nlinarith
        have h10 := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hn0.le B₀)
        rw [← Real.rpow_add hn0] at h10
        exact h10.trans_eq (by ring_nf)
      have h11 := mul_le_mul_of_nonneg_right h7 hD0.le
      rw [hR2F]
      linarith
    obtain ⟨φ, hφ, happ, -⟩ := covering aF hl20 (show (0:ℝ) < 1 / 8 by norm_num) haF1 R2F
      (fun u => sr Y u * h u) hhn
    set val : V n → ℝ := fun v => Pj c v + ∑ w, aF v w * φ w with hval
    set ψ := unhat val with hψ
    have hlin : ∀ v, Pj (hatA S) v = Pj c v + Pj h v := by
      intro v
      have e : (fun u => sr Y u * hatA S u) =
          (fun u => sr Y u * c u) + fun u => sr Y u * h u := by
        funext u; simp only [hh, Pi.add_apply]; ring
      simp only [hPj]
      rw [e, mulVec_add, Pi.add_apply, add_div]
    have hdiff : ∀ v ∈ symmDiff S ψ, (3 / 8 : ℝ) ^ 2 ≤ (hatA S v - Pj (hatA S) v) ^ 2 := by
      intro v hv
      have hne : hatA S v ≠ hatA ψ v := by
        intro heq
        have : v ∈ S ↔ v ∈ ψ := by
          unfold hatA at heq
          by_cases hv' : IsEvenV v <;> by_cases a : v ∈ S <;> by_cases b : v ∈ ψ <;>
            simp [hv', a, b] at heq ⊢
        rcases mem_symmDiff.1 hv with ⟨a, b⟩ | ⟨a, b⟩
        exacts [b (this.1 a), b (this.2 a)]
      have h1 : |Pj (hatA S) v - val v| ≤ 1 / 8 := by
        have h2 : Pj h v = ∑ w, aF v w * (sr Y w * h w) := haF2 v _
        have e : Pj (hatA S) v - val v = Pj h v - ∑ w, aF v w * φ w := by
          rw [hlin]; simp only [hval]; ring
        rw [e, h2, abs_sub_comm]
        exact happ v
      have h3 := abs_le.1 h1
      rw [hψ, hatA_unhat] at hne
      rw [← sq_abs (hatA S v - _)]
      refine pow_le_pow_left₀ (by norm_num) ?_ 2
      rcases h01 S v with a | a <;> rw [a] at hne ⊢ <;> split_ifs at hne with hc'
      · rw [zero_sub, abs_neg]
        exact le_trans (by linarith [h3.1]) (le_abs_self _)
      · exact absurd rfl hne
      · exact absurd rfl hne
      · rw [not_le] at hc'
        exact le_trans (by linarith [h3.2]) (le_abs_self _)
    have hsum : ∑ v ∈ symmDiff S ψ, wdeg Y v ≤ 20 * cutE Y S := by
      have h1 : ∑ v ∈ symmDiff S ψ, wdeg Y v * (3 / 8) ^ 2 ≤
          ∑ v, wdeg Y v * (hatA S v - Pj (hatA S) v) ^ 2 :=
        (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hdiff v hv) (hr v).le).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun v _ _ => mul_nonneg (hr v).le (sq_nonneg _))
      rw [← sum_mul] at h1
      have h2 := hproj1 (hatA S)
      have e : energy Y (hatA S) = cutE Y S := rfl
      linarith
    refine ⟨ψ, Finset.mem_filter.2 ⟨mem_image.2 ⟨(g₀, φ), mem_product.2 ⟨mem_univ _, hφ⟩, rfl⟩, ?_⟩,
      hsum⟩
    have := cutE_change hY S ψ
    linarith
  · intro w hw
    obtain ⟨φ, hφ, rfl⟩ := mem_image.1 hw
    have hφn := (Finset.mem_filter.1 hφ).2
    have h1 : ∀ v, sr Y v * (∑ w, aW v w * φ w) = (Mf U (fun i => lam i * big i) *ᵥ φ) v := by
      intro v
      rw [← haW2 v φ, mul_div_cancel₀ _ (sr_pos hr v).ne']
    rw [hnorm]
    simp only [h1]
    have h2 := sum_Mf_sq_le hU hU' (fun i => lam i * big i) hlb φ
    have e : (2 * (n : ℝ) ^ 2) ^ 2 * D = 4 * R2W := by rw [hR2W]; ring
    linarith
  · intro g hg
    rw [hnorm] at hg
    obtain ⟨φ, hφ, happ, hφn⟩ := covering aW hl20 hεW0 haW1 R2W (fun u => sr Y u * g u) hg
    refine ⟨fun v => ∑ w, aW v w * φ w, mem_image.2 ⟨φ, Finset.mem_filter.2 ⟨hφ, hφn⟩, rfl⟩,
      fun v => ?_⟩
    rw [hPw, abs_sub_comm]
    exact happ v

end Combined.Flow
