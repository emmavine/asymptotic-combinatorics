module

public import OneFactorizations.GaussEstimate.Basic

@[expose] public section

/-!
# Global maximization of the permanent on a Frobenius sphere
-/

namespace OneFactorizations.GaussEstimate

open Finset Equiv

noncomputable section

variable {k : ℕ}

/-- Transposition. -/
def tr (x : Mat k) : Mat k := fun p => x (p.2, p.1)

lemma sum_tr (f : ℝ → ℝ) (x : Mat k) : ∑ p, f (tr x p) = ∑ p, f (x p) :=
  Equiv.sum_comp (Equiv.prodComm (Fin k) (Fin k)) (fun p => f (x p))

lemma per_tr (x : Mat k) : per (tr x) = per x := by
  unfold per
  rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin k))) (tp x)]
  refine sum_congr rfl fun σ _ => ?_
  unfold tp tr
  dsimp only
  rw [← Equiv.prod_comp σ (fun i => x (i, (Equiv.inv (Perm (Fin k))) σ i))]
  refine prod_congr rfl fun i _ => ?_
  change x (σ i, i) = x (σ i, σ⁻¹ (σ i))
  simp

lemma sq_sub_one_tr (x : Mat k) : sq (tr x - 1) = sq (x - 1) :=
  sum_tr (fun a => (a - 1) ^ 2) x

/-- Mix the squares of rows `i` and `i'` with parameter `t`. -/
def mix (i i' : Fin k) (t : ℝ) (x : Mat k) : Mat k := fun p =>
  if p.1 = i then Real.sqrt ((1 - t) * x (i, p.2) ^ 2 + t * x (i', p.2) ^ 2)
  else if p.1 = i' then Real.sqrt (t * x (i, p.2) ^ 2 + (1 - t) * x (i', p.2) ^ 2)
  else x p

lemma mix_nonneg {i i' : Fin k} {t : ℝ} {x : Mat k} (hx : ∀ p, 0 ≤ x p) (p) :
    0 ≤ mix i i' t x p := by
  unfold mix
  split_ifs
  · positivity
  · positivity
  · exact hx p

lemma sum_rows {i i' : Fin k} (h : i ≠ i') (f g : Fin k × Fin k → ℝ)
    (hfg : ∀ a j, a ≠ i → a ≠ i' → f (a, j) = g (a, j)) :
    ∑ p, f p - ∑ p, g p = ∑ j, ((f (i, j) + f (i', j)) - (g (i, j) + g (i', j))) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_sub_distrib]
  rw [← sum_subset (subset_univ {i, i'}), sum_pair h]
  · rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  · intro a _ ha
    simp only [mem_insert, mem_singleton, not_or] at ha
    rw [sum_congr rfl fun j _ => hfg a j ha.1 ha.2, sub_self]

lemma mix_row_left (i i' : Fin k) (t : ℝ) (x : Mat k) (j : Fin k) :
    mix i i' t x (i, j) = Real.sqrt ((1 - t) * x (i, j) ^ 2 + t * x (i', j) ^ 2) := by
  simp [mix]

lemma mix_row_right {i i' : Fin k} (h : i ≠ i') (t : ℝ) (x : Mat k) (j : Fin k) :
    mix i i' t x (i', j) = Real.sqrt (t * x (i, j) ^ 2 + (1 - t) * x (i', j) ^ 2) := by
  simp [mix, h.symm]

lemma mix_other {i i' a : Fin k} (h1 : a ≠ i) (h2 : a ≠ i') (t : ℝ) (x : Mat k) (j : Fin k) :
    mix i i' t x (a, j) = x (a, j) := by
  simp [mix, h1, h2]

lemma sq_mix {i i' : Fin k} (h : i ≠ i') {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (x : Mat k) :
    sq (mix i i' t x) = sq x := by
  have := sum_rows h (fun p => mix i i' t x p ^ 2) (fun p => x p ^ 2)
    (fun a j h1 h2 => by rw [mix_other h1 h2])
  unfold sq
  rw [← sub_eq_zero, this]
  refine sum_eq_zero fun j _ => ?_
  have : 0 ≤ 1 - t := by linarith
  rw [mix_row_left, mix_row_right h, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

lemma quart_mix {i i' : Fin k} (h : i ≠ i') {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (x : Mat k) :
    ∑ p, mix i i' t x p ^ 4 - ∑ p, x p ^ 4 =
      -(2 * t * (1 - t)) * ∑ j, (x (i, j) ^ 2 - x (i', j) ^ 2) ^ 2 := by
  have := sum_rows h (fun p => mix i i' t x p ^ 4) (fun p => x p ^ 4)
    (fun a j h1 h2 => by rw [mix_other h1 h2])
  rw [this, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have : 0 ≤ 1 - t := by linarith
  have e4 : ∀ a : ℝ, 0 ≤ a → Real.sqrt a ^ 4 = a ^ 2 := by
    intro a ha
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt ha]
  rw [mix_row_left, mix_row_right h, e4 _ (by positivity), e4 _ (by positivity)]
  ring

lemma sqrt_mix_le {a b c d t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) * (a * c) + t * (b * d) ≤
      Real.sqrt ((1 - t) * a ^ 2 + t * b ^ 2) * Real.sqrt (t * d ^ 2 + (1 - t) * c ^ 2) := by
  have s1 : 0 ≤ 1 - t := by linarith
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [mul_nonneg (mul_nonneg t0 s1) (sq_nonneg (a * d - b * c))]

lemma per_le_per_mix {i i' : Fin k} (h : i ≠ i') {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {x : Mat k} (hx : ∀ p, 0 ≤ x p) : per x ≤ per (mix i i' t x) := by
  set y := mix i i' t x with hy
  have key : ∀ σ : Perm (Fin k), tp x σ + tp x (σ * swap i i') ≤
      tp y σ + tp y (σ * swap i i') := by
    intro σ
    have split : ∀ (z : Mat k) (τ : Perm (Fin k)), tp z τ =
        z (i, τ i) * z (i', τ i') * ∏ a ∈ (univ.erase i).erase i', z (a, τ a) := by
      intro z τ
      unfold tp
      rw [← mul_prod_erase univ (fun a => z (a, τ a)) (mem_univ i),
        ← mul_prod_erase (univ.erase i) (fun a => z (a, τ a))
          (mem_erase.2 ⟨h.symm, mem_univ _⟩), mul_assoc]
    set R := ∏ a ∈ (univ.erase i).erase i', x (a, σ a) with hR
    have mem : ∀ a ∈ (univ.erase i).erase i', a ≠ i ∧ a ≠ i' := by
      intro a ha
      simp only [mem_erase] at ha
      exact ⟨ha.2.1, ha.1⟩
    have Ry : ∏ a ∈ (univ.erase i).erase i', y (a, σ a) = R :=
      prod_congr rfl fun a ha => mix_other (mem a ha).1 (mem a ha).2 _ _ _
    have sw : ∀ z : Mat k, ∏ a ∈ (univ.erase i).erase i', z (a, (σ * swap i i') a) =
        ∏ a ∈ (univ.erase i).erase i', z (a, σ a) := by
      intro z
      refine prod_congr rfl fun a ha => ?_
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne (mem a ha).1 (mem a ha).2]
    have R0 : 0 ≤ R := prod_nonneg fun _ _ => hx _
    have si : (σ * swap i i') i = σ i' := by simp
    have si' : (σ * swap i i') i' = σ i := by simp
    rw [split x σ, split x (σ * swap i i'), split y σ, split y (σ * swap i i'),
      sw x, sw y, Ry, si, si', ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ R0
    simp only [hy, mix_row_left, mix_row_right h]
    have h1 := sqrt_mix_le (hx (i, σ i)) (hx (i', σ i)) (hx (i', σ i')) (hx (i, σ i')) t0 t1
    have h2 := sqrt_mix_le (hx (i, σ i')) (hx (i', σ i')) (hx (i', σ i)) (hx (i, σ i)) t0 t1
    linarith
  have dbl : ∀ z : Mat k, ∑ σ, (tp z σ + tp z (σ * swap i i')) = 2 * per z := by
    intro z
    rw [sum_add_distrib, two_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight (swap i i')) (tp z)
  have := sum_le_sum (s := univ) fun σ _ => key σ
  rw [dbl, dbl] at this
  linarith

/-- One mixing step: `Φ` decreases strictly and the constraints persist. -/
lemma mix_step {x y : Mat k} {ρ : ℝ} (hρ : 0 ≤ ρ) (hy : ∀ p, 0 ≤ y p)
    (hfar : ρ ^ 2 < sq (y - 1)) {i i' j : Fin k} (hne : y (i, j) ≠ y (i', j))
    (hper : per x ≤ per y) :
    ∃ z : Mat k, (∀ p, 0 ≤ z p) ∧ sq z = sq y ∧ ρ ^ 2 ≤ sq (z - 1) ∧ per x ≤ per z ∧
      ∑ p, z p ^ 4 < ∑ p, y p ^ 4 := by
  have h : i ≠ i' := fun e => hne (by rw [e])
  have h0 : mix i i' 0 y = y := by
    funext ⟨a, b⟩
    by_cases h1 : a = i
    · subst h1
      rw [mix_row_left]
      simp [Real.sqrt_sq (hy _)]
    by_cases h2 : a = i'
    · subst h2
      rw [mix_row_right h]
      simp [Real.sqrt_sq (hy _)]
    exact mix_other h1 h2 _ _ _
  have cont : Continuous fun t => sq (mix i i' t y - 1) := by
    refine continuous_sq.comp (Continuous.sub (continuous_pi fun p => ?_) continuous_const)
    change Continuous (fun t : ℝ => mix i i' t y p)
    by_cases h1 : p.1 = i
    · have e : (fun t => mix i i' t y p) =
          fun t => Real.sqrt ((1 - t) * y (i, p.2) ^ 2 + t * y (i', p.2) ^ 2) :=
        funext fun t => ite_eq_left h1
      rw [e]; fun_prop
    by_cases h2 : p.1 = i'
    · have e : (fun t => mix i i' t y p) =
          fun t => Real.sqrt (t * y (i, p.2) ^ 2 + (1 - t) * y (i', p.2) ^ 2) :=
        funext fun t => (ite_eq_right h1).trans (ite_eq_left h2)
      rw [e]; fun_prop
    · have e : (fun t => mix i i' t y p) = fun _ => y p :=
        funext fun t => (ite_eq_right h1).trans (ite_eq_right h2)
      rw [e]; fun_prop
  have hev : ∀ᶠ t in nhds (0 : ℝ), ρ ^ 2 < sq (mix i i' t y - 1) :=
    continuousAt_const.eventually_lt cont.continuousAt (by rw [h0]; exact hfar)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 hev
  set t := min (δ / 2) (1 / 2) with ht
  have t0 : 0 < t := lt_min (by linarith) (by norm_num)
  have t1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htd : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos t0]
    exact (min_le_left _ _).trans_lt (by linarith)
  refine ⟨mix i i' t y, mix_nonneg hy, sq_mix h t0.le t1 y, (hδ htd).le,
    hper.trans (per_le_per_mix h t0.le t1 hy), ?_⟩
  have e := quart_mix h t0.le t1 y
  have pos : 0 < ∑ b, (y (i, b) ^ 2 - y (i', b) ^ 2) ^ 2 := by
    refine sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, ?_⟩
    have : y (i, j) ^ 2 - y (i', j) ^ 2 ≠ 0 := by
      intro e
      rw [sub_eq_zero, sq_eq_sq₀ (hy _) (hy _)] at e
      exact hne e
    positivity
  have : 0 < 2 * t * (1 - t) := by
    have : t ≤ 1 / 2 := min_le_right _ _
    have : 0 < 1 - t := by linarith
    positivity
  nlinarith [mul_pos this pos]

lemma isClosed_constraints (ρ : ℝ) (x : Mat k) : IsClosed
    {y : Mat k | (∀ p, 0 ≤ y p) ∧ sq y = (k : ℝ) ^ 2 ∧ ρ ^ 2 ≤ sq (y - 1) ∧ per x ≤ per y} := by
  have h1 : IsClosed {y : Mat k | ∀ p, 0 ≤ y p} := by
    have e : {y : Mat k | ∀ p, 0 ≤ y p} = ⋂ p, {y : Mat k | 0 ≤ y p} := by
      ext y; simp
    rw [e]
    exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
  have h2 : IsClosed {y : Mat k | sq y = (k : ℝ) ^ 2} :=
    isClosed_eq continuous_sq continuous_const
  have c3 : Continuous fun y : Mat k => sq (y - 1) := by
    unfold sq
    exact continuous_finsetSum _ fun p _ =>
      (((continuous_apply p).sub continuous_const).pow 2)
  have h3 : IsClosed {y : Mat k | ρ ^ 2 ≤ sq (y - 1)} := isClosed_le continuous_const c3
  have h4 : IsClosed {y : Mat k | per x ≤ per y} :=
    isClosed_le continuous_const continuous_per
  exact h1.inter (h2.inter (h3.inter h4))

lemma exists_min (ρ : ℝ) {x : Mat k} (hx : ∀ p, 0 ≤ x p)
    (hsq : sq x = (k : ℝ) ^ 2) (hfar : ρ ^ 2 ≤ sq (x - 1)) :
    ∃ y : Mat k, ((∀ p, 0 ≤ y p) ∧ sq y = (k : ℝ) ^ 2 ∧ ρ ^ 2 ≤ sq (y - 1) ∧ per x ≤ per y) ∧
      ∀ z : Mat k, (∀ p, 0 ≤ z p) → sq z = (k : ℝ) ^ 2 → ρ ^ 2 ≤ sq (z - 1) → per x ≤ per z →
        ∑ p, y p ^ 4 ≤ ∑ p, z p ^ 4 := by
  have hcl := isClosed_constraints ρ x
  have hsub : {y : Mat k | (∀ p, 0 ≤ y p) ∧ sq y = (k : ℝ) ^ 2 ∧ ρ ^ 2 ≤ sq (y - 1) ∧
      per x ≤ per y} ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) k := by
    intro y hy p _
    refine ⟨hy.1 p, ?_⟩
    have h : y p ^ 2 ≤ (k : ℝ) ^ 2 := by
      rw [← hy.2.1]
      exact single_le_sum (f := fun p => y p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p)
    exact (abs_le_of_sq_le_sq' h (Nat.cast_nonneg k)).2
  have hc := (isCompact_univ_pi fun _ : Fin k × Fin k =>
    isCompact_Icc (a := (0 : ℝ)) (b := (k : ℝ))).of_isClosed_subset hcl hsub
  have cf : Continuous fun y : Mat k => ∑ p, y p ^ 4 :=
    continuous_finsetSum _ fun p _ => (continuous_apply p).pow 4
  obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn ⟨x, hx, hsq, hfar, le_rfl⟩ cf.continuousOn
  exact ⟨y, hy, fun z h1 h2 h3 h4 => isMinOn_iff.1 hmin z ⟨h1, h2, h3, h4⟩⟩

/-- The maximum of `per` outside a ball, on the sphere of radius `k` of the nonnegative orthant,
is dominated by its values on the boundary of the ball. -/
theorem exists_sphere (hk : 0 < k) {ρ : ℝ} (hρ : 0 < ρ) {x : Mat k} (hx : ∀ p, 0 ≤ x p)
    (hsq : sq x = (k : ℝ) ^ 2) (hfar : ρ ^ 2 ≤ sq (x - 1)) :
    ∃ y : Mat k, (∀ p, 0 ≤ y p) ∧ sq y = (k : ℝ) ^ 2 ∧ sq (y - 1) = ρ ^ 2 ∧ per x ≤ per y := by
  obtain ⟨y, hy, hmin⟩ := exists_min ρ hx hsq hfar
  obtain ⟨y0, ysq, yfar, yper⟩ := hy
  rcases yfar.lt_or_eq with hlt | heq
  swap
  · exact ⟨y, y0, ysq, heq.symm, yper⟩
  exfalso
  have no_step : ∀ z : Mat k, (∀ p, 0 ≤ z p) → sq z = (k : ℝ) ^ 2 → ρ ^ 2 ≤ sq (z - 1) →
      per x ≤ per z → ∑ p, z p ^ 4 < ∑ p, y p ^ 4 → False := by
    intro z h1 h2 h3 h4 h5
    exact absurd (hmin z h1 h2 h3 h4) (not_le.2 h5)
  have rows : ∀ i i' j : Fin k, y (i, j) = y (i', j) := by
    intro i i' j
    by_contra hne
    obtain ⟨z, h1, h2, h3, h4, h5⟩ := mix_step hρ.le y0 hlt hne yper
    exact no_step z h1 (h2.trans ysq) h3 h4 h5
  have cols : ∀ i j j' : Fin k, y (i, j) = y (i, j') := by
    intro i j j'
    by_contra hne
    obtain ⟨z, h1, h2, h3, h4, h5⟩ := mix_step (x := x) (y := tr y) hρ.le (fun p => y0 _)
      (by rwa [sq_sub_one_tr]) (i := j) (i' := j') (j := i) hne (by rwa [per_tr])
    have e2 : sq (tr z) = sq z := sum_tr (fun a => a ^ 2) z
    have e3 : sq (tr y) = sq y := sum_tr (fun a => a ^ 2) y
    have e4 : ∑ p, tr z p ^ 4 = ∑ p, z p ^ 4 := sum_tr (fun a => a ^ 4) z
    have e5 : ∑ p, tr y p ^ 4 = ∑ p, y p ^ 4 := sum_tr (fun a => a ^ 4) y
    refine no_step (tr z) (fun p => h1 _) ?_ (by rwa [sq_sub_one_tr]) (by rwa [per_tr]) ?_
    · rw [e2, h2, e3, ysq]
    · rw [e4, ← e5]; exact h5
  have i0 : Fin k := ⟨0, hk⟩
  have const : ∀ p, y p = y (i0, i0) := by
    rintro ⟨i, j⟩
    rw [rows i i0 j, cols i0 j i0]
  have hc1 : y (i0, i0) = 1 := by
    have : sq y = (k : ℝ) ^ 2 * y (i0, i0) ^ 2 := by
      unfold sq
      rw [sum_congr rfl fun p _ => by rw [const p], sum_const, card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [ysq] at this
    have k0 : (0 : ℝ) < (k : ℝ) ^ 2 := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have : y (i0, i0) ^ 2 = 1 ^ 2 := by
      have := mul_left_cancel₀ k0.ne' ((mul_one _).trans this)
      rw [← this, one_pow]
    exact (sq_eq_sq₀ (y0 _) zero_le_one).1 this
  have : sq (y - 1) = 0 := by
    refine sum_eq_zero fun p _ => ?_
    simp [const p, hc1]
  rw [this] at hlt
  exact absurd hlt (not_lt.2 (sq_nonneg _))

end

end OneFactorizations.GaussEstimate
