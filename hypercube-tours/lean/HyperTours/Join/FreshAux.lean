module

public import HyperTours.Join.PathCover
public import HyperTours.Join.Marks
public import HyperTours.Join.ContactsAux
public import Tours.Quantile

/-!
# Auxiliary facts for `FreshStep`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace HyperTours
namespace Join

open Tours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Least costs -/

lemma leastCost_le {P : Finset (Sym2 V) → Prop} {z : Sym2 V → ℝ} {M : Finset (Sym2 V)} (h : P M) :
    leastCost P z ≤ ∑ e ∈ M, z e := by
  classical
  have m : M ∈ ({N | P N} : Finset (Finset (Sym2 V))) := by simpa using h
  unfold leastCost
  rw [dif_pos ⟨M, m⟩]
  exact inf'_le _ m

lemma leastCost_nonneg {P : Finset (Sym2 V) → Prop} {z : Sym2 V → ℝ} (hz : ∀ e, 0 ≤ z e) :
    0 ≤ leastCost P z := by
  unfold leastCost
  split
  · exact le_inf' _ _ fun M _ => sum_nonneg fun e _ => hz e
  · exact le_rfl

lemma measurable_leastCost (P : Finset (Sym2 V) → Prop) : Measurable (leastCost P) := by
  classical
  unfold leastCost
  split
  · rename_i h
    have key : Measurable (({M | P M} : Finset (Finset (Sym2 V))).inf' h
        fun M (z : Sym2 V → ℝ) => ∑ e ∈ M, z e) :=
      Finset.inf'_induction h _ (p := Measurable) (fun _ a _ b => a.min b)
        (fun M _ => Finset.measurable_sum _ fun e _ => measurable_pi_apply e)
    have e : (({M | P M} : Finset (Finset (Sym2 V))).inf' h
        fun M (z : Sym2 V → ℝ) => ∑ e ∈ M, z e)
        = fun z => ({M | P M} : Finset (Finset (Sym2 V))).inf' h fun M => ∑ e ∈ M, z e :=
      funext fun z => Finset.inf'_apply _ _ _
    rwa [e] at key
  · exact measurable_const

/-! ## The comparison of the costs -/

lemma scalar_bound {s : ℝ} {g : ℝ → ℝ} (hs : 0 < s)
    (asymp : Tendsto (fun t => g t / t ^ (1 / s)) (𝓝[>] 0) (𝓝 1))
    (g0 : g 0 = 0) {Z : ℝ} (bd : ∀ t, g t ≤ Z) (Z0 : 0 ≤ Z) {a ε : ℝ} (ha : 1 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      g (y ^ 2) ≤ (1 + ε) * x ^ (2 / s)
        + C * (x ^ (2 * a / s) + |x - y| ^ min 2 (2 / s)) := by
  set γ := min 2 (2 / s) with hγ
  have γ0 : 0 < γ := lt_min two_pos (div_pos two_pos hs)
  set ε1 := min (ε / 3) 1 with hε1
  have e10 : 0 < ε1 := lt_min (by positivity) one_pos
  -- a margin for the ratio of the two arguments
  obtain ⟨η, η0, hη⟩ : ∃ η : ℝ, 0 < η ∧ (1 + ε1) * (1 + η) ^ (2 / s) ≤ 1 + ε := by
    have c : Tendsto (fun η : ℝ => (1 + ε1) * (1 + η) ^ (2 / s)) (𝓝 0)
        (𝓝 ((1 + ε1) * (1 + 0) ^ (2 / s))) :=
      ((tendsto_const_nhds.add tendsto_id).rpow_const (Or.inl (by norm_num))).const_mul _
    rw [add_zero, Real.one_rpow, mul_one] at c
    have lt : 1 + ε1 < 1 + ε := by
      have : ε1 ≤ ε / 3 := min_le_left _ _
      linarith
    have ev := (c.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually_le_const lt
    obtain ⟨η, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  -- the range where `g` is close to the power
  obtain ⟨t0, t00, ht0⟩ : ∃ t0 : ℝ, 0 < t0 ∧ ∀ t, 0 ≤ t → t < t0 → g t ≤ (1 + ε1) * t ^ (1 / s) := by
    have ev := asymp.eventually_le_const (show (1:ℝ) < 1 + ε1 by linarith)
    obtain ⟨t0, t00, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
    refine ⟨t0, t00, fun t t0' tl => ?_⟩
    rcases t0'.eq_or_lt with rfl | tp
    · rw [g0, Real.zero_rpow (one_div_pos.2 hs).ne', mul_zero]
    · have := sub ⟨tp, tl⟩
      exact (div_le_iff₀ (Real.rpow_pos_of_pos tp _)).1 this
  set δ := min 1 (min (Real.sqrt t0 / 3) 1) with hδ
  have sq0 : 0 < Real.sqrt t0 := Real.sqrt_pos.2 t00
  have δ0 : 0 < δ := lt_min one_pos (lt_min (by positivity) one_pos)
  have δ1 : δ ≤ 1 := min_le_left _ _
  have δt : δ ≤ Real.sqrt t0 / 3 := (min_le_right _ _).trans (min_le_left _ _)
  set m := min (δ ^ (2 * a / s)) (δ ^ γ) with hm
  have m0 : 0 < m := lt_min (Real.rpow_pos_of_pos δ0 _) (Real.rpow_pos_of_pos δ0 _)
  set C1 := (1 + ε1) * (1 + 1 / η) ^ (2 / s) with hC1
  have C10 : 0 ≤ C1 := mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  refine ⟨max C1 (Z / m), le_trans C10 (le_max_left _ _), fun x y x0 y0 => ?_⟩
  have X0 : 0 ≤ x ^ (2 * a / s) := Real.rpow_nonneg x0 _
  have D0 : 0 ≤ |x - y| ^ γ := Real.rpow_nonneg (abs_nonneg _) _
  have M0 : 0 ≤ (1 + ε) * x ^ (2 / s) := mul_nonneg (by linarith) (Real.rpow_nonneg x0 _)
  have sqp : ∀ u : ℝ, 0 ≤ u → (u ^ 2) ^ (1 / s) = u ^ (2 / s) := by
    intro u u0
    rw [← Real.rpow_natCast_mul u0]; congr 1; push_cast; ring
  by_cases h : x ≤ δ ∧ |x - y| ≤ δ
  · obtain ⟨xd, dd⟩ := h
    have yd : y ≤ 2 * δ := by
      have := (abs_le.1 dd).1
      linarith
    have yt : y ^ 2 < t0 := by
      have h1 : y < Real.sqrt t0 := by linarith
      have h2 := pow_lt_pow_left₀ h1 y0 two_ne_zero
      rwa [Real.sq_sqrt t00.le] at h2
    have gy := ht0 (y ^ 2) (sq_nonneg _) yt
    rw [sqp y y0] at gy
    refine gy.trans ?_
    by_cases c : |x - y| ≤ η * x
    · have yx : y ≤ (1 + η) * x := by
        have := (abs_le.1 c).1
        linarith
      have h1 : y ^ (2 / s) ≤ (1 + η) ^ (2 / s) * x ^ (2 / s) := by
        rw [← Real.mul_rpow (by positivity) x0]
        exact Real.rpow_le_rpow y0 yx (div_nonneg zero_le_two hs.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 + ε1 by linarith)
      have h3 := mul_le_mul_of_nonneg_right hη (Real.rpow_nonneg x0 (2 / s))
      rw [mul_assoc] at h3
      have h4 : 0 ≤ max C1 (Z / m) * (x ^ (2 * a / s) + |x - y| ^ γ) :=
        mul_nonneg (le_trans C10 (le_max_left _ _)) (add_nonneg X0 D0)
      linarith
    · have c' : x ≤ |x - y| / η := by
        rw [le_div_iff₀ η0, mul_comm]; exact (not_le.1 c).le
      have yd' : y ≤ (1 + 1 / η) * |x - y| := by
        have h1 := neg_le_abs (x - y)
        have h2 : (1 + 1 / η) * |x - y| = |x - y| + |x - y| / η := by ring
        linarith
      have h1 : y ^ (2 / s) ≤ (1 + 1 / η) ^ (2 / s) * |x - y| ^ (2 / s) := by
        rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
        exact Real.rpow_le_rpow y0 yd' (div_nonneg zero_le_two hs.le)
      have h2 : |x - y| ^ (2 / s) ≤ |x - y| ^ γ := by
        rcases (abs_nonneg (x - y)).eq_or_lt with z | z
        · rw [← z, Real.zero_rpow (div_pos two_pos hs).ne', Real.zero_rpow γ0.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge z (dd.trans δ1) (min_le_right _ _)
      have h3 : (1 + ε1) * y ^ (2 / s) ≤ C1 * |x - y| ^ γ := by
        rw [hC1, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
          (Real.rpow_nonneg (by positivity) _))) (by linarith)
      have h4 : C1 * |x - y| ^ γ ≤ max C1 (Z / m) * (x ^ (2 * a / s) + |x - y| ^ γ) :=
        mul_le_mul (le_max_left _ _) (by linarith) D0 (le_trans C10 (le_max_left _ _))
      linarith
  · have low : m ≤ x ^ (2 * a / s) + |x - y| ^ γ := by
      rcases not_and_or.1 h with h | h
      · have h1 : δ ^ (2 * a / s) ≤ x ^ (2 * a / s) :=
          Real.rpow_le_rpow δ0.le (not_le.1 h).le (div_nonneg (by linarith) hs.le)
        have : m ≤ δ ^ (2 * a / s) := min_le_left _ _
        linarith
      · have h1 : δ ^ γ ≤ |x - y| ^ γ := Real.rpow_le_rpow δ0.le (not_le.1 h).le γ0.le
        have : m ≤ δ ^ γ := min_le_right _ _
        linarith
    have h2 : Z ≤ max C1 (Z / m) * (x ^ (2 * a / s) + |x - y| ^ γ) := by
      have h3 : Z = Z / m * m := (div_mul_cancel₀ Z m0.ne').symm
      exact h3.le.trans (mul_le_mul (le_max_right _ _) low m0.le
        (le_trans C10 (le_max_left _ _)))
    have := bd (y ^ 2)
    linarith

/-- Hölder's inequality in the form used for the deviation term. -/
lemma sum_rpow_le {ι : Type*} (P : Finset ι) (δ : ι → ℝ) (δ0 : ∀ i, 0 ≤ δ i) {γ N Δ : ℝ}
    (γ0 : 0 < γ) (γ2 : γ ≤ 2) (card : (#P : ℝ) ≤ N) (Δ0 : 0 ≤ Δ) (sq : ∑ i ∈ P, δ i ^ 2 ≤ Δ ^ 2) :
    ∑ i ∈ P, δ i ^ γ ≤ N ^ (1 - γ / 2) * Δ ^ γ := by
  have N0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) card
  set p := 2 / γ with hp
  have p1 : 1 ≤ p := by rw [hp, le_div_iff₀ γ0]; linarith
  have p0 : 0 < p := by linarith
  have h := Real.rpow_sum_le_const_mul_sum_rpow P (fun i => δ i ^ γ) p1
  have e : ∀ i ∈ P, |δ i ^ γ| ^ p = δ i ^ 2 := by
    intro i _
    rw [abs_of_nonneg (Real.rpow_nonneg (δ0 i) _), ← Real.rpow_mul (δ0 i),
      show γ * p = ((2:ℕ):ℝ) by rw [hp]; push_cast; field_simp, Real.rpow_natCast]
  have e' : ∀ i ∈ P, |δ i ^ γ| = δ i ^ γ := fun i _ => abs_of_nonneg (Real.rpow_nonneg (δ0 i) _)
  rw [sum_congr rfl e, sum_congr rfl e'] at h
  have S0 : 0 ≤ ∑ i ∈ P, δ i ^ γ := sum_nonneg fun i _ => Real.rpow_nonneg (δ0 i) _
  have h2 : (∑ i ∈ P, δ i ^ γ) ^ p ≤ N ^ (p - 1) * Δ ^ 2 :=
    h.trans (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) card (by linarith)) sq
      (sum_nonneg fun i _ => sq_nonneg _) (Real.rpow_nonneg N0 _))
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg S0 _) h2 (inv_nonneg.2 p0.le)
  rw [Real.rpow_rpow_inv S0 p0.ne', Real.mul_rpow (Real.rpow_nonneg N0 _) (sq_nonneg _),
    ← Real.rpow_mul N0, ← Real.rpow_natCast Δ 2, ← Real.rpow_mul Δ0] at h3
  have a1 : (p - 1) * p⁻¹ = 1 - γ / 2 := by rw [hp]; field_simp
  have a2 : ((2:ℕ):ℝ) * p⁻¹ = γ := by rw [hp]; push_cast; field_simp
  rwa [a1, a2] at h3

/-- The half norms of two planar vectors differ by at most their distance. -/
lemma abs_norm_sub_le (a b c d : ℝ) :
    |Real.sqrt ((a ^ 2 + b ^ 2) / 2) - Real.sqrt ((c ^ 2 + d ^ 2) / 2)|
      ≤ Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  set u := Real.sqrt ((a ^ 2 + b ^ 2) / 2) with hu
  set v := Real.sqrt ((c ^ 2 + d ^ 2) / 2) with hv
  have u2 : u ^ 2 = (a ^ 2 + b ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have v2 : v ^ 2 = (c ^ 2 + d ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have uv : 0 ≤ u * v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have cs : (a * c + b * d) / 2 ≤ u * v := by
    have h1 : ((a * c + b * d) / 2) ^ 2 ≤ (u * v) ^ 2 := by
      rw [mul_pow, u2, v2]
      nlinarith [sq_nonneg (a * d - b * c)]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h1 uv)
  refine Real.abs_le_sqrt ?_
  nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]

/-! ## Counting the sets of end pairs -/

lemma card_small_le {α : Type*} [DecidableEq α] (E : Finset α) {K x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) :
    (#(E.powerset.filter fun T => (#T : ℝ) ≤ K) : ℝ) ≤ x ^ (-K) * Real.exp (x * #E) := by
  have each : ∀ T ∈ E.powerset.filter (fun T => (#T : ℝ) ≤ K), (1:ℝ) ≤ x ^ (-K) * x ^ #T := by
    intro T hT
    have h := (mem_filter.1 hT).2
    rw [← Real.rpow_natCast x, ← Real.rpow_add x0]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos x0 x1 (by linarith)
  have h1 := card_nsmul_le_sum (E.powerset.filter fun T => (#T : ℝ) ≤ K)
    (fun T => x ^ (-K) * x ^ #T) 1 each
  rw [nsmul_eq_mul, mul_one] at h1
  have xk : 0 ≤ x ^ (-K) := Real.rpow_nonneg x0.le _
  refine h1.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun T _ _ => mul_nonneg xk (pow_nonneg x0.le _)).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ xk
  have h2 : ∑ T ∈ E.powerset, x ^ #T = (x + 1) ^ #E := by
    have := sum_pow_mul_eq_add_pow x 1 E
    simpa only [one_pow, mul_one] using this
  rw [h2, mul_comm x, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) _

lemma card_edges_le (D : ℕ) [DecidableRel (Q D).Adj] : #(Q D).edgeFinset ≤ 2 ^ D * D := by
  have sub : (Q D).edgeFinset ⊆ (univ : Finset (Cube D × Fin D)).image
      fun p => s(p.1, Function.update p.1 p.2 (!p.1 p.2)) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have h : #{i | x i ≠ y i} = 1 := he
      obtain ⟨i, hi⟩ := card_eq_one.1 h
      refine mem_image.2 ⟨(x, i), mem_univ _, ?_⟩
      have e : Function.update x i (!x i) = y := by
        funext j
        by_cases hj : j = i
        · subst hj
          have : j ∈ ({i | x i ≠ y i} : Finset (Fin D)) := by rw [hi]; exact mem_singleton_self _
          rw [mem_filter] at this
          rw [Function.update_self]
          have h2 := this.2
          revert h2
          cases x j <;> cases y j <;> simp
        · have : j ∉ ({i | x i ≠ y i} : Finset (Fin D)) := by
            rw [hi]; simpa using hj
          rw [mem_filter, not_and, not_not] at this
          rw [Function.update_of_ne hj]
          exact this (mem_univ _)
      simp only [e]
  refine (card_le_card sub).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ## Moments of a variable with a Gaussian tail -/

lemma moment_of_tail {c q : ℝ} (c0 : 0 < c) (q0 : 0 < q) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (W : Ω → ℝ),
      (∀ ω, 0 ≤ W ω) → Measurable W →
      (∀ t : ℝ, 0 < t → μ {ω | t ≤ W ω} ≤ ENNReal.ofReal (Real.exp (-c * t ^ 2))) →
      ∫⁻ ω, ENNReal.ofReal (W ω ^ q) ∂μ ≤ M := by
  set I := ∫⁻ t in Set.Ioi (0:ℝ),
    ENNReal.ofReal (Real.exp (-c * t ^ 2)) * ENNReal.ofReal (t ^ (q - 1)) with hI
  have fin : I ≠ ⊤ := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq c0 (show -1 < q - 1 by linarith)
    have h2 := h.lintegral_lt_top
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h2)
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have t0 : (0:ℝ) < t := ht
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  refine ⟨ENNReal.ofReal q * I, ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin,
    fun Ω _ μ W W0 Wm tail => ?_⟩
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ W0) Wm.aemeasurable q0]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) _
  exact mul_le_mul_left (tail t ht) _

end Join
end HyperTours
