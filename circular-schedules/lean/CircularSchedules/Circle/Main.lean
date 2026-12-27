module

public import CircularSchedules.Steps
public import GrayCodes.Bregman

/-!
# Theorems B and C from Theorem A and Proposition 10

The upper bound in Theorem C is Brègman's inequality (`GrayCodes.bregmanBound_proved`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CircularSchedules.Circle
open Finset Filter Real Schedules SimpleGraph Sequential
open scoped Topology

/-! ## Hamiltonian cycles and permutations -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The edges of a Hamiltonian cycle are the edges `x — σ x` of a permutation along the graph. -/
lemma exists_perm (G : SimpleGraph V) {E : Finset (Sym2 V)} (hE : E ∈ hamCycles G) (h3 : 3 ≤ Fintype.card V) :
    ∃ σ : Equiv.Perm V, (∀ x, G.Adj x (σ x)) ∧ univ.image (fun x => s(x, σ x)) = E := by
  obtain ⟨a, p, hp, rfl⟩ := hE
  set m := Fintype.card V with hm
  have len : p.length = m := hp.length_eq
  set l := (List.range m).map p.getVert with hl
  have lenl : l.length = m := by simp [hl]
  have inj : Set.InjOn p.getVert {i | i ≤ p.length - 1} := hp.isCycle.getVert_injOn'
  have nd : l.Nodup := (List.nodup_map_iff_inj_on List.nodup_range).2 fun i hi j hj e => by
    rw [List.mem_range] at hi hj
    exact inj (show i ≤ p.length - 1 by omega) (show j ≤ p.length - 1 by omega) e
  have wrap : ∀ i < m, p.getVert ((i + 1) % m) = p.getVert (i + 1) := fun i hi => by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with h | h
    · rw [show i + 1 = m from h, Nat.mod_self, p.getVert_zero, ← len, p.getVert_length]
    · rw [Nat.mod_eq_of_lt h]
  have step : ∀ i < m, l.formPerm (p.getVert i) = p.getVert (i + 1) := fun i hi => by
    have h := List.formPerm_apply_getElem l nd i (by omega)
    simp only [hl, List.getElem_map, List.getElem_range, List.length_map, List.length_range] at h
    rw [hl, h, wrap i hi]
  have surj : ∀ x, ∃ i < m, p.getVert i = x := fun x => by
    have : (univ : Finset V) ⊆ (range m).image p.getVert := by
      intro y _
      have h1 : ((range m).image p.getVert).card = m := by
        rw [card_image_of_injOn, card_range]
        intro i hi j hj e
        rw [coe_range, Set.mem_Iio] at hi hj
        exact inj (show i ≤ p.length - 1 by omega) (show j ≤ p.length - 1 by omega) e
      rw [eq_univ_of_card _ h1]
      exact mem_univ _
    obtain ⟨i, hi, h⟩ := mem_image.1 (this (mem_univ x))
    exact ⟨i, mem_range.1 hi, h⟩
  refine ⟨l.formPerm, fun x => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := surj x
    rw [step i hi]
    exact p.adj_getVert_succ (by omega)
  · ext e
    rw [mem_image, List.mem_toFinset]
    have edge : e ∈ p.edges ↔ ∃ i < m, s(p.getVert i, p.getVert (i + 1)) = e := by
      rw [List.mem_iff_getElem]
      have g : ∀ i (hi : i < p.edges.length), p.edges[i] = s(p.getVert i, p.getVert (i + 1)) := fun i hi => by
        simp only [Walk.edges, List.getElem_map, Walk.darts_getElem_eq_getVert]
        rfl
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, by rw [Walk.length_edges] at hi; omega, (g i hi).symm⟩
      · rintro ⟨i, hi, rfl⟩
        have hi' : i < p.edges.length := by rw [Walk.length_edges]; omega
        exact ⟨i, hi', g i hi'⟩
    rw [edge]
    constructor
    · rintro ⟨x, -, rfl⟩
      obtain ⟨i, hi, rfl⟩ := surj x
      exact ⟨i, hi, by rw [step i hi]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨p.getVert i, mem_univ _, by rw [step i hi]⟩

/-- **Brègman** for the number of Hamiltonian cycles. -/
lemma card_hamCycles_le (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 0 < Δ) (deg : ∀ v, G.degree v ≤ Δ)
    (h3 : 3 ≤ Fintype.card V) :
    ((hamCycles G).ncard : ℝ) ≤ ((Δ.factorial : ℕ) : ℝ) ^ ((Fintype.card V : ℝ) / Δ) := by
  classical
  have key : (hamCycles G).ncard ≤ (univ.filter fun σ : Equiv.Perm V => ∀ a, G.Adj a (σ a)).card := by
    choose f hf1 hf2 using fun E (hE : E ∈ hamCycles G) => exists_perm G hE h3
    have fin : (hamCycles G).Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ fin]
    refine card_le_card_of_injOn (fun E => if h : E ∈ hamCycles G then f E h else 1) (fun E hE => ?_)
      (fun E hE E' hE' e => ?_)
    · rw [mem_coe, Set.Finite.mem_toFinset] at hE
      rw [mem_coe, mem_filter]
      simp only [dif_pos hE]
      exact ⟨mem_univ _, hf1 E hE⟩
    · rw [mem_coe, Set.Finite.mem_toFinset] at hE hE'
      simp only [dif_pos hE, dif_pos hE'] at e
      rw [← hf2 E hE, ← hf2 E' hE', e]
  refine (Nat.cast_le.2 key).trans ?_
  exact GrayCodes.bregmanBound_proved V G.Adj Δ hΔ fun a => by
    refine le_trans (le_of_eq ?_) (deg a)
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

/-- Stirling, upper bound. -/
lemma log_factorial_le {n : ℕ} (hn : 0 < n) : log (n.factorial : ℝ) ≤ n * log n - n + 1 + log n / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at h
  rw [Stirling.stirlingSeq_one] at h
  set n := k + 1 with hnd
  have n0 : (0:ℝ) < n := by positivity
  unfold Stirling.stirlingSeq at h
  rw [div_le_iff₀ (by positivity)] at h
  have l := log_le_log (by positivity) h
  have s2 : (0:ℝ) < √2 := by positivity
  rw [log_mul (by positivity) (by positivity), log_div (exp_pos _).ne' s2.ne', log_exp, log_mul (by positivity) (by positivity),
    log_pow, log_div n0.ne' (exp_pos _).ne', log_exp, log_sqrt (by positivity), log_sqrt (by positivity),
    log_mul two_ne_zero n0.ne'] at l
  show log ((n.factorial : ℕ) : ℝ) ≤ _
  linarith

/-! ## Asymptotic facts -/

lemma one_le_c : 1 ≤ c := by
  unfold c
  have h1 : (1:ℝ) ≤ √(π / 2) := by
    rw [one_le_sqrt]; linarith [two_le_pi]
  have h2 : (1:ℝ) ≤ √(exp 1) := by
    rw [one_le_sqrt]; exact one_le_exp zero_le_one
  have h3 : exp (1 / 2) = √(exp 1) := exp_half 1
  rw [h3]
  nlinarith

lemma prob_le_one' (N : ℕ) (P : (Fin (N - 1) → Equiv.Perm (Fin N)) → Prop) : prob N P ≤ 1 := by
  classical
  unfold prob
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

/-- Two events of probability close to one imply a third one. -/
lemma tendsto_of_two (P Q R : (n : ℕ) → (Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n))) → Prop)
    (hP : Tendsto (fun n => prob (2 * n) (P n)) atTop (𝓝 1)) (hQ : Tendsto (fun n => prob (2 * n) (Q n)) atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, ∀ F, P n F → Q n F → R n F) : Tendsto (fun n => prob (2 * n) (R n)) atTop (𝓝 1) := by
  classical
  have low : Tendsto (fun n => prob (2 * n) (P n) + prob (2 * n) (Q n) - 1) atTop (𝓝 1) := by
    have := (hP.add hQ).sub_const 1
    norm_num at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one' _ _)
  filter_upwards [h] with n hn
  unfold prob
  set A := factorizations (2 * n)
  have key : (A.filter (P n)).card + (A.filter (Q n)).card ≤ A.card + (A.filter (R n)).card := by
    rw [← card_union_add_card_inter]
    refine add_le_add (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) (card_le_card fun F hF => ?_)
    rw [mem_inter, mem_filter, mem_filter] at hF
    exact mem_filter.2 ⟨hF.1.1, hn F hF.1.2 hF.2.2⟩
  rcases (Nat.cast_nonneg (α := ℝ) A.card).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  rw [← add_div, div_sub_one h0.ne', div_le_div_iff_of_pos_right h0, sub_le_iff_le_add']
  exact_mod_cast key

/-! ## The pointwise statement -/

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- On the events of Theorem A: a circular order, groupings, and the number of circular orders. -/
lemma pointwise (manyCycles : ManyCycles) (ε : ℝ) (ε0 : 0 < ε) : ∃ η > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ F : Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n)),
      (∀ i, |(((compat F).degree i : ℕ) : ℝ) - c * √(2 * n : ℕ)| ≤ η * √(2 * n : ℕ)) →
      (∀ f g : Fin (2 * n - 1) → ℝ,
        |∑ i, ∑ k, ((if (compat F).Adj i k then (1 : ℝ) else 0) - c / √(2 * n : ℕ)) * f i * g k| ≤
          η * √(2 * n : ℕ) * (√(∑ i, f i ^ 2) * √(∑ k, g k ^ 2))) →
      (compat F).IsHamiltonian ∧ (∀ i, GroupedWithout F i) ∧
        |log (circularOrders F) - ((2 * n : ℕ) / 2 * log (2 * n : ℕ) + (log c - 1) * (2 * n : ℕ))| ≤ ε * (2 * n : ℕ) := by
  set ε1 := min (ε / 8) (1 / 2) with hε1
  have e10 : 0 < ε1 := lt_min (by linarith) (by norm_num)
  have e11 : ε1 ≤ 1 / 2 := min_le_right _ _
  have e12 : ε1 ≤ ε / 8 := min_le_left _ _
  obtain ⟨η7, h70, m₀, H⟩ := manyCycles ε1 e10
  set η := min η7 (ε / 8) with hη
  have η0 : 0 < η := lt_min h70 (by linarith)
  have η1 : η ≤ η7 := min_le_left _ _
  have η2 : η ≤ ε / 8 := min_le_right _ _
  refine ⟨η / 2, by linarith, ?_⟩
  have c1 := one_le_c
  have c0 : 0 < c := by linarith
  have tN : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  have td : Tendsto (fun n : ℕ => c * √(2 * n : ℕ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tN).const_mul_atTop c0
  have tlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    have := isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using this
  have tinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  -- the Stirling error
  have tstir : Tendsto (fun x : ℝ => (1 + log x / 2) / x) atTop (𝓝 0) := by
    have := tinv.add (tlog.div_const 2)
    simp only [zero_div, add_zero] at this
    refine this.congr fun x => by ring
  have tΔ : Tendsto (fun n : ℕ => ⌈(1 + η) * (c * √(2 * n : ℕ))⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (td.const_mul_atTop (by linarith))
  have tstir' := tstir.comp (tendsto_natCast_atTop_atTop.comp tΔ)
  have small : Tendsto (fun n : ℕ => (log (c * √(2 * n : ℕ))) / ((2 * n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => log c / ((2 * n : ℕ) : ℝ) + log ((2 * n : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) / 2) atTop (𝓝 0) := by
      have := (tN.const_div_atTop (log c)).add ((tlog.comp tN).div_const 2)
      simpa [Function.comp_def] using this
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have N0 : (0:ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    rw [log_mul c0.ne' (by positivity), log_sqrt N0.le]; ring
  filter_upwards [eventually_ge_atTop (m₀ + 2), tN.eventually_ge_atTop (2 / η), td.eventually_ge_atTop (2 / η),
    td.eventually_ge_atTop 1, tstir'.eventually (ge_mem_nhds (by linarith : (0:ℝ) < ε / 8)),
    small.eventually (ge_mem_nhds (by linarith : (0:ℝ) < ε / 8)),
    tN.eventually_ge_atTop (8 / ε)] with n hn hN hd1 hd2 hstir hsmall hNε
  simp only [Function.comp] at hstir
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hNd
  set d := c * √N with hd
  set m := 2 * n - 1 with hmd
  intro F deg spec
  have card : Fintype.card (Fin m) = m := Fintype.card_fin _
  have N0 : 0 < N := by rw [hNd]; exact_mod_cast (by omega : 0 < 2 * n)
  have mN : (m:ℝ) = N - 1 := by rw [hNd, hmd, Nat.cast_sub (by omega), Nat.cast_one]
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have s0 : 0 < √N := sqrt_pos.2 N0
  have d0 : 0 < d := mul_pos c0 s0
  have sd : √N ≤ d := by rw [hd]; exact le_mul_of_one_le_left s0.le c1
  have hodd : Odd (Fintype.card (Fin m)) := by rw [card]; exact ⟨n - 1, by omega⟩
  have hdm : (Fintype.card (Fin m) : ℝ) ^ ((2:ℝ) / 5) ≤ d := by
    rw [card]
    have h1 : (m:ℝ) ^ ((2:ℝ) / 5) ≤ N ^ ((2:ℝ) / 5) := rpow_le_rpow m0.le (by linarith) (by norm_num)
    have h2 : N ^ ((2:ℝ) / 5) ≤ N ^ ((1:ℝ) / 2) :=
      rpow_le_rpow_of_exponent_le (by rw [hNd]; exact_mod_cast (by omega : 1 ≤ 2 * n)) (by norm_num)
    rw [← sqrt_eq_rpow] at h2
    exact h1.trans (h2.trans sd)
  have deg' : ∀ v, |(((compat F).degree v : ℕ) : ℝ) - d| ≤ η * d := fun v => by
    refine (deg v).trans ?_
    exact mul_le_mul (by linarith) sd s0.le η0.le
  have spec' : ∀ f g : Fin m → ℝ,
      |∑ i, ∑ k, ((if (compat F).Adj i k then (1 : ℝ) else 0) - d / Fintype.card (Fin m)) * f i * g k| ≤
        η * d * (√(∑ i, f i ^ 2) * √(∑ k, g k ^ 2)) := fun f g => by
    rw [card]
    set X := √(∑ i, f i ^ 2) * √(∑ k, g k ^ 2) with hX
    have X0 : 0 ≤ X := by positivity
    set δ := d / m - c / √N with hδ
    have δe : δ = c / √N / m := by
      have h2 : √N ^ 2 = (m:ℝ) + 1 := by rw [sq_sqrt N0.le, mN]; ring
      rw [hδ, hd]; field_simp; linear_combination h2
    have δ0 : 0 ≤ δ := by rw [δe]; positivity
    have e : ∑ i, ∑ k, ((if (compat F).Adj i k then (1 : ℝ) else 0) - d / m) * f i * g k =
        ∑ i, ∑ k, ((if (compat F).Adj i k then (1 : ℝ) else 0) - c / √N) * f i * g k - δ * ((∑ i, f i) * ∑ k, g k) := by
      rw [sum_mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by rw [hδ]; ring
    have l1 : ∀ f : Fin m → ℝ, |∑ i, f i| ≤ √m * √(∑ i, f i ^ 2) := fun f => by
      have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m))) (f := f)
      rw [card_univ, card] at h
      rw [← sqrt_mul m0.le]
      exact abs_le_sqrt h
    have b2 : |δ * ((∑ i, f i) * ∑ k, g k)| ≤ c / √N * X := by
      rw [abs_mul, abs_of_nonneg δ0, abs_mul]
      have := mul_le_mul (l1 f) (l1 g) (abs_nonneg _) (by positivity)
      refine (mul_le_mul_of_nonneg_left this δ0).trans (le_of_eq ?_)
      have h3 : √(m:ℝ) * √(m:ℝ) = m := mul_self_sqrt m0.le
      rw [δe, hX]
      calc c / √N / m * (√m * √(∑ i, f i ^ 2) * (√m * √(∑ k, g k ^ 2)))
          = c / √N / m * (√m * √m) * (√(∑ i, f i ^ 2) * √(∑ k, g k ^ 2)) := by ring
        _ = _ := by rw [h3]; field_simp
    have b3 : c / √N ≤ η / 2 * d := by
      have h1 : 1 ≤ η / 2 * N := by
        rw [div_le_iff₀ η0] at hN; linarith
      rw [div_le_iff₀ s0, hd]
      have : η / 2 * (c * √N) * √N = c * (η / 2 * N) := by
        rw [show η / 2 * (c * √N) * √N = c * (η / 2 * (√N * √N)) by ring, mul_self_sqrt N0.le]
      rw [this]
      exact le_mul_of_one_le_right c0.le h1
    have b1 : η / 2 * √N * X ≤ η / 2 * d * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sd (by linarith)) X0
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := add_le_add ((spec f g).trans b1) (b2.trans (mul_le_mul_of_nonneg_right b3 X0))
    linarith
  obtain ⟨ham, grp, low⟩ := H (Fin m) (compat F) d (by rw [card]; omega) hodd hdm
    (fun v => (deg' v).trans (mul_le_mul_of_nonneg_right η1 d0.le))
    (fun f g => (spec' f g).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right η1 d0.le) (by positivity)))
  refine ⟨ham, fun i => grp i, ?_⟩
  have m3 : 3 ≤ Fintype.card (Fin m) := by
    rw [card]
    have : 2 ≤ n := by omega
    omega
  -- upper bound
  set Δ := ⌈(1 + η) * d⌉₊ with hΔ
  have Δlo : (1 + η) * d ≤ Δ := Nat.le_ceil _
  have Δ0 : (0:ℝ) < Δ := lt_of_lt_of_le (mul_pos (by linarith) d0) Δlo
  have Δ0' : 0 < Δ := by exact_mod_cast Δ0
  have Δup : (Δ:ℝ) ≤ (1 + 2 * η) * d := by
    have h1 : (Δ:ℝ) < (1 + η) * d + 1 := Nat.ceil_lt_add_one (mul_pos (by linarith) d0).le
    have h2 : 1 ≤ η * d := by
      have := mul_le_mul_of_nonneg_left hd1 η0.le
      rw [mul_div_cancel₀ _ η0.ne'] at this
      linarith
    linarith
  have degΔ : ∀ v, (compat F).degree v ≤ Δ := fun v => by
    have h1 := (abs_le.1 (deg' v)).2
    have h2 : (((compat F).degree v : ℕ) : ℝ) ≤ Δ := by linarith
    exact_mod_cast h2
  have up := card_hamCycles_le (compat F) Δ Δ0' degΔ m3
  rw [card] at up low
  have ypos : 0 < (1 - ε1) * d / exp 1 := div_pos (mul_pos (by linarith) d0) (exp_pos _)
  have hpos : (0:ℝ) < ((hamCycles (compat F)).ncard : ℝ) := (pow_pos ypos m).trans_le low
  have hL : circularOrders F = (hamCycles (compat F)).ncard := rfl
  rw [hL]
  set h : ℝ := ((hamCycles (compat F)).ncard : ℝ) with hh
  have lo' : (m:ℝ) * (log d - 1) - 2 * ε1 * m ≤ log h := by
    have l := log_le_log (pow_pos ypos m) low
    rw [log_pow, log_div (mul_pos (by linarith) d0).ne' (exp_pos _).ne', log_mul (by linarith) d0.ne', log_exp] at l
    have l1 : -(2 * ε1) ≤ log (1 - ε1) := by
      have h1 := one_sub_inv_le_log_of_pos (x := 1 - ε1) (by linarith)
      have h2 : -(2 * ε1) ≤ 1 - (1 - ε1)⁻¹ := by
        have : (1 - ε1)⁻¹ ≤ 1 + 2 * ε1 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
        linarith
      exact h2.trans h1
    have := mul_le_mul_of_nonneg_left l1 m0.le
    nlinarith
  have up' : log h ≤ (m:ℝ) * (log d - 1) + m * (ε / 4 + ε / 8) := by
    have f0 : (0:ℝ) < (Δ.factorial : ℝ) := by exact_mod_cast Δ.factorial_pos
    have l := log_le_log hpos up
    rw [log_rpow f0] at l
    have st := log_factorial_le Δ0'
    have l2 : (m:ℝ) / Δ * log (Δ.factorial : ℝ) ≤ m * (log Δ - 1 + (1 + log Δ / 2) / Δ) := by
      refine (mul_le_mul_of_nonneg_left st (div_nonneg m0.le Δ0.le)).trans (le_of_eq ?_)
      field_simp
      ring
    have lΔ : log (Δ:ℝ) ≤ log d + 2 * η := by
      have := log_le_log Δ0 Δup
      rw [log_mul (by linarith) d0.ne'] at this
      have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 1 + 2 * η by linarith)
      linarith
    have : (m:ℝ) * (log Δ - 1 + (1 + log Δ / 2) / Δ) ≤ m * (log d - 1 + (ε / 4 + ε / 8)) :=
      mul_le_mul_of_nonneg_left (by linarith) m0.le
    linarith
  have T : N / 2 * log N + (log c - 1) * N = N * (log d - 1) := by
    rw [hd, log_mul c0.ne' s0.ne', log_sqrt N0.le]; ring
  rw [T]
  have ld : 0 ≤ log d := log_nonneg hd2
  have s1 : log d ≤ ε / 8 * N := (div_le_iff₀ N0).1 hsmall
  have s2 : 1 ≤ ε / 8 * N := by
    rw [div_le_iff₀ ε0] at hNε; linarith
  have e : N * (log d - 1) = (m:ℝ) * (log d - 1) + (log d - 1) := by rw [mN]; ring
  have mle : (m:ℝ) ≤ N := by linarith
  have k1 : 2 * ε1 * m ≤ ε / 4 * N := mul_le_mul (by linarith) mle m0.le (by linarith)
  have k2 : (m:ℝ) * (ε / 4 + ε / 8) ≤ N * (ε / 4 + ε / 8) := mul_le_mul_of_nonneg_right mle (by linarith)
  rw [e, abs_le]
  constructor <;> nlinarith

/-- Theorems B and C from Theorem A and Proposition 10. -/
theorem circle_of_spectrum : TheoremDegrees → TheoremSpectrum → ManyCycles → TheoremCircle ∧ TheoremGrouping ∧ TheoremCount := by
  classical
  intro hdeg hspec manyCycles
  have key : ∀ ε > (0:ℝ), ∀ R : (n : ℕ) → (Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n))) → Prop,
      (∀ (n : ℕ) (F : Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n))),
        (compat F).IsHamiltonian → (∀ i, GroupedWithout F i) →
        |log (circularOrders F) - ((2 * n : ℕ) / 2 * log (2 * n : ℕ) + (log c - 1) * (2 * n : ℕ))| ≤ ε * (2 * n : ℕ) →
        R n F) → Tendsto (fun n => prob (2 * n) (R n)) atTop (𝓝 1) := by
    intro ε ε0 R hR
    obtain ⟨η, η0, ev⟩ := pointwise manyCycles ε ε0
    refine tendsto_of_two _ _ R (hdeg η η0) (hspec η η0) ?_
    filter_upwards [ev] with n hn F h1 h2
    obtain ⟨a, b, d⟩ := hn F (fun i => by convert h1 i) (fun f g => by convert h2 f g)
    exact hR n F a b d
  refine ⟨?_, ?_, fun ε ε0 => ?_⟩
  · exact key 1 one_pos (fun n F => (compat F).IsHamiltonian) fun n F a _ _ => a
  · exact key 1 one_pos (fun n F => ∀ i, GroupedWithout F i) fun n F _ b _ => b
  · exact key ε ε0 (fun n F =>
      |log (circularOrders F) - ((2 * n : ℕ) / 2 * log (2 * n : ℕ) + (log c - 1) * (2 * n : ℕ))| ≤ ε * (2 * n : ℕ))
      fun n F _ _ d => d

end CircularSchedules.Circle
