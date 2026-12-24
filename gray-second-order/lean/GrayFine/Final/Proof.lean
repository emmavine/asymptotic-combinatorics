module

public import GrayFine.Skeleton
public import Gray.FoldFast

/-!
# Section 10.2: the lower bound from the contacts, the layers and the gluing
-/

@[expose] public section

open Finset SimpleGraph Filter Asymptotics
open Real (log exp exp_pos)
open scoped Classical

noncomputable section

open RuskeySavage (V)

namespace GrayFine
namespace Final

variable {d : ℕ}

lemma mem_ends {R : SimpleGraph (V d)} {v : V d} : v ∈ ends R ↔ ∃ w, R.Adj v w := by
  simp [ends]

/-! ## The empty objects -/

lemma ends_bot : ends (⊥ : SimpleGraph (V d)) = ∅ := by
  unfold ends
  exact eq_empty_of_forall_notMem fun v hv => (mem_ends.mp hv).elim fun _ h => h

lemma deg_card (G : SimpleGraph (V d)) (v : V d) : deg G v = (univ.filter fun w => G.Adj v w).card := by
  unfold deg
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

lemma deg_bot (v : V d) : deg (⊥ : SimpleGraph (V d)) v = 0 := by
  rw [deg_card, card_eq_zero]
  exact eq_empty_of_forall_notMem fun w hw => by simp at hw

lemma triples_card (hd : 4 ≤ d) (i : Fin d) : alpha * (d : ℝ) ^ 3 ≤ ((triples i).card : ℝ) := by
  set E : Finset (Fin d) := univ.erase i with hE
  set F : Finset (Σ _ : Fin d, Σ _ : Fin d, Fin d) :=
    E.sigma fun j => (E.erase j).sigma fun k => (E.erase j).erase k with hF
  have cF : F.card = (d - 1) * ((d - 2) * (d - 3)) := by
    have c1 : E.card = d - 1 := by simp [hE]
    have c2 : ∀ j ∈ E, (E.erase j).card = d - 2 := fun j hj => by
      rw [card_erase_of_mem hj, c1]
      omega
    have c3 : ∀ j ∈ E, ∀ k ∈ E.erase j, ((E.erase j).erase k).card = d - 3 := fun j hj k hk => by
      rw [card_erase_of_mem hk, c2 j hj]
      omega
    rw [hF, card_sigma]
    have : ∀ j ∈ E, ((E.erase j).sigma fun k => (E.erase j).erase k).card = (d - 2) * (d - 3) := fun j hj => by
      rw [card_sigma, sum_congr rfl (c3 j hj), sum_const, c2 j hj, smul_eq_mul]
    rw [sum_congr rfl this, sum_const, c1, smul_eq_mul]
  have le : F.card ≤ (triples i).card := by
    refine card_le_card_of_injOn (fun p => (p.1, p.2.1, p.2.2)) (fun p hp => ?_) ?_
    · rw [mem_coe, hF, mem_sigma, mem_sigma] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      rw [mem_erase] at h2 h3
      rw [mem_erase] at h3
      have j := (mem_erase.mp h1).1
      have k := (mem_erase.mp h2.2).1
      have l := (mem_erase.mp h3.2.2).1
      exact mem_filter.mpr ⟨mem_univ _, j, k, l, h2.1.symm, h3.2.1.symm, h3.1.symm⟩
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  have hD : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have low : (d : ℝ) / 4 * ((d / 4) * (d / 4)) ≤ (F.card : ℝ) := by
    rw [cF]
    push_cast [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show 2 ≤ d by omega),
      Nat.cast_sub (show 3 ≤ d by omega)]
    refine mul_le_mul (by linarith) (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))
      (by positivity) (by linarith)
  refine le_trans ?_ (low.trans (by exact_mod_cast le))
  have e : (d : ℝ) / 4 * ((d / 4) * (d / 4)) = 1 / 64 * (d : ℝ) ^ 3 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by unfold alpha; norm_num) (by positivity)

lemma T_nonneg (d : ℕ) : 0 ≤ T d := by
  unfold T
  positivity

lemma admissible_bot (hd : 4 ≤ d) (B : Finset (V d)) : Admissible B (⊥ : SimpleGraph (V d)) := by
  refine ⟨bot_le, fun v => by rw [deg_bot]; exact zero_le_one, ?_, ?_, ?_, ?_⟩
  · intro v i
    rw [ends_bot, filter_true_of_mem fun t _ => disjoint_empty_right _]
    exact triples_card hd i
  · rw [ends_bot]
    exact disjoint_empty_left _
  · rw [ends_bot, card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (T_nonneg d)
  · have : Phi (⊥ : SimpleGraph (V d)) = 0 := by
      unfold Phi
      have h : ∀ (v : V d) i, nu (⊥ : SimpleGraph (V d)) v i = 0 := fun v i => by
        unfold nu
        rw [card_eq_zero]
        exact eq_empty_of_forall_notMem fun w hw => by simp at hw
      simp [h]
    rw [this]
    exact T_nonneg d

lemma goodB_empty : GoodB (∅ : Finset (V d)) := by
  refine ⟨?_, fun v => ?_⟩
  · rw [card_empty, Nat.cast_zero]
    positivity
  · have : nbrs (∅ : Finset (V d)) v = ∅ := by
      unfold nbrs
      exact filter_eq_empty_iff.mpr fun _ _ => notMem_empty _
    rw [this, card_empty, Nat.cast_zero]
    positivity

lemma goodHoles_empty : GoodHoles (∅ : Finset (V d)) ∅ := by
  refine ⟨Subset.refl _, ?_, fun _ _ => 0, fun _ _ => rfl, fun v => ?_, fun v => ?_, fun v i => ?_⟩
  · rw [card_empty, Nat.cast_zero]
    positivity
  · simp [bd, ind]
  · simp only [av, sum_const_zero, zero_div, abs_zero]
    positivity
  · simp only [av, sum_const_zero, zero_div, abs_zero]
    positivity

lemma pairing_bot : Pairing (∅ : Finset (V d)) ⊥ :=
  ⟨fun v => by rw [deg_bot]; exact zero_le_one, by rw [ends_bot]⟩

/-- A matching has half as many edges as ends. -/
lemma two_edges {R : SimpleGraph (V d)} (h : ∀ v, deg R v ≤ 1) :
    2 * R.edgeSet.ncard ≤ (ends R).card := by
  have hs := R.sum_degrees_eq_twice_card_edges
  have e : R.edgeSet.ncard = R.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [e, ← hs]
  have : ∀ v, R.degree v ≤ if v ∈ ends R then 1 else 0 := by
    intro v
    have hd : R.degree v = deg R v := by
      rw [deg_card, ← card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp
    split_ifs with hv
    · rw [hd]
      exact h v
    · rw [Nat.le_zero, hd, deg_card, card_eq_zero]
      exact eq_empty_of_forall_notMem fun w hw => hv (mem_filter.mpr ⟨mem_univ _, w, (mem_filter.mp hw).2⟩)
  refine (sum_le_sum fun v _ => this v).trans_eq ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones]

/-! ## A sum of binomial coefficients -/

lemma log_sum_choose {N t : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) :
    log ((∑ j ∈ range (t + 1), N.choose j : ℕ) : ℝ) ≤ t * log (exp 1 * N / t) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hNR : (0 : ℝ) < N := by exact_mod_cast ht.trans htN
  set x : ℝ := t / N with hx
  have hx0 : 0 < x := div_pos htR hNR
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hNR]
    exact_mod_cast htN
  have h1 : (∑ j ∈ range (t + 1), (N.choose j : ℝ)) * x ^ t ≤ (x + 1) ^ N := by
    rw [add_pow, sum_mul]
    refine le_trans (sum_le_sum fun j hj => ?_)
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => by positivity)
    rw [one_pow, mul_one, mul_comm (x ^ j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 (Nat.lt_succ_iff.mp (mem_range.mp hj)))
      (Nat.cast_nonneg _)
  have h2 : (x + 1) ^ N ≤ exp t := by
    have h := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N
    rw [← Real.exp_nat_mul] at h
    have e : (N : ℝ) * x = t := by
      rw [hx]
      field_simp
    rwa [e] at h
  have hpos : (0 : ℝ) < ∑ j ∈ range (t + 1), (N.choose j : ℝ) := by
    refine sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨0, mem_range.mpr (by omega), by simp⟩
  have h3 := Real.log_le_log (mul_pos hpos (pow_pos hx0 t)) (h1.trans h2)
  rw [Real.log_mul hpos.ne' (pow_ne_zero _ hx0.ne'), Real.log_pow, Real.log_exp] at h3
  rw [Nat.cast_sum]
  have e : exp 1 * N / t = exp 1 / x := by
    rw [hx]
    field_simp
  rw [e, Real.log_div (Real.exp_pos _).ne' hx0.ne', Real.log_exp]
  linarith

/-! ## The last four layers -/

set_option maxHeartbeats 1000000 in
/-- (10.1): the cycles of the final layers that contain a given matching. -/
lemma final_layers {C : ℝ} (hC : 0 ≤ C) (hO : OneLayerAt C d) (hd4 : 4 ≤ d) (hL : 1 ≤ log d)
    (hT1 : 2 ≤ T d) (hTV : 4 * T d ≤ 2 ^ d) (hbig : (4 * C + 1216) * (T d * log d) < 4 * (2 ^ d * (log d - 1)))
    {B : Finset (V d)} {R : SimpleGraph (V d)} (hR : Admissible B R) (hne : R ≠ ⊥) (a : Fin 2 → Bool) :
    exp (4 * (2 ^ d * (log d - 1)) - (4 * C + 1216) * (T d * log d)) ≤
      ((GrayFold.Ports.required (Gray3.Q d) R a).ncard : ℝ) := by
  set t := ⌈5 / 4 * T d⌉₊ with ht
  have ht1 : 5 / 4 * T d ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) ≤ 2 * T d := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 5 / 4 * T d by linarith)
    rw [← ht] at this
    linarith
  have hR' : Admissible ∅ R := ⟨hR.le, hR.matching, hR.room, disjoint_empty_right _, hR.card, hR.phi⟩
  obtain ⟨𝒳, hne𝒳, hlayer, hlog, hcyc⟩ := hO ∅ ∅ goodB_empty goodHoles_empty R hR' ⊥ pairing_bot
  rw [card_empty, Nat.cast_zero, zero_div, zero_mul, sub_zero] at hlog
  have hRt : R.edgeSet.ncard ≤ t := by
    have h1 : 2 * (R.edgeSet.ncard : ℝ) ≤ (ends R).card := by exact_mod_cast two_edges hR.matching
    have h2 := hR.card
    have : (R.edgeSet.ncard : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have hdegR : ∀ v, deg R v = if v ∈ ends R then 1 else 0 := by
    intro v
    split_ifs with hv
    · refine le_antisymm (hR.matching v) ?_
      obtain ⟨w, hw⟩ := (mem_filter.mp hv).2
      rw [deg_card]
      exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
    · rw [deg_card, card_eq_zero]
      exact eq_empty_of_forall_notMem fun w hw => hv (mem_filter.mpr ⟨mem_univ _, w, (mem_filter.mp hw).2⟩)
  have haug : ∀ X ∈ 𝒳, X ≤ Gray3.Q d ∧ GrayFold.Ports.Augmented X R ∧ Nat.card (X ⊔ R).ConnectedComponent ≤ t := by
    intro X hX
    have h := hlayer X hX
    have deg2 : ∀ v, deg X v + deg R v = 2 := by
      intro v
      rw [h.deg_eq v, hdegR v, empty_union]
      split_ifs <;> rfl
    refine ⟨h.le, fun v => ?_, ?_⟩
    · exact deg2 v
    have closed : ∀ c : (X ⊔ R ⊔ ⊥).ConnectedComponent, Closed (X ⊔ R ⊔ ⊥) c := by
      intro c v _
      have e : (X ⊔ R ⊔ ⊥ : SimpleGraph (V d)) = X ⊔ R := sup_bot_eq _
      rw [e, deg_card, ← deg2 v, deg_card, deg_card, ← card_union_of_disjoint]
      · congr 1
        ext w
        simp
      · refine disjoint_left.mpr fun w h1 h2 => ?_
        exact h.disj v w (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hn := (hcyc X hX).1
    have e : numClosed (X ⊔ R ⊔ ⊥) = Nat.card (X ⊔ R ⊔ ⊥).ConnectedComponent := by
      unfold numClosed
      rw [← Set.ncard_univ]
      congr 1
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact closed c
    rw [e, sup_bot_eq] at hn
    have : (Nat.card (X ⊔ R).ConnectedComponent : ℝ) ≤ t := hn.trans ht1
    exact_mod_cast this
  obtain ⟨tX, htne, htnd, htch, htcov, -⟩ := GrayFold.Vertical.orderedPath (d := d) (Equiv.refl _)
  have hcardV : Fintype.card (V d) = 2 ^ d := by simp [V]
  have ht0 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have hk2 : t + R.edgeSet.ncard ≤ Fintype.card (V d) := by
    have h1 : (R.edgeSet.ncard : ℝ) ≤ t := by exact_mod_cast hRt
    have : ((t + R.edgeSet.ncard : ℕ) : ℝ) ≤ 2 ^ d := by
      push_cast
      linarith
    rw [hcardV]
    exact_mod_cast this
  have hdegQ : ∀ x : V d, deg (Gray3.Q d) x ≤ d := by
    intro x
    rw [deg_card]
    refine le_trans (card_le_card fun w hw => ?_)
      (le_trans (card_image_le (s := univ) (f := fun i => RuskeySavage.flip i x)) (by simp))
    have hw' : (Gray3.Q d).Adj x w := by simpa using hw
    obtain ⟨i, hi⟩ := RuskeySavage.adj_iff_flip.mp hw'
    exact mem_image.mpr ⟨i, mem_univ _, hi.symm⟩
  have hv := GrayFold.Ports.vanishingLast (X := Gray3.Q d) (R := R) tX htne htnd htch htcov
    (fun x => hR.matching x) hR.le t d hdegQ (by omega) hk2 𝒳 hne𝒳 haug a
  set k := t + R.edgeSet.ncard with hk
  have hkR1 : T d ≤ k := by
    have : (t : ℝ) ≤ k := by exact_mod_cast Nat.le_add_right _ _
    linarith
  have hkR2 : (k : ℝ) ≤ 4 * T d := by
    have h1 : (k : ℝ) ≤ 2 * t := by
      have : k ≤ 2 * t := by omega
      exact_mod_cast this
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hD0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlogk : log (exp 1 * (Fintype.card (V d) : ℝ) * d / k) ≤ 4 * log d ∧
      0 ≤ log (exp 1 * (Fintype.card (V d) : ℝ) * d / k) := by
    have hc : (Fintype.card (V d) : ℝ) = 2 ^ d := by rw [hcardV]; push_cast; ring
    rw [hc]
    have e1 : (1 : ℝ) ≤ exp 1 := Real.one_le_exp zero_le_one
    have hk2' : (k : ℝ) ≤ 2 ^ d := hkR2.trans hTV
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have ge1 : 1 ≤ exp 1 * (2 : ℝ) ^ d * d / k := by
      rw [le_div_iff₀ hk0, one_mul]
      refine hk2'.trans ?_
      have h2 : (2 : ℝ) ^ d ≤ exp 1 * 2 ^ d := le_mul_of_one_le_left (by positivity) e1
      exact h2.trans (le_mul_of_one_le_right (by positivity) hd1)
    refine ⟨?_, Real.log_nonneg ge1⟩
    have le : exp 1 * (2 : ℝ) ^ d * d / k ≤ exp 1 * (2 : ℝ) ^ d * d / T d :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hkR1
    refine (Real.log_le_log (by linarith) le).trans ?_
    have e : exp 1 * (2 : ℝ) ^ d * d / T d = exp 1 * (d : ℝ) ^ (53 / 25 : ℝ) := by
      have e2 : (d : ℝ) ^ (53 / 25 : ℝ) = d / (d : ℝ) ^ (-(28 / 25) : ℝ) := by
        rw [Real.rpow_neg hD0.le, div_inv_eq_mul]
        have : (53 / 25 : ℝ) = 1 + 28 / 25 := by norm_num
        rw [this, Real.rpow_add hD0, Real.rpow_one]
      have p : (d : ℝ) ^ (-(28 / 25) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD0 _).ne'
      rw [e2]
      unfold T
      field_simp
    rw [e, Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hD0 _).ne', Real.log_exp,
      Real.log_rpow hD0]
    linarith
  have hloss : 76 * (k : ℝ) * log (exp 1 * (Fintype.card (V d) : ℝ) * d / k) ≤ 1216 * (T d * log d) := by
    have h := mul_le_mul hkR2 hlogk.1 hlogk.2 (mul_nonneg (by norm_num) (T_nonneg d))
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
    ring
  have main : 4 * (2 ^ d * (log d - 1)) - (4 * C + 1216) * (T d * log d) ≤
      log ((GrayFold.Ports.required (Gray3.Q d) R a).ncard : ℝ) := by
    refine le_trans ?_ hv
    linarith only [hlog, hloss]
  have pos : 0 < (GrayFold.Ports.required (Gray3.Q d) R a).ncard := by
    rcases Nat.eq_zero_or_pos (GrayFold.Ports.required (Gray3.Q d) R a).ncard with h | h
    swap
    · exact h
    rw [h, Nat.cast_zero, Real.log_zero] at main
    linarith only [main, hbig]
  have posR : (0 : ℝ) < (GrayFold.Ports.required (Gray3.Q d) R a).ncard := by exact_mod_cast pos
  rw [← Real.exp_log posR]
  exact Real.exp_le_exp.mpr main

/-! ## The number of bits of the layer index -/

def bits (n : ℕ) : ℕ := Nat.clog 2 ⌈(n : ℝ) ^ (1 / 10 : ℝ) * log n ^ 2⌉₊

/-- Everything that is needed about `n`, `b` and `d = n - b`. -/
structure Sizes (n b d : ℕ) : Prop where
  sum : d + b = n
  b3 : 3 ≤ b
  half : n ≤ 2 * d
  ln : 2 ≤ log n
  bln : (b : ℝ) ≤ log n
  pow_lo : (n : ℝ) ^ (1 / 10 : ℝ) * log n ^ 2 ≤ 2 ^ b
  pow_hi : (2 : ℝ) ^ b ≤ 4 * ((n : ℝ) ^ (1 / 10 : ℝ) * log n ^ 2)
  layers : 2 ^ b ≤ d

lemma sizes : ∀ᶠ n : ℕ in atTop, Sizes n (bits n) (n - bits n) := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have logn : Tendsto (fun n : ℕ => log n) atTop atTop := Real.tendsto_log_atTop.comp cast
  have h1 : ∀ᶠ n : ℕ in atTop, log (log n) ≤ 1 / 20 * log n := by
    have := (Real.isLittleO_log_id_atTop.comp_tendsto logn).bound (show (0 : ℝ) < 1 / 20 by norm_num)
    filter_upwards [this, logn.eventually (eventually_ge_atTop 1)] with n hn h1n
    simp only [Function.comp, id, Real.norm_eq_abs] at hn
    rw [abs_of_nonneg (Real.log_nonneg h1n), abs_of_nonneg (by linarith)] at hn
    exact hn
  have h2 : ∀ᶠ n : ℕ in atTop, log n ≤ 1 / 4 * (n : ℝ) ^ (2 / 5 : ℝ) := by
    have := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 / 5 by norm_num)).comp_tendsto cast).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [this, logn.eventually (eventually_ge_atTop 0)] with n hn h0
    simp only [Function.comp, Real.norm_eq_abs] at hn
    rwa [abs_of_nonneg h0, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hn
  filter_upwards [h1, h2, logn.eventually (eventually_ge_atTop 100), eventually_ge_atTop 1000] with n h1 h2 hl hn
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set x : ℝ := (n : ℝ) ^ (1 / 10 : ℝ) * log n ^ 2 with hx
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hx8 : 8 ≤ x := by
    have : (8 : ℝ) ≤ log n ^ 2 := by nlinarith
    exact this.trans (le_mul_of_one_le_left (sq_nonneg _) hr1)
  have eb : bits n = Nat.clog 2 ⌈x⌉₊ := rfl
  set b := bits n with hb
  have hc : ⌈x⌉₊ ≤ 2 ^ b := by
    rw [eb]
    exact Nat.le_pow_clog one_lt_two _
  have lo : x ≤ 2 ^ b := (Nat.le_ceil x).trans (by exact_mod_cast hc)
  have hceil : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc8 : 8 ≤ ⌈x⌉₊ := by
    have : (8 : ℝ) ≤ ⌈x⌉₊ := hx8.trans (Nat.le_ceil x)
    exact_mod_cast this
  have b3 : 3 ≤ b := by
    have : (2 : ℝ) ^ 3 ≤ 2 ^ b := le_trans (by linarith) lo
    exact (pow_le_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mp this
  have hi : (2 : ℝ) ^ b ≤ 4 * x := by
    have h := Nat.pow_pred_clog_lt_self 2 (show 1 < ⌈x⌉₊ by omega)
    rw [← eb] at h
    have e : 2 ^ b = 2 * 2 ^ (Nat.pred b) := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel (by omega)]
    have h' : 2 ^ b ≤ 2 * ⌈x⌉₊ := by omega
    have : (2 : ℝ) ^ b ≤ 2 * ⌈x⌉₊ := by exact_mod_cast h'
    linarith
  have bln : (b : ℝ) ≤ log n := by
    have h := Real.log_le_log (by positivity) hi
    have e : log (4 * x) = log 4 + (1 / 10 * log n + 2 * log (log n)) := by
      rw [hx, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (pow_ne_zero _ (by linarith)),
        Real.log_rpow hn0, Real.log_pow]
      norm_num
    have l4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [Real.log_pow, e, l4] at h
    have l2 := Real.log_two_gt_d9
    have l2' := Real.log_two_lt_d9
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    nlinarith
  have lnle : log n ≤ (n : ℝ) / 2 := by
    refine (Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 4 by positivity) |> fun h => ?_)
    rw [Real.log_div hn0.ne' (by norm_num)] at h
    have l4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have l2' := Real.log_two_lt_d9
    linarith
  have half : n ≤ 2 * (n - b) := by
    have : (b : ℝ) ≤ n / 2 := bln.trans lnle
    have : 2 * b ≤ n := by
      have h : (2 : ℝ) * b ≤ n := by linarith
      exact_mod_cast h
    omega
  have sum : n - b + b = n := by omega
  have layers : 2 ^ b ≤ n - b := by
    have hsq : log n ^ 2 ≤ 1 / 16 * (n : ℝ) ^ (4 / 5 : ℝ) := by
      have h := mul_le_mul h2 h2 (by linarith) (by positivity)
      have e : (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ) = (n : ℝ) ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_add hn0]
        norm_num
      rw [pow_two]
      refine h.trans_eq ?_
      rw [← e]
      ring
    have h3 : x ≤ 1 / 16 * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (n : ℝ) ^ (1 / 10 : ℝ) by positivity)
      refine h.trans ?_
      have e : (n : ℝ) ^ (1 / 10 : ℝ) * (1 / 16 * (n : ℝ) ^ (4 / 5 : ℝ)) = 1 / 16 * (n : ℝ) ^ (9 / 10 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hn0]
        norm_num
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      conv_rhs => rw [← Real.rpow_one n]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have : (2 : ℝ) ^ b * 2 ≤ n := by linarith
    have : 2 ^ b * 2 ≤ n := by exact_mod_cast this
    omega
  exact ⟨sum, b3, half, by linarith, bln, lo, hi, layers⟩

end Final

open Final

set_option maxHeartbeats 2000000 in
/-- **Section 10.2.** -/
theorem finalStep : FinalStep := by
  intro hContacts hOne hGlue
  obtain ⟨CC0, dC, hC⟩ := hContacts
  obtain ⟨CO0, dO, hO0⟩ := hOne
  set CC := max CC0 0 with hCC
  set CO := max CO0 0 with hCO
  have hCC0 : 0 ≤ CC := le_max_right _ _
  have hCO0 : 0 ≤ CO := le_max_right _ _
  have hO : ∀ d ≥ dO, OneLayerAt CO d := by
    intro d hd B H hB hH R hR π hπ
    obtain ⟨𝒳, h1, h2, h3, h4⟩ := hO0 d hd B H hB hH R hR π hπ
    refine ⟨𝒳, h1, h2, le_trans (sub_le_sub_left ?_ _) h3, h4⟩
    refine mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (T_nonneg d) ?_)
    exact Real.log_natCast_nonneg d
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have logd : Tendsto (fun n : ℕ => log n) atTop atTop := Real.tendsto_log_atTop.comp cast
  -- the conditions on `d`
  have P : ∀ᶠ d : ℕ in atTop, (((dC ≤ d ∧ dO ≤ d) ∧ (4 ≤ d ∧ 40 ≤ log d)) ∧
      ((CC * (d : ℝ) ^ (-(1 / 10) : ℝ) ≤ 1 ∧ log d ≤ (d : ℝ) ^ (1 / 50 : ℝ)) ∧
        (CO + 304) * (d : ℝ) ^ (-(28 / 25) : ℝ) * log d < log d - 1)) := by
    have a : ∀ᶠ d : ℕ in atTop, CC * (d : ℝ) ^ (-(1 / 10) : ℝ) ≤ 1 := by
      have t := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp cast).const_mul CC
      exact t.eventually (Iic_mem_nhds (by rw [mul_zero]; exact one_pos))
    have b : ∀ᶠ d : ℕ in atTop, log d ≤ (d : ℝ) ^ (1 / 50 : ℝ) := by
      have := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 50 by norm_num)).comp_tendsto cast).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [this, logd.eventually (eventually_ge_atTop 0)] with n hn h0
      simp only [Function.comp, Real.norm_eq_abs, one_mul] at hn
      rwa [abs_of_nonneg h0, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hn
    have c : ∀ᶠ d : ℕ in atTop, (CO + 304) * (d : ℝ) ^ (-(28 / 25) : ℝ) < 1 / 2 := by
      have t := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 28 / 25 by norm_num)).comp cast).const_mul (CO + 304)
      exact t.eventually (Iio_mem_nhds (by rw [mul_zero]; norm_num))
    refine (((eventually_ge_atTop dC).and (eventually_ge_atTop dO)).and ((eventually_ge_atTop 4).and
      (logd.eventually (eventually_ge_atTop 40)))).and ((a.and b).and ?_)
    filter_upwards [c, logd.eventually (eventually_ge_atTop 3)] with d hc hl
    have := mul_lt_mul_of_pos_right hc (show 0 < log d by linarith)
    linarith
  obtain ⟨d1, hd1⟩ := eventually_atTop.mp P
  obtain ⟨n1, hn1⟩ := eventually_atTop.mp sizes
  refine ⟨16 + 16 * CC + 4 * (CO + 1224), max n1 (2 * d1), fun n hn => ?_⟩
  have S := hn1 n (le_trans (le_max_left _ _) hn)
  set b := bits n with hbdef
  set d := n - b with hddef
  have hdn : d + b = n := S.sum
  have hd1' : d1 ≤ d := by
    have := le_trans (le_max_right _ _) hn
    have := S.half
    omega
  obtain ⟨⟨⟨hdC, hdO⟩, hd4, hl40⟩, ⟨hsmall, hlogpow⟩, hbig⟩ := hd1 d hd1'
  have hD : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hD0 : (0 : ℝ) < d := by linarith
  have hnD : (n : ℝ) ≤ 2 * d := by exact_mod_cast S.half
  have hDn : (d : ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogDn : log d ≤ log n := Real.log_le_log hD0 hDn
  have l2 := Real.log_two_lt_d9
  have hlognD : log n ≤ 2 * log d := by
    have h := Real.log_le_log hn0 hnD
    rw [Real.log_mul two_ne_zero hD0.ne'] at h
    linarith
  have hbR : (b : ℝ) ≤ 2 * log d := S.bln.trans hlognD
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast S.b3
  have hpow8 : 8 ≤ 2 ^ b := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos S.b3)
  have hpow8R : (8 : ℝ) ≤ 2 ^ b := by exact_mod_cast hpow8
  have hGb := hGlue b S.b3
  set L := 2 ^ b - 4 with hLdef
  obtain ⟨m, I, hm1, hm2, hIb, hIsum, hglue⟩ := hGb
  have hL4 : (L : ℝ) + 4 = 2 ^ b := by
    have : L + 4 = 2 ^ b := by omega
    exact_mod_cast this
  have hm : (m : ℝ) ≤ (d : ℝ) ^ (1 / 10 : ℝ) * log d ^ 5 := by
    have h1 : (2 : ℝ) * m ≤ 2 ^ b * b := by exact_mod_cast hm1
    have hr : (n : ℝ) ^ (1 / 10 : ℝ) ≤ 2 * (d : ℝ) ^ (1 / 10 : ℝ) := by
      refine (Real.rpow_le_rpow hn0.le hnD (by norm_num)).trans ?_
      rw [Real.mul_rpow zero_le_two hD0.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      conv_rhs => rw [← Real.rpow_one 2]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hl2 : log n ^ 2 ≤ (2 * log d) ^ 2 := pow_le_pow_left₀ (by linarith [S.ln]) hlognD 2
    have hx : (n : ℝ) ^ (1 / 10 : ℝ) * log n ^ 2 ≤ 2 * (d : ℝ) ^ (1 / 10 : ℝ) * (2 * log d) ^ 2 :=
      mul_le_mul hr hl2 (sq_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ b * b ≤ 4 * (2 * (d : ℝ) ^ (1 / 10 : ℝ) * (2 * log d) ^ 2) * (2 * log d) :=
      mul_le_mul (S.pow_hi.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) hbR hb0 (by positivity)
    have h3 : (32 : ℝ) * ((d : ℝ) ^ (1 / 10 : ℝ) * log d ^ 3) ≤ (d : ℝ) ^ (1 / 10 : ℝ) * log d ^ 5 := by
      have e : (d : ℝ) ^ (1 / 10 : ℝ) * log d ^ 5 = log d ^ 2 * ((d : ℝ) ^ (1 / 10 : ℝ) * log d ^ 3) := by ring
      rw [e]
      have h32 : (32 : ℝ) ≤ log d ^ 2 := by nlinarith
      have : 0 ≤ log d := by linarith
      exact mul_le_mul_of_nonneg_right h32 (by positivity)
    have e : 4 * (2 * (d : ℝ) ^ (1 / 10 : ℝ) * (2 * log d) ^ 2) * (2 * log d) =
        2 * (32 * ((d : ℝ) ^ (1 / 10 : ℝ) * log d ^ 3)) := by ring
    rw [e] at h2
    linarith only [h1, h2, h3]
  have hLd : L ≤ d := le_trans (Nat.sub_le _ _) S.layers
  have hI2 : ∀ a, ((I a).card : ℝ) ≤ log d ^ 2 := by
    intro a
    have h1 : ((I a).card : ℝ) ≤ b := by exact_mod_cast hIb a
    have h2 : 2 * log d ≤ log d ^ 2 := by nlinarith
    linarith
  obtain ⟨q, -, hqlo, 𝒞, h𝒞ne, h𝒞, h𝒞log⟩ := hC d hdC m L I hm hLd hI2
  set ε : ℝ := CC * (d : ℝ) ^ (-(1 / 10) : ℝ) / log d ^ 2 with hε
  have hl2 : 1600 ≤ log d ^ 2 := by nlinarith
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by linarith)]
    linarith
  have hεC : CC0 * (d : ℝ) ^ (-(1 / 10) : ℝ) / log d ^ 2 ≤ ε :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (sq_nonneg _)
  set V0 : ℝ := 2 ^ d with hV0
  set TT : ℝ := T d with hTT
  set LL : ℝ := log d with hLL
  have hV0pos : 0 < V0 := by positivity
  have eT : TT = V0 * (d : ℝ) ^ (-(28 / 25) : ℝ) := rfl
  have hsqd : d ^ 2 ≤ 2 ^ d := by
    have : ∀ k, 4 ≤ k → k ^ 2 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have h : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        rw [pow_succ 2 k]
        omega
    exact this d hd4
  have hT1 : 2 ≤ TT := by
    have h1 : 2 * (d : ℝ) ^ (28 / 25 : ℝ) ≤ V0 := by
      have h2 : (d : ℝ) ^ (28 / 25 : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_two] at h2
      have h3 : 2 * (d : ℝ) ^ (28 / 25 : ℝ) ≤ (d : ℝ) ^ 2 := by
        have h4 : (2 : ℝ) ≤ (d : ℝ) ^ (22 / 25 : ℝ) := by
          have h5 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (22 / 25 : ℝ) :=
            (Real.rpow_le_rpow (by norm_num) hD (by norm_num)).trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
          have e : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          rwa [e] at h5
        have e : (d : ℝ) ^ (22 / 25 : ℝ) * (d : ℝ) ^ (28 / 25 : ℝ) = (d : ℝ) ^ 2 := by
          rw [← Real.rpow_add hD0, ← Real.rpow_two]
          norm_num
        rw [← e]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      exact h3.trans (by rw [hV0]; exact_mod_cast hsqd)
    rw [eT, Real.rpow_neg hD0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hD0 _)]
    exact h1
  have hTV : 4 * TT ≤ V0 := by
    have h1 : 4 ≤ (d : ℝ) ^ (28 / 25 : ℝ) := by
      refine hD.trans ?_
      conv_lhs => rw [← Real.rpow_one d]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [eT, Real.rpow_neg hD0.le]
    have h2 : 4 * ((d : ℝ) ^ (28 / 25 : ℝ))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hD0 _)]
      exact h1
    have h3 := mul_le_mul_of_nonneg_left h2 hV0pos.le
    rw [mul_one] at h3
    refine le_trans (le_of_eq ?_) h3
    ring
  have hbig' : (4 * CO + 1216) * (TT * LL) < 4 * (V0 * (LL - 1)) := by
    have h := mul_lt_mul_of_pos_left hbig (show 0 < 4 * V0 by positivity)
    rw [eT]
    refine lt_of_eq_of_lt ?_ (h.trans_eq ?_)
    · ring
    · ring
  set t := ⌈5 / 4 * TT⌉₊ with ht
  have ht1 : 5 / 4 * TT ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) ≤ 2 * TT := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 5 / 4 * TT by linarith)
    rw [← ht] at this
    linarith
  set ld : ℝ := log ((d : ℝ) / 2) with hld
  set E : Fin L → ℝ := fun a => V0 * (LL - 1) - ((I a).card * q : ℝ) / 2 * ld - CO * (TT * LL) with hE
  set N : Fin L → ℕ := fun a => ⌈exp (E a)⌉₊ with hN
  set EM : ℝ := 4 * (V0 * (LL - 1)) - (4 * CO + 1216) * (TT * LL) with hEM
  set M := ⌈exp EM⌉₊ with hM
  -- the choices in every layer
  have choices : ∀ c ∈ 𝒞, (∀ i j, i ≠ j → Disjoint (c i) (c j)) ∧
      ∃ Adm : SimpleGraph (V d) → Prop, Adm ⊥ ∧
        (∀ R, Adm R → R ≤ Gray3.Q d ∧ (∀ v, deg R v ≤ 1) ∧ Disjoint (ends R) (allB c) ∧ R.edgeSet.ncard ≤ t ∧
          (R ≠ ⊥ → ∀ a, M ≤ (GrayFold.Ports.required (Gray3.Q d) R a).ncard)) ∧
        ∀ a, LayerChoices Adm (allB c) (holesOf (I a) c) (N a) := by
    intro c hc
    obtain ⟨hcard, hdisj, hB, hH⟩ := h𝒞 c hc
    refine ⟨hdisj, fun R => Admissible (allB c) R, admissible_bot hd4 _, fun R hR => ?_, fun a R hR π hπ => ?_⟩
    · have hRt : R.edgeSet.ncard ≤ t := by
        have h1 : 2 * (R.edgeSet.ncard : ℝ) ≤ (ends R).card := by exact_mod_cast two_edges hR.matching
        have h2 := hR.card
        rw [← hTT] at h2
        have : (R.edgeSet.ncard : ℝ) ≤ t := by linarith
        exact_mod_cast this
      refine ⟨hR.le, hR.matching, hR.disj, hRt, fun hne a => ?_⟩
      have h := final_layers hCO0 (hO d hdO) hd4 (by linarith) hT1 hTV hbig' hR hne a
      exact Nat.ceil_le.mpr h
    · have hholes : (holesOf (I a) c).card = (I a).card * q := by
        unfold holesOf
        rw [card_biUnion fun i _ j _ h => hdisj i j h, sum_congr rfl fun i _ => hcard i, sum_const, smul_eq_mul]
      obtain ⟨𝒳, hne, hlayer, hlog, hcyc⟩ := hO d hdO (allB c) (holesOf (I a) c) hB (hH a) R hR π hπ
      refine ⟨𝒳, ?_, fun X hX => ⟨hlayer X hX, (hcyc X hX).2⟩⟩
      have pos : (0 : ℝ) < 𝒳.card := by exact_mod_cast card_pos.mpr hne
      refine Nat.ceil_le.mpr ?_
      rw [← Real.exp_log pos]
      refine Real.exp_le_exp.mpr (le_trans (le_of_eq ?_) hlog)
      simp only [hE, hholes, Nat.cast_mul]
      rfl
  have main := hglue d (by omega) t M N 𝒞 choices
  rw [hdn] at main
  -- the logarithm
  set Sm := ∑ j ∈ range (t + 1), (d * 2 ^ d).choose j with hSm
  have hC1 : (0 : ℝ) < 𝒞.card := by exact_mod_cast card_pos.mpr h𝒞ne
  have hN1 : ∀ a, (0 : ℝ) < N a := fun a =>
    lt_of_lt_of_le (exp_pos (E a)) (Nat.le_ceil _)
  have hM1 : (0 : ℝ) < M := lt_of_lt_of_le (exp_pos EM) (Nat.le_ceil _)
  have mainR : (𝒞.card : ℝ) * (∏ a, (N a : ℝ)) * M ≤ (Sm : ℝ) ^ L * Gray3.H n := by exact_mod_cast main
  have lhspos : (0 : ℝ) < (𝒞.card : ℝ) * (∏ a, (N a : ℝ)) * M :=
    mul_pos (mul_pos hC1 (prod_pos fun a _ => hN1 a)) hM1
  have rhspos := lhspos.trans_le mainR
  have hSpos : (0 : ℝ) < Sm := by
    have : 0 < Sm := by
      rw [hSm]
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr (by omega), by simp⟩
    exact_mod_cast this
  have hHpos : (0 : ℝ) < Gray3.H n := pos_of_mul_pos_right rhspos (pow_nonneg hSpos.le _)
  have logs := Real.log_le_log lhspos mainR
  rw [Real.log_mul (mul_pos hC1 (prod_pos fun a _ => hN1 a)).ne' hM1.ne',
    Real.log_mul hC1.ne' (prod_pos fun a _ => hN1 a).ne', Real.log_prod (fun a _ => (hN1 a).ne'),
    Real.log_mul (pow_ne_zero _ hSpos.ne') hHpos.ne', Real.log_pow] at logs
  have lowN : ∑ a, E a ≤ ∑ a, log (N a) := by
    refine sum_le_sum fun a _ => ?_
    rw [← Real.log_exp (E a)]
    exact Real.log_le_log (exp_pos _) (Nat.le_ceil _)
  have lowM : EM ≤ log M := by
    rw [← Real.log_exp EM]
    exact Real.log_le_log (exp_pos _) (Nat.le_ceil _)
  have sumE : ∑ a, E a = (L : ℝ) * (V0 * (LL - 1)) - (m : ℝ) * q * ld - (L : ℝ) * (CO * (TT * LL)) := by
    have hI' : ∑ a, ((I a).card : ℝ) = 2 * m := by exact_mod_cast hIsum
    simp only [hE]
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul, ← sum_mul, ← sum_div, ← sum_mul, hI']
    ring
  have logS : log (Sm : ℝ) ≤ 8 * (TT * LL) := by
    have htN : t ≤ d * 2 ^ d := by
      have h1 : (t : ℝ) ≤ V0 := by linarith
      have h2 : t ≤ 2 ^ d := by
        rw [hV0] at h1
        exact_mod_cast h1
      exact h2.trans (Nat.le_mul_of_pos_left _ (by omega))
    have ht0 : 1 ≤ t := by
      have : (1 : ℝ) ≤ t := by linarith
      exact_mod_cast this
    have h := log_sum_choose ht0 htN
    refine h.trans ?_
    have htR : (0 : ℝ) < t := by linarith
    have e : ((d * 2 ^ d : ℕ) : ℝ) = d * V0 := by push_cast; rfl
    rw [e]
    have l : log (exp 1 * (d * V0) / t) ≤ 4 * LL := by
      have le : exp 1 * (d * V0) / t ≤ exp 1 * (d * V0) / TT :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      refine (Real.log_le_log (by positivity) le).trans ?_
      have e : exp 1 * (d * V0) / TT = exp 1 * (d : ℝ) ^ (53 / 25 : ℝ) := by
        have e2 : (d : ℝ) ^ (53 / 25 : ℝ) = d / (d : ℝ) ^ (-(28 / 25) : ℝ) := by
          rw [Real.rpow_neg hD0.le, div_inv_eq_mul]
          have : (53 / 25 : ℝ) = 1 + 28 / 25 := by norm_num
          rw [this, Real.rpow_add hD0, Real.rpow_one]
        have p : (d : ℝ) ^ (-(28 / 25) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD0 _).ne'
        rw [e2, eT]
        field_simp
      rw [e, Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hD0 _).ne', Real.log_exp,
        Real.log_rpow hD0, ← hLL]
      linarith
    have l0 : 0 ≤ log (exp 1 * (d * V0) / t) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ htR, one_mul]
      have h1 : (t : ℝ) ≤ V0 := by linarith
      have h2 : V0 ≤ d * V0 := le_mul_of_one_le_left hV0pos.le (by linarith)
      have h3 : d * V0 ≤ exp 1 * (d * V0) :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)
      linarith
    refine (mul_le_mul ht2 l l0 (by linarith)).trans_eq ?_
    ring
  have logC : (m : ℝ) * q * (ld + 1 - ε) ≤ log 𝒞.card := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) h𝒞log
    linarith
  -- the lower bound for the number of cycles
  have TL0 : 0 ≤ TT * LL := mul_nonneg (by linarith) (by linarith)
  have logH : (2 : ℝ) ^ b * (V0 * (LL - 1)) + (m : ℝ) * q * (1 - ε) - (CO + 1224) * ((2 : ℝ) ^ b * (TT * LL)) ≤
      log (Gray3.H n) := by
    have h1 := mul_le_mul_of_nonneg_left logS (Nat.cast_nonneg (α := ℝ) L)
    have h2 : (L : ℝ) * (CO * (TT * LL)) + (4 * CO + 1216) * (TT * LL) + (L : ℝ) * (8 * (TT * LL)) ≤
        (CO + 1224) * ((2 : ℝ) ^ b * (TT * LL)) := by
      rw [← hL4]
      have e : (CO + 1224) * (((L : ℝ) + 4) * (TT * LL)) =
          (L : ℝ) * (CO * (TT * LL)) + (4 * CO + 1216) * (TT * LL) + (L : ℝ) * (8 * (TT * LL)) +
            (1216 * ((L : ℝ) * (TT * LL)) + 3680 * (TT * LL)) := by ring
      rw [e]
      exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (Nat.cast_nonneg _) TL0)) (mul_nonneg (by norm_num) TL0))
    have h3 : (2 : ℝ) ^ b * (V0 * (LL - 1)) = (L : ℝ) * (V0 * (LL - 1)) + 4 * (V0 * (LL - 1)) := by
      rw [← hL4]
      ring
    linarith only [logs, lowN, lowM, sumE, h1, h2, h3, logC, hEM]
  -- the gain from the contacts
  have gain : (2 : ℝ) ^ b * V0 * (b / d * (1 - 8 / 2 ^ b - 2 * ε)) ≤ (m : ℝ) * q * (1 - ε) := by
    have hq : 2 * V0 / d * (1 - ε) ≤ q := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hqlo
      linarith
    have h2m : (2 : ℝ) ^ b * b - 8 * b ≤ 2 * m := by
      have : (2 : ℝ) ^ b * b ≤ 2 * m + 8 * b := by exact_mod_cast hm2
      linarith
    have nn : 0 ≤ (2 : ℝ) ^ b * b - 8 * b := by
      have := mul_le_mul_of_nonneg_right hpow8R hb0
      linarith
    have h4 : ((2 : ℝ) ^ b * b - 8 * b) * (V0 / d * (1 - ε)) ≤ (m : ℝ) * q := by
      have h := mul_le_mul h2m (le_refl (V0 / d * (1 - ε)))
        (mul_nonneg (by positivity) (by linarith)) (by positivity)
      refine h.trans ?_
      have e : 2 * (m : ℝ) * (V0 / d * (1 - ε)) = m * (2 * V0 / d * (1 - ε)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 - ε by linarith)
    refine le_trans ?_ h5
    have p : (2 : ℝ) ^ b ≠ 0 := by positivity
    have e : ((2 : ℝ) ^ b * b - 8 * b) * (V0 / d * (1 - ε)) * (1 - ε) =
        (2 : ℝ) ^ b * V0 * (b / d * ((1 - 8 / 2 ^ b) * (1 - ε) ^ 2)) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    have h8 : 8 / (2 : ℝ) ^ b ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hpow8R
    have h80 : 0 ≤ 8 / (2 : ℝ) ^ b := by positivity
    nlinarith [mul_nonneg h80 (mul_nonneg hε0 (show 0 ≤ 2 - ε by linarith)),
      mul_nonneg (show 0 ≤ 1 - 8 / (2 : ℝ) ^ b by linarith) (sq_nonneg ε), sq_nonneg ε]
  have e2n : (2 : ℝ) ^ n = 2 ^ b * V0 := by
    rw [hV0, ← pow_add, add_comm, hdn]
  have ratio : LL - 1 + b / d - 8 * b / (d * 2 ^ b) - 2 * ε * b / d - (CO + 1224) * ((d : ℝ) ^ (-(28 / 25) : ℝ) * LL)
      ≤ log (Gray3.H n) / 2 ^ n := by
    rw [e2n, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add (add_le_add (le_refl ((2 : ℝ) ^ b * (V0 * (LL - 1)))) gain)
      (le_refl (-((CO + 1224) * ((2 : ℝ) ^ b * (TT * LL)))))) ((le_of_eq (by ring)).trans logH))
    rw [eT]
    have p : (2 : ℝ) ^ b ≠ 0 := by positivity
    field_simp
    ring
  -- in terms of `n`
  set X : ℝ := (n : ℝ) ^ (-(11 / 10) : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hrn : (n : ℝ) ^ (1 / 10 : ℝ) * n = (n : ℝ) ^ (11 / 10 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn0]
    norm_num
  have eX : X = ((n : ℝ) ^ (11 / 10 : ℝ))⁻¹ := by rw [hX, Real.rpow_neg hn0.le]
  have hdX : (d : ℝ) ^ (-(11 / 10) : ℝ) ≤ 4 * X := by
    have h1 : (n : ℝ) ^ (11 / 10 : ℝ) ≤ 4 * (d : ℝ) ^ (11 / 10 : ℝ) := by
      refine (Real.rpow_le_rpow hn0.le hnD (by norm_num)).trans ?_
      rw [Real.mul_rpow zero_le_two hD0.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (2 : ℝ) ^ (11 / 10 : ℝ) ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      rw [Real.rpow_two] at this
      linarith
    rw [eX, Real.rpow_neg hD0.le, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hD0 _) (Real.rpow_pos_of_pos hn0 _), one_mul]
    exact h1
  have E1 : 8 * (b : ℝ) / (d * 2 ^ b) ≤ 16 * X := by
    have hln := S.ln
    have h1 : (n : ℝ) ^ (11 / 10 : ℝ) * (b : ℝ) ≤ 2 * (d * 2 ^ b) := by
      have h2 : (b : ℝ) ≤ log n ^ 2 := by
        exact S.bln.trans (le_self_pow₀ (by linarith only [hln]) two_ne_zero)
      have h3 : (n : ℝ) ^ (1 / 10 : ℝ) * b ≤ 2 ^ b :=
        (mul_le_mul_of_nonneg_left h2 (by positivity)).trans S.pow_lo
      have h4 := mul_le_mul hnD h3 (by positivity) (by positivity)
      rw [← hrn]
      refine le_trans (le_of_eq (by ring)) (h4.trans_eq (by ring))
    rw [eX, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hn0 _)]
    linarith only [h1]
  have E2 : 2 * ε * b / d ≤ 16 * CC * X := by
    have h1 : (b : ℝ) / log d ^ 2 ≤ 2 := by
      rw [← hLL, div_le_iff₀ (by linarith only [hl2])]
      have h80 : (80 : ℝ) * LL ≤ 2 * LL ^ 2 := by
        have := mul_le_mul_of_nonneg_left hl40 (show (0 : ℝ) ≤ 2 * LL by linarith only [hl40])
        linarith only [this]
      linarith only [h80, hbR, hl40]
    have e : 2 * ε * b / d = 2 * CC * ((d : ℝ) ^ (-(1 / 10) : ℝ) / d) * (b / log d ^ 2) := by
      rw [hε]
      ring
    have e3 : (d : ℝ) ^ (-(1 / 10) : ℝ) / d = (d : ℝ) ^ (-(11 / 10) : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one d]
      rw [← Real.rpow_sub hD0]
      norm_num
    rw [e, e3]
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hdX (show 0 ≤ 2 * CC by linarith)) h1
      (div_nonneg hb0 (sq_nonneg _)) (mul_nonneg (by linarith) (by positivity))
    refine h2.trans_eq ?_
    ring
  have E3 : (d : ℝ) ^ (-(28 / 25) : ℝ) * LL ≤ 4 * X := by
    refine le_trans (mul_le_mul_of_nonneg_left hlogpow (by positivity)) ?_
    rw [← Real.rpow_add hD0]
    refine le_trans (le_of_eq ?_) hdX
    norm_num
  have hlogn : log n ≤ LL + b / d := by
    have e : (n : ℝ) = d * (1 + b / d) := by
      have : (n : ℝ) = d + b := by exact_mod_cast hdn.symm
      rw [this]
      field_simp
    have p : (0 : ℝ) < 1 + b / d := by positivity
    have h := Real.log_le_sub_one_of_pos p
    conv_lhs => rw [e]
    rw [Real.log_mul hD0.ne' p.ne', ← hLL]
    linarith
  have E3' := mul_le_mul_of_nonneg_left E3 (show 0 ≤ CO + 1224 by linarith)
  have eq : (16 + 16 * CC + 4 * (CO + 1224)) * X = 16 * X + 16 * CC * X + (CO + 1224) * (4 * X) := by ring
  linarith only [ratio, E1, E2, E3', hlogn, eq]

end GrayFine
