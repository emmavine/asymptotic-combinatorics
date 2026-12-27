module

public import CircularSchedules.Statement
public import Jackson.Law
public import ArcMarginals.Applications.Counting.Graphs

/-!
# Proposition 10: counting Hamiltonian circuits of an almost regular expander

Sample every arc independently with probability `n² / d`, where `n = ⌈exp(√(log m) / 2)⌉`, correct a typical sample into a
doubly stochastic matrix (`Jackson.correct`), apply the counting theorem, and average.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CircularSchedules.Sparse
open Finset Real Filter Topology Jackson ArcMarginals Realization Applications.Counting

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open Classical in
/-- Oriented Hamiltonian circuits of the digraph `a`. -/
noncomputable def circ (a : Q → Q → Prop) : Finset (Equiv.Perm Q) :=
  univ.filter fun σ => IsCircuit σ ∧ ∀ x, a x (σ x)

/-- The number of circuits of a typical sparse subgraph. -/
theorem count_of_good (K : ℕ) : ∃ n₀ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n ≥ n₀, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (a : Q → Q → Prop) (δ N₀ : ℝ), (∀ x, ¬ a x x) → 0 ≤ δ → 12 * δ ≤ 1 / 2 → log (Fintype.card Q) ≤ (n : ℝ) →
    (1 / 5) * log n ^ 2 / 2 ≤ log N₀ + 2 * log n → 0 < N₀ → Good a ((n : ℝ) ^ 2) δ (1 / 12) N₀ K →
    ((n : ℝ) ^ 2 * exp (-(12 * δ) - 1 - ε n)) ^ Fintype.card Q ≤ ((circ a).card : ℝ) := by
  classical
  obtain ⟨n₁, ε, hε, hR⟩ := card_hamCircuits_ge (1 / 2) 1 3 (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun C => ⌈exp (2 * (C + 2) / (1 / 5))⌉₊)
  refine ⟨max n₁ (32 * K + 1152), ε, hε, fun n hn Q _ _ a δ N₀ irr δ0 δ1 hu hN hN0 hg => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn3⟩ := hn
  have N1 : (32 * K + 1152 : ℝ) ≤ n := by exact_mod_cast hn3
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have N2 : (1152 : ℝ) ≤ n := by linarith
  have N0 : (0 : ℝ) < n := by linarith
  have q0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  obtain ⟨W, W1, W2, W3⟩ := correct hg q0 δ0 (by norm_num) (by linarith)
  have e12 : δ / (1 / 12) = 12 * δ := by ring
  rw [e12] at W3
  have lo : (1:ℝ) / 2 / (n:ℝ) ^ 2 ≤ (1 - 12 * δ) / (n:ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) q0.le
  have hi : (1 + 12 * δ) / (n:ℝ) ^ 2 ≤ 2 / (n:ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) q0.le
  have i0 := Jackson.ind_nonneg a
  have W0 : ∀ x y, 0 ≤ W x y := fun x y => le_trans (mul_nonneg (le_trans (by positivity) lo) (i0 x y)) (W3 x y).1
  have Woff : ∀ x y, ¬ a x y → W x y = 0 := fun x y h => by
    have := W3 x y
    simp only [Jackson.ind, h, if_false, mul_zero] at this
    exact le_antisymm this.2 this.1
  have i1 : ∀ x y, Jackson.ind a x y ≤ 1 := fun x y => by unfold Jackson.ind; split_ifs <;> norm_num
  have Wle : ∀ x y, W x y ≤ 2 / (n:ℝ) ^ 2 := fun x y => by
    refine (W3 x y).2.trans ((mul_le_mul_of_nonneg_right hi (i0 x y)).trans ?_)
    exact mul_le_of_le_one_right (by positivity) (i1 x y)
  have hdeg : ∀ k : ℕ, |(k:ℝ) - (n:ℝ) ^ 2| ≤ δ * (n:ℝ) ^ 2 → k ≤ 2 * n ^ 2 := fun k hk => by
    have := (abs_le.1 hk).2
    have h2 : (k:ℝ) ≤ 2 * (n:ℝ) ^ 2 := by nlinarith
    exact_mod_cast h2
  have hr : ∀ x, (univ.filter fun y => a x y).card ≤ 2 * n ^ 2 := fun x => hdeg _ (by convert hg.row x)
  have hc : ∀ y, (univ.filter fun x => a x y).card ≤ 2 * n ^ 2 := fun y => hdeg _ (by convert hg.col y)
  have clsU : ∀ i, classOf (fun _ : Q => (0 : ZMod 1)) i = univ := fun i => by
    simp only [classOf]; exact filter_true_of_mem fun x _ => Subsingleton.elim _ _
  have adm : Admissible (1 / 2) 1 3 (fun C => ⌈exp (2 * (C + 2) / (1 / 5))⌉₊) n W 1 (fun _ => (0 : ZMod 1)) :=
    { bisto := ⟨W0, W1, W2⟩
      diag := fun x => Woff x x (irr x)
      size := by
        refine hu.trans ?_
        rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
        exact le_self_pow₀ (by linarith) (by norm_num)
      r_pos := le_rfl
      r_le := by
        rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast, Nat.cast_one]
        exact one_le_pow₀ (by linarith)
      card_eq := fun i j => by rw [clsU, clsU]
      step := fun x y _ => Subsingleton.elim _ _
      gap := fun i f g => by
        rw [clsU, clsU]
        obtain ⟨m, hm⟩ := cheeger (W := W) (h := 1 / 24) (by norm_num) W0 W1 W2 (fun S T hST => by
          have h1 := hg.exp S T hST
          have h2 : 1 / 2 / (n:ℝ) ^ 2 * bdry (Jackson.ind a) S T ≤ bdry W S T := by
            simp only [bdry, mul_sum]
            refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
            split_ifs
            · exact (mul_le_mul_of_nonneg_right lo (i0 x y)).trans (W3 x y).1
            · simp
          refine le_trans ?_ h2
          have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 / 2 / (n:ℝ) ^ 2 by positivity)
          refine le_trans (le_of_eq ?_) this
          field_simp; ring) f g
        refine ⟨m, le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
          (sum_nonneg fun _ _ => sq_nonneg _))) hm⟩
        rw [rpow_neg_one, inv_le_comm₀ N0 (by norm_num)]
        norm_num; exact_mod_cast N2
      floor := fun x y h => by
        have ha : a x y := by by_contra h'; exact h (Woff x y h')
        have := (W3 x y).1
        simp only [Jackson.ind, ha, if_true, mul_one] at this
        refine le_trans ?_ (lo.trans this)
        rw [rpow_neg N0.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast, inv_le_comm₀ (by positivity) (by positivity)]
        rw [show ((1:ℝ) / 2 / (n:ℝ) ^ 2)⁻¹ = 2 * (n:ℝ) ^ 2 by field_simp]
        nlinarith [sq_nonneg ((n:ℝ))]
      localNorm := fun C hC S T hS hT f g => by
        have hC' : exp (2 * (C + 2) / (1 / 5)) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hC)
        have l1 : 2 * (C + 2) / (1 / 5) ≤ log n := (le_log_iff_exp_le N0).2 hC'
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1 / 5)] at l1
        have l0 : 0 < log n := log_pos (by linarith)
        have hNC : (n:ℝ) ^ C ≤ N₀ := by
          rw [← log_le_log_iff (by positivity) hN0, log_pow]
          nlinarith
        have := sparse_norm a S T K (2 * n ^ 2) (fun S' h1 T' h2 => by
          have := hg.sparse S' T' ((Nat.cast_le.2 (card_le_card h1)).trans (hS.trans hNC))
            ((Nat.cast_le.2 (card_le_card h2)).trans (hT.trans hNC))
          convert this) hr hc W (2 / (n:ℝ) ^ 2) W0 Wle Woff f g
        refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (sum_nonneg fun _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _))
        have b2 : ((n:ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (n:ℝ)⁻¹ := by
          rw [← rpow_natCast ((n:ℝ) ^ (-(1 / 2) : ℝ)) 2, ← rpow_mul N0.le,
            show -(1 / 2 : ℝ) * ((2:ℕ):ℝ) = -1 by norm_num, rpow_neg_one]
        rw [b2]
        push_cast
        rw [show (2 / (n:ℝ) ^ 2) ^ 2 * (4 * K * (2 * (n:ℝ) ^ 2)) = 32 * K / (n:ℝ) ^ 2 by field_simp; ring,
          div_le_iff₀ q0, show (n:ℝ)⁻¹ * (n:ℝ) ^ 2 = n by field_simp]
        linarith }
  have h1 := hR n hn1 Q W 1 (fun _ => 0) adm
  have sub' : hamCircuits W ⊆ circ a := fun σ hσ => by
    rw [mem_hamCircuits] at hσ
    refine mem_filter.2 ⟨mem_univ _, hσ.1, fun x => ?_⟩
    by_contra h
    exact hσ.2 x (Woff _ _ h)
  refine le_trans ?_ (h1.trans (by exact_mod_cast card_le_card sub'))
  have c0 : (0:ℝ) < 1 + 12 * δ := by linarith
  have ent : (Fintype.card Q : ℝ) * (2 * log n - 12 * δ) ≤ matEntropy W := by
    have row : ∀ x, 2 * log n - 12 * δ ≤ ∑ y, negMulLog (W x y) := fun x => by
      have : ∀ y, W x y * (2 * log n - 12 * δ) ≤ negMulLog (W x y) := fun y => by
        rcases (W0 x y).eq_or_lt with h | h
        · rw [← h]; simp
        have hax : a x y := by by_contra h'; exact h.ne' (Woff x y h')
        have up : W x y ≤ (1 + 12 * δ) / (n:ℝ) ^ 2 := by
          have := (W3 x y).2
          simpa [Jackson.ind, hax] using this
        have l := log_le_log h up
        rw [log_div c0.ne' q0.ne', log_pow] at l
        have l2 := log_le_sub_one_of_pos c0
        have : negMulLog (W x y) = W x y * (- log (W x y)) := by unfold negMulLog; ring
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ h.le
        push_cast at l; linarith
      have := sum_le_sum (s := univ) fun y _ => this y
      rwa [← sum_mul, W1, one_mul] at this
    have := sum_le_sum (s := univ) fun x _ => row x
    rwa [sum_const, card_univ, nsmul_eq_mul] at this
  have e : (n:ℝ) ^ 2 * exp (-(12 * δ) - 1 - ε n) = exp (2 * log n - 12 * δ - 1 - ε n) := by
    have : (n:ℝ) ^ 2 = exp (2 * log n) := by
      rw [show (2:ℝ) * log n = ((2:ℕ):ℝ) * log n by norm_num, exp_nat_mul, exp_log N0]
    rw [this, ← exp_add]; congr 1; ring
  rw [e, ← exp_nat_mul, exp_le_exp]
  linarith

/-- Probability that all the coins of a set come up. -/
lemma prob_all {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : Finset ι) :
    ∑ ω : ι → Bool, (coins ι p h0 h1).weight ω * (if ∀ i ∈ A, ω i = true then 1 else 0) = p ^ A.card := by
  have e1 : ∀ ω : ι → Bool, (if ∀ i ∈ A, ω i = true then (1:ℝ) else 0) =
      ∏ i, if i ∈ A then (if ω i = true then 1 else 0) else 1 := fun ω => by
    rw [prod_ite_mem, univ_inter, prod_boole]
    split_ifs <;> rfl
  have e2 : ∑ ω : ι → Bool, (coins ι p h0 h1).weight ω * (if ∀ i ∈ A, ω i = true then 1 else 0) =
      ∏ i, ∑ a : Bool, (if a then p else 1 - p) * (if i ∈ A then (if a = true then 1 else 0) else 1) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [prod_mul_distrib]
    exact congrArg ((coins ι p h0 h1).weight ω * ·) (e1 ω)
  have e3 : ∀ i, ∑ a : Bool, (if a then p else 1 - p) * (if i ∈ A then (if a = true then (1:ℝ) else 0) else 1) =
      if i ∈ A then p else 1 := fun i => by
    rw [Fintype.sum_bool]
    by_cases h : i ∈ A <;> simp [h]
  rw [e2, prod_congr rfl fun i _ => e3 i, prod_ite_mem, univ_inter, prod_const]

/-- Averaging: the expected number of circuits of the sample is `p ^ m` times the number of circuits of `B`. -/
lemma sum_circ_sub (B : Q → Q → Prop) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ ω : Q × Q → Bool, (coins (Q × Q) p h0 h1).weight ω * ((circ (sub B ω)).card : ℝ) =
      (circ B).card * p ^ Fintype.card Q := by
  classical
  have e : ∀ ω : Q × Q → Bool, ((circ (sub B ω)).card : ℝ) =
      ∑ σ ∈ circ B, if ∀ z ∈ univ.image (fun x => (x, σ x)), ω z = true then (1:ℝ) else 0 := fun ω => by
    have h1 : circ (sub B ω) = (circ B).filter fun σ => ∀ z ∈ univ.image (fun x => (x, σ x)), ω z = true := by
      unfold circ
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun σ _ => ?_
      rw [forall_mem_image]
      unfold sub
      constructor
      · rintro ⟨a, b⟩
        exact ⟨⟨a, fun x => (b x).1⟩, fun x _ => (b x).2⟩
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨a, fun x => ⟨b x, c (Finset.mem_univ x)⟩⟩
    rw [sum_boole, h1]
  have step : ∑ ω : Q × Q → Bool, (coins (Q × Q) p h0 h1).weight ω * ((circ (sub B ω)).card : ℝ) =
      ∑ σ ∈ circ B, ∑ ω : Q × Q → Bool, (coins (Q × Q) p h0 h1).weight ω *
        (if ∀ z ∈ univ.image (fun x => (x, σ x)), ω z = true then (1:ℝ) else 0) := by
    refine Eq.trans ?_ sum_comm
    exact sum_congr rfl fun ω _ => (congrArg _ (e ω)).trans (mul_sum _ _ _)
  rw [step]
  have : ∀ σ : Equiv.Perm Q, ∑ ω : Q × Q → Bool, (coins (Q × Q) p h0 h1).weight ω *
      (if ∀ z ∈ univ.image (fun x => (x, σ x)), ω z = true then (1:ℝ) else 0) = p ^ Fintype.card Q := fun σ => by
    rw [prob_all, card_image_of_injective _ fun x y h => (Prod.ext_iff.1 h).1, card_univ]
  rw [sum_congr rfl fun σ _ => this σ, sum_const, nsmul_eq_mul]

/-- The scale `n` used for `m` vertices. -/
noncomputable def scale (m : ℕ) : ℕ := ⌈exp (√(log m) / 2)⌉₊

lemma tendsto_log_nat : Tendsto (fun m : ℕ => log m) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_scale : Tendsto scale atTop atTop := by
  have h1 : Tendsto (fun m : ℕ => exp (√(log m) / 2)) atTop atTop :=
    tendsto_exp_atTop.comp ((Real.tendsto_sqrt_atTop.comp tendsto_log_nat).atTop_div_const (by norm_num))
  exact tendsto_nat_ceil_atTop.comp h1

/-- Elementary facts about the scale. -/
lemma scale_facts {m : ℕ} (hL : 25 ≤ log m) :
    log m ≤ 4 * log (scale m) ^ 2 ∧ log (scale m) ^ 2 ≤ log m ∧ 2 * log (scale m) ≤ (2 / 5) * log m ∧
      log m ^ 2 ≤ 24 * (scale m : ℝ) ^ 2 ∧ log m ^ 2 ≤ 384 * (scale m : ℝ) := by
  set L := log m with hLd
  set n := (scale m : ℝ) with hn
  set s := √L with hs
  have s2 : s ^ 2 = L := sq_sqrt (by linarith)
  have s5 : 5 ≤ s := le_sqrt_of_sq_le (by linarith)
  have lo : exp (s / 2) ≤ n := Nat.le_ceil _
  have n0 : 0 < n := (exp_pos _).trans_le lo
  have up : n ≤ 2 * exp (s / 2) := by
    have h1 : n < exp (s / 2) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    have h2 : 1 ≤ exp (s / 2) := one_le_exp (by linarith)
    linarith
  have l1 : s / 2 ≤ log n := (le_log_iff_exp_le n0).2 lo
  have l2 : log n ≤ s := by
    have := log_le_log n0 up
    rw [log_mul two_ne_zero (exp_pos _).ne', log_exp] at this
    have h2 : log 2 < 1 := by have := log_two_lt_d9; linarith
    linarith
  have l0 : 0 ≤ log n := by linarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
  swap
  · have h2 := (pow_div_factorial_le_exp (x := s / 2) (by linarith) 4).trans lo
    have h3 : (s / 2) ^ 4 = L ^ 2 / 16 := by rw [← s2]; ring
    have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h3, h4] at h2
    linarith
  have h1 : exp s ≤ n ^ 2 := by
    have := pow_le_pow_left₀ (exp_pos _).le lo 2
    rwa [← exp_nat_mul, show ((2:ℕ):ℝ) * (s / 2) = s by push_cast; ring] at this
  have h2 := pow_div_factorial_le_exp (x := s) (by linarith) 4
  have h3 : s ^ 4 = L ^ 2 := by rw [← s2]; ring
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h3, h4, div_le_iff₀ (by norm_num)] at h2
  linarith

set_option maxHeartbeats 1600000 in
/-- **Proposition 10**, for circuits: an almost regular digraph with large boundaries has many Hamiltonian circuits. -/
theorem many_circuits : ∀ ε > (0:ℝ), ε < 1 → ∃ η > (0:ℝ), ∃ m₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (B : Q → Q → Prop) [DecidableRel B] (d : ℝ), m₀ ≤ Fintype.card Q → (Fintype.card Q : ℝ) ^ ((2:ℝ)/5) ≤ d →
    (∀ x, ¬ B x x) → (∀ x, |((univ.filter fun y => B x y).card : ℝ) - d| ≤ η * d) →
    (∀ y, |((univ.filter fun x => B x y).card : ℝ) - d| ≤ η * d) →
    (∀ S T : Finset Q, S.card + T.card ≤ Fintype.card Q → d * (S.card + T.card) ≤ 6 * bdry (Jackson.ind B) S T) →
    ((1 - ε) * d / exp 1) ^ Fintype.card Q ≤ ((circ B).card : ℝ) := by
  intro ε ε0 ε1
  obtain ⟨n₁, εn, hεn, hcount⟩ := count_of_good 40
  set η := min (ε / 180) (1 / 120) with hη
  have η0 : 0 < η := lt_min (by linarith) (by norm_num)
  have η1 : η ≤ 1 / 120 := min_le_right _ _
  have η2 : η ≤ ε / 180 := min_le_left _ _
  have ev : ∀ᶠ m : ℕ in atTop, max 9216 (192 / η ^ 2) ≤ log m ∧ n₁ ≤ scale m ∧ εn (scale m) ≤ ε / 3 ∧
      3 ≤ m ∧ 3 * log 2 / ε ≤ (m:ℝ) := by
    refine (tendsto_log_nat.eventually_ge_atTop _).and ((tendsto_scale.eventually_ge_atTop _).and ?_)
    refine ((tendsto_scale.eventually (hεn.eventually (ge_mem_nhds (by linarith : (0:ℝ) < ε / 3))))).and ?_
    exact (eventually_ge_atTop 3).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 ev
  refine ⟨η, η0, m₀, fun Q _ _ B _ d hm hd irr row col hexp => ?_⟩
  obtain ⟨hL, hn1, hen, m3, mlog⟩ := hm₀ _ hm
  set m := Fintype.card Q with hmd
  set L := log m with hLd
  have L1 : 9216 ≤ L := (le_max_left _ _).trans hL
  have L2 : 192 / η ^ 2 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨f1, f2, f3, f4, f5⟩ := scale_facts (m := m) (by rw [← hLd]; linarith)
  rw [← hLd] at f1 f2 f3 f4 f5
  set n := scale m with hnd
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have n0 : (0:ℝ) < n := (exp_pos _).trans_le (Nat.le_ceil _)
  have d0 : 0 < d := (rpow_pos_of_pos m0 _).trans_le hd
  have ld : (2 / 5) * L ≤ log d := by
    have := log_le_log (rpow_pos_of_pos m0 _) hd
    rwa [log_rpow m0] at this
  have q0 : (0:ℝ) < (n:ℝ) ^ 2 := by positivity
  have qd : (n:ℝ) ^ 2 ≤ d := by
    rw [← log_le_log_iff q0 d0, log_pow]; push_cast; linarith
  set p := (n:ℝ) ^ 2 / d with hp
  have p0 : 0 < p := by positivity
  have p1 : p ≤ 1 := (div_le_one d0).2 qd
  have pd : p * d = (n:ℝ) ^ 2 := by rw [hp]; field_simp
  set N₀ := √d / (n:ℝ) ^ 2 with hN₀
  have rd : 0 < √d := sqrt_pos.2 d0
  have N₀0 : 0 < N₀ := by positivity
  have Np : N₀ * p = 1 / √d := by rw [hN₀, hp]; field_simp; rw [sq_sqrt d0.le]
  have d1 : 1 ≤ d := by
    refine le_trans ?_ hd
    exact one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
  have e1 : 8 * L ≤ η ^ 2 * (n:ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at L2
    have h1 : 192 * L ≤ η ^ 2 * L ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right L2 (by linarith : (0:ℝ) ≤ L)]
    have h2 := mul_le_mul_of_nonneg_left f4 (sq_nonneg η)
    nlinarith
  have e2 : 384 * L ≤ (n:ℝ) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right L1 (by linarith : (0:ℝ) ≤ L)]
  have good := prob_good B (by omega : 2 ≤ Fintype.card Q) d0 p0 p1 η0.le (by linarith) (K := 40) (N₀ := N₀)
    (fun x => by convert row x; simp) (fun y => by convert col y; simp) hexp (by rw [pd, ← hmd, ← hLd]; exact e1)
    (by rw [pd, ← hmd, ← hLd]; exact e2) N₀0
    (by
      rw [Np, one_div_one_div, log_sqrt d0.le, ← hmd, ← hLd]
      push_cast; linarith)
    (by rw [Np, div_le_one rd]; exact one_le_sqrt.2 d1)
  rw [pd, ← hmd] at good
  set P := coins (Q × Q) p p0.le p1 with hP
  let G : P.Outcome → Prop := fun ω => Good (sub B ω) ((n:ℝ) ^ 2) (5 * η) (1 / 12) N₀ 40
  have compl : P.prob G + P.prob (fun ω => ¬ G ω) = 1 := by
    classical
    rw [P.prob_eq, P.prob_eq, ← sum_add_distrib, ← P.sum_weight]
    exact sum_congr rfl fun ω _ => by by_cases h : G ω <;> simp [h]
  have bad : P.prob (fun ω => ¬ G ω) ≤ 1 / 2 := by
    refine good.trans ?_
    have h3 : (3:ℝ) ≤ m := by exact_mod_cast m3
    have := pow_le_pow_left₀ (by norm_num) h3 3
    rw [div_le_iff₀ (by positivity)]
    linarith
  set X := (n:ℝ) ^ 2 * exp (-(12 * (5 * η)) - 1 - εn n) with hX
  have X0 : 0 < X := by positivity
  have hGX : ∀ ω, G ω → X ^ m ≤ ((circ (sub B ω)).card : ℝ) := fun ω hω => by
    refine hcount n hn1 Q (sub B ω) (5 * η) N₀ (fun x h => irr x h.1) (by linarith) (by linarith) ?_ ?_ N₀0 hω
    · rw [← hmd, ← hLd]
      have h1 : L ≤ (n:ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right L1 (by linarith : (0:ℝ) ≤ L)]
      exact h1
    · rw [hN₀, log_div rd.ne' q0.ne', log_sqrt d0.le, log_pow]; push_cast
      linarith
  have avg : X ^ m / 2 ≤ (circ B).card * p ^ m := by
    classical
    rw [← sum_circ_sub B p0.le p1]
    have h1 : X ^ m * P.prob G ≤ ∑ ω : Q × Q → Bool, P.weight ω * ((circ (sub B ω)).card : ℝ) := by
      rw [P.prob_eq, mul_sum]
      refine sum_le_sum fun (ω : Q × Q → Bool) _ => ?_
      split_ifs with h
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hGX ω h) (P.weight_nonneg ω)
      · rw [mul_zero]; exact mul_nonneg (P.weight_nonneg ω) (Nat.cast_nonneg _)
    refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_left (show (1:ℝ) / 2 ≤ P.prob G by linarith) (pow_nonneg X0.le m)
    linarith
  have key : ((1 - ε) * d / exp 1) ^ m * p ^ m ≤ X ^ m / 2 := by
    have h2 : (1:ℝ) / 2 = exp (-log 2) := by rw [exp_neg, exp_log two_pos, one_div]
    have h3 : exp (-ε / 3) ^ m ≤ 1 / 2 := by
      rw [h2, ← exp_nat_mul, exp_le_exp]
      rw [div_le_iff₀ ε0] at mlog
      nlinarith
    have h4 : (1 - ε) * d / exp 1 * p ≤ X * exp (-ε / 3) := by
      have l : (1 - ε) * d / exp 1 * p = (n:ℝ) ^ 2 * ((1 - ε) * exp (-1)) := by
        rw [hp, exp_neg]; field_simp
      rw [l, hX, mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left ?_ q0.le
      refine (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg ε) (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (mul_nonneg (div_nonneg (mul_nonneg (by linarith) d0.le) (exp_pos _).le) p0.le) h4 m).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg X0.le m)).trans (le_of_eq ?_)
    ring
  exact le_of_mul_le_mul_right (key.trans avg) (pow_pos p0 m)

end CircularSchedules.Sparse
