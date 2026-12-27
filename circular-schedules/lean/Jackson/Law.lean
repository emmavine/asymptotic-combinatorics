module

public import ArcMarginals.Realization.Theorem
public import Jackson.Sampling

/-! # A random Hamilton cycle with almost uniform arc marginals in a dense digraph

A sparse random subgraph is corrected into a doubly stochastic matrix, to which the realization theorem applies. -/

@[expose] public section

namespace Jackson
open Finset Real ArcMarginals Realization

section Correct
variable {Q : Type} [Fintype Q] [DecidableEq Q]

open Classical in
lemma ind_row (a : Q → Q → Prop) (x : Q) : ∑ y, ind a x y = (univ.filter fun y => a x y).card := by simp [ind]
open Classical in
lemma ind_col (a : Q → Q → Prop) (y : Q) : ∑ x, ind a x y = (univ.filter fun x => a x y).card := by simp [ind]

lemma ind_nonneg (a : Q → Q → Prop) (x y : Q) : 0 ≤ ind a x y := by unfold ind; split_ifs <;> norm_num

/-- Correction of the weights of a good graph. -/
theorem correct {a : Q → Q → Prop} {q δ h N₀ : ℝ} {K : ℕ} (hg : Good a q δ h N₀ K) (q0 : 0 < q) (δ0 : 0 ≤ δ) (h0 : 0 < h)
    (hη : δ / h ≤ 1) : ∃ W : Q → Q → ℝ, (∀ x, ∑ y, W x y = 1) ∧ (∀ y, ∑ x, W x y = 1) ∧
      ∀ x y, (1 - δ / h) / q * ind a x y ≤ W x y ∧ W x y ≤ (1 + δ / h) / q * ind a x y := by
  classical
  set η := δ / h with hηd
  have η0 : 0 ≤ η := div_nonneg δ0 h0.le
  set l := (1 - η) / q with hl
  set c := 2 * η / q with hc
  have hrow : ∀ x, |∑ y, ind a x y - q| ≤ δ * q := fun x => by rw [ind_row]; convert hg.row x
  have hcol : ∀ x, |∑ y, ind a y x - q| ≤ δ * q := fun x => by rw [ind_col]; convert hg.col x
  have tot : ∑ x, ∑ y, ind a x y = ∑ y, ∑ x, ind a x y := sum_comm
  obtain ⟨Y, y0, y1, y2, y3⟩ := transport (fun x y => c * ind a x y)
    (fun x y => mul_nonneg (div_nonneg (by linarith) q0.le) (ind_nonneg a x y))
    (fun x => 1 - l * ∑ y, ind a x y) (fun y => 1 - l * ∑ x, ind a x y)
    (by simp only [sum_sub_distrib, ← mul_sum, tot]) (fun A B _ _ => by
      set S := univ.filter A with hS
      set T := univ.filter B with hT
      let E1 : ℝ := ∑ x, ∑ y, if A x ∧ ¬ B y then ind a x y else 0
      let E2 : ℝ := ∑ x, ∑ y, if ¬ A x ∧ B y then ind a x y else 0
      have e1 : (∑ i, ∑ j, if A i ∧ ¬ B j then c * ind a i j else 0) = c * E1 := by
        simp only [E1, mul_sum, mul_ite, mul_zero]
      have hE : bdry (ind a) S T = E1 + E2 := by
        simp only [bdry, E1, E2, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        by_cases h1 : A x <;> by_cases h2 : B y <;> simp [hS, hT, h1, h2]
      have hE' : bdry (ind a) Sᶜ Tᶜ = E1 + E2 := by
        rw [← hE]; simp only [bdry]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ T <;> simp [h1, h2]
      -- row sums over `A` minus column sums over `B`
      have d1 : (∑ x, if A x then ∑ y, ind a x y else 0) - (∑ y, if B y then ∑ x, ind a x y else 0) = E1 - E2 := by
        have a1 : (∑ x, if A x then ∑ y, ind a x y else 0) = ∑ x, ∑ y, if A x then ind a x y else 0 :=
          sum_congr rfl fun x _ => by split_ifs <;> simp
        have a2 : (∑ y, if B y then ∑ x, ind a x y else 0) = ∑ x, ∑ y, if B y then ind a x y else 0 := by
          rw [sum_comm]; exact sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [a1, a2]
        simp only [E1, E2, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        by_cases h1 : A x <;> by_cases h2 : B y <;> simp [h1, h2]
      have d1' : (∑ x, if A x then 0 else ∑ y, ind a x y) - (∑ y, if B y then 0 else ∑ x, ind a x y) = E2 - E1 := by
        have a1 : ∀ (p : Q → Prop) [DecidablePred p] (f : Q → ℝ), (∑ x, if p x then 0 else f x) =
            ∑ x, f x - ∑ x, if p x then f x else 0 := fun p _ f => by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [a1, a1, tot]; linarith
      have sA : (∑ i, if A i then 1 - l * ∑ y, ind a i y else 0) = S.card - l * ∑ x, if A x then ∑ y, ind a x y else 0 := by
        rw [hS, card_filter, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by split_ifs <;> simp
      have sB : (∑ i, if B i then 1 - l * ∑ y, ind a y i else 0) = T.card - l * ∑ x, if B x then ∑ y, ind a y x else 0 := by
        rw [hT, card_filter, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [e1, sA, sB]
      have E10 : 0 ≤ E1 := sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs; exacts [ind_nonneg _ _ _, le_rfl]
      have E20 : 0 ≤ E2 := sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs; exacts [ind_nonneg _ _ _, le_rfl]
      -- main estimate
      have main : ((S.card : ℝ) - T.card) * q ≤ (E1 - E2) + η * (E1 + E2) := by
        have low : ∀ (p : Q → Prop) [DecidablePred p] (f : Q → ℝ), (∀ x, |f x - q| ≤ δ * q) →
            |(∑ x, if p x then f x else 0) - (univ.filter p).card * q| ≤ δ * q * (univ.filter p).card := fun p _ f hf => by
          have : (∑ x, if p x then f x else 0) - (univ.filter p).card * q = ∑ x ∈ univ.filter p, (f x - q) := by
            rw [sum_sub_distrib, sum_filter, sum_const, nsmul_eq_mul]
          rw [this]
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hf x).trans (le_of_eq ?_))
          rw [sum_const, nsmul_eq_mul]; ring
        by_cases hle : S.card + T.card ≤ Fintype.card Q
        · have x1 := hg.exp S T hle
          rw [hE] at x1
          have b1 := abs_le.1 (low A _ hrow)
          have b2 := abs_le.1 (low B _ hcol)
          have x2 : δ * q * (S.card + T.card) ≤ η * (E1 + E2) := by
            rw [hηd, div_mul_eq_mul_div, le_div_iff₀ h0]
            have := mul_le_mul_of_nonneg_left x1 δ0; linarith
          rw [← hS] at b1; rw [← hT] at b2
          linarith [b1.1, b2.2]
        · have cS := card_add_card_compl S
          have cT := card_add_card_compl T
          have x1 := hg.exp Sᶜ Tᶜ (by omega)
          rw [hE'] at x1
          have eS : (univ.filter fun x => ¬ A x) = Sᶜ := by rw [hS, compl_filter]
          have eT : (univ.filter fun x => ¬ B x) = Tᶜ := by rw [hT, compl_filter]
          have b1 := abs_le.1 (low (fun x => ¬ A x) _ hrow)
          have b2 := abs_le.1 (low (fun x => ¬ B x) _ hcol)
          rw [eS] at b1; rw [eT] at b2
          simp only [ite_not] at b1 b2
          have x2 : δ * q * (Sᶜ.card + Tᶜ.card) ≤ η * (E1 + E2) := by
            rw [hηd, div_mul_eq_mul_div, le_div_iff₀ h0]
            have := mul_le_mul_of_nonneg_left x1 δ0; linarith
          have cS' : (S.card : ℝ) + Sᶜ.card = Fintype.card Q := by exact_mod_cast cS
          have cT' : (T.card : ℝ) + Tᶜ.card = Fintype.card Q := by exact_mod_cast cT
          have : ((S.card : ℝ) - T.card) * q = (Tᶜ.card - Sᶜ.card) * q := by congr 1; linarith
          rw [this]
          linarith [b1.2, b2.1]
      have : (S.card : ℝ) - l * (∑ x, if A x then ∑ y, ind a x y else 0) - (T.card - l * ∑ x, if B x then ∑ y, ind a y x else 0)
          = (S.card - T.card) - l * (E1 - E2) := by rw [← d1]; ring
      rw [this, hl, hc, ← mul_le_mul_iff_left₀ q0]
      have r1 : ((S.card : ℝ) - T.card - (1 - η) / q * (E1 - E2)) * q = (S.card - T.card) * q - (1 - η) * (E1 - E2) := by
        field_simp
      have r2 : 2 * η / q * E1 * q = 2 * η * E1 := by field_simp
      rw [r1, r2]; linarith)
  refine ⟨fun x y => l * ind a x y + Y x y, fun x => ?_, fun y => ?_, fun x y => ⟨?_, ?_⟩⟩
  · rw [sum_add_distrib, ← mul_sum, y2]; ring
  · rw [sum_add_distrib, ← mul_sum, y3]; ring
  · linarith [y0 x y]
  · have : (1 + η) / q * ind a x y = l * ind a x y + c * ind a x y := by rw [hl, hc]; ring
    rw [this]; linarith [y1 x y]

/-- Average of laws. -/
lemma average_law (P : FinProd) (G : P.Outcome → Prop) (hG : P.prob G > 0) (B : Q → Q → Prop)
    (W : P.Outcome → Q → Q → ℝ) (ν : P.Outcome → Equiv.Perm Q → ℝ)
    (h1 : ∀ ω, G ω → (∀ σ, 0 ≤ ν ω σ) ∧ ∑ σ, ν ω σ = 1 ∧ (∀ σ, ν ω σ ≠ 0 → IsCircuit σ ∧ ∀ x, B x (σ x)) ∧
      ∀ x y, marg (ν ω) x y = W ω x y) :
    ∃ μ : Equiv.Perm Q → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧ (∀ σ, μ σ ≠ 0 → IsCircuit σ ∧ ∀ x, B x (σ x)) ∧
      ∀ x y, marg μ x y = (∑ ω, by classical exact if G ω then P.weight ω * W ω x y else 0) / P.prob G := by
  classical
  refine ⟨fun σ => (∑ ω, if G ω then P.weight ω * ν ω σ else 0) / P.prob G, fun σ => ?_, ?_, fun σ hσ => ?_, fun x y => ?_⟩
  · refine div_nonneg (sum_nonneg fun ω _ => ?_) hG.le
    split_ifs with h
    · exact mul_nonneg (P.weight_nonneg ω) ((h1 ω h).1 σ)
    · exact le_rfl
  · rw [← sum_div, div_eq_one_iff_eq hG.ne', sum_comm, P.prob_eq]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · rw [← mul_sum, (h1 ω h).2.1, mul_one]
    · simp
  · have : ∑ ω, (if G ω then P.weight ω * ν ω σ else 0) ≠ 0 := fun e => hσ (by simp only [e, zero_div])
    obtain ⟨ω, -, hω⟩ := exists_ne_zero_of_sum_ne_zero this
    split_ifs at hω with h
    · exact (h1 ω h).2.2.1 σ (right_ne_zero_of_mul hω)
    · exact absurd rfl hω
  · simp only [marg, Realization.prob]
    have e : ∀ σ : Equiv.Perm Q, (if σ x = y then (∑ ω, if G ω then P.weight ω * ν ω σ else 0) / P.prob G else 0) =
        (∑ ω, if G ω then P.weight ω * (if σ x = y then ν ω σ else 0) else 0) / P.prob G := fun σ => by
      split_ifs with h
      · rfl
      · simp
    simp only [e]
    rw [← sum_div, sum_comm]
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · rw [← mul_sum, ← (h1 ω h).2.2.2 x y]
      simp only [marg, Realization.prob]
      exact congrArg _ (sum_congr rfl fun σ _ => by congr)
    · simp

/-- The law attached to one good subgraph. -/
lemma law_of_good {K : ℕ} {ε₀ : ℝ} (hε : 0 < ε₀) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (a : Q → Q → Prop) (δ N₀ : ℝ), (∀ x, ¬ a x x) → 0 ≤ δ → 12 * δ ≤ 1 / 2 → log (Fintype.card Q) ≤ 4 * log n ^ 2 →
    ε₀ * log n ^ 2 / 2 ≤ log N₀ + 2 * log n → 0 < N₀ → Good a ((n : ℝ) ^ 2) δ (1 / 12) N₀ K →
    ∃ (W : Q → Q → ℝ) (ν : Equiv.Perm Q → ℝ),
      (∀ x y, (1 - 12 * δ) / (n : ℝ) ^ 2 * ind a x y ≤ W x y ∧ W x y ≤ (1 + 12 * δ) / (n : ℝ) ^ 2 * ind a x y) ∧
      (∀ σ, 0 ≤ ν σ) ∧ ∑ σ, ν σ = 1 ∧ (∀ σ, ν σ ≠ 0 → IsCircuit σ ∧ ∀ x, a x (σ x)) ∧ ∀ x y, marg ν x y = W x y := by
  classical
  obtain ⟨n₁, hR⟩ := marginals_of_realization realization (1 / 2) 1 3 (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun C => ⌈exp (2 * (C + 2) / ε₀)⌉₊)
  have ev : ∀ᶠ x : ℝ in Filter.atTop, 4 * log x ^ 2 ≤ x := by
    have := (isLittleO_pow_log_id_atTop (n := 2)).bound (show (0:ℝ) < 1 / 4 by norm_num)
    filter_upwards [this, Filter.eventually_ge_atTop 0] with x hx h0
    simp only [norm_eq_abs, id, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg (log x))] at hx
    linarith
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually ev)
  refine ⟨max n₁ (max n₂ (32 * K + 1152)), fun n hn Q _ _ a δ N₀ irr δ0 δ1 hu hN hN0 hg => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3⟩ := hn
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
  have i0 := ind_nonneg a
  have W0 : ∀ x y, 0 ≤ W x y := fun x y => le_trans (mul_nonneg (le_trans (by positivity) lo) (i0 x y)) (W3 x y).1
  have Woff : ∀ x y, ¬ a x y → W x y = 0 := fun x y h => by
    have := W3 x y
    simp only [ind, h, if_false, mul_zero] at this
    exact le_antisymm this.2 this.1
  have i1 : ∀ x y, ind a x y ≤ 1 := fun x y => by unfold ind; split_ifs <;> norm_num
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
  obtain ⟨ν, ν1, ν2⟩ := hR n hn1 Q W 1 (fun _ => 0)
    { bisto := ⟨W0, W1, W2⟩
      diag := fun x => Woff x x (irr x)
      size := by
        refine hu.trans ((hn₂ n hn2).trans ?_)
        rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
        nlinarith [sq_nonneg ((n:ℝ))]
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
          have h2 : 1 / 2 / (n:ℝ) ^ 2 * bdry (ind a) S T ≤ bdry W S T := by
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
        simp only [ind, ha, if_true, mul_one] at this
        refine le_trans ?_ (lo.trans this)
        rw [rpow_neg N0.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast, inv_le_comm₀ (by positivity) (by positivity)]
        rw [show ((1:ℝ) / 2 / (n:ℝ) ^ 2)⁻¹ = 2 * (n:ℝ) ^ 2 by field_simp]
        nlinarith [sq_nonneg ((n:ℝ))]
      localNorm := fun C hC S T hS hT f g => by
        have hC' : exp (2 * (C + 2) / ε₀) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hC)
        have l1 : 2 * (C + 2) / ε₀ ≤ log n := (le_log_iff_exp_le N0).2 hC'
        rw [div_le_iff₀ hε] at l1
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
  refine ⟨W, ν, W3, ν1.nonneg, ν1.sum_one, fun σ hσ => ⟨(ν1.supp σ hσ).1, fun x => ?_⟩, ν2⟩
  by_contra h
  exact (ν1.supp σ hσ).2 x (Woff _ _ h)

lemma sum_coin (ι : Type) [Fintype ι] [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : ι) :
    ∑ ω : ι → Bool, (coins ι p h0 h1).weight ω * (if ω i = true then 1 else 0) = p := by
  have := ExpectTools.expect_coord (coins ι p h0 h1) i (fun a : Bool => if a = true then (1:ℝ) else 0)
  refine Eq.trans this ?_
  change ∑ a : Bool, (if a then p else 1 - p) * (if a = true then (1:ℝ) else 0) = p
  simp

set_option maxHeartbeats 3200000 in
/-- **Random Hamilton cycle.** A digraph with almost equal degrees `Δ` and edge expansion carries a law on its Hamilton
cycles in which every arc has probability `(1 + O(n ^ (-1/2))) / Δ`. -/
theorem digraphLaw {ε₀ : ℝ} (hε : 0 < ε₀) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (B : Q → Q → Prop) (Δ : ℝ), (∀ x, ¬ B x x) → log (Fintype.card Q) ≤ 4 * log n ^ 2 → 0 < Δ →
    ε₀ * log n ^ 2 ≤ log Δ → Δ ≤ 2 * Fintype.card Q →
    (∀ x, |((univ.filter fun y => (by classical exact decide (B x y)) = true).card : ℝ) - Δ| ≤ Δ / n) →
    (∀ y, |((univ.filter fun x => (by classical exact decide (B x y)) = true).card : ℝ) - Δ| ≤ Δ / n) →
    (∀ S T : Finset Q, S.card + T.card ≤ Fintype.card Q → Δ * (S.card + T.card) ≤ 6 * bdry (ind B) S T) →
    ∃ μ : Equiv.Perm Q → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧ (∀ σ, μ σ ≠ 0 → IsCircuit σ ∧ ∀ x, B x (σ x)) ∧
      ∀ x y, B x y → |marg μ x y - 1 / Δ| ≤ 1 / (√n * Δ) := by
  classical
  set K : ℕ := ⌈40 / ε₀⌉₊ with hK
  obtain ⟨n₁, h1⟩ := law_of_good (K := K) hε
  have ev : ∀ᶠ x : ℝ in Filter.atTop, 32 * log x ^ 2 ≤ x / 1000000 := by
    have := (isLittleO_pow_log_id_atTop (n := 2)).bound (show (0:ℝ) < 1 / 32000000 by norm_num)
    filter_upwards [this, Filter.eventually_ge_atTop 0] with x hx h0
    simp only [norm_eq_abs, id, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg (log x))] at hx
    linarith
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually ev)
  refine ⟨max n₁ (max n₂ (max 1000000 ⌈exp (2 / ε₀)⌉₊)), fun n hn Q _ _ B Δ irr hu hΔ hΔ1 hΔ2 row col hexp => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hn
  have N1 : (1000000 : ℝ) ≤ n := by exact_mod_cast hn3
  have N0 : (0 : ℝ) < n := by linarith
  have l1 : 1 ≤ log n := by
    rw [le_log_iff_exp_le N0]; linarith [exp_one_lt_d9]
  have l2 : 2 / ε₀ ≤ log n := (le_log_iff_exp_le N0).2 ((Nat.le_ceil _).trans (by exact_mod_cast hn4))
  have l3 : 2 ≤ log n * ε₀ := (div_le_iff₀ hε).1 l2
  have a1 := hn₂ n hn2
  set s := √(n:ℝ) with hs
  have s2 : s ^ 2 = n := sq_sqrt N0.le
  have s1 : 1000 ≤ s := le_sqrt_of_sq_le (by linarith)
  set u := Fintype.card Q
  have q0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hnΔ : (n:ℝ) ^ 2 ≤ Δ := by
    rw [← log_le_log_iff q0 hΔ, log_pow]; push_cast; nlinarith
  have u3 : (n:ℝ) ^ 2 ≤ 2 * u := hnΔ.trans hΔ2
  have u4 : (1000 : ℝ) ≤ u := by nlinarith
  have hu2 : 2 ≤ u := by have : (2:ℝ) ≤ u := by linarith
                         exact_mod_cast this
  set p := (n:ℝ) ^ 2 / Δ with hp
  have p0 : 0 < p := by positivity
  have p1 : p ≤ 1 := (div_le_one hΔ).2 hnΔ
  have pq : p * Δ = (n:ℝ) ^ 2 := by rw [hp]; field_simp
  set δ₁ := 1 / (1000 * s) with hδ₁
  have s0 : 0 < s := by linarith
  have δpos : 0 < δ₁ := by positivity
  have δsq : δ₁ ^ 2 * (n:ℝ) ^ 2 = n / 1000000 := by rw [hδ₁, ← s2]; field_simp; norm_num
  have δle : δ₁ ≤ 1 / 1000000 := by
    rw [hδ₁]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have δn : Δ / n ≤ δ₁ * Δ := by
    rw [div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hΔ.le
    rw [hδ₁]; refine one_div_le_one_div_of_le (by positivity) ?_
    rw [← s2]; nlinarith
  set N₀ := √Δ / (n:ℝ) ^ 2 with hN₀
  have rΔ : 0 < √Δ := sqrt_pos.2 hΔ
  have N₀0 : 0 < N₀ := by positivity
  have Np : N₀ * p = 1 / √Δ := by
    rw [hN₀, hp]; field_simp; rw [sq_sqrt hΔ.le]
  have Δ1 : 1 ≤ Δ := by nlinarith
  have good := prob_good B hu2 hΔ p0 p1 δpos.le (by linarith) (K := K) (N₀ := N₀) (fun x => (row x).trans δn)
    (fun y => (col y).trans δn) hexp (by rw [pq, δsq]; linarith) (by rw [pq]; nlinarith) N₀0
    (by
      rw [Np, one_div_one_div, log_sqrt hΔ.le]
      have k1 : 40 ≤ K * ε₀ := (div_le_iff₀ hε).1 (Nat.le_ceil _)
      have k2 : (0:ℝ) ≤ K := Nat.cast_nonneg _
      have k3 : (K:ℝ) * (ε₀ * log n ^ 2) ≤ K * log Δ := mul_le_mul_of_nonneg_left hΔ1 k2
      have k4 : 40 * log n ^ 2 ≤ K * ε₀ * log n ^ 2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg _)
      have k5 : 1 ≤ log n ^ 2 := one_le_pow₀ l1
      nlinarith)
    (by rw [Np, div_le_one rΔ]; exact one_le_sqrt.2 Δ1)
  rw [pq] at good
  set P := coins (Q × Q) p p0.le p1 with hP
  let G : P.Outcome → Prop := fun ω => Good (sub B ω) ((n:ℝ) ^ 2) (5 * δ₁) (1 / 12) N₀ K
  have compl : P.prob G + P.prob (fun ω => ¬ G ω) = 1 := by
    rw [P.prob_eq, P.prob_eq, ← sum_add_distrib, ← P.sum_weight]
    exact sum_congr rfl fun ω _ => by by_cases h : G ω <;> simp [h]
  set β := P.prob (fun ω => ¬ G ω) with hβ
  have β0 : 0 ≤ β := P.prob_nonneg _
  have β1 : β ≤ p / n := by
    refine good.trans ?_
    have u0 : (0:ℝ) < u := by linarith
    rw [hp, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (12:ℝ) * (Δ * n) ≤ 24 * u * n := by nlinarith
    refine this.trans ?_
    have h3 : (24:ℝ) * n ≤ (n:ℝ) ^ 2 := by nlinarith
    calc (24:ℝ) * u * n = u * (24 * n) := by ring
      _ ≤ u * (n:ℝ) ^ 2 := mul_le_mul_of_nonneg_left h3 u0.le
      _ ≤ (n:ℝ) ^ 2 * (u:ℝ) ^ 3 := by
        rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ q0.le
        nlinarith [mul_pos u0 u0]
  have β2 : β ≤ 1 / n := β1.trans (div_le_div_of_nonneg_right p1 N0.le)
  have n3 : 1 / (n:ℝ) ≤ 1 / 1000000 := one_div_le_one_div_of_le (by norm_num) N1
  have Gpos : 0 < P.prob G := by linarith
  have hlaw : ∀ ω, G ω → _ := fun ω hω => h1 n hn1 Q (sub B ω) (5 * δ₁) N₀ (fun x h => irr x h.1) (by linarith) (by linarith)
    hu (by
      rw [hN₀, log_div rΔ.ne' q0.ne', log_sqrt hΔ.le, log_pow]; push_cast; linarith) N₀0 hω
  let W : P.Outcome → Q → Q → ℝ := fun ω => if h : G ω then (hlaw ω h).choose else 0
  let ν : P.Outcome → Equiv.Perm Q → ℝ := fun ω => if h : G ω then (hlaw ω h).choose_spec.choose else 0
  have hW : ∀ ω (h : G ω), _ := fun ω h => (hlaw ω h).choose_spec.choose_spec
  have hWν : ∀ ω (h : G ω), W ω = (hlaw ω h).choose ∧ ν ω = (hlaw ω h).choose_spec.choose := fun ω h => by
    simp only [W, ν, h, dif_pos, and_self]
  obtain ⟨μ, m1, m2, m3, m4⟩ := average_law P G Gpos B W ν (fun ω h => by
    obtain ⟨e1, e2⟩ := hWν ω h
    obtain ⟨-, c1, c2, c3, c4⟩ := hW ω h
    rw [e1, e2]
    exact ⟨c1, c2, fun σ hσ => ⟨(c3 σ hσ).1, fun x => ((c3 σ hσ).2 x).1⟩, c4⟩)
  refine ⟨μ, m1, m2, m3, fun x y hxy => ?_⟩
  rw [m4]
  obtain ⟨η, hη⟩ : ∃ η, η = 12 * (5 * δ₁) := ⟨_, rfl⟩
  have ηs : η = 6 / 100 / s := by rw [hη, hδ₁]; field_simp; norm_num
  have η0 : 0 ≤ η := by rw [hη]; positivity
  have η1 : η ≤ 1 / 2 := by linarith
  have iω : ∀ ω : Q × Q → Bool, ind (sub B ω) x y = if ω (x, y) = true then 1 else 0 := fun ω => by
    simp [ind, sub, hxy]
  have bd : ∀ ω : Q × Q → Bool, G ω → (1 - η) / (n:ℝ) ^ 2 * (if ω (x, y) = true then 1 else 0) ≤ W ω x y ∧
      W ω x y ≤ (1 + η) / (n:ℝ) ^ 2 * (if ω (x, y) = true then 1 else 0) := fun ω h => by
    have := (hW ω h).1 x y
    rw [← (hWν ω h).1, ← hη] at this
    exact ⟨le_trans (le_of_eq (congrArg _ (iω ω).symm)) this.1, this.2.trans (le_of_eq (congrArg _ (iω ω)))⟩
  have coin := sum_coin (Q × Q) p0.le p1 (x, y)
  have w0 := P.weight_nonneg
  set Sg := ∑ ω, (if G ω then P.weight ω * W ω x y else 0) with hSg
  have up : Sg ≤ (1 + η) / (n:ℝ) ^ 2 * p := by
    rw [← coin, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    split_ifs with h h' h'
    · have := (bd ω h).2
      rw [if_pos h'] at this
      exact (mul_le_mul_of_nonneg_left this (w0 ω)).trans (le_of_eq (by ring))
    · have := (bd ω h).2
      rw [if_neg h'] at this
      exact (mul_le_mul_of_nonneg_left this (w0 ω)).trans (le_of_eq (by ring))
    · exact mul_nonneg (by positivity) (mul_nonneg (w0 ω) zero_le_one)
    · simp
  have dn : (1 - η) / (n:ℝ) ^ 2 * (p - β) ≤ Sg := by
    have h0 : 0 ≤ (1 - η) / (n:ℝ) ^ 2 := div_nonneg (by linarith) q0.le
    have e2 : p - β = ∑ ω : Q × Q → Bool, (P.weight ω * (if ω (x, y) = true then 1 else 0) - if ¬ G ω then P.weight ω else 0) :=
      ((sum_sub_distrib _ _).trans (congrArg₂ _ coin (P.prob_eq _).symm)).symm
    rw [e2, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    by_cases h : G ω
    · simp only [h, not_true_eq_false, if_false, if_true, sub_zero]
      have := (bd ω h).1
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left this (w0 ω))
    · simp only [h, not_false_eq_true, if_false, if_true]
      refine mul_nonpos_of_nonneg_of_nonpos h0 ?_
      have : P.weight ω * (if ω (x, y) = true then (1:ℝ) else 0) ≤ P.weight ω := by
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]; exact w0 ω
      exact sub_nonpos.2 this
  have pn : p / (n:ℝ) ^ 2 = 1 / Δ := by rw [hp]; field_simp
  have up' : Sg ≤ (1 + η) / Δ := up.trans (le_of_eq (by rw [div_mul_eq_mul_div, mul_div_assoc, pn]; ring))
  have dn' : (1 - η) * (1 - 1 / n) / Δ ≤ Sg := by
    refine le_trans ?_ dn
    have : (1 - η) / (n:ℝ) ^ 2 * (p * (1 - 1 / n)) = (1 - η) * (1 - 1 / n) / Δ := by
      rw [show (1 - η) / (n:ℝ) ^ 2 * (p * (1 - 1 / n)) = (1 - η) * (1 - 1 / n) * (p / (n:ℝ) ^ 2) by ring, pn]; ring
    rw [← this]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) q0.le)
    have : p * (1 - 1 / n) = p - p / n := by ring
    linarith
  have G1 : 1 - 1 / n ≤ P.prob G := by linarith
  have G2 : P.prob G ≤ 1 := by linarith
  have sn : 1 / (n:ℝ) ≤ 1 / 1000 / s := by
    rw [div_div]; refine one_div_le_one_div_of_le (by positivity) ?_
    rw [← s2]; nlinarith
  have goal : ∀ t : ℝ, |t - 1| ≤ 1 / s → |t / Δ - 1 / Δ| ≤ 1 / (s * Δ) := fun t ht => by
    rw [← sub_div, abs_div, abs_of_pos hΔ, ← div_div]
    exact div_le_div_of_nonneg_right ht hΔ.le
  have e : Sg / P.prob G = (Sg * Δ / P.prob G) / Δ := by field_simp
  rw [e]
  refine goal _ ?_
  have x1 : Sg * Δ ≤ 1 + η := (le_div_iff₀ hΔ).1 up'
  have x2 : (1 - η) * (1 - 1 / n) ≤ Sg * Δ := (div_le_iff₀ hΔ).1 dn'
  have t0 : 0 < 1 / s := by positivity
  have t1 : 1 / s ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) s1
  have η' : η = 6 / 100 * (1 / s) := by rw [ηs]; ring
  have sn' : 1 / (n:ℝ) ≤ 1 / 1000 * (1 / s) := sn.trans (le_of_eq (by ring))
  have nn0 : 0 < 1 / (n:ℝ) := by positivity
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ Gpos]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ Gpos]
    nlinarith

end Correct
end Jackson
