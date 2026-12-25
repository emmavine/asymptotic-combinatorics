module

public import IndepPos.Weights
public import Ruskey.TwoCases
public import ArcMarginals.Realization.Theorem

/-!
# The matrix of the exact weights satisfies the hypotheses of the realization theorem
-/

@[expose] public section

namespace IndepPos

open Finset Realization

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Setup

/-- The truncated family, as a type. -/
abbrev Om (s : Setup V) : Type := {S : Finset V // S ∈ s.Γ}

/-- Matrix of the weights. -/
noncomputable def mat (s : Setup V) (W : Finset V → V → ℝ) (S T : s.Om) : ℝ :=
  ∑ x, if tog x S.1 = T.1 then W S.1 x else 0

variable {s : Setup V} {μ τ : ℝ} {ζ : Finset V → ℝ} {W : Finset V → V → ℝ}

lemma mat_tog {S T : s.Om} {x : V} (h : tog x S.1 = T.1) : s.mat W S T = W S.1 x := by
  unfold mat
  rw [sum_eq_single x, if_pos h]
  · intro y _ hy
    exact if_neg fun hc => hy (tog_inj (hc.trans h.symm))
  · simp

lemma mat_ne {S T : s.Om} (h : s.mat W S T ≠ 0) : ∃ x, tog x S.1 = T.1 ∧ W S.1 x ≠ 0 := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hc : tog x S.1 = T.1
  · rw [if_pos hc] at hx; exact ⟨x, hc, hx⟩
  · rw [if_neg hc] at hx; exact absurd rfl hx

namespace Weights

variable (hW : s.Weights μ τ ζ W)
include hW

lemma mat_symm (S T : s.Om) : s.mat W S T = s.mat W T S := by
  unfold mat
  refine sum_congr rfl fun x _ => ?_
  have : tog x S.1 = T.1 ↔ tog x T.1 = S.1 :=
    ⟨fun h => by rw [← h, tog_tog], fun h => by rw [← h, tog_tog]⟩
  by_cases h : tog x S.1 = T.1
  · rw [if_pos h, if_pos (this.1 h), ← h, hW.symm]
  · rw [if_neg h, if_neg fun hc => h (this.2 hc)]

lemma mat_nonneg (S T : s.Om) : 0 ≤ s.mat W S T :=
  sum_nonneg fun x _ => by split_ifs; exacts [hW.nonneg _ _, le_rfl]

lemma mat_sum (φ : Finset V → ℝ) (S : s.Om) :
    ∑ T : s.Om, s.mat W S T * φ T.1 = ∑ x, W S.1 x * φ (tog x S.1) := by
  unfold mat
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : W S.1 x = 0
  · rw [h, zero_mul]; exact sum_eq_zero fun T _ => by split_ifs <;> simp
  · have hx := (hW.supp _ _ h).2
    rw [sum_eq_single (⟨tog x S.1, hx⟩ : s.Om)]
    · rw [if_pos rfl]
    · intro T _ hT
      rw [if_neg fun hc => hT (Subtype.ext hc.symm), zero_mul]
    · simp

lemma mat_row (S : s.Om) : ∑ T, s.mat W S T = 1 - ζ S.1 := by
  have := hW.mat_sum (fun _ => 1) S
  simp only [mul_one] at this
  rw [this, hW.row _ S.2]

lemma mat_le (hμ : 0 ≤ μ) (S T : s.Om) : s.mat W S T ≤ μ := by
  by_cases h : s.mat W S T = 0
  · rw [h]; exact hμ
  · obtain ⟨x, hx, -⟩ := mat_ne h
    rw [mat_tog hx]; exact hW.le _ _

lemma mat_floor (S T : s.Om) (h : s.mat W S T ≠ 0) : τ ≤ s.mat W S T := by
  obtain ⟨x, hx, hx'⟩ := mat_ne h
  rw [mat_tog hx]; exact hW.floor _ _ hx'

lemma mat_poincare {K : ℝ} (hK : 0 ≤ K) (hV : 0 < Fintype.card V) (hgap : s.GammaGap K) (F : s.Om → ℝ) :
    ∃ c : ℝ, ∑ S, (F S - c) ^ 2 ≤
      2 * (Fintype.card V : ℝ) ^ 2 * K * ∑ S, ∑ T, s.mat W S T * (F S - F T) ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  set f : Finset V → ℝ := fun S => if h : S ∈ s.Γ then F ⟨S, h⟩ else 0 with hf
  have hfF : ∀ S : s.Om, f S.1 = F S := fun S => by simp only [hf]; rw [dif_pos S.2]
  obtain ⟨c, hc⟩ := hgap f
  refine ⟨c, ?_⟩
  have e1 : ∑ S : s.Om, (F S - c) ^ 2 = ∑ S ∈ s.Γ, (f S - c) ^ 2 := by
    rw [← sum_coe_sort s.Γ fun S => (f S - c) ^ 2]
    exact sum_congr rfl fun S _ => by rw [hfF]
  have e2 : ∑ S : s.Om, ∑ T, s.mat W S T * (F S - F T) ^ 2 = ∑ S ∈ s.Γ, ∑ x, W S x * (f S - f (tog x S)) ^ 2 := by
    rw [← sum_coe_sort s.Γ fun S => ∑ x, W S x * (f S - f (tog x S)) ^ 2]
    refine sum_congr rfl fun S _ => ?_
    rw [← hW.mat_sum (fun T => (f S.1 - f T) ^ 2) S]
    exact sum_congr rfl fun T _ => by rw [hfF, hfF]
  rw [e1, e2]
  refine hc.trans ?_
  rw [show 2 * (Fintype.card V : ℝ) ^ 2 * K * ∑ S ∈ s.Γ, ∑ x, W S x * (f S - f (tog x S)) ^ 2 =
    K * (2 * (Fintype.card V : ℝ) ^ 2 * ∑ S ∈ s.Γ, ∑ x, W S x * (f S - f (tog x S)) ^ 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hK
  unfold EΓ
  rw [mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · have h1 := hW.est S hS x h
    rw [div_le_iff₀ (by positivity)] at h1
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (f S - f (tog x S)))
    linarith
  · exact mul_nonneg (by positivity) (mul_nonneg (hW.nonneg _ _) (sq_nonneg _))

omit hW in
/-- Degeneracy. -/
lemma mat_degenerate (U : Finset s.Om) (hU : U.Nonempty) :
    ∃ v ∈ U, ((U.filter fun y => s.mat W v y ≠ 0).card : ℝ) ≤ Real.logb 2 U.card := by
  classical
  set e := Fintype.equivFin V with he
  set c : s.Om → Fin (Fintype.card V) → Bool := fun S i => decide (e.symm i ∈ S.1) with hc
  have hci : Function.Injective c := by
    intro S T h
    apply Subtype.ext
    ext a
    have := congrFun h (e a)
    simpa [hc] using this
  obtain ⟨w, hw, hwd⟩ := Applications.Products.hamming_degenerate (α := fun _ : Fin (Fintype.card V) => Bool) (b := 2)
    (by norm_num) (fun i => by simp) (U.image c) (hU.image c)
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  refine ⟨v, hv, ?_⟩
  rw [card_image_of_injective _ hci] at hwd
  norm_num at hwd
  refine le_trans ?_ hwd
  have h1 : (U.filter fun y => s.mat W v y ≠ 0).image c ⊆ (U.image c).filter fun y =>
      Applications.Products.Hamming (α := fun _ : Fin (Fintype.card V) => Bool) (c v) y := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    obtain ⟨x, hx, -⟩ := mat_ne hy2
    refine mem_filter.2 ⟨mem_image_of_mem c hy1, e x, ?_, fun j hj => ?_⟩
    · simp only [hc, Equiv.symm_apply_apply, ← hx, ne_eq, decide_eq_decide, mem_tog]
      tauto
    · simp only [hc, ← hx, decide_eq_decide]
      exact mem_tog_of_ne fun h => hj (by rw [← h]; simp)
  have h2 := card_le_card h1
  rw [card_image_of_injective _ hci] at h2
  exact_mod_cast h2

lemma mat_localNorm (hμ : 0 < μ) (hζ : ∀ S, 0 ≤ ζ S) {Q : ℝ} (hQ : 2 ≤ Q) (S' T' : Finset s.Om)
    (hcard : ((S'.card : ℝ) + T'.card) ≤ Q) :
    LocalNormLE (s.mat W) S' T' (4 * Real.sqrt (μ * Real.logb 2 Q)) := by
  have hlog : 1 ≤ Real.logb 2 Q := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; exact hQ
  refine Ruskey.localNorm_of_degenerate_wt (s.mat W) hW.mat_symm (fun S => ?_) hW.mat_nonneg hμ (hW.mat_le hμ.le)
    (by linarith) S' T' (fun S => ?_) fun U hU hne => ?_
  · by_contra hc
    obtain ⟨x, hx, -⟩ := mat_ne hc
    exact tog_ne x _ hx
  · refine (sum_le_univ_sum_of_nonneg fun y => hW.mat_nonneg S y).trans ?_
    rw [hW.mat_row]; linarith [hζ S.1]
  · obtain ⟨v, hv, hvd⟩ := mat_degenerate (W := W) U hne
    refine ⟨v, hv, le_trans hvd ?_⟩
    have h1 : (0 : ℝ) < U.card := by exact_mod_cast hne.card_pos
    refine Real.logb_le_logb_of_le one_lt_two h1 (le_trans ?_ hcard)
    exact_mod_cast (card_le_card hU).trans (card_union_le _ _)

end Weights

omit [Fintype V] in
lemma chi_step {S T : Finset V} {x : V} (h : tog x S = T) : chi T = -chi S := by rw [← h, chi_tog]

lemma card_Om (s : Setup V) : (Fintype.card s.Om : ℝ) ≤ 2 ^ Fintype.card V := by
  have : Fintype.card s.Om ≤ 2 ^ Fintype.card V := by
    rw [Fintype.card_coe]; exact (card_le_univ _).trans_eq (Fintype.card_finset)
  exact_mod_cast this

lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

/-! ## The two circuits -/

/-- **Balanced case.** -/
theorem circuit_balanced (B d : ℕ) (hB : 1 ≤ B) (hd : 7 ≤ d) : ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (s : Setup V) (W : Finset V → V → ℝ) (K μ : ℝ), n₀ ≤ Fintype.card V → 0 ≤ K → K ≤ (Fintype.card V : ℝ) ^ B →
    s.GammaGap K → 0 < μ → μ ≤ 2 * (Fintype.card V : ℝ) ^ (-(2 / 5) : ℝ) →
    s.Weights μ (1 / (Fintype.card V : ℝ) ^ d) (fun _ => 0) W →
    ∃ σ : Equiv.Perm s.Om, IsCircuit σ ∧ ∀ S, s.mat W S (σ S) ≠ 0 := by
  classical
  choose nn hnn using Ruskey.threshold (a := 2 / 5) (by norm_num) (by norm_num)
  obtain ⟨n₁, H⟩ := exists_circuit_of_marginals (marginals_of_realization realization) (2 / 5 / 3) (B + 3 : ℕ) d
    (by norm_num) (by norm_num) (by push_cast; linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)])
    (by exact_mod_cast (by omega : 1 ≤ d)) nn
  refine ⟨max 4 n₁, fun V _ _ s W K μ hn hK hKB hgap hμ hμ1 hW => ?_⟩
  set N := Fintype.card V with hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hn
  have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  refine H N ((le_max_right _ _).trans hn) s.Om (s.mat W) 2 (Ruskey.sgnCls fun S => chi S.1)
    (Ruskey.admissible_two (by omega) (by exact_mod_cast (by omega : 1 ≤ d)) hW.mat_nonneg hW.mat_symm
      (fun S => by rw [hW.mat_row, sub_zero]) (fun S T h => ?_) ?_ (fun F => ?_) (fun S T h => ?_)
      fun C hC S' T' hS' hT' => ?_)
  · obtain ⟨x, hx, -⟩ := mat_ne h
    exact Ruskey.sgnCls_step (fun S => chi_cases S.1) (chi_step hx)
  · refine (card_Om s).trans ((two_pow_le_exp _).trans (Real.exp_le_exp.2 ?_))
    rw [Real.rpow_natCast]; exact le_self_pow₀ hN1 (by omega)
  · obtain ⟨c, hc⟩ := hW.mat_poincare hK (by omega) hgap F
    refine ⟨c, ?_⟩
    set E := ∑ S, ∑ T, s.mat W S T * (F S - F T) ^ 2
    have hE : 0 ≤ E := sum_nonneg fun S _ => sum_nonneg fun T _ => mul_nonneg (hW.mat_nonneg _ _) (sq_nonneg _)
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast, inv_mul_le_iff₀ (by positivity)]
    refine hc.trans ?_
    have h1 : 2 * (N : ℝ) ^ 2 * K ≤ 2 * (N : ℝ) ^ 2 * N ^ B := mul_le_mul_of_nonneg_left hKB (by positivity)
    have h2 : 2 * (N : ℝ) ^ 2 * N ^ B ≤ N ^ (B + 3) / 2 := by
      have : (N : ℝ) ^ (B + 3) = N ^ 2 * N ^ B * N := by ring
      rw [this]
      have : 0 < (N : ℝ) ^ 2 * N ^ B := by positivity
      nlinarith
    calc _ ≤ (N : ℝ) ^ (B + 3) / 2 * E := mul_le_mul_of_nonneg_right (h1.trans h2) hE
      _ = _ := by ring
  · refine le_trans (le_of_eq ?_) (hW.mat_floor S T h)
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast, one_div]
  · have hp : (1 : ℝ) ≤ (N : ℝ) ^ C := one_le_pow₀ hN1
    refine Ruskey.localNorm_mono (hW.mat_localNorm hμ (fun _ => le_rfl) (by linarith : (2 : ℝ) ≤ 2 * (N : ℝ) ^ C) S' T'
      (by linarith)) ?_
    have hlog : 0 ≤ Real.logb 2 (2 * (N : ℝ) ^ C) := Real.logb_nonneg one_lt_two (by linarith)
    have h5 := hnn C N hC
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h6 : 0 ≤ (N : ℝ) ^ (-7 : ℝ) := by positivity
    have h7 := mul_le_mul_of_nonneg_right hμ1 hlog
    have h8 : 0 ≤ μ * Real.logb 2 (2 * (N : ℝ) ^ C) := by positivity
    linarith

/-- **Difference one.** `ζ` is the weight of the edges to a new vertex. -/
theorem circuit_gapOne (B d : ℕ) (hB : 1 ≤ B) (hd : 7 ≤ d) : ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (s : Setup V) (W : Finset V → V → ℝ) (K μ : ℝ) (ζ : Finset V → ℝ) (ε : ℝ),
    n₀ ≤ Fintype.card V → 0 ≤ K → K ≤ (Fintype.card V : ℝ) ^ B →
    s.GammaGap K → 0 < μ → μ ≤ 2 * (Fintype.card V : ℝ) ^ (-(2 / 5) : ℝ) →
    (ε = 1 ∨ ε = -1) → (∀ S, ζ S ≠ 0 → ζ S = 1 / (Fintype.card V : ℝ) ^ d ∧ chi S = ε) → ∑ S ∈ s.Γ, ζ S = 1 →
    s.Weights μ (1 / (Fintype.card V : ℝ) ^ d) ζ W →
    ∃ σ : Equiv.Perm (Option s.Om), IsCircuit σ ∧ ∀ S T, σ (some S) = some T → s.mat W S T ≠ 0 := by
  classical
  choose nn hnn using Ruskey.threshold (a := 2 / 5) (by norm_num) (by norm_num)
  obtain ⟨n₁, H⟩ := exists_circuit_of_marginals (marginals_of_realization realization) (2 / 5 / 3) (B + 4 : ℕ)
    (d + 1 : ℕ) (by norm_num) (by norm_num) (by push_cast; linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)])
    (by exact_mod_cast (by omega : 1 ≤ d + 1)) nn
  refine ⟨max 16 n₁, fun V _ _ s W K μ ζ ε hn hK hKB hgap hμ hμ1 hε hζ hζ1 hW => ?_⟩
  set N := Fintype.card V with hN
  have hN4 : 16 ≤ N := (le_max_left _ _).trans hn
  have hN4' : (16 : ℝ) ≤ N := by exact_mod_cast hN4
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  set β : ℝ := 1 / (N : ℝ) ^ d with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by positivity)]; exact one_le_pow₀ hN1
  set b : s.Om → ℝ := fun S => ζ S.1 with hb
  have hbv : ∀ S, b S ≠ 0 → b S = β := fun S h => (hζ S.1 h).1
  have hζ0 : ∀ S, 0 ≤ ζ S := fun S => by
    by_cases h : ζ S = 0
    · rw [h]
    · rw [(hζ S h).1]; exact hβ0.le
  have hb0 : ∀ S, 0 ≤ b S := fun S => hζ0 S.1
  have hbβ : ∀ S, b S ≤ β := fun S => by
    by_cases h : b S = 0
    · rw [h]; exact hβ0.le
    · rw [hbv S h]
  have hbs : ∑ S, b S = 1 := by rw [← hζ1]; exact sum_coe_sort s.Γ ζ
  set χ : s.Om → ℝ := fun S => ε * chi S.1 with hχ
  have hχc : ∀ S, χ S = 1 ∨ χ S = -1 := fun S => by
    rcases hε with h | h <;> rcases chi_cases S.1 with h' | h' <;> simp only [hχ, h, h'] <;> norm_num
  set cls : Option s.Om → ZMod 2 := fun o => o.elim 1 (Ruskey.sgnCls χ) with hcls
  have hc1 : ∀ S, b S ≠ 0 → Ruskey.sgnCls χ S = 0 := fun S hS => by
    refine if_pos ?_
    simp only [hχ]; rw [(hζ S.1 hS).2]
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hbN : ∀ S, b S ≠ 0 → (N : ℝ) ^ (-((d + 1 : ℕ) : ℝ)) ≤ b S := fun S hS => by
    rw [hbv S hS, Real.rpow_neg hN0.le, Real.rpow_natCast, hβ, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 (by omega))
  suffices hadm : Admissible (2 / 5 / 3) (B + 4 : ℕ) (d + 1 : ℕ) nn N (Ruskey.addVertex (s.mat W) b) 2 cls by
    obtain ⟨σ, hσ, hσs⟩ := H N ((le_max_right _ _).trans hn) (Option s.Om) (Ruskey.addVertex (s.mat W) b) 2 cls hadm
    refine ⟨σ, hσ, fun S T h => ?_⟩
    have := hσs (some S)
    rwa [h] at this
  refine Ruskey.admissible_two (by omega) (by exact_mod_cast (by omega : 1 ≤ d + 1)) ?_ ?_ ?_ ?_ ?_ (fun F => ?_) ?_
      fun C hC S' T' hS' hT' => ?_
  · rintro (_ | S) (_ | T)
    exacts [le_rfl, hb0 T, hb0 S, hW.mat_nonneg S T]
  · rintro (_ | S) (_ | T)
    exacts [rfl, rfl, rfl, hW.mat_symm S T]
  · rintro (_ | S)
    · rw [Fintype.sum_option]; simp only [Ruskey.addVertex]; rw [hbs, zero_add]
    · rw [Fintype.sum_option]; simp only [Ruskey.addVertex]; rw [hW.mat_row]; simp only [hb]; ring
  · rintro (_ | S) (_ | T) h
    · exact absurd rfl h
    · change Ruskey.sgnCls χ T = 1 + 1
      rw [hc1 T h]; rfl
    · change 1 = Ruskey.sgnCls χ S + 1
      rw [hc1 S h]; rfl
    · obtain ⟨x, hx, -⟩ := mat_ne h
      refine Ruskey.sgnCls_step hχc ?_
      simp only [hχ]; rw [chi_step hx]; ring
  · rw [Fintype.card_option]; push_cast
    have h1 : (2 : ℝ) ^ N + 1 ≤ 2 ^ (N + 1) := by
      rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two; linarith
    refine (add_le_add_left (card_Om s) 1).trans (h1.trans ((two_pow_le_exp _).trans (Real.exp_le_exp.2 ?_)))
    rw [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have h2 : (N : ℝ) ^ 2 ≤ N ^ (d + 1) := pow_le_pow_right₀ hN1 (by omega)
    push_cast; nlinarith
  · obtain ⟨c, hc⟩ := hW.mat_poincare hK (by omega) hgap fun S => F (some S)
    refine ⟨c, ?_⟩
    set E := ∑ S, ∑ T, s.mat W S T * (F (some S) - F (some T)) ^ 2 with hE
    set VV := ∑ S, (F (some S) - c) ^ 2 with hVV
    set U := ∑ S, b S * (F none - F (some S)) ^ 2 with hU
    have hV0 : 0 ≤ VV := sum_nonneg fun _ _ => sq_nonneg _
    have hU0 : 0 ≤ U := sum_nonneg fun S _ => mul_nonneg (hb0 S) (sq_nonneg _)
    have hE0 : 0 ≤ E := sum_nonneg fun S _ => sum_nonneg fun T _ => mul_nonneg (hW.mat_nonneg _ _) (sq_nonneg _)
    have e1 : ∑ x, ∑ y, Ruskey.addVertex (s.mat W) b x y * (F x - F y) ^ 2 = E + 2 * U := by
      rw [Fintype.sum_option]
      simp only [Fintype.sum_option, Ruskey.addVertex, sum_add_distrib]
      have : ∑ S, b S * (F (some S) - F none) ^ 2 = U := sum_congr rfl fun S _ => by ring
      rw [this]; ring
    have h1 : (F none - c) ^ 2 ≤ 2 * U + 2 * VV := by
      calc (F none - c) ^ 2 = ∑ S, b S * (F none - c) ^ 2 := by rw [← sum_mul, hbs, one_mul]
        _ ≤ ∑ S, (2 * (b S * (F none - F (some S)) ^ 2) + 2 * (F (some S) - c) ^ 2) := by
          refine sum_le_sum fun S _ => ?_
          have k1 : (F none - c) ^ 2 ≤ 2 * (F none - F (some S)) ^ 2 + 2 * (F (some S) - c) ^ 2 := by
            nlinarith [sq_nonneg ((F none - F (some S)) - (F (some S) - c))]
          have k2 := mul_le_mul_of_nonneg_left k1 (hb0 S)
          have k3 : b S * (F (some S) - c) ^ 2 ≤ (F (some S) - c) ^ 2 :=
            mul_le_of_le_one_left (sq_nonneg _) ((hbβ S).trans hβ1)
          linarith
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    rw [e1, Fintype.sum_option, Real.rpow_neg hN0.le, Real.rpow_natCast, inv_mul_le_iff₀ (by positivity)]
    have h2 : VV ≤ 2 * (N : ℝ) ^ 2 * N ^ B * E :=
      hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKB (by positivity)) hE0)
    have h3 : (N : ℝ) ^ (B + 4) = N ^ 2 * N ^ B * N ^ 2 := by ring
    set A := (N : ℝ) ^ 2 * N ^ B with hA
    have hA1 : 1 ≤ A := by
      rw [hA]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) (one_le_pow₀ hN1)
    have h4 : (256 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    rw [h3]
    have h5 : 256 * A ≤ A * (N : ℝ) ^ 2 := by nlinarith
    have h6 : 256 * A * ((E + 2 * U) / 2) ≤ A * (N : ℝ) ^ 2 * ((E + 2 * U) / 2) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    have h7 : 2 * (N : ℝ) ^ 2 * N ^ B * E = 2 * (A * E) := by rw [hA]; ring
    rw [h7] at h2
    have h8 : 0 ≤ A * E := by positivity
    have h9 : U ≤ A * U := by nlinarith
    change (F none - c) ^ 2 + VV ≤ _
    nlinarith
  · rintro (_ | S) (_ | T) h
    · exact absurd rfl h
    · exact hbN T h
    · exact hbN S h
    · refine le_trans ?_ (hW.mat_floor S T h)
      rw [Real.rpow_neg hN0.le, Real.rpow_natCast, hβ, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 (by omega))
  · have hp : (1 : ℝ) ≤ (N : ℝ) ^ C := one_le_pow₀ hN1
    have hcard : ∀ U : Finset (Option s.Om), ((univ.filter fun x => some x ∈ U).card : ℝ) ≤ U.card := fun U => by
      have : (univ.filter fun x : s.Om => some x ∈ U).card ≤ U.card :=
        card_le_card_of_injOn some (fun x hx => by simpa using hx) fun x _ y _ h => Option.some.inj h
      exact_mod_cast this
    have hloc := hW.mat_localNorm hμ hζ0 (by linarith : (2 : ℝ) ≤ 2 * (N : ℝ) ^ C)
      (univ.filter fun x => some x ∈ S') (univ.filter fun x => some x ∈ T') (by linarith [hcard S', hcard T'])
    have hb2 : ∑ S, b S ^ 2 ≤ β := by
      calc ∑ S, b S ^ 2 ≤ ∑ S, β * b S := sum_le_sum fun S _ => by
            rw [pow_two]; exact mul_le_mul_of_nonneg_right (hbβ S) (hb0 S)
        _ = β := by rw [← mul_sum, hbs, mul_one]
    refine Ruskey.addVertex_localNorm hb2 S' T' hloc ?_
    have hlog : 0 ≤ Real.logb 2 (2 * (N : ℝ) ^ C) := Real.logb_nonneg one_lt_two (by linarith)
    have h5 := hnn C N hC
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h7 := mul_le_mul_of_nonneg_right hμ1 hlog
    have h8 : β ≤ (N : ℝ) ^ (-7 : ℝ) := by
      rw [hβ, Real.rpow_neg hN0.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 hd)
    linarith

end Setup

end IndepPos
