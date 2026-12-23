module

public import RuskeySavage.Statements.Selection
public import RuskeySavage.Basic.Asymptotics

@[expose] public section

/-!
# The unresolved vertices are sparse

`ToolLate` bounds the probability that some ball contains many unresolved vertices ("late doubles"), with
`u_n(H, p) = 2^{n+1} e^{-n²} + 2 n^p e^{-L₀}` and `L₀ = 1/ζ`. It reduces (T5) to two bounds on the law of the unresolved
vertices. `toolLate_proved` proves it for an arbitrary law of `(G, 𝒯)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-- `e^{-L₀}`, `L₀ = 1/ζ`. -/
noncomputable def lateP (n : ℕ) : ℝ := Real.exp (-(zetaP n)⁻¹)

/-- **The lemma on unresolved vertices.** `U` is the set `𝓗 ∪ S` of the monitored positions, `C` is fixed before `n`. -/
def ToolLate : Prop :=
  ∀ C : ℝ, 0 < C → ∀ H : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n))
    (U : Finset (V n)) (μ : FinDist (DrawState n)), InCase M o → (∀ ω ∈ μ.supp, ω.2 ⊆ U) →
    (∀ v ∈ U, μ.prob (fun ω => v ∈ ω.2) ≤ lateP n) →
    (∀ U' ⊆ U, expec μ (fun ω => Real.exp ((ω.2 ∩ U').card)) ≤
      Real.exp (C * U'.card * lateP n)) →
    ∀ p : ℕ, 1 ≤ p → μ.prob (fun ω => ¬ LateSparse M o H p ω.2) ≤
      2 ^ (n + 1) * Real.exp (-(n : ℝ) ^ 2) + 2 * (n : ℝ) ^ p * lateP n

section Law

variable {β : Type*} (μ : FinDist β)

/-- Markov: if `A` implies `1 ≤ f`, then `Pr(A) ≤ E f`. -/
lemma prob_le_expec {A : β → Prop} {f : β → ℝ} (h0 : ∀ b ∈ μ.supp, 0 ≤ f b)
    (h : ∀ b ∈ μ.supp, A b → 1 ≤ f b) : μ.prob A ≤ expec μ f := by
  classical
  unfold FinDist.prob expec
  refine sum_le_sum fun b hb => ?_
  split_ifs with hA
  · exact le_mul_of_one_le_right (μ.w_nonneg b hb) (h b hb hA)
  · exact mul_nonneg (μ.w_nonneg b hb) (h0 b hb)

lemma expec_add (f g : β → ℝ) : expec μ (fun b => f b + g b) = expec μ f + expec μ g := by
  unfold expec; rw [← sum_add_distrib]; exact sum_congr rfl fun b _ => mul_add _ _ _

lemma expec_mul (c : ℝ) (f : β → ℝ) : expec μ (fun b => c * f b) = c * expec μ f := by
  unfold expec; rw [mul_sum]; exact sum_congr rfl fun b _ => by ring

lemma expec_sum {κ : Type*} (s : Finset κ) (f : κ → β → ℝ) :
    expec μ (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, expec μ (f i) := by
  unfold expec; simp_rw [mul_sum]; exact sum_comm

lemma expec_congr {f g : β → ℝ} (h : ∀ b ∈ μ.supp, f b = g b) : expec μ f = expec μ g :=
  sum_congr rfl fun b hb => by rw [h b hb]

end Law

/-- The vertical free edges have at most `2 m` ends. -/
lemma card_touch_le (M : Finset (Sym2 (V n))) (s : Fin n) :
    (univ.filter fun v : V n => 0 < deg (freeVert M (some s)) v).card ≤ 2 * freeDir M s := by
  classical
  have hl : IsLoopless (freeVert M (some s)) := fun e he => by
    unfold freeVert at he
    exact not_isDiag_of_edge (mem_freeE.1 (mem_filter.1 he).1).1
  have h1 : (univ.filter fun v : V n => 0 < deg (freeVert M (some s)) v).card ≤
      ∑ v, deg (freeVert M (some s)) v := by
    rw [card_eq_sum_ones, sum_filter]
    exact sum_le_sum fun v _ => by split_ifs <;> omega
  have h2 : (freeVert M (some s)).card ≤ freeDir M s := by
    unfold freeVert freeDir Wcount
    refine card_le_card fun e he => ?_
    obtain ⟨he', t, ht, hd⟩ := mem_filter.1 he
    rw [← Option.some.inj ht] at hd
    exact mem_filter.2 ⟨mem_univ _, mem_freeE.1 he', hd⟩
  rw [ForestPieces.sum_deg_eq hl] at h1
  omega

/-- `C (n+1)^H e^{-L₀} ≤ log 2` for `n` large. -/
lemma late_small (C : ℝ) (H : ℕ) : ∀ᶠ n : ℕ in atTop,
    C * ((n : ℝ) + 1) ^ H * lateP n ≤ Real.log 2 := by
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- `x = n^{κ/3}`, `L₀ ≥ x`
  have h1 : Tendsto (fun x : ℝ => x ^ (300000 * H : ℝ) * Real.exp (-1 * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ 1 one_pos
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 300000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).const_mul (|C| * 2 ^ H)
  rw [mul_zero] at h3
  filter_upwards [h3.eventually_le_const hlog, eventually_ge_atTop 1] with n hn hn1
  refine le_trans ?_ hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hq0 := qP_pos n
  -- `L₀ = q^{-1/3} ≥ n^{κ/3}`
  have hL : (n : ℝ) ^ (1 / 300000 : ℝ) ≤ (zetaP n)⁻¹ := by
    have h4 : zetaP n ≤ (n : ℝ) ^ (-(1 / 300000) : ℝ) := by
      unfold zetaP
      calc qP n ^ (1 / 3 : ℝ) ≤ ((n : ℝ) ^ (-(1 / 100000 : ℝ))) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hq0.le (qP_bounds hn1).1 (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hnp.le]; norm_num
    have hz : 0 < zetaP n := Real.rpow_pos_of_pos hq0 _
    calc (n : ℝ) ^ (1 / 300000 : ℝ) = ((n : ℝ) ^ (-(1 / 300000) : ℝ))⁻¹ := by
          rw [Real.rpow_neg hnp.le, inv_inv]
      _ ≤ _ := inv_anti₀ hz h4
  have e1 : lateP n ≤ Real.exp (-1 * (n : ℝ) ^ (1 / 300000 : ℝ)) :=
    Real.exp_le_exp.2 (by linarith)
  have e2 : ((n : ℝ) + 1) ^ H ≤ 2 ^ H * ((n : ℝ) ^ (1 / 300000 : ℝ)) ^ (300000 * H : ℝ) := by
    rw [← Real.rpow_mul hnp.le, show (1 / 300000 : ℝ) * (300000 * H) = (H : ℕ) by ring,
      Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) H
  have hlp : 0 ≤ lateP n := (Real.exp_pos _).le
  calc C * ((n : ℝ) + 1) ^ H * lateP n
      ≤ |C| * (2 ^ H * ((n : ℝ) ^ (1 / 300000 : ℝ)) ^ (300000 * H : ℝ)) *
          Real.exp (-1 * (n : ℝ) ^ (1 / 300000 : ℝ)) := by
        refine mul_le_mul (mul_le_mul (le_abs_self C) e2 (by positivity) (abs_nonneg C)) e1 hlp ?_
        positivity
    _ = _ := by simp only [Function.comp]; ring

/-- **The lemma on unresolved vertices** holds. -/
theorem toolLate_proved : ToolLate := by
  classical
  intro C hC H
  obtain ⟨n₀, h₀⟩ := exists_forall_ge ((late_small C H).and (eventually_ge_atTop 1))
  refine ⟨n₀, fun n hn M o U μ hcase hU h1 h2 p hp => ?_⟩
  obtain ⟨hsmall, hn1⟩ := h₀ n hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlp : 0 < lateP n := Real.exp_pos _
  -- probability of being late, at every position
  have h1' : ∀ v, μ.prob (fun ω => v ∈ ω.2) ≤ lateP n := by
    intro v
    by_cases hv : v ∈ U
    · exact h1 v hv
    · rw [prob_eq_expec]
      have : expec μ (fun b => if v ∈ b.2 then (1 : ℝ) else 0) = expec μ (fun _ => 0) :=
        expec_congr μ fun b hb => if_neg fun h => hv (hU b hb h)
      rw [this]; simpa [expec] using hlp.le
  -- the balls
  have hball : ∀ v, expec μ (fun ω => Real.exp ((ω.2 ∩ ball v H).card)) ≤ 2 := by
    intro v
    have e1 : expec μ (fun ω => Real.exp ((ω.2 ∩ ball v H).card)) =
        expec μ (fun ω => Real.exp ((ω.2 ∩ (ball v H ∩ U)).card)) := by
      refine expec_congr μ fun ω hω => ?_
      have : ω.2 ∩ (ball v H ∩ U) = ω.2 ∩ ball v H := by
        ext x; simp only [mem_inter]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hU ω hω h.1⟩⟩
      rw [this]
    rw [e1]
    refine (h2 _ inter_subset_right).trans ?_
    have e2 : ((ball v H ∩ U).card : ℝ) ≤ ((n : ℝ) + 1) ^ H := by
      have : (ball v H ∩ U).card ≤ (n + 1) ^ H :=
        (card_le_card inter_subset_left).trans (card_ball_le v H)
      exact_mod_cast this
    calc Real.exp (C * ((ball v H ∩ U).card : ℝ) * lateP n) ≤ Real.exp (Real.log 2) := by
          refine Real.exp_le_exp.2 (le_trans ?_ hsmall)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hC.le) hlp.le
      _ = 2 := Real.exp_log (by norm_num)
  -- coefficient of the vertical test: `n^p / m`
  let co : ℝ := match o with
    | none => 0
    | some s => (n : ℝ) ^ p / freeDir M s
  have hco : 0 ≤ co := by
    simp only [co]; cases o with
    | none => exact le_rfl
    | some s => positivity
  set Vt := univ.filter fun v : V n => 0 < deg (freeVert M o) v with hVt
  let f : DrawState n → ℝ := fun ω =>
    (∑ v : V n, Real.exp (-(n : ℝ) ^ 2) * Real.exp ((ω.2 ∩ ball v H).card)) +
      co * ∑ v ∈ Vt, if v ∈ ω.2 then (1 : ℝ) else 0
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => add_nonneg
    (sum_nonneg fun v _ => by positivity)
    (mul_nonneg hco (sum_nonneg fun v _ => by split_ifs <;> norm_num))
  have hmain : μ.prob (fun ω => ¬ LateSparse M o H p ω.2) ≤ expec μ f := by
    refine prob_le_expec μ (fun ω _ => hf0 ω) fun ω _ hbad => ?_
    unfold LateSparse at hbad
    rw [not_and_or] at hbad
    rcases hbad with hbad | hbad
    · push Not at hbad
      obtain ⟨v, hv⟩ := hbad
      have e1 : (1 : ℝ) ≤ Real.exp (-(n : ℝ) ^ 2) * Real.exp ((ω.2 ∩ ball v H).card) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : ((n ^ 2 : ℕ) : ℝ) ≤ (ω.2 ∩ ball v H).card := by exact_mod_cast hv.le
        push_cast at this
        linarith
      refine e1.trans ((single_le_sum (f := fun v : V n => Real.exp (-(n : ℝ) ^ 2) *
        Real.exp ((ω.2 ∩ ball v H).card)) (fun v _ => by positivity) (mem_univ v)).trans ?_)
      exact le_add_of_nonneg_right
        (mul_nonneg hco (sum_nonneg fun v _ => by split_ifs <;> norm_num))
    · push Not at hbad
      obtain ⟨s, rfl, hs⟩ := hbad
      have hm : (0 : ℝ) < freeDir M s :=
        (Real.rpow_pos_of_pos (by norm_num) _).trans_le hcase.1
      have e1 : (∑ v ∈ Vt, if v ∈ ω.2 then (1 : ℝ) else 0) =
          (ω.2.filter fun t => 0 < deg (freeVert M (some s)) t).card := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext v; simp [hVt, and_comm]
      have e2 : (1 : ℝ) ≤ co * ∑ v ∈ Vt, if v ∈ ω.2 then (1 : ℝ) else 0 := by
        rw [e1]
        have e3 : co * (freeDir M s * (n : ℝ) ^ (-(p : ℝ))) = 1 := by
          simp only [co]
          rw [Real.rpow_neg hnp.le, Real.rpow_natCast]
          field_simp
        rw [← e3]
        exact mul_le_mul_of_nonneg_left hs.le hco
      exact e2.trans (le_add_of_nonneg_left (sum_nonneg fun v _ => by positivity))
  refine hmain.trans ?_
  have hexp : expec μ f = (∑ v : V n, Real.exp (-(n : ℝ) ^ 2) *
      expec μ (fun ω => Real.exp ((ω.2 ∩ ball v H).card))) +
      co * ∑ v ∈ Vt, μ.prob (fun ω => v ∈ ω.2) := by
    simp only [f]
    rw [expec_add, expec_sum, expec_mul, expec_sum]
    simp_rw [expec_mul, prob_eq_expec]
  rw [hexp]
  refine add_le_add ?_ ?_
  · calc (∑ v : V n, Real.exp (-(n : ℝ) ^ 2) *
          expec μ (fun ω => Real.exp ((ω.2 ∩ ball v H).card)))
        ≤ ∑ _v : V n, Real.exp (-(n : ℝ) ^ 2) * 2 :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hball v) (Real.exp_pos _).le
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  · have e1 : ∑ v ∈ Vt, μ.prob (fun ω => v ∈ ω.2) ≤ Vt.card * lateP n := by
      rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun v _ => h1' v
    refine (mul_le_mul_of_nonneg_left e1 hco).trans ?_
    cases o with
    | none => simp only [co, zero_mul]; positivity
    | some s =>
      have hm : (0 : ℝ) < freeDir M s :=
        (Real.rpow_pos_of_pos (by norm_num) _).trans_le hcase.1
      have e2 : (Vt.card : ℝ) ≤ 2 * freeDir M s := by exact_mod_cast card_touch_le M s
      simp only [co]
      calc (n : ℝ) ^ p / freeDir M s * (Vt.card * lateP n)
          ≤ (n : ℝ) ^ p / freeDir M s * (2 * freeDir M s * lateP n) := by gcongr
        _ = _ := by field_simp

end Combined
