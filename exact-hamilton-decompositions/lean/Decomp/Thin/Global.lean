module

public import Decomp.Thin.Tests
public import Decomp.Thin.Norm

@[expose] public section

/-!
# All rectangles after the tests

* `rect_of_walks`: the rectangle condition on the sets of walks gives it on all rectangles.
* `large_final`: long walks, which are not tested, satisfy the condition with high probability for the final law. This uses the local cost.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Matrix ArcMarginals Realization Realization.Slicing Realization.Witness Decomp.Sector

noncomputable section

variable {E Q : Type} [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q] {cls : E → Q} {p : E → ℝ}
  {h0 : ∀ e, 0 ≤ p e} {h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1}
  {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {g : ℝ} {i : α × β → E}

lemma rc_union {M : α → β → ℝ} (hM : ∀ x y, Y x y = 0 → M x y = 0) {W U : Finset (α ⊕ β)} (hd : Disjoint W U)
    (h : ∀ u ∈ W, ∀ v ∈ U, ¬ adj Y u v) :
    ∑ x, ∑ y, rc (W ∪ U) x y * M x y = ∑ x, ∑ y, rc W x y * M x y + ∑ x, ∑ y, rc U x y * M x y := by
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hY : Y x y = 0
  · rw [hM x y hY]; ring
  have a1 : (.inl x : α ⊕ β) ∈ W → (.inr y : α ⊕ β) ∉ U := fun a b => h _ a _ b hY
  have a2 : (.inr y : α ⊕ β) ∈ W → (.inl x : α ⊕ β) ∉ U := fun a b => h _ a _ b hY
  have a3 : (.inl x : α ⊕ β) ∈ W → (.inl x : α ⊕ β) ∉ U := fun a b => disjoint_left.1 hd a b
  have a4 : (.inr y : α ⊕ β) ∈ W → (.inr y : α ⊕ β) ∉ U := fun a b => disjoint_left.1 hd a b
  unfold rc
  simp only [mem_union]
  by_cases b1 : (.inl x : α ⊕ β) ∈ W <;> by_cases b2 : (.inr y : α ⊕ β) ∈ W
  · simp [b1, b2, a3 b1, a4 b2]
  · simp [b1, b2, a1 b1, a3 b1]
  · simp [b1, b2, a2 b2, a4 b2]
  · simp [b1, b2]

/-- **All rectangles from the walks.** -/
theorem rect_of_walks {M : α → β → ℝ} (hM : ∀ x y, Y x y = 0 → M x y = 0) {τ : ℝ}
    (hw : ∀ (l : ℕ) (w : Fin l → α ⊕ β), good Y w → |∑ x, ∑ y, rc (pl w) x y * M x y| ≤ τ * #(pl w)) (S : Finset α) (T : Finset β) :
    |∑ x ∈ S, ∑ y ∈ T, M x y| ≤ τ * (#S + #T) := by
  have all : ∀ (s : ℝ), |s| = 1 → ∀ U : Finset (α ⊕ β), s * ∑ x, ∑ y, rc U x y * M x y ≤ τ * #U := by
    intro s hs
    refine sets_of_walks (R := adj Y) adj_symm (Φ := fun U => s * ∑ x, ∑ y, rc U x y * M x y) (by simp [rc]) (fun W U hd h => ?_) fun w _ hw1 hw2 => ?_
    · rw [rc_union hM hd h, mul_add]
    · have e : pl w.get = w.toFinset := by unfold pl; rw [List.ofFn_get]
      have h := hw w.length w.get ⟨by rw [List.ofFn_get]; exact hw1, by rw [e]; exact hw2⟩
      rw [e] at h
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs, one_mul]; exact h
  set U : Finset (α ⊕ β) := S.disjSum T with hU
  have cU : (#U : ℝ) = #S + #T := by rw [hU, card_disjSum]; push_cast; ring
  have e : ∑ x, ∑ y, rc U x y * M x y = ∑ x ∈ S, ∑ y ∈ T, M x y := by
    have : ∀ x y, rc U x y * M x y = if x ∈ S then (if y ∈ T then M x y else 0) else 0 := by
      intro x y
      unfold rc
      simp only [hU, inl_mem_disjSum, inr_mem_disjSum]
      by_cases a : x ∈ S <;> by_cases b : y ∈ T <;> simp [a, b]
    simp only [this]
    rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
    rw [sum_eq_zero (s := univ.filter fun x => ¬ x ∈ S) fun x hx => sum_eq_zero fun y _ => if_neg (mem_filter.1 hx).2, add_zero,
      filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x hx => ?_
    simp only [if_pos hx, sum_ite_mem, univ_inter]
  have a1 := all 1 (by simp) U
  have a2 := all (-1) (by simp) U
  rw [e, cU] at a1 a2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The local cost, for `finalProb`. -/
lemma final_cost {P : FinProd} {J : P.Outcome × P.Outcome × Finset P.ι → ℝ} {s : ℕ} {G : ℝ} (R : Resampled P s G J) (U : Finset P.ι)
    (A : P.Outcome → Prop) (h : P.DependsOn A ↑U) : finalProb J A ≤ P.prob A * Real.exp (2 * G * #U) := by
  classical
  refine le_trans (le_of_eq ?_) (R.cost U A h)
  unfold finalProb
  exact sum_congr rfl fun _ _ => by congr

open Classical in
/-- **Long walks**, for the final law. -/
theorem large_final (hY : Bistochastic₂ Y) (H : Emb p Y g i) {d : ℕ} (d1 : 1 ≤ d) (hd : ∀ u, #(near Y u) ≤ d) {τ : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1)
    {J : (choice cls p h0 h1).Outcome × (choice cls p h0 h1).Outcome × Finset (choice cls p h0 h1).ι → ℝ} {s : ℕ} {G : ℝ}
    (R : Resampled (choice cls p h0 h1) s G J) (G0 : 0 ≤ G) (m₀ : ℕ) {θ : ℝ} (θ0 : 0 ≤ θ)
    (hθ : d * Real.exp (-(τ ^ 2 * g / 8) + 4 * G * d) ≤ Real.exp (-θ)) :
    finalProb J (fun ω => ¬ ∀ (l : ℕ) (w : Fin l → α ⊕ β), m₀ < l → good Y w → ¬ badSet cls Y g i τ (pl w) ω)
      ≤ (2 * Fintype.card (α ⊕ β) + 1) * (2 * Fintype.card (α ⊕ β) * Real.exp (-(θ * m₀))) := by
  set N := Fintype.card (α ⊕ β) with hN
  set κ := Σ l : Fin (2 * N + 1), (Fin l → α ⊕ β) with hκ
  have one : ∀ (l : ℕ) (w : Fin l → α ⊕ β), finalProb J (fun ω => good Y w ∧ badSet cls Y g i τ (pl w) ω)
      ≤ (if (List.ofFn w).IsChain (adj Y) then 1 else 0 : ℕ) * (2 * (Real.exp (-(τ ^ 2 * g / 8) + 4 * G * d)) ^ l) := by
    intro l w
    refine (final_cost R (readsOf cls Y i fun x y => rc (pl w) x y ≠ 0) _ fun ω ω' h => ?_).trans ?_
    · rw [bad_congr fun q hq => h q hq]
    · refine (mul_le_mul_of_nonneg_right (good_prob hY H τ0 τ1 w) (Real.exp_pos _).le).trans ?_
      split_ifs
      · rw [Nat.cast_one, one_mul, mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
        have c : (#(readsOf cls Y i fun x y => rc (pl w) x y ≠ 0) : ℝ) ≤ 2 * (l * d) := by exact_mod_cast rect_card hY hd w
        have := mul_le_mul_of_nonneg_left c (show 0 ≤ 2 * G by linarith)
        linarith
      · simp
  refine (finalProb_mono R.nonneg (B := fun ω => ∃ k : κ, m₀ < (k.1 : ℕ) ∧ good Y k.2 ∧ badSet cls Y g i τ (pl k.2) ω) fun o _ h => ?_).trans ?_
  · push Not at h
    obtain ⟨l, w, a1, a2, a3⟩ := h
    have : l < 2 * N + 1 := by
      have := a2.2.trans (Nat.mul_le_mul_left 2 (card_le_univ (pl w)))
      omega
    exact ⟨⟨⟨l, this⟩, w⟩, a1, a2, a3⟩
  refine (finalProb_exists R.nonneg _).trans ?_
  rw [Fintype.sum_sigma]
  have row : ∀ l : Fin (2 * N + 1), ∑ w : Fin l → α ⊕ β, finalProb J (fun ω => m₀ < (l : ℕ) ∧ good Y w ∧ badSet cls Y g i τ (pl w) ω)
      ≤ 2 * N * Real.exp (-(θ * m₀)) := by
    rintro ⟨l, hl⟩
    simp only
    by_cases c : m₀ < l
    swap
    · refine (sum_eq_zero fun w _ => ?_).trans_le (by positivity)
      unfold finalProb
      exact sum_eq_zero fun o _ => if_neg fun h => c h.1
    obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    set e := Real.exp (-(τ ^ 2 * g / 8) + 4 * G * d) with he
    have e0 : 0 < e := Real.exp_pos _
    calc _ ≤ ∑ w : Fin (l + 1) → α ⊕ β, ((if (List.ofFn w).IsChain (adj Y) then 1 else 0 : ℕ) : ℝ) * (2 * e ^ (l + 1)) :=
          sum_le_sum fun w _ => (finalProb_mono R.nonneg fun _ _ h => h.2).trans (one (l + 1) w)
      _ ≤ (N * d ^ l : ℕ) * (2 * e ^ (l + 1)) := by
          rw [← sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast walks_all (adj_card hY hd) l
      _ ≤ 2 * N * (d * e) ^ (l + 1) := by
          have : (d : ℝ) ^ l ≤ (d : ℝ) ^ (l + 1) := pow_le_pow_right₀ (by exact_mod_cast d1) (Nat.le_succ l)
          push_cast
          rw [mul_pow]
          calc (N : ℝ) * d ^ l * (2 * e ^ (l + 1)) = 2 * N * (d ^ l * e ^ (l + 1)) := by ring
            _ ≤ _ := by gcongr
      _ ≤ 2 * N * Real.exp (-(θ * m₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (pow_le_pow_left₀ (by positivity) hθ _).trans ?_
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : (m₀ : ℝ) ≤ (l + 1 : ℕ) := by exact_mod_cast c.le
          have := mul_le_mul_of_nonneg_left this θ0
          linarith
  refine (sum_le_sum fun l _ => row l).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end

end Decomp.Thin
