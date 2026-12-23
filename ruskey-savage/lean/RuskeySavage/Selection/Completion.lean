module

public import RuskeySavage.Selection.Announcements

@[expose] public section

/-!
# Completions of a state, and the tower property

`SForest.compl s g` is the expectation of `g` over the values of the variables `pick`, `coin` that are still
hidden in `s`. Every query, decision, signal chain and trial keeps it in expectation.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw.SForest

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (F : SForest V)

/-! ## Completions of a state -/

/-- Weight of the value `x` of a variable whose revealed value is `o`. -/
noncomputable def cw {α : Type*} [DecidableEq α] (o : Option α) (μ : α → ℝ) (x : α) : ℝ :=
  match o with
  | none => μ x
  | some y => if x = y then 1 else 0

/-- Expectation of `g` over the completions of the hidden variables of `s`. -/
noncomputable def compl (s : State V) (g : (V → Option V) → (V → Bool) → ℝ) : ℝ :=
  ∑ P : V → Option V, ∑ C : V → Bool,
    (∏ v, cw (s.pick v) (F.muPick v) (P v)) * (∏ v, cw (s.coin v) (F.muCoin v) (C v)) * g P C

/-- `P`, `C` extend the revealed values of `s`. -/
def Agrees (s : State V) (P : V → Option V) (C : V → Bool) : Prop :=
  (∀ v x, s.pick v = some x → P v = x) ∧ (∀ v y, s.coin v = some y → C v = y)

lemma agrees_exists (s : State V) : ∃ P C, Agrees s P C :=
  ⟨fun v => (s.pick v).getD none, fun v => (s.coin v).getD false,
    fun v x h => by simp [h], fun v y h => by simp [h]⟩

private lemma sum_cw {α : Type*} [Fintype α] [DecidableEq α] (o : Option α) {μ : α → ℝ}
    (h : ∑ x, μ x = 1) : ∑ x, cw o μ x = 1 := by
  cases o with
  | none => exact h
  | some y => simp [cw]

lemma compl_const (s : State V) (c : ℝ) : F.compl s (fun _ _ => c) = c := by
  have h1 : ∑ P : V → Option V, ∏ v, cw (s.pick v) (F.muPick v) (P v) = 1 := by
    rw [← Fintype.prod_sum fun v x => cw (s.pick v) (F.muPick v) x]
    exact prod_eq_one fun v _ => sum_cw _ (F.muPick_sum v)
  have h2 : ∑ C : V → Bool, ∏ v, cw (s.coin v) (F.muCoin v) (C v) = 1 := by
    rw [← Fintype.prod_sum fun v x => cw (s.coin v) (F.muCoin v) x]
    exact prod_eq_one fun v _ => sum_cw _ (F.muCoin_sum v)
  unfold compl
  have e : ∀ P : V → Option V, ∑ C : V → Bool, (∏ v, cw (s.pick v) (F.muPick v) (P v)) *
      (∏ v, cw (s.coin v) (F.muCoin v) (C v)) * c = (∏ v, cw (s.pick v) (F.muPick v) (P v)) * c := by
    intro P
    rw [← sum_mul, ← mul_sum, h2, mul_one]
  rw [sum_congr rfl fun P _ => e P, ← sum_mul, h1, one_mul]

lemma compl_congr (s : State V) {g h : (V → Option V) → (V → Bool) → ℝ}
    (e : ∀ P C, Agrees s P C → g P C = h P C) : F.compl s g = F.compl s h := by
  unfold compl
  refine sum_congr rfl fun P _ => sum_congr rfl fun C _ => ?_
  by_cases a : Agrees s P C
  · rw [e P C a]
  unfold Agrees at a
  rcases not_and_or.1 a with a | a
  · push Not at a
    obtain ⟨v, x, hx, ne⟩ := a
    rw [prod_eq_zero (mem_univ v) (show cw (s.pick v) (F.muPick v) (P v) = 0 by simp [cw, hx, ne])]
    ring
  · push Not at a
    obtain ⟨v, x, hx, ne⟩ := a
    have z : ∏ u, cw (s.coin u) (F.muCoin u) (C u) = 0 :=
      prod_eq_zero (mem_univ v) (by simp [cw, hx, ne])
    rw [z]; ring

private lemma sum_update {α : Type*} [Fintype α] [DecidableEq α] (o : V → Option α) (μ : V → α → ℝ)
    (v : V) (h : o v = none) (P : V → α) :
    ∑ x, μ v x * ∏ u, cw (Function.update o v (some x) u) (μ u) (P u) = ∏ u, cw (o u) (μ u) (P u) := by
  have e : ∀ x, ∏ u, cw (Function.update o v (some x) u) (μ u) (P u) =
      (if P v = x then 1 else 0) * ∏ u ∈ univ.erase v, cw (o u) (μ u) (P u) := by
    intro x
    rw [← mul_prod_erase univ _ (mem_univ v), Function.update_self]
    congr 1
    exact prod_congr rfl fun u hu => by rw [Function.update_of_ne (mem_erase.1 hu).1]
  simp_rw [e, ← mul_assoc, ← sum_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq univ (P v), if_pos (mem_univ _), ← mul_prod_erase univ _ (mem_univ v), h]
  rfl

private lemma sum_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ x, ∑ b, ∑ c, f x b c = ∑ b, ∑ c, ∑ x, f x b c := by
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

lemma compl_pick (s : State V) (v : V) (h : s.pick v = none) (g : (V → Option V) → (V → Bool) → ℝ) :
    ∑ x, F.muPick v x * F.compl { s with pick := Function.update s.pick v (some x) } g = F.compl s g := by
  unfold compl
  dsimp only
  simp_rw [mul_sum]
  rw [sum_swap3]
  refine sum_congr rfl fun P _ => sum_congr rfl fun C _ => ?_
  rw [← sum_update s.pick F.muPick v h P, sum_mul, sum_mul]
  exact sum_congr rfl fun x _ => by ring

lemma compl_coin (s : State V) (v : V) (h : s.coin v = none) (g : (V → Option V) → (V → Bool) → ℝ) :
    ∑ x, F.muCoin v x * F.compl { s with coin := Function.update s.coin v (some x) } g = F.compl s g := by
  unfold compl
  dsimp only
  simp_rw [mul_sum]
  rw [sum_swap3]
  refine sum_congr rfl fun P _ => sum_congr rfl fun C _ => ?_
  rw [← sum_update s.coin F.muCoin v h C, mul_sum, sum_mul]
  exact sum_congr rfl fun x _ => by ring

/-! ## Revealing keeps the completions (tower property) -/

lemma compl_qPick (v : V) (s : State V) (g : (V → Option V) → (V → Bool) → ℝ) :
    Dist.ex (F.qPick v s) (fun r => F.compl r.2 g) = F.compl s g := by
  cases h : s.pick v with
  | none => rw [F.ex_qPick_fresh h]; exact F.compl_pick s v h g
  | some x =>
    have : F.qPick v s = Dist.pure (x, s) := by unfold qPick; rw [h]
    rw [this, Dist.ex_pure]

lemma compl_qCoin (v : V) (s : State V) (g : (V → Option V) → (V → Bool) → ℝ) :
    Dist.ex (F.qCoin v s) (fun r => F.compl r.2 g) = F.compl s g := by
  cases h : s.coin v with
  | none => rw [F.ex_qCoin_fresh h]; exact F.compl_coin s v h g
  | some x =>
    have : F.qCoin v s = Dist.pure (x, s) := by unfold qCoin; rw [h]
    rw [this, Dist.ex_pure]

lemma compl_step (v : V) (a : Bool) (s : State V) (g : (V → Option V) → (V → Bool) → ℝ) :
    Dist.ex (F.step v a s) (fun r => F.compl r.2 g) = F.compl s g := by
  unfold step
  split_ifs
  · rw [Dist.ex_pure]; rfl
  · rw [Dist.ex_bind, ← F.compl_qPick v s g]
    refine Dist.ex_congr fun r _ => ?_
    rw [Dist.ex_bind, ← F.compl_qCoin v r.2.2 g]
    exact Dist.ex_congr fun c _ => by rw [Dist.ex_pure]; rfl
  · rw [Dist.ex_bind, ← F.compl_qPick v s g]
    exact Dist.ex_congr fun c _ => by rw [Dist.ex_pure]; rfl
  · rw [Dist.ex_pure]; rfl
  · rw [Dist.ex_bind, ← F.compl_qPick v s g]
    exact Dist.ex_congr fun c _ => by rw [Dist.ex_pure]; rfl

lemma compl_chain (g : (V → Option V) → (V → Bool) → ℝ) (n : ℕ) : ∀ (v : V) (a : Bool) (s : State V),
    Dist.ex (F.chain n v a s) (fun o => F.compl o.st g) = F.compl s g := by
  induction n with
  | zero => intro v a s; exact Dist.ex_pure _ _
  | succ n ih =>
    intro v a s
    change Dist.ex (Dist.bind (F.step v a s) _) _ = _
    rw [Dist.ex_bind, ← F.compl_step v a s g]
    refine Dist.ex_congr fun b _ => ?_
    split_ifs
    · rw [Dist.ex_pure]
    · split
      · rw [Dist.ex_pure]
      · rw [Dist.ex_bind]
        simp only [Dist.ex_pure]
        exact ih _ _ _

lemma compl_run (g : (V → Option V) → (V → Bool) → ℝ) (s : State V) (e : Trial V) :
    Dist.ex (F.run s e) (fun o => F.compl o.st g) = F.compl s g := by
  rcases e with h | v
  · simp only [run]
    split_ifs
    · rw [Dist.ex_bind, ← F.compl_qPick h s g]
      refine Dist.ex_congr fun r _ => ?_
      split_ifs
      · rw [Dist.ex_bind]
        simp only [Dist.ex_pure]
        rw [F.compl_chain]
        rfl
      · rw [Dist.ex_pure]
    · rw [Dist.ex_pure]
  · simp only [run]
    split_ifs
    all_goals try rw [Dist.ex_pure]
    all_goals
      split
      · exact F.compl_chain g _ _ _ _
      · rw [Dist.ex_pure]

end Combined.Draw.SForest
