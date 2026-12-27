module

public import ArcMarginals.Realization.SlicingEstimates.Walk

@[expose] public section

/-!
# The local tests of the slicing: definition, locality and failure probabilities
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Matrix ArcMarginals Realization.Witness

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {W : α → β → ℝ}
  {P : FinProd} {k : ℕ}

/-- Activity indicator of copy `j`. -/
def xi (act : P.Outcome → Fin k → α ⊕ β → Bool) (j : Fin k) (x : P.Outcome) (z : α ⊕ β) : ℝ :=
  if act x j z = true then 1 else 0

lemma xi_ind (act : P.Outcome → Fin k → α ⊕ β → Bool) (j : Fin k) (x : P.Outcome) :
    ind (activeSet act x j Sum.inl) (activeSet act x j Sum.inr) = xi act j x := by
  funext z
  rcases z with y | y <;> simp [ind, activeSet, xi]

lemma xi01 (act : P.Outcome → Fin k → α ⊕ β → Bool) (j : Fin k) (x : P.Outcome) (z : α ⊕ β) :
    xi act j x z = 0 ∨ xi act j x z = 1 := by
  unfold xi; split_ifs <;> simp

/-- The truncated arcs, which only read a neighbourhood. -/
noncomputable def arcT (W : α → β → ℝ) (ξ : α ⊕ β → ℝ) (col : α ⊕ β → Bool) (p : ℝ) (i : Bool) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  Matrix.of fun u v => if col v ≠ i then placeWalk W u v * ξ v / max (bdeg W ξ col i u) (p / 4) else 0

noncomputable def movedT (W : α → β → ℝ) (ξ : α ⊕ β → ℝ) (col : α ⊕ β → Bool) (p : ℝ) (i : Bool)
    (j : ℕ) (v : α ⊕ β) : ℝ :=
  ∑ u, side u * ξ u * defect W ξ col p i u * (arcT W ξ col p i ^ j) u v

lemma movedT_zero (ξ : α ⊕ β → ℝ) (col : α ⊕ β → Bool) (p : ℝ) (i : Bool) (v : α ⊕ β) :
    movedT W ξ col p i 0 v = side v * ξ v * defect W ξ col p i v := by
  unfold movedT
  simp [Matrix.one_apply]

lemma movedT_succ (ξ : α ⊕ β → ℝ) (col : α ⊕ β → Bool) (p : ℝ) (i : Bool) (j : ℕ) (v : α ⊕ β) :
    movedT W ξ col p i (j + 1) v = ∑ u, movedT W ξ col p i j u * arcT W ξ col p i u v := by
  unfold movedT
  simp only [pow_succ, Matrix.mul_apply, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Failure of the test of kind `τ` at place `v`. -/
def bad (W : α → β → ℝ) (p t0 τ : ℝ) (J : ℕ) (ξ : α ⊕ β → ℝ) (col : α ⊕ β → Bool) (kind : Fin 4)
    (i : Bool) (v : α ⊕ β) : Prop :=
  if kind = 0 then ξ v = 1 ∧ ∑ w, placeWalk W v w * ξ w < p / 2
  else if kind = 1 then ξ v = 1 ∧ bdeg W ξ col i v < p / 4
  else if kind = 2 then t0 < |defect W ξ col p i v|
  else τ < |movedT W ξ col p i J v|

lemma bad_congr (hW : Bistochastic₂ W) {p t0 τ : ℝ} {J : ℕ} {ξ ξ' : α ⊕ β → ℝ} {col col' : α ⊕ β → Bool}
    (kind : Fin 4) (i : Bool) (v : α ⊕ β)
    (h : ∀ z ∈ ball W (J + 1) v, ξ z = ξ' z ∧ col z = col' z) :
    bad W p t0 τ J ξ col kind i v ↔ bad W p t0 τ J ξ' col' kind i v := by
  have inb : ∀ (j : ℕ), j ≤ J + 1 → ∀ z ∈ ball W j v, ξ z = ξ' z ∧ col z = col' z :=
    fun j hj z hz => h z (ball_mono hW hj v hz)
  have near1 : ∀ u w, placeWalk W u w ≠ 0 → w ∈ ball W 1 u := fun u w => adj_mem_ball hW
  have at1 : ∀ w, placeWalk W v w ≠ 0 → ξ w = ξ' w ∧ col w = col' w :=
    fun w hw => inb 1 (by omega) w (near1 v w hw)
  have self := h v (self_mem_ball hW _ v)
  have hb : ∀ u, (∀ w, placeWalk W u w ≠ 0 → ξ w = ξ' w ∧ col w = col' w) →
      bdeg W ξ col i u = bdeg W ξ' col' i u ∧ defect W ξ col p i u = defect W ξ' col' p i u ∧
      ∑ w, placeWalk W u w * ξ w = ∑ w, placeWalk W u w * ξ' w := by
    intro u hu
    refine ⟨sum_congr rfl fun w _ => ?_, sum_congr rfl fun w _ => ?_, sum_congr rfl fun w _ => ?_⟩
    all_goals
      by_cases c : placeWalk W u w = 0
      · simp [c]
      · rw [(hu w c).1]
        try rw [(hu w c).2]
  have mv : ∀ j ≤ J, ∀ w, (∀ z ∈ ball W (j + 1) w, ξ z = ξ' z ∧ col z = col' z) →
      movedT W ξ col p i j w = movedT W ξ' col' p i j w := by
    intro j
    induction j with
    | zero =>
      intro _ w hw
      rw [movedT_zero, movedT_zero, (hw w (self_mem_ball hW _ w)).1,
        (hb w fun z hz => hw z (near1 w z hz)).2.1]
    | succ j ih =>
      intro hj w hw
      rw [movedT_succ, movedT_succ]
      refine sum_congr rfl fun u _ => ?_
      by_cases c : placeWalk W u w = 0
      · simp [arcT, c]
      have uw : u ∈ ball W 1 w := near1 w u (by rwa [pw_symm])
      have sub : ∀ d ≤ j + 1, ∀ z ∈ ball W d u, ξ z = ξ' z ∧ col z = col' z := fun d hd z hz =>
        hw z (ball_mono hW (by omega) w (ball_comp hW 1 d uw hz))
      have hu := (hb u fun z hz => sub 1 (by omega) z (near1 u z hz)).1
      have hww := hw w (self_mem_ball hW _ w)
      rw [ih (by omega) u (sub (j + 1) le_rfl)]
      simp only [arcT, Matrix.of_apply, hu, hww.1, hww.2]
  unfold bad
  rw [self.1, (hb v at1).1, (hb v at1).2.1, (hb v at1).2.2, mv J le_rfl v h]

/-- The family of tests. -/
noncomputable def theTests (hW : Bistochastic₂ W) (grp : α ⊕ β → P.ι)
    (act : P.Outcome → Fin k → α ⊕ β → Bool)
    (hdet : ∀ ω ω' j z, ω (grp z) = ω' (grp z) → act ω j z = act ω' j z) (p t0 τ : ℝ) (J : ℕ) :
    Tests (coloured P) :=
  { T := Fin 4 × Fin k × Bool × (α ⊕ β)
    vars := fun t => (ball W (J + 1) t.2.2.2).image grp
    fails := fun t ω => bad W p t0 τ J (xi act t.2.1 (uncolour ω)) (fun z => (ω (grp z)).2)
      t.1 t.2.2.1 t.2.2.2
    local_ := fun t ω ω' h => by
      refine bad_congr hW _ _ _ fun z hz => ?_
      have e : ω (grp z) = ω' (grp z) := h _ (mem_image_of_mem grp hz)
      refine ⟨?_, congrArg Prod.snd e⟩
      unfold xi uncolour
      rw [hdet (fun i => (ω i).1) (fun i => (ω' i).1) t.2.1 z (congrArg Prod.fst e)] }

/-- No failing test gives the degree tests of every copy. -/
lemma of_not_bad (hW : Bistochastic₂ W) {a B D p : ℝ} {J n : ℕ} {ξ : α ⊕ β → ℝ}
    (hξ : ∀ z, ξ z = 0 ∨ ξ z = 1) {col : α ⊕ β → Bool}
    (h : ∀ kind i v, ¬ bad W p ((n : ℝ) ^ (-a / 4)) ((n : ℝ) ^ (-(B + 2 * D + 3))) J ξ col kind i v) :
    (∀ u, ξ u = 1 → p / 2 ≤ ∑ v, placeWalk W u v * ξ v) ∧ TransportTests W ξ col a B D p 1 J n := by
  have h0 : ∀ u, ξ u = 1 → p / 2 ≤ ∑ v, placeWalk W u v * ξ v := fun u hu => by
    have := h 0 true u
    unfold bad at this
    rw [if_pos rfl] at this
    exact not_lt.1 fun c => this ⟨hu, c⟩
  have h1 : ∀ i u, ξ u = 1 → p / 4 ≤ bdeg W ξ col i u := fun i u hu => by
    have := h 1 i u
    unfold bad at this
    rw [if_neg (show (1 : Fin 4) ≠ 0 by decide), if_pos rfl] at this
    exact not_lt.1 fun c => this ⟨hu, c⟩
  refine ⟨h0, h1, fun i u _ => ?_, fun i v => ?_⟩
  · have := h 2 i u
    unfold bad at this
    rw [if_neg (show (2 : Fin 4) ≠ 0 by decide), if_neg (show (2 : Fin 4) ≠ 1 by decide), if_pos rfl,
      not_lt] at this
    rwa [one_mul]
  · have e : ∀ j w, moved W ξ col p i j w = movedT W ξ col p i j w ∧
        (ξ w ≠ 1 → movedT W ξ col p i j w = 0) := by
      intro j
      induction j with
      | zero =>
        intro w
        refine ⟨by rw [movedT_zero]; rfl, fun c => ?_⟩
        rw [movedT_zero, (hξ w).resolve_right c]; ring
      | succ j ih =>
        intro w
        constructor
        · rw [movedT_succ]
          change ∑ u, moved W ξ col p i j u * arc W ξ col i u w = _
          refine sum_congr rfl fun u _ => ?_
          rw [(ih u).1]
          by_cases c : ξ u = 1
          · congr 1
            unfold arc arcT
            rw [Matrix.of_apply, max_eq_left (h1 i u c)]
          · rw [(ih u).2 c, zero_mul, zero_mul]
        · intro c
          rw [movedT_succ]
          refine sum_eq_zero fun u _ => ?_
          rw [show arcT W ξ col p i u w = 0 by
            simp [arcT, (hξ w).resolve_right c], mul_zero]
    have := h 3 i v
    unfold bad at this
    rw [if_neg (show (3 : Fin 4) ≠ 0 by decide), if_neg (show (3 : Fin 4) ≠ 1 by decide),
      if_neg (show (3 : Fin 4) ≠ 2 by decide), not_lt] at this
    rwa [(e J v).1]

/-! ## Probabilities -/

/-- A colour is uniform and independent of the values. -/
lemma colour_expect (g : P.ι) (ψ : Bool → ℝ) (h : P.Outcome → ℝ) :
    (coloured P).expect (fun ω => ψ (ω g).2 * h (uncolour ω))
      = (ψ true + ψ false) / 2 * P.expect h := by
  classical
  have base : (coloured P).expect (fun ω => h (uncolour ω)) = P.expect h := by
    unfold FinProd.expect
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (coloured P).Outcome))
      (t := (univ : Finset P.Outcome)) (g := uncolour) fun _ _ => mem_univ _]
    refine sum_congr rfl fun x _ => ?_
    rw [← weight_fibre P x, sum_mul]
    exact sum_congr rfl fun ω hω => by dsimp only; rw [(mem_filter.1 hω).2]
  let flipf : (coloured P).Outcome → (coloured P).Outcome :=
    fun ω => Function.update ω g ((ω g).1, !(ω g).2)
  have eg : ∀ ω, flipf ω g = ((ω g).1, !(ω g).2) := fun ω => Function.update_self (β := (coloured P).Ω) _ _ _
  have en : ∀ ω i, i ≠ g → flipf ω i = ω i := fun ω i c => Function.update_of_ne (β := (coloured P).Ω) c _ _
  have inv : Function.Involutive flipf := by
    intro ω
    funext i
    by_cases c : i = g
    · subst c
      rw [eg, eg]
      exact Prod.ext rfl (Bool.not_not _)
    · rw [en _ _ c, en _ _ c]
  have fw : ∀ ω, (coloured P).weight (flipf ω) = (coloured P).weight ω := by
    intro ω
    refine prod_congr rfl fun i _ => ?_
    by_cases c : i = g
    · subst c; rw [eg]; rfl
    · rw [en _ _ c]
  have fu : ∀ ω, uncolour (flipf ω) = uncolour ω := by
    intro ω
    funext i
    unfold uncolour
    by_cases c : i = g
    · subst c; rw [eg]
    · rw [en _ _ c]
  have swap : (coloured P).expect (fun ω => ψ (ω g).2 * h (uncolour ω))
      = (coloured P).expect (fun ω => ψ (!(ω g).2) * h (uncolour ω)) := by
    unfold FinProd.expect
    refine (Equiv.sum_comp inv.toPerm (fun ω => (coloured P).weight ω * (ψ (ω g).2 * h (uncolour ω)))).symm.trans ?_
    refine sum_congr rfl fun ω _ => ?_
    change (coloured P).weight (flipf ω) * (ψ (flipf ω g).2 * h (uncolour (flipf ω))) = _
    rw [fw, fu, eg]
  have two : (coloured P).expect (fun ω => ψ (ω g).2 * h (uncolour ω))
      + (coloured P).expect (fun ω => ψ (!(ω g).2) * h (uncolour ω))
      = (ψ true + ψ false) * P.expect h := by
    rw [← base]
    unfold FinProd.expect
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    have key : ∀ c : Bool, ψ c + ψ (!c) = ψ true + ψ false := fun c => by
      cases c <;> simp [add_comm]
    linear_combination ((coloured P).weight ω * h (uncolour ω)) * key (ω g).2
  rw [← swap] at two
  linarith

/-- To bound a probability over values and colours, fix the colours. -/
lemma coloured_prob_le (A : P.Outcome → (P.ι → Bool) → Prop) {θ : ℝ}
    (h : ∀ c, P.prob (fun x => A x c) ≤ θ) :
    (coloured P).prob (fun ω => A (uncolour ω) (fun i => (ω i).2)) ≤ θ := by
  classical
  set e : (coloured P).Outcome ≃ (P.ι → Bool) × P.Outcome :=
    { toFun := fun ω => (fun i => (ω i).2, fun i => (ω i).1)
      invFun := fun q i => (q.2 i, q.1 i)
      left_inv := fun ω => rfl
      right_inv := fun q => rfl } with he
  set u : ℝ := ∏ _i : P.ι, (1 / 2 : ℝ) with hu
  have u1 : ∑ _c : P.ι → Bool, u = 1 := by
    have := (prod_univ_sum (fun _ : P.ι => (univ : Finset Bool)) (fun _ _ => (1 / 2 : ℝ))).symm
    rw [Fintype.piFinset_univ] at this
    rw [hu, this]
    exact prod_eq_one fun _ _ => by norm_num
  have eq : (coloured P).prob (fun ω => A (uncolour ω) (fun i => (ω i).2))
      = ∑ c : P.ι → Bool, u * P.prob (fun x => A x c) := by
    unfold FinProd.prob
    simp only [mul_sum]
    rw [← Fintype.sum_prod_type' (f := fun c x => u * if A x c then P.weight x else 0)]
    refine Fintype.sum_equiv e _ _ fun ω => ?_
    have w : (coloured P).weight ω = P.weight (uncolour ω) * u := by
      rw [hu]
      unfold FinProd.weight
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      change P.p i (ω i).1 / 2 = P.p i (ω i).1 * (1 / 2)
      ring
    change _ = u * if A (uncolour ω) (fun i => (ω i).2) then P.weight (uncolour ω) else 0
    split_ifs
    · rw [w, mul_comm]
    · rw [mul_zero]
  rw [eq]
  refine (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c)
    (prod_nonneg fun _ _ => by norm_num)).trans_eq ?_
  rw [← sum_mul, u1, one_mul]

section Fail

variable (hW : Bistochastic₂ W) (grp : α ⊕ β → P.ι) (act : P.Outcome → Fin k → α ⊕ β → Bool)
  (hdet : ∀ ω ω' j z, ω (grp z) = ω' (grp z) → act ω j z = act ω' j z) {p : ℝ}
  (hp : 0 < p) (hp1 : p ≤ 1) (hprob : ∀ j z, P.prob (fun ω => act ω j z = true) = p)
  (hedge : ∀ u v, placeWalk W u v ≠ 0 → grp u ≠ grp v)
  {g b : ℝ} (g0 : 0 < g) (hg : ∀ i, ((univ.filter fun z => grp z = i).card : ℝ) ≤ g)
include hW hdet hp hp1 hprob hg g0

lemma xi_expect (j : Fin k) (z : α ⊕ β) : P.expect (fun x => xi act j x z) = p := by
  rw [← hprob j z]
  unfold FinProd.expect FinProd.prob xi
  refine sum_congr rfl fun x _ => ?_
  by_cases c : act x j z = true <;> simp [c]

lemma xi_dep (j : Fin k) (z : α ⊕ β) {x y : P.Outcome} (h : x (grp z) = y (grp z)) :
    xi act j x z = xi act j y z := by
  unfold xi; rw [hdet x y j z h]

/-- The three tests which are sums over one neighbourhood. -/
lemma local_fail (b0 : 0 < b) (hb : ∀ u v, placeWalk W u v ≤ b) (j : Fin k) (i : Bool)
    (v : α ⊕ β) (φ : Bool → ℝ → ℝ)
    (hφ : ∀ c c' x x', (x = 0 ∨ x = 1) → (x' = 0 ∨ x' = 1) → |φ c x - φ c' x'| ≤ 1 / p)
    {m t V : ℝ} (hV : g * (b / p) * (1 / p) ≤ V) (V0 : 0 < V) (t0 : 0 ≤ t)
    (hm : (coloured P).expect
      (fun ω => ∑ w, placeWalk W v w * φ (ω (grp w)).2 (xi act j (uncolour ω) w)) = m) :
    (coloured P).prob (fun ω => t ≤ |(∑ w, placeWalk W v w * φ (ω (grp w)).2 (xi act j (uncolour ω) w)) - m|)
      ≤ 2 * Real.exp (-2 * t ^ 2 / V) := by
  classical
  rw [← hm]
  refine group_conc (coloured P) grp _ (fun w => placeWalk W v w / p) (g := g) (mx := b / p) (S := 1 / p)
    (fun w => div_nonneg (pw_nonneg hW _ _) hp.le) (fun l ω η he => ?_) hg g0.le
    (fun w => by gcongr; exact hb _ _) (div_nonneg b0.le hp.le) ?_ hV V0 t0
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_filter]
    refine sum_le_sum fun w _ => ?_
    split_ifs with c
    · rw [← mul_sub, abs_mul, abs_of_nonneg (pw_nonneg hW _ _), div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hφ _ _ _ _ (xi01 _ _ _ _) (xi01 _ _ _ _)) (pw_nonneg hW _ _)
    · have e : ω (grp w) = η (grp w) := he _ c
      have e2 : xi act j (uncolour ω) w = xi act j (uncolour η) w :=
        xi_dep hW grp act hdet hp hp1 hprob g0 hg j w (congrArg Prod.fst e)
      rw [e, e2, sub_self, abs_zero]
  · rw [← sum_div, pw_sum hW]

lemma local_mean (j : Fin k) (v : α ⊕ β) (φ : Bool → ℝ → ℝ) {q0 q1 : Bool → ℝ}
    (hφ : ∀ c x, (x = 0 ∨ x = 1) → φ c x = q0 c + q1 c * x) :
    (coloured P).expect
        (fun ω => ∑ w, placeWalk W v w * φ (ω (grp w)).2 (xi act j (uncolour ω) w))
      = (q0 true + q0 false) / 2 + (q1 true + q1 false) / 2 * p := by
  rw [expect_sum]
  have : ∀ w, (coloured P).expect (fun ω => placeWalk W v w * φ (ω (grp w)).2 (xi act j (uncolour ω) w))
      = placeWalk W v w * ((q0 true + q0 false) / 2 + (q1 true + q1 false) / 2 * p) := by
    intro w
    rw [expect_cmul]
    congr 1
    have e : (fun ω : (coloured P).Outcome => φ (ω (grp w)).2 (xi act j (uncolour ω) w))
        = fun ω => q0 (ω (grp w)).2 * (fun _ => (1 : ℝ)) (uncolour ω)
          - (-q1 (ω (grp w)).2) * (fun x => xi act j x w) (uncolour ω) := by
      funext ω
      rw [hφ _ _ (xi01 _ _ _ _)]; ring
    rw [e, expect_sub', colour_expect (grp w) q0 (fun _ => 1),
      colour_expect (grp w) (fun c => -q1 c) (fun x => xi act j x w), expect_const',
      xi_expect hW grp act hdet hp hp1 hprob g0 hg]
    ring
  rw [sum_congr rfl fun w _ => this w, ← sum_mul, pw_sum hW, one_mul]

include hedge in
/-- The moved defect, with the colours and the other variables frozen. -/
lemma moved_fail (j : Fin k) (i : Bool) (v : α ⊕ β) (J : ℕ) {e τ V : ℝ} (e0 : 0 < e)
    (he : ∀ u w, (Mw W ^ J) u w ≤ e)
    (hV : g * (2 * ((4 / p) ^ J * e) / p) * (2 * (4 / p) ^ J / p) ≤ V) (V0 : 0 < V) (τ0 : 0 ≤ τ)
    (c : P.ι → Bool) (z : P.Outcome) :
    P.prob (fun w => τ ≤ |movedT W (xi act j (fun l => if c l = i then w l else z l))
        (fun u => c (grp u)) p i J v|) ≤ 2 * Real.exp (-2 * τ ^ 2 / V) := by
  classical
  set mix : P.Outcome → P.Outcome := fun w l => if c l = i then w l else z l with hmix
  set col : α ⊕ β → Bool := fun u => c (grp u) with hcol
  have dep := @xi_dep α β _ _ _ _ W P k hW grp act hdet p hp hp1 hprob g g0 hg
  have frozen : ∀ w u, col u ≠ i → xi act j (mix w) u = xi act j z u := by
    intro w u cu
    exact dep j u (if_neg cu)
  set T : Matrix (α ⊕ β) (α ⊕ β) ℝ := arcT W (xi act j z) col p i with hT
  have hTm : ∀ w, arcT W (xi act j (mix w)) col p i = T := by
    intro w
    ext u y
    simp only [hT, arcT, Matrix.of_apply]
    split_ifs with cy
    · have hbd : bdeg W (xi act j (mix w)) col i u = bdeg W (xi act j z) col i u := by
        refine sum_congr rfl fun y' _ => ?_
        split_ifs with cy'
        · rw [frozen w y' cy']
        · rfl
      rw [hbd, frozen w y cy]
    · rfl
  set K : α ⊕ β → ℝ := fun u => (T ^ J) u v with hK
  have c4 : (0 : ℝ) ≤ 4 / p := div_nonneg (by norm_num) hp.le
  have xi0 : ∀ x u, 0 ≤ xi act j x u := fun x u => by rcases xi01 act j x u with h | h <;> rw [h]; norm_num
  have xi1 : ∀ x u, xi act j x u ≤ 1 := fun x u => by rcases xi01 act j x u with h | h <;> rw [h]; norm_num
  have p4 : (0 : ℝ) < p / 4 := by linarith
  have T0 : ∀ u y, 0 ≤ T u y := by
    intro u y
    simp only [hT, arcT, Matrix.of_apply]
    split_ifs
    · exact div_nonneg (mul_nonneg (pw_nonneg hW _ _) (xi0 _ _)) (p4.le.trans (le_max_right _ _))
    · exact le_rfl
  have Tle : ∀ u y, T u y ≤ 4 / p * Mw W u y := by
    intro u y
    have h0 := pw_nonneg hW u y
    simp only [hT, arcT, Matrix.of_apply, Mw_apply]
    split_ifs
    · rw [div_le_iff₀ (p4.trans_le (le_max_right _ _))]
      have h1 : 4 / p * placeWalk W u y * (p / 4) = placeWalk W u y := by field_simp
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (bdeg W (xi act j z) col i u) (p / 4))
        (mul_nonneg c4 h0)
      have h3 := mul_le_of_le_one_right h0 (xi1 z y)
      linarith
    · exact mul_nonneg c4 h0
  have Tpow : ∀ m u y, 0 ≤ (T ^ m) u y ∧ (T ^ m) u y ≤ (4 / p) ^ m * (Mw W ^ m) u y := by
    intro m
    induction m with
    | zero => intro u y; simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      intro u y
      rw [pow_succ T, Matrix.mul_apply, pow_succ (Mw W), Matrix.mul_apply, pow_succ (4 / p)]
      refine ⟨sum_nonneg fun l _ => mul_nonneg (ih _ _).1 (T0 _ _), ?_⟩
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      refine (mul_le_mul (ih u l).2 (Tle l y) (T0 _ _)
        (mul_nonneg (pow_nonneg c4 _) (Mpow_nonneg hW _ _ _))).trans_eq ?_
      ring
  have K0 : ∀ u, 0 ≤ K u := fun u => (Tpow J u v).1
  have Kmx : ∀ u, K u ≤ (4 / p) ^ J * e := fun u =>
    (Tpow J u v).2.trans (mul_le_mul_of_nonneg_left (he _ _) (pow_nonneg c4 _))
  have Ksum : ∑ u, K u ≤ (4 / p) ^ J := by
    refine (sum_le_sum fun u _ => (Tpow J u v).2).trans_eq ?_
    rw [← mul_sum, Mpow_col hW, mul_one]
  set Dw : P.Outcome → α ⊕ β → ℝ := fun w u =>
    ∑ y, if col y = i then placeWalk W u y * (1 - xi act j (mix w) y / p) else 0 with hDw
  set f : P.Outcome → ℝ := fun w => ∑ u, K u * side u * (xi act j (mix w) u * Dw w u) with hf
  have fm : ∀ w, movedT W (xi act j (mix w)) col p i J v = f w := by
    intro w
    unfold movedT
    rw [hTm]
    refine sum_congr rfl fun u _ => ?_
    have : defect W (xi act j (mix w)) col p i u = Dw w u := by
      simp only [hDw]; rfl
    rw [this]
    simp only [hK]; ring
  -- the mean vanishes
  have mean : P.expect f = 0 := by
    simp only [hf]
    rw [expect_sum]
    refine sum_eq_zero fun u _ => ?_
    rw [expect_cmul]
    have e1 : (fun w => xi act j (mix w) u * Dw w u) = fun w => ∑ y,
        xi act j (mix w) u * (if col y = i then placeWalk W u y * (1 - xi act j (mix w) y / p) else 0) := by
      funext w
      simp only [hDw, mul_sum]
    rw [e1, expect_sum, sum_eq_zero, mul_zero]
    intro y _
    by_cases cy : col y = i
    swap
    · simp only [if_neg cy, mul_zero]; exact expect_const' P 0
    by_cases cP : placeWalk W u y = 0
    · simp only [cP, zero_mul, ite_self, mul_zero]; exact expect_const' P 0
    have ne := hedge u y cP
    have ey : ∀ w, xi act j (mix w) y = xi act j w y := fun w => dep j y (if_pos cy)
    have e2 : (fun w => xi act j (mix w) u *
          (if col y = i then placeWalk W u y * (1 - xi act j (mix w) y / p) else 0))
        = fun w => placeWalk W u y * ((1 - xi act j w y / p) * xi act j (mix w) u) := by
      funext w
      rw [if_pos cy, ey]; ring
    rw [e2, expect_cmul, expect_indep P (fun l => l = grp y)]
    · have : P.expect (fun w => 1 - xi act j w y / p) = 0 := by
        have e3 : (fun w => 1 - xi act j w y / p) = fun w => 1 - p⁻¹ * xi act j w y := by
          funext w; ring
        rw [e3, expect_sub', expect_cmul, expect_const',
          xi_expect hW grp act hdet hp hp1 hprob g0 hg, inv_mul_cancel₀ hp.ne', sub_self]
      rw [this, zero_mul, mul_zero]
    · intro x x' h
      rw [dep j y (h _ rfl)]
    · intro x x' h
      refine dep j u ?_
      simp only [hmix]
      split_ifs
      exacts [h _ ne, rfl]
  -- bounded differences
  set cz : α ⊕ β → ℝ := fun y => (K y + ∑ u, K u * placeWalk W u y) / p with hcz
  have cz0 : ∀ y, 0 ≤ cz y := fun y =>
    div_nonneg (add_nonneg (K0 y) (sum_nonneg fun u _ => mul_nonneg (K0 u) (pw_nonneg hW _ _))) hp.le
  have czmx : ∀ y, cz y ≤ 2 * ((4 / p) ^ J * e) / p := by
    intro y
    have h1 : ∑ u, K u * placeWalk W u y ≤ (4 / p) ^ J * e := by
      refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (Kmx u) (pw_nonneg hW _ _)).trans_eq ?_
      rw [← mul_sum, pw_sum' hW, mul_one]
    have := Kmx y
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  have swapKP : ∑ y, ∑ u, K u * placeWalk W u y = ∑ u, K u := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => by rw [← mul_sum, pw_sum hW, mul_one]
  have czS : ∑ y, cz y ≤ 2 * (4 / p) ^ J / p := by
    simp only [hcz]
    rw [← sum_div, sum_add_distrib, swapKP]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  have bd : ∀ l (w w' : P.Outcome), (∀ m, m ≠ l → w m = w' m) →
      |f w - f w'| ≤ ∑ y ∈ univ.filter (fun y => grp y = l), cz y := by
    intro l w w' hww
    set I : α ⊕ β → ℝ := fun y => if grp y = l then 1 else 0 with hI
    have diff : ∀ y, |xi act j (mix w) y - xi act j (mix w') y| ≤ I y := by
      intro y
      simp only [hI]
      split_ifs with cy
      · rw [abs_le]
        have := xi0 (mix w) y; have := xi1 (mix w) y
        have := xi0 (mix w') y; have := xi1 (mix w') y
        constructor <;> linarith
      · have : xi act j (mix w) y = xi act j (mix w') y := by
          refine dep j y ?_
          simp only [hmix]
          split_ifs
          exacts [hww _ cy, rfl]
        rw [this, sub_self, abs_zero]
    have q01 : ∀ x y, |1 - xi act j x y / p| ≤ 1 / p := by
      intro x y
      have p1 : 1 ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
      rcases xi01 act j x y with h | h <;> rw [h]
      · simpa using p1
      · rw [abs_le]; constructor <;> linarith [one_div_pos.2 hp]
    have Dabs : ∀ x u, |Dw x u| ≤ 1 / p := by
      intro x u
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun y => placeWalk W u y * (1 / p)) fun y _ => ?_).trans_eq ?_
      · split_ifs
        · rw [abs_mul, abs_of_nonneg (pw_nonneg hW _ _)]
          exact mul_le_mul_of_nonneg_left (q01 _ _) (pw_nonneg hW _ _)
        · rw [abs_zero]; exact mul_nonneg (pw_nonneg hW _ _) (one_div_nonneg.2 hp.le)
      · rw [← sum_mul, pw_sum hW, one_mul]
    have Ddiff : ∀ u, |Dw w u - Dw w' u| ≤ ∑ y, placeWalk W u y * I y / p := by
      intro u
      simp only [hDw]
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      have I0 : 0 ≤ I y := by simp only [hI]; split_ifs <;> norm_num
      split_ifs
      · rw [← mul_sub, abs_mul, abs_of_nonneg (pw_nonneg hW _ _), mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pw_nonneg hW _ _)
        have : 1 - xi act j (mix w) y / p - (1 - xi act j (mix w') y / p)
            = -((xi act j (mix w) y - xi act j (mix w') y) / p) := by ring
        rw [this, abs_neg, abs_div, abs_of_pos hp]
        exact div_le_div_of_nonneg_right (diff y) hp.le
      · rw [sub_self, abs_zero]
        exact div_nonneg (mul_nonneg (pw_nonneg hW _ _) I0) hp.le
    have term : ∀ u, |K u * side u * (xi act j (mix w) u * Dw w u)
          - K u * side u * (xi act j (mix w') u * Dw w' u)|
        ≤ K u * (I u / p + ∑ y, placeWalk W u y * I y / p) := by
      intro u
      have s1 : |side u| = 1 := by rcases u with a | a <;> simp [side]
      rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (K0 u), s1, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (K0 u)
      have split : xi act j (mix w) u * Dw w u - xi act j (mix w') u * Dw w' u
          = (xi act j (mix w) u - xi act j (mix w') u) * Dw w u
            + xi act j (mix w') u * (Dw w u - Dw w' u) := by ring
      rw [split]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, div_eq_mul_one_div]
        exact mul_le_mul (diff u) (Dabs _ _) (abs_nonneg _) ((abs_nonneg _).trans (diff u))
      · rw [abs_mul, abs_of_nonneg (xi0 _ _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (xi1 _ _)).trans (Ddiff u)
    simp only [hf]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ => term u).trans_eq ?_)
    have r : ∑ y ∈ univ.filter (fun y => grp y = l), cz y = ∑ y, I y * cz y := by
      rw [sum_filter]
      exact sum_congr rfl fun y _ => by simp only [hI, ite_mul, one_mul, zero_mul]
    have l1 : ∑ u, K u * (I u / p + ∑ y, placeWalk W u y * I y / p)
        = ∑ u, I u * K u / p + ∑ y, I y * (∑ u, K u * placeWalk W u y) / p := by
      have : ∑ y, I y * (∑ u, K u * placeWalk W u y) / p = ∑ u, ∑ y, K u * (placeWalk W u y * I y / p) := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum, sum_div]
        exact sum_congr rfl fun u _ => by ring
      rw [this, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_add, mul_sum]
      congr 1
      ring
    rw [r, l1, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by simp only [hcz]; ring
  have key := group_conc P grp f cz (g := g) (mx := 2 * ((4 / p) ^ J * e) / p) (S := 2 * (4 / p) ^ J / p)
    (V := V) (t := τ) cz0 bd hg g0.le czmx
    (div_nonneg (mul_nonneg zero_le_two (mul_nonneg (pow_nonneg c4 _) e0.le)) hp.le) czS hV V0 τ0
  rw [mean] at key
  simp only [sub_zero] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  funext w
  rw [fm]

end Fail

/-- **Every test fails with probability at most `θ`.** -/
lemma tests_fail (hW : Bistochastic₂ W) (grp : α ⊕ β → P.ι) (act : P.Outcome → Fin k → α ⊕ β → Bool)
    (hdet : ∀ ω ω' j z, ω (grp z) = ω' (grp z) → act ω j z = act ω' j z) {p t0 τ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hprob : ∀ j z, P.prob (fun ω => act ω j z = true) = p)
    (hedge : ∀ u v, placeWalk W u v ≠ 0 → grp u ≠ grp v)
    {g b e V1 V3 θ : ℝ} (g0 : 0 < g) (hg : ∀ i, ((univ.filter fun z => grp z = i).card : ℝ) ≤ g)
    (b0 : 0 < b) (hb : ∀ u v, placeWalk W u v ≤ b) {J : ℕ} (e0 : 0 < e) (he : ∀ u w, (Mw W ^ J) u w ≤ e)
    (hV1 : g * (b / p) * (1 / p) ≤ V1) (V10 : 0 < V1)
    (hV3 : g * (2 * ((4 / p) ^ J * e) / p) * (2 * (4 / p) ^ J / p) ≤ V3) (V30 : 0 < V3)
    (t00 : 0 ≤ t0) (τ0 : 0 ≤ τ) (tp : t0 ≤ p / 4)
    (θ1 : 2 * Real.exp (-2 * t0 ^ 2 / V1) ≤ θ) (θ3 : 2 * Real.exp (-2 * τ ^ 2 / V3) ≤ θ)
    (j : Fin k) (kind : Fin 4) (i : Bool) (v : α ⊕ β) :
    (coloured P).prob (fun ω => bad W p t0 τ J (xi act j (uncolour ω)) (fun z => (ω (grp z)).2) kind i v)
      ≤ θ := by
  classical
  have mono : ∀ t, t0 ≤ t → 2 * Real.exp (-2 * t ^ 2 / V1) ≤ θ := by
    intro t ht
    refine le_trans ?_ θ1
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have := pow_le_pow_left₀ t00 ht 2
    exact div_le_div_of_nonneg_right (by linarith) V10.le
  have lf := fun (φ : Bool → ℝ → ℝ) hφ {m t : ℝ} (ht : 0 ≤ t) hm =>
    local_fail hW grp act hdet hp hp1 hprob g0 hg b0 hb j i v φ hφ (m := m) hV1 V10 ht hm
  have lm := fun (φ : Bool → ℝ → ℝ) (q0 q1 : Bool → ℝ) hφ =>
    local_mean hW grp act hdet hp hp1 hprob g0 hg j v φ (q0 := q0) (q1 := q1) hφ
  have p1 : 1 ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
  have bounded : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |x - y| ≤ 1 / p := by
    intro x y _ _ _ _
    rw [abs_le]; constructor <;> linarith
  unfold bad
  split_ifs
  · set φ : Bool → ℝ → ℝ := fun _ x => x with hφ
    have hm := lm φ (fun _ => 0) (fun _ => 1) (fun c x _ => by simp [hφ])
    have hm' : (coloured P).expect (fun ω => ∑ w, placeWalk W v w * φ (ω (grp w)).2 (xi act j (uncolour ω) w)) = p := by
      rw [hm]; ring
    refine (prob_mono' (coloured P) fun ω h => ?_).trans ((lf φ (fun c c' x x' hx hx' => ?_)
      (show (0 : ℝ) ≤ p / 2 by linarith) hm').trans (mono _ (by linarith)))
    · have h2 := h.2
      change ∑ w, placeWalk W v w * xi act j (uncolour ω) w < p / 2 at h2
      simp only [hφ]
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · refine bounded _ _ ?_ ?_ ?_ ?_ <;>
        rcases hx with h | h <;> rcases hx' with h' | h' <;> simp [hφ, h, h']
  · set φ : Bool → ℝ → ℝ := fun c x => if c ≠ i then x else 0 with hφ
    have hm := lm φ (fun _ => 0) (fun c => if c ≠ i then 1 else 0)
      (fun c x _ => by simp only [hφ]; split_ifs <;> ring)
    have hm' : (coloured P).expect (fun ω => ∑ w, placeWalk W v w * φ (ω (grp w)).2 (xi act j (uncolour ω) w))
        = p / 2 := by
      rw [hm]; cases i <;> norm_num <;> ring
    refine (prob_mono' (coloured P) fun ω h => ?_).trans ((lf φ (fun c c' x x' hx hx' => ?_)
      (show (0 : ℝ) ≤ p / 4 by linarith) hm').trans (mono _ tp))
    · have h2 := h.2
      have e2 : bdeg W (xi act j (uncolour ω)) (fun z => (ω (grp z)).2) i v
          = ∑ w, placeWalk W v w * φ (ω (grp w)).2 (xi act j (uncolour ω) w) := by
        refine sum_congr rfl fun w _ => ?_
        simp only [hφ]
        split_ifs <;> ring
      rw [e2] at h2
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · refine bounded _ _ ?_ ?_ ?_ ?_ <;>
        rcases hx with h | h <;> rcases hx' with h' | h' <;> simp only [hφ, h, h'] <;>
        split_ifs <;> norm_num
  · set φ : Bool → ℝ → ℝ := fun c x => if c = i then 1 - x / p else 0 with hφ
    have hm := lm φ (fun c => if c = i then 1 else 0) (fun c => if c = i then -p⁻¹ else 0)
      (fun c x _ => by simp only [hφ]; split_ifs <;> ring)
    have hm' : (coloured P).expect (fun ω => ∑ w, placeWalk W v w * φ (ω (grp w)).2 (xi act j (uncolour ω) w))
        = 0 := by
      rw [hm]; cases i <;> simp <;> field_simp <;> ring
    refine (prob_mono' (coloured P) fun ω h => ?_).trans ((lf φ (fun c c' x x' hx hx' => ?_)
      t00 hm').trans (mono _ le_rfl))
    · have e2 : defect W (xi act j (uncolour ω)) (fun z => (ω (grp z)).2) p i v
          = ∑ w, placeWalk W v w * φ (ω (grp w)).2 (xi act j (uncolour ω) w) := by
        refine sum_congr rfl fun w _ => ?_
        simp only [hφ]
        split_ifs <;> ring
      rw [e2] at h
      rw [sub_zero]
      exact h.le
    · have vals : ∀ d y, (y = 0 ∨ y = 1) → φ d y = 0 ∨ φ d y = 1 ∨ φ d y = 1 - 1 / p := by
        intro d y hy
        simp only [hφ]
        split_ifs
        swap
        · exact Or.inl rfl
        rcases hy with h | h <;> rw [h]
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inr rfl)
      rw [abs_le]
      rcases vals c x hx with h | h | h <;> rcases vals c' x' hx' with h' | h' | h' <;> rw [h, h'] <;>
        constructor <;> linarith
  · refine le_trans (prob_mono' (coloured P) (B := fun ω => τ ≤ |movedT W (xi act j (uncolour ω))
      (fun z => (ω (grp z)).2) p i J v|) fun ω h => h.le) ?_
    refine coloured_prob_le (P := P) (fun x c => τ ≤ |movedT W (xi act j x) (fun z => c (grp z)) p i J v|)
      fun c => ?_
    refine le_trans ?_ θ3
    have key := moved_fail hW grp act hdet hp hp1 hprob hedge g0 hg j i v J e0 he hV3 V30 τ0 c
    have split := sum_mix P (fun l => c l = i) (fun x =>
      if τ ≤ |movedT W (xi act j x) (fun z => c (grp z)) p i J v| then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at split
    unfold FinProd.prob
    rw [split]
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (key z) (P.weight_nonneg z)).trans_eq ?_
    rw [← sum_mul, P.sum_weight, one_mul]

end Realization.Slicing
