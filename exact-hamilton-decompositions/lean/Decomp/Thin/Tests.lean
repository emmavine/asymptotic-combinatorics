module

public import Decomp.Thin.Local
public import Decomp.Thin.Walks

@[expose] public section

/-!
# The tests of the sparsification

* `walkTests j t`: `|(P ^ j dv (R - Y))_z| ≤ t`, for each place `z` (`j = 0`: the degrees).
* `rectTests τ m₀`: `|∑ (R - Y)| ≤ τ |W|` on the set `W` of the places of each walk of length `l ≤ m₀` with `l ≤ 2 |W|`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Matrix ArcMarginals Realization Realization.Slicing Realization.Witness Decomp.Sector

noncomputable section

variable {E Q : Type} [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q] {cls : E → Q} {p : E → ℝ}
  {h0 : ∀ e, 0 ≤ p e} {h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1}
  {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {g : ℝ} {i : α × β → E}

/-! ## Walk tests -/

/-- The coefficients of `(P ^ j dv M) z`. -/
def wc (Y : α → β → ℝ) (j : ℕ) (z : α ⊕ β) (x : α) (y : β) : ℝ := (Mw Y ^ j) z (.inl x) - (Mw Y ^ j) z (.inr y)

lemma wc_sum (M : α → β → ℝ) (j : ℕ) (z : α ⊕ β) : ∑ x, ∑ y, wc Y j z x y * M x y = ((Mw Y ^ j) *ᵥ dv M) z := by
  change _ = ∑ u, (Mw Y ^ j) z u * dv M u
  rw [sum_dv]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_comm _ _

lemma wc_ball (hY : Bistochastic₂ Y) {j : ℕ} {z : α ⊕ β} {x : α} {y : β} (h : wc Y j z x y ≠ 0) :
    .inl x ∈ ball Y j z ∨ .inr y ∈ ball Y j z := by
  by_contra c
  rw [not_or] at c
  have a1 : (Mw Y ^ j) z (.inl x) = 0 := by by_contra h'; exact c.1 (Mpow_ball hY j h')
  have a2 : (Mw Y ^ j) z (.inr y) = 0 := by by_contra h'; exact c.2 (Mpow_ball hY j h')
  exact h (by unfold wc; rw [a1, a2, sub_zero])

/-- The walk tests. -/
def walkTests (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1) (Y : α → β → ℝ) (g : ℝ) (i : α × β → E)
    (j : ℕ) (t : ℝ) : Tests (choice cls p h0 h1) where
  T := α ⊕ β
  vars z := readsOf cls Y i fun x y => wc Y j z x y ≠ 0
  fails z ω := t < |∑ x, ∑ y, wc Y j z x y * dev cls Y g i ω x y|
  local_ z ω ω' h := by rw [lin_congr h]

lemma walk_prob (hY : Bistochastic₂ Y) (H : Emb p Y g i) {j : ℕ} {ε t : ℝ} (he : ∀ u v, (Mw Y ^ j) u v ≤ ε) (ε0 : 0 < ε) (t0 : 0 ≤ t)
    (t1 : t ≤ 1) (z : α ⊕ β) :
    (choice cls p h0 h1).prob ((walkTests h0 h1 Y g i j t).fails z) ≤ 2 * Real.exp (-(t ^ 2 * g / (8 * ε))) := by
  have g0 := H.pos
  have P0 := fun u => Mpow_nonneg hY j z u
  have h := dev_tail (cls := cls) (h0 := h0) (h1 := h1) H (wc Y j z) (V := 2 * ε / g) (t := t) (by positivity) t0 ?_ fun x y => ?_
  · refine h.trans (le_of_eq ?_)
    congr 3; field_simp; ring
  · rw [mul_div_cancel₀ _ g0.ne']
    have h2 : En Y (fun u => (Mw Y ^ j) z u) ≤ 2 * 1 * ∑ u, (Mw Y ^ j) z u ^ 2 :=
      En_le_norm hY.nonneg (fun x => (hY.row x).le) (fun y => (hY.col y).le) _
    have h3 : ∑ u, (Mw Y ^ j) z u ^ 2 ≤ ε := by
      calc ∑ u, (Mw Y ^ j) z u ^ 2 ≤ ∑ u, ε * (Mw Y ^ j) z u := sum_le_sum fun u _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (he z u) (P0 u)
        _ = ε := by rw [← mul_sum, Mpow_row hY, mul_one]
    calc _ = En Y (fun u => (Mw Y ^ j) z u) := rfl
      _ ≤ 2 * ε := by linarith
  · rw [mul_div_cancel₀ _ g0.ne']
    have a1 : |wc Y j z x y| ≤ ε := abs_le.2 ⟨by unfold wc; linarith [P0 (.inl x), he z (.inr y)], by unfold wc; linarith [P0 (.inr y), he z (.inl x)]⟩
    nlinarith [abs_nonneg (wc Y j z x y)]

lemma walk_card (hY : Bistochastic₂ Y) {d : ℕ} (hd : ∀ u, #(near Y u) ≤ d) (j : ℕ) (t : ℝ) (z : α ⊕ β) :
    #((walkTests h0 h1 Y g i j t).vars z) ≤ 2 * (d ^ j * d) :=
  (card_reads hY hd (ball Y j z) fun x y h => wc_ball hY h).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (ball_card j hd z)))

lemma walk_risk (hY : Bistochastic₂ Y) {d : ℕ} (hd : ∀ u, #(near Y u) ≤ d) {j : ℕ} {t r m : ℝ} (r0 : 0 ≤ r)
    (hr : ∀ z, (choice cls p h0 h1).prob ((walkTests h0 h1 Y g i j t).fails z) ≤ r) (q : Q)
    (hq : (#(univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q) : ℝ) ≤ m) :
    ∑ z ∈ univ.filter (fun z => q ∈ (walkTests h0 h1 Y g i j t).vars z), (choice cls p h0 h1).prob ((walkTests h0 h1 Y g i j t).fails z)
      ≤ m * (2 * d ^ j * r) := by
  classical
  have key := sum_reads (cls := cls) (Y := Y) (i := i) (fun (z : α ⊕ β) x y => wc Y j z x y ≠ 0) (fun _ => r) (fun _ => r0) q
    (r := 2 * d ^ j * r) (by positivity) hq fun x y _ => ?_
  · refine (sum_le_sum fun z _ => hr z).trans (le_trans (le_of_eq ?_) key)
    refine sum_congr ?_ fun _ _ => rfl
    ext z; exact ⟨fun h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩, fun h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩⟩
  · refine (le_of_eq (sum_filter (fun z : α ⊕ β => wc Y j z x y ≠ 0) fun _ => r).symm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ r0
    have sub : (univ.filter fun z : α ⊕ β => wc Y j z x y ≠ 0) ⊆ ball Y j (.inl x) ∪ ball Y j (.inr y) := fun z hz => by
      rcases wc_ball hY (mem_filter.1 hz).2 with c | c
      · exact mem_union_left _ ((ball_symm j _ _).1 c)
      · exact mem_union_right _ ((ball_symm j _ _).1 c)
    have b := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (ball_card j hd _) (ball_card j hd _)))
    calc (#(univ.filter fun z : α ⊕ β => wc Y j z x y ≠ 0) : ℝ) ≤ ((d ^ j + d ^ j : ℕ) : ℝ) := by exact_mod_cast b
      _ = _ := by push_cast; ring

/-! ## Rectangle tests -/

/-- Adjacency of places. -/
def adj (Y : α → β → ℝ) (u v : α ⊕ β) : Prop := placeWalk Y u v ≠ 0

lemma adj_symm (u v : α ⊕ β) (h : adj Y u v) : adj Y v u := by unfold adj at *; rwa [pw_symm]

open Classical in
lemma adj_card (hY : Bistochastic₂ Y) {d : ℕ} (hd : ∀ u, #(near Y u) ≤ d) (u : α ⊕ β) : #(univ.filter fun v => adj Y u v) ≤ d := by
  refine (card_le_card fun v hv => ?_).trans (hd u)
  have h := adj_mem_ball hY (mem_filter.1 hv).2
  simpa only [ball, near, pow_one] using h

/-- The coefficients of the sum over `W × W`. -/
def rc (W : Finset (α ⊕ β)) (x : α) (y : β) : ℝ := if .inl x ∈ W ∧ .inr y ∈ W then 1 else 0

lemma rc_sum (M : α → β → ℝ) (W : Finset (α ⊕ β)) : ∑ x, ∑ y, rc W x y * M x y = ∑ x, ∑ y, cut M W x y :=
  sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold rc cut; split_ifs <;> simp

lemma rc_ne {W : Finset (α ⊕ β)} {x : α} {y : β} (h : rc W x y ≠ 0) : .inl x ∈ W ∧ .inr y ∈ W := by
  by_contra c; exact h (if_neg c)

/-- The rectangle condition fails on the set `W`. -/
def badSet (cls : E → Q) (Y : α → β → ℝ) (g : ℝ) (i : α × β → E) (τ : ℝ) (W : Finset (α ⊕ β)) (ω : Q → Option E) : Prop :=
  τ * #W < |∑ x, ∑ y, rc W x y * dev cls Y g i ω x y|

lemma bad_prob (hY : Bistochastic₂ Y) (H : Emb p Y g i) {τ : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) {W : Finset (α ⊕ β)} (hW : W.Nonempty) :
    (choice cls p h0 h1).prob (badSet cls Y g i τ W) ≤ 2 * Real.exp (-(τ ^ 2 * g / 4 * #W)) := by
  have g0 := H.pos
  have w0 : (1 : ℝ) ≤ #W := by exact_mod_cast hW.card_pos
  have h := dev_tail (cls := cls) (h0 := h0) (h1 := h1) H (rc W) (V := #W / g) (t := τ * #W) (by positivity) (by positivity) ?_ fun x y => ?_
  · refine h.trans (le_of_eq ?_)
    congr 3
    have : (#W : ℝ) ≠ 0 := by linarith
    field_simp
  · rw [mul_div_cancel₀ _ g0.ne']
    calc ∑ x, ∑ y, Y x y * rc W x y ^ 2 ≤ ∑ x, ∑ y, (if .inl x ∈ W then Y x y else 0) := sum_le_sum fun x _ => sum_le_sum fun y _ => by
          have := hY.nonneg x y
          by_cases a : (.inl x : α ⊕ β) ∈ W <;> by_cases b : (.inr y : α ⊕ β) ∈ W <;> simp [rc, a, b, this]
      _ = ∑ x : α, if (.inl x : α ⊕ β) ∈ W then (1 : ℝ) else 0 := sum_congr rfl fun x _ => by split_ifs <;> simp [hY.row]
      _ ≤ #W := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_le_card_of_injOn Sum.inl (fun x hx => (mem_filter.1 hx).2) Sum.inl_injective.injOn
  · rw [mul_div_cancel₀ _ g0.ne']
    have a1 : |rc W x y| ≤ 1 := by unfold rc; split_ifs <;> simp
    have a2 : 0 ≤ τ * #W := by positivity
    have a3 : τ * #W ≤ #W := mul_le_of_le_one_left (by linarith) τ1
    nlinarith [abs_nonneg (rc W x y)]

/-- The set of the places of a walk, and the condition on the walk. -/
def pl {l : ℕ} (w : Fin l → α ⊕ β) : Finset (α ⊕ β) := (List.ofFn w).toFinset

def good (Y : α → β → ℝ) {l : ℕ} (w : Fin l → α ⊕ β) : Prop := (List.ofFn w).IsChain (adj Y) ∧ l ≤ 2 * #(pl w)

lemma pl_card {l : ℕ} (w : Fin l → α ⊕ β) : #(pl w) ≤ l := (List.toFinset_card_le _).trans_eq (List.length_ofFn)

lemma bad_congr {τ : ℝ} {W : Finset (α ⊕ β)} {ω ω' : Q → Option E} (h : ∀ q ∈ readsOf cls Y i (fun x y => rc W x y ≠ 0), ω q = ω' q) :
    badSet cls Y g i τ W ω ↔ badSet cls Y g i τ W ω' := by
  unfold badSet; rw [lin_congr h]

/-- The rectangle tests. -/
def rectTests (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1) (Y : α → β → ℝ) (g : ℝ) (i : α × β → E)
    (τ : ℝ) (m₀ : ℕ) : Tests (choice cls p h0 h1) where
  T := Σ l : Fin (m₀ + 1), (Fin l → α ⊕ β)
  vars w := readsOf cls Y i fun x y => rc (pl w.2) x y ≠ 0
  fails w ω := good Y w.2 ∧ badSet cls Y g i τ (pl w.2) ω
  local_ w ω ω' h := by rw [bad_congr h]

open Classical in
/-- The failure probability of a walk of any length. -/
lemma good_prob (hY : Bistochastic₂ Y) (H : Emb p Y g i) {τ : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) {l : ℕ} (w : Fin l → α ⊕ β) :
    (choice cls p h0 h1).prob (fun ω => good Y w ∧ badSet cls Y g i τ (pl w) ω)
      ≤ if (List.ofFn w).IsChain (adj Y) then 2 * Real.exp (-(τ ^ 2 * g / 8 * l)) else 0 := by
  by_cases c : good Y w
  · rw [if_pos c.1]
    rcases (pl w).eq_empty_or_nonempty with e | e
    · refine le_trans ((choice cls p h0 h1).prob_mono (B := fun _ => False) fun ω hω => ?_) ((FinProd.prob_false _).trans_le (by positivity))
      have := hω.2
      unfold badSet at this
      rw [e] at this
      simp [rc] at this
    · refine ((choice cls p h0 h1).prob_mono fun ω hω => hω.2).trans ((bad_prob hY H τ0 τ1 e).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
      have h2 : (l : ℝ) ≤ 2 * #(pl w) := by exact_mod_cast c.2
      have h3 : 0 ≤ τ ^ 2 * g / 8 := by have := H.pos; positivity
      have := mul_le_mul_of_nonneg_left h2 h3
      linarith
  · refine le_trans ((choice cls p h0 h1).prob_mono (B := fun _ => False) fun ω hω => c hω.1) ((FinProd.prob_false _).trans_le ?_)
    split_ifs <;> positivity

lemma rect_card (hY : Bistochastic₂ Y) {d : ℕ} (hd : ∀ u, #(near Y u) ≤ d) {l : ℕ} (w : Fin l → α ⊕ β) :
    #(readsOf cls Y i fun x y => rc (pl w) x y ≠ 0) ≤ 2 * (l * d) :=
  (card_reads hY hd (pl w) fun x y h => Or.inl (rc_ne h).1).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pl_card w)))

open Classical in
lemma rect_risk (hY : Bistochastic₂ Y) (H : Emb p Y g i) {d : ℕ} (d1 : 1 ≤ d) (hd : ∀ u, #(near Y u) ≤ d) {τ : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1)
    (m₀ : ℕ) {m : ℝ} (q : Q) (hq : (#(univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q) : ℝ) ≤ m) :
    ∑ w ∈ univ.filter (fun w => q ∈ (rectTests h0 h1 Y g i τ m₀).vars w), (choice cls p h0 h1).prob ((rectTests h0 h1 Y g i τ m₀).fails w)
      ≤ m * ∑ l ∈ range (m₀ + 1), l * d ^ l * (2 * Real.exp (-(τ ^ 2 * g / 8 * l))) := by
  have key := sum_reads (cls := cls) (Y := Y) (i := i) (T := Σ l : Fin (m₀ + 1), (Fin l → α ⊕ β)) (fun w x y => rc (pl w.2) x y ≠ 0)
    (fun w => (choice cls p h0 h1).prob ((rectTests h0 h1 Y g i τ m₀).fails w)) (fun w => FinProd.prob_nonneg _ _) q
    (r := ∑ l ∈ range (m₀ + 1), l * d ^ l * (2 * Real.exp (-(τ ^ 2 * g / 8 * l)))) (sum_nonneg fun l _ => by positivity) hq fun x y _ => ?_
  · refine le_trans (le_of_eq ?_) key
    refine sum_congr ?_ fun _ _ => rfl
    ext z; exact ⟨fun h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩, fun h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩⟩
  · rw [Fintype.sum_sigma]
    refine (le_of_eq (Fin.sum_univ_eq_sum_range (fun l => ∑ w : Fin l → α ⊕ β, if rc (pl w) x y ≠ 0 then
      (choice cls p h0 h1).prob (fun ω => good Y w ∧ badSet cls Y g i τ (pl w) ω) else 0) (m₀ + 1))).trans ?_
    refine sum_le_sum fun l _ => ?_
    set e := 2 * Real.exp (-(τ ^ 2 * g / 8 * l)) with he
    have e0 : 0 ≤ e := by positivity
    calc _ ≤ ∑ w : Fin l → α ⊕ β, ((if (List.ofFn w).IsChain (adj Y) ∧ .inl x ∈ List.ofFn w then 1 else 0 : ℕ) : ℝ) * e := by
          refine sum_le_sum fun w _ => ?_
          split_ifs with a b b
          · refine (good_prob hY H τ0 τ1 w).trans ?_
            rw [if_pos b.1]; push_cast; rw [one_mul]
          · refine (good_prob hY H τ0 τ1 w).trans ?_
            rw [if_neg fun c => b ⟨c, List.mem_toFinset.1 (rc_ne a).1⟩]; push_cast; rw [zero_mul]
          · positivity
          · positivity
      _ ≤ _ := by
          rw [← sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ e0
          have b : ∑ w : Fin l → α ⊕ β, (if (List.ofFn w).IsChain (adj Y) ∧ .inl x ∈ List.ofFn w then 1 else 0) ≤ l * d ^ l := by
            convert walks_through adj_symm d1 (adj_card hY hd) l (.inl x)
          exact_mod_cast b

end

end Decomp.Thin
