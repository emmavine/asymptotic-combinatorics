module

public import Decomp.Thin.Choice
public import Decomp.Thin.Defs
public import Decomp.Thin.Energy

@[expose] public section

/-!
# One sector inside the random choice

`Emb`: the entries of the sector `Y` are entries of the random choice, with the probabilities `g Y`. `dev` is the matrix `R - Y`.
Every linear function of `dev` has the tail and the second moment of `Thin/Choice`, and reads the classes of its entries.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset ArcMarginals Realization Realization.Slicing Realization.Witness Decomp.Sector

noncomputable section

variable {E Q : Type} [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q] {cls : E → Q} {p : E → ℝ}
  {h0 : ∀ e, 0 ≤ p e} {h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1}
  {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {g : ℝ} {i : α × β → E}

/-- The entries of `Y` are entries of the choice, with probabilities `g Y`. -/
structure Emb (p : E → ℝ) (Y : α → β → ℝ) (g : ℝ) (i : α × β → E) : Prop where
  inj : Function.Injective i
  prob : ∀ x y, p (i (x, y)) = g * Y x y
  pos : 0 < g

/-- The entry is chosen. -/
def sel (cls : E → Q) (Y : α → β → ℝ) (i : α × β → E) (ω : Q → Option E) (x : α) (y : β) : Prop :=
  Y x y ≠ 0 ∧ ω (cls (i (x, y))) = some (i (x, y))

/-- `R - Y`. -/
def dev (cls : E → Q) (Y : α → β → ℝ) (g : ℝ) (i : α × β → E) (ω : Q → Option E) (x : α) (y : β) : ℝ :=
  scaled (sel cls Y i ω) g x y - Y x y

lemma dev_zero {ω : Q → Option E} {x : α} {y : β} (h : Y x y = 0) : dev cls Y g i ω x y = 0 := by
  simp [dev, scaled, ones, sel, h]

/-- The coefficients in the choice of a linear function of `dev`. -/
def coef (Y : α → β → ℝ) (g : ℝ) (i : α × β → E) (c : α → β → ℝ) : E → ℝ :=
  Function.extend i (fun e => if Y e.1 e.2 ≠ 0 then c e.1 e.2 / g else 0) 0

lemma coef_apply (H : Emb p Y g i) (c : α → β → ℝ) (e : α × β) : coef Y g i c (i e) = if Y e.1 e.2 ≠ 0 then c e.1 e.2 / g else 0 :=
  H.inj.extend_apply _ _ e

lemma sum_coef (H : Emb p Y g i) (c : α → β → ℝ) (φ : E → ℝ → ℝ) (hφ : ∀ e, φ e 0 = 0) :
    ∑ e, φ e (coef Y g i c e) = ∑ x, ∑ y, φ (i (x, y)) (if Y x y ≠ 0 then c x y / g else 0) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective i H.inj _ _ (fun e he => ?_) fun e => ?_).symm
  · unfold coef
    rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => he ⟨a, ha⟩)]; exact hφ e
  · rw [coef_apply H]

lemma csum_dev (H : Emb p Y g i) (c : α → β → ℝ) (ω : Q → Option E) :
    csum cls p (coef Y g i c) ω = ∑ x, ∑ y, c x y * dev cls Y g i ω x y := by
  unfold csum
  rw [sum_coef H c (fun e r => r * (hit cls ω e - p e)) fun e => zero_mul _]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have g0 := H.pos.ne'
  by_cases hY : Y x y = 0
  · rw [dev_zero hY]; simp [hY]
  · rw [if_pos hY, H.prob]
    unfold hit dev scaled ones sel
    by_cases c : ω (cls (i (x, y))) = some (i (x, y)) <;> simp [c, hY] <;> field_simp

lemma sum_var (H : Emb p Y g i) (c : α → β → ℝ) : ∑ e, p e * coef Y g i c e ^ 2 = (∑ x, ∑ y, Y x y * c x y ^ 2) / g := by
  rw [sum_coef H c (fun e r => p e * r ^ 2) fun e => by simp, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  have g0 := H.pos.ne'
  rw [H.prob]
  by_cases hY : Y x y = 0
  · simp [hY]
  · rw [if_pos hY]; field_simp

/-- **Tail of a linear function of `R - Y`.** -/
theorem dev_tail (H : Emb p Y g i) (c : α → β → ℝ) {V t : ℝ} (V0 : 0 < V) (t0 : 0 ≤ t) (hV : ∑ x, ∑ y, Y x y * c x y ^ 2 ≤ g * V)
    (hc : ∀ x y, |c x y| * t ≤ 2 * (g * V)) :
    (choice cls p h0 h1).prob (fun ω => t < |∑ x, ∑ y, c x y * dev cls Y g i ω x y|) ≤ 2 * Real.exp (-(t ^ 2 / (4 * V))) := by
  refine ((choice cls p h0 h1).prob_mono fun ω hω => ?_).trans (choice_tail (cls := cls) (p := p) (h0 := h0) (h1 := h1)
    (c := coef Y g i c) V0 t0 ?_ fun e => ?_)
  · rw [csum_dev H]; exact le_of_lt hω
  · rw [sum_var H, div_le_iff₀ H.pos, mul_comm]; exact hV
  · by_cases he : ∃ a, i a = e
    · obtain ⟨⟨x, y⟩, rfl⟩ := he
      rw [coef_apply H]
      split_ifs
      · rw [abs_div, abs_of_pos H.pos, div_mul_eq_mul_div, div_le_iff₀ H.pos]
        linarith [hc x y]
      · rw [abs_zero, zero_mul]; positivity
    · unfold coef
      rw [Function.extend_apply' _ _ _ he]
      simp only [Pi.zero_apply, abs_zero, zero_mul]; positivity

theorem dev_var (H : Emb p Y g i) (c : α → β → ℝ) :
    (choice cls p h0 h1).expect (fun ω => (∑ x, ∑ y, c x y * dev cls Y g i ω x y) ^ 2) ≤ (∑ x, ∑ y, Y x y * c x y ^ 2) / g := by
  rw [← sum_var H]
  refine le_trans (le_of_eq ((choice cls p h0 h1).expect_congr fun ω => ?_)) (choice_var (cls := cls) (p := p) (h0 := h0) (h1 := h1) _)
  rw [csum_dev H]

theorem dev_mean (H : Emb p Y g i) (c : α → β → ℝ) :
    (choice cls p h0 h1).expect (fun ω => ∑ x, ∑ y, c x y * dev cls Y g i ω x y) = 0 := by
  rw [← csum_mean (cls := cls) (p := p) (h0 := h0) (h1 := h1) (coef Y g i c)]
  exact (choice cls p h0 h1).expect_congr fun ω => (csum_dev H c ω).symm

/-- The classes of the positive entries `e` with `S e`. -/
def readsOf (cls : E → Q) (Y : α → β → ℝ) (i : α × β → E) (S : α → β → Prop) : Finset Q := by
  classical exact (univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ S e.1 e.2).image fun e => cls (i e)

lemma mem_reads {S : α → β → Prop} {q : Q} : q ∈ readsOf cls Y i S ↔ ∃ x y, Y x y ≠ 0 ∧ S x y ∧ cls (i (x, y)) = q := by
  classical
  unfold readsOf
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨x, y, h, e⟩ => ⟨x, y, h.1, h.2, e⟩, fun ⟨x, y, h, h', e⟩ => ⟨x, y, ⟨h, h'⟩, e⟩⟩

/-- `dev` at an entry reads its class only. -/
lemma dev_congr {S : α → β → Prop} {ω ω' : Q → Option E} (h : ∀ q ∈ readsOf cls Y i S, ω q = ω' q) {x : α} {y : β} (hS : S x y) :
    dev cls Y g i ω x y = dev cls Y g i ω' x y := by
  by_cases hY : Y x y = 0
  · rw [dev_zero hY, dev_zero hY]
  · unfold dev scaled ones sel
    rw [h _ (mem_reads.2 ⟨x, y, hY, hS, rfl⟩)]

lemma lin_congr {c : α → β → ℝ} {ω ω' : Q → Option E} (h : ∀ q ∈ readsOf cls Y i (fun x y => c x y ≠ 0), ω q = ω' q) :
    ∑ x, ∑ y, c x y * dev cls Y g i ω x y = ∑ x, ∑ y, c x y * dev cls Y g i ω' x y := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hc : c x y = 0
  · rw [hc, zero_mul, zero_mul]
  · rw [dev_congr h hc]

/-- The number of the positive entries at a set of places. -/
lemma card_reads (hY : Bistochastic₂ Y) {d : ℕ} (hd : ∀ u, #(near Y u) ≤ d) {S : α → β → Prop} (U : Finset (α ⊕ β))
    (hS : ∀ x y, S x y → .inl x ∈ U ∨ .inr y ∈ U) : #(readsOf cls Y i S) ≤ 2 * (#U * d) := by
  classical
  have nb : ∀ x y, Y x y ≠ 0 → (.inr y : α ⊕ β) ∈ near Y (.inl x) ∧ (.inl x : α ⊕ β) ∈ near Y (.inr y) := by
    intro x y h
    have h1 := adj_mem_ball (W := Y) (u := .inl x) (v := .inr y) hY h
    have h2 := adj_mem_ball (W := Y) (u := .inr y) (v := .inl x) hY h
    simp only [ball, pow_one] at h1 h2
    exact ⟨h1, h2⟩
  have sub : (univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ S e.1 e.2) ⊆
      (univ.filter fun e : α × β => (.inl e.1 : α ⊕ β) ∈ U ∧ (.inr e.2 : α ⊕ β) ∈ near Y (.inl e.1))
      ∪ univ.filter fun e : α × β => (.inr e.2 : α ⊕ β) ∈ U ∧ (.inl e.1 : α ⊕ β) ∈ near Y (.inr e.2) := by
    intro e he
    obtain ⟨-, a, b⟩ := mem_filter.1 he
    rcases hS _ _ b with c | c
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, c, (nb _ _ a).1⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, c, (nb _ _ a).2⟩)
  have half : ∀ (φ : α × β → α ⊕ β) (ψ : α × β → α ⊕ β), (∀ e e', φ e = φ e' → ψ e = ψ e' → e = e') →
      #(univ.filter fun e : α × β => φ e ∈ U ∧ ψ e ∈ near Y (φ e)) ≤ #U * d := by
    intro φ ψ hinj
    rw [card_eq_sum_card_fiberwise (f := φ) (t := U) fun e he => (mem_filter.1 he).2.1]
    refine (sum_le_card_nsmul _ _ d fun u _ => ?_).trans_eq (smul_eq_mul _ _)
    refine le_trans (card_le_card_of_injOn ψ (t := near Y u) (fun e he => ?_) fun e he e' he' h => ?_) (hd u)
    · obtain ⟨a, b⟩ := mem_filter.1 he
      rw [← b]; exact (mem_filter.1 a).2.2
    · exact hinj e e' (((mem_filter.1 he).2).trans (mem_filter.1 he').2.symm) h
  unfold readsOf
  refine card_image_le.trans ((card_le_card sub).trans ((card_union_le _ _).trans ?_))
  have a1 := half (fun e => .inl e.1) (fun e => .inr e.2) fun e e' h h' => Prod.ext (Sum.inl_injective h) (Sum.inr_injective h')
  have a2 := half (fun e => .inr e.2) (fun e => .inl e.1) fun e e' h h' => Prod.ext (Sum.inl_injective h') (Sum.inr_injective h)
  omega

/-- The risk per variable is distributed on the entries of the class. -/
lemma sum_reads {T : Type} [Fintype T] (S : T → α → β → Prop) [∀ t x y, Decidable (S t x y)] (f : T → ℝ) (f0 : ∀ t, 0 ≤ f t) (q : Q) {r : ℝ} {m : ℝ} (r0 : 0 ≤ r)
    (hq : (#(univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q) : ℝ) ≤ m)
    (hr : ∀ x y, Y x y ≠ 0 → ∑ t, (if S t x y then f t else 0) ≤ r) :
    ∑ t ∈ univ.filter (fun t => q ∈ readsOf cls Y i (S t)), f t ≤ m * r := by
  calc ∑ t ∈ univ.filter (fun t => q ∈ readsOf cls Y i (S t)), f t
      ≤ ∑ t, ∑ e ∈ univ.filter (fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q), if S t e.1 e.2 then f t else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun t _ => ?_
        have nn : ∀ e ∈ univ.filter (fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q), 0 ≤ if S t e.1 e.2 then f t else 0 := fun e _ => by
          split_ifs; exacts [f0 t, le_rfl]
        split_ifs with h
        · obtain ⟨x, y, h1, h2, h3⟩ := mem_reads.1 h
          exact (if_pos h2).symm.le.trans (single_le_sum nn (mem_filter.2 ⟨mem_univ (x, y), h1, h3⟩))
        · exact sum_nonneg nn
    _ ≤ ∑ _e ∈ univ.filter (fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q), r := by
        rw [sum_comm]
        exact sum_le_sum fun e he => hr _ _ (mem_filter.1 he).2.1
    _ ≤ m * r := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hq r0

end

end Decomp.Thin
