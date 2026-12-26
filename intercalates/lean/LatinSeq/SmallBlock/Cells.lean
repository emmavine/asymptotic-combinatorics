module

public import LatinSeq.Counting.Bijections

@[expose] public section

/-!
# Several independent bijections with no common pair (upper bound)

Cells `c : ι`, vertex sets `S c ⊆ α` and `T c ⊆ β`, independent uniform bijections `τ c : S c ≃ T c`.
`card_disjoint_le`: if `8 (K+1) ≤ |S c|` (`K` = number of cells) and `2 K ≤ μ ≤ |S c|`, then the proportion of tuples
without a common pair is at most `exp (-∑_{a<c} |S a ∩ S c| |T a ∩ T c| · lo a · lo c · (1 - 2K/μ)²)`,
where `lo c = 1/|S c| - 4 (K+1)/|S c|²`.
The events "the pair `(x, y)` is in the two cells `a` and `c`" are excluded one at a time.
-/

namespace LatinSeq.SmallBlock

open Finset Equiv LatinSeq.Counting
open scoped Classical

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The tuples of bijections, one on each cell. -/
abbrev Tup (S : ι → Finset α) (T : ι → Finset β) := ∀ c, {x // x ∈ S c} ≃ {y // y ∈ T c}

/-- The bijection `σ` contains the pair `(x, y)`. -/
def Has {A : Finset α} {B : Finset β} (σ : {x // x ∈ A} ≃ {y // y ∈ B}) (x : α) (y : β) : Prop :=
  ∃ h : x ∈ A, (σ ⟨x, h⟩ : β) = y

lemma has_iff {A : Finset α} {B : Finset β} (σ : {x // x ∈ A} ≃ {y // y ∈ B}) {x : α} {y : β} (hx : x ∈ A)
    (hy : y ∈ B) : Has σ x y ↔ σ ⟨x, hx⟩ = ⟨y, hy⟩ := by
  constructor
  · rintro ⟨h, e⟩; exact Subtype.ext e
  · intro e; exact ⟨hx, by rw [e]⟩

lemma has_mem {A : Finset α} {B : Finset β} {σ : {x // x ∈ A} ≃ {y // y ∈ B}} {x : α} {y : β} (h : Has σ x y) :
    x ∈ A ∧ y ∈ B := by
  obtain ⟨hx, e⟩ := h
  exact ⟨hx, e ▸ (σ ⟨x, hx⟩).2⟩

lemma has_unique_right {A : Finset α} {B : Finset β} {σ : {x // x ∈ A} ≃ {y // y ∈ B}} {x : α} {y y' : β}
    (h : Has σ x y) (h' : Has σ x y') : y = y' := by
  obtain ⟨_, e⟩ := h
  obtain ⟨_, e'⟩ := h'
  exact e.symm.trans e'

lemma has_unique_left {A : Finset α} {B : Finset β} {σ : {x // x ∈ A} ≃ {y // y ∈ B}} {x x' : α} {y : β}
    (h : Has σ x y) (h' : Has σ x' y) : x = x' := by
  obtain ⟨_, e⟩ := h
  obtain ⟨_, e'⟩ := h'
  exact congrArg Subtype.val (σ.injective (Subtype.ext (e.trans e'.symm)))

variable {S : ι → Finset α} {T : ι → Finset β} {D : Finset (ι × ι × α × β)}

/-- The events: a pair of cells `a < c` and a pair inside `(S a ∩ S c) × (T a ∩ T c)`. -/
def Ev (S : ι → Finset α) (T : ι → Finset β) : Finset (ι × ι × α × β) :=
  univ.filter fun t => t.1 < t.2.1 ∧ (t.2.2.1 ∈ S t.1 ∧ t.2.2.1 ∈ S t.2.1) ∧ t.2.2.2 ∈ T t.1 ∧ t.2.2.2 ∈ T t.2.1

lemma mem_Ev {a c : ι} {x : α} {y : β} : (a, c, x, y) ∈ Ev S T ↔
    a < c ∧ (x ∈ S a ∧ x ∈ S c) ∧ y ∈ T a ∧ y ∈ T c := by simp [Ev]

/-- None of the events of `D` occurs. -/
def AvD (D : Finset (ι × ι × α × β)) (τ : Tup S T) : Prop :=
  ∀ t ∈ D, ¬ (Has (τ t.1) t.2.2.1 t.2.2.2 ∧ Has (τ t.2.1) t.2.2.1 t.2.2.2)

/-- The pairs which the bijection of cell `b` may not use, given the other cells. -/
def Bl (D : Finset (ι × ι × α × β)) (τ : Tup S T) (b : ι) (x : α) (y : β) : Prop :=
  ∃ c, c ≠ b ∧ (min b c, max b c, x, y) ∈ D ∧ Has (τ c) x y

def lo (S : ι → Finset α) (c : ι) : ℝ := 1 / (S c).card - 4 * (Fintype.card ι + 1) / ((S c).card : ℝ) ^ 2

def hi (S : ι → Finset α) (c : ι) : ℝ := 1 / (S c).card + 4 * (Fintype.card ι + 1) / ((S c).card : ℝ) ^ 2

lemma sum_fiber (b : ι) (P : Tup S T → Prop) [DecidablePred P] :
    ∑ τ : Tup S T, (univ.filter fun σ => P (Function.update τ b σ)).card
      = Fintype.card ({x // x ∈ S b} ≃ {y // y ∈ T b}) * (univ.filter P).card := by
  rw [mul_comm, ← card_univ, ← card_product, ← card_sigma]
  refine card_bij' (fun z _ => (Function.update z.1 b z.2, z.1 b)) (fun w _ => ⟨Function.update w.1 b w.2, w.1 b⟩)
    (fun z hz => ?_) (fun w hw => ?_) (fun z _ => ?_) (fun w _ => ?_)
  · rw [mem_sigma, mem_filter] at hz
    rw [mem_product, mem_filter]
    exact ⟨⟨mem_univ _, hz.2.2⟩, mem_univ _⟩
  · rw [mem_product, mem_filter] at hw
    rw [mem_sigma, mem_filter]
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    simpa using hw.1.2
  · simp
  · simp

lemma fiber_le {b : ι} {P Q : Tup S T → Prop} [DecidablePred P] [DecidablePred Q] {r : ℝ}
    (h : ∀ τ : Tup S T, ((univ.filter fun σ => P (Function.update τ b σ)).card : ℝ)
      ≤ r * (univ.filter fun σ => Q (Function.update τ b σ)).card) :
    ((univ.filter P).card : ℝ) ≤ r * (univ.filter Q).card := by
  rcases isEmpty_or_nonempty (Tup S T) with he | ⟨⟨τ0⟩⟩
  · simp [univ_eq_empty]
  have hc : (0 : ℝ) < Fintype.card ({x // x ∈ S b} ≃ {y // y ∈ T b}) := by
    have : Nonempty ({x // x ∈ S b} ≃ {y // y ∈ T b}) := ⟨τ0 b⟩
    exact_mod_cast Fintype.card_pos
  have h1 := sum_le_sum fun τ (_ : τ ∈ (univ : Finset (Tup S T))) => h τ
  rw [← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_fiber, sum_fiber] at h1
  push_cast at h1
  refine le_of_mul_le_mul_left ?_ hc
  linarith

lemma avD_update (hD : D ⊆ Ev S T) {b : ι} {τ : Tup S T} {σ : {x // x ∈ S b} ≃ {y // y ∈ T b}} :
    AvD D (Function.update τ b σ) ↔
      AvD (D.filter fun t => t.1 ≠ b ∧ t.2.1 ≠ b) τ ∧ ∀ v, ¬ Bl D τ b v.1 (σ v).1 := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun v ⟨c, hc, hmem, hhas⟩ => ?_⟩
    · rw [mem_filter] at ht
      have := h t ht.1
      rwa [Function.update_of_ne ht.2.1, Function.update_of_ne ht.2.2] at this
    · have hs : Has σ v.1 (σ v).1 := ⟨v.2, rfl⟩
      have hu : Has (Function.update τ b σ b) v.1 (σ v).1 := by rwa [Function.update_self]
      have hu' : Has (Function.update τ b σ c) v.1 (σ v).1 := by rwa [Function.update_of_ne hc]
      have := h _ hmem
      dsimp only at this
      rcases lt_or_gt_of_ne hc with hlt | hlt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at this
        exact this ⟨hu', hu⟩
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at this
        exact this ⟨hu, hu'⟩
  · rintro ⟨h1, h2⟩ ⟨a, c, x, y⟩ ht
    obtain ⟨hac, _, _⟩ := mem_Ev.1 (hD ht)
    dsimp only
    rintro ⟨ha, hc⟩
    by_cases hab : a = b
    · subst hab
      rw [Function.update_self] at ha
      rw [Function.update_of_ne hac.ne'] at hc
      obtain ⟨hx, e⟩ := ha
      refine h2 ⟨x, hx⟩ ⟨c, hac.ne', ?_, ?_⟩
      · rwa [e, min_eq_left hac.le, max_eq_right hac.le]
      · rwa [e]
    by_cases hcb : c = b
    · subst hcb
      rw [Function.update_self] at hc
      rw [Function.update_of_ne hab] at ha
      obtain ⟨hx, e⟩ := hc
      refine h2 ⟨x, hx⟩ ⟨a, hab, ?_, ?_⟩
      · rwa [e, min_eq_right hac.le, max_eq_left hac.le]
      · rwa [e]
    rw [Function.update_of_ne hab] at ha
    rw [Function.update_of_ne hcb] at hc
    exact h1 (a, c, x, y) (mem_filter.2 ⟨ht, hab, hcb⟩) ⟨ha, hc⟩

lemma bl_update {b : ι} {τ : Tup S T} {σ : {x // x ∈ S b} ≃ {y // y ∈ T b}} {x : α} {y : β} :
    Bl D (Function.update τ b σ) b x y ↔ Bl D τ b x y := by
  refine exists_congr fun c => and_congr_right fun hc => ?_
  rw [Function.update_of_ne hc]

lemma card_le_of_cells {γ : Type*} (s : Finset γ) (P : ι → γ → Prop) (h : ∀ y ∈ s, ∃ c, P c y)
    (hu : ∀ c y y', P c y → P c y' → y = y') : s.card ≤ Fintype.card ι := by
  have hc : ∀ y : {y // y ∈ s}, ∃ c, P c y.1 := fun y => h y.1 y.2
  choose f hf using hc
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective f fun y y' e => Subtype.ext (hu (f y) _ _ (hf y) (e ▸ hf y'))

lemma bl_deg (τ : Tup S T) (b : ι) (v : {x // x ∈ S b}) :
    (univ.filter fun w : {y // y ∈ T b} => Bl D τ b v.1 w.1).card ≤ Fintype.card ι :=
  card_le_of_cells _ (fun c w => Has (τ c) v.1 w.1)
    (fun w hw => by obtain ⟨c, _, _, h⟩ := (mem_filter.1 hw).2; exact ⟨c, h⟩)
    fun _ _ _ h h' => Subtype.ext (has_unique_right h h')

lemma bl_deg' (τ : Tup S T) (b : ι) (w : {y // y ∈ T b}) :
    (univ.filter fun v : {x // x ∈ S b} => Bl D τ b v.1 w.1).card ≤ Fintype.card ι :=
  card_le_of_cells _ (fun c v => Has (τ c) v.1 w.1)
    (fun w hw => by obtain ⟨c, _, _, h⟩ := (mem_filter.1 hw).2; exact ⟨c, h⟩)
    fun _ _ _ h h' => Subtype.ext (has_unique_left h h')

lemma lo_nonneg {c : ι} (hm : 8 * (Fintype.card ι + 1) ≤ (S c).card) : 0 ≤ lo S c := by
  have h : 8 * ((Fintype.card ι : ℝ) + 1) ≤ (S c).card := by exact_mod_cast hm
  have h1 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h0 : (0 : ℝ) < (S c).card := by linarith
  unfold lo
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) h0, one_mul, sq]
  exact mul_le_mul_of_nonneg_right (by linarith) h0.le

variable (hm : ∀ c, 8 * (Fintype.card ι + 1) ≤ (S c).card)
include hm

/-- Conditional upper bound for the presence of a pair in cell `b`. -/
lemma cell_upper (hD : D ⊆ Ev S T) (b : ι) (x : α) (y : β) (P : Tup S T → Prop)
    (hP : ∀ τ σ, P (Function.update τ b σ) ↔ P τ) :
    ((univ.filter fun τ : Tup S T => (AvD D τ ∧ P τ) ∧ Has (τ b) x y).card : ℝ)
      ≤ hi S b * (univ.filter fun τ : Tup S T => AvD D τ ∧ P τ).card := by
  have hhi : 0 ≤ hi S b := by unfold hi; positivity
  refine fiber_le (b := b) (P := fun τ => (AvD D τ ∧ P τ) ∧ Has (τ b) x y) (Q := fun τ => AvD D τ ∧ P τ) fun τ => ?_
  by_cases hx : x ∈ S b ∧ y ∈ T b
  swap
  · have : (univ.filter fun σ => (AvD D (Function.update τ b σ) ∧ P (Function.update τ b σ)) ∧
        Has (Function.update τ b σ b) x y) = ∅ :=
      filter_eq_empty_iff.2 fun σ _ h => hx (has_mem h.2)
    rw [this, card_empty, Nat.cast_zero]
    exact mul_nonneg hhi (Nat.cast_nonneg _)
  by_cases hg : AvD (D.filter fun t => t.1 ≠ b ∧ t.2.1 ≠ b) τ ∧ P τ
  swap
  · have : (univ.filter fun σ => (AvD D (Function.update τ b σ) ∧ P (Function.update τ b σ)) ∧
        Has (Function.update τ b σ b) x y) = ∅ :=
      filter_eq_empty_iff.2 fun σ _ h => hg ⟨((avD_update hD).1 h.1.1).1, (hP _ _).1 h.1.2⟩
    rw [this, card_empty, Nat.cast_zero]
    exact mul_nonneg hhi (Nat.cast_nonneg _)
  have e1 : (univ.filter fun σ => AvD D (Function.update τ b σ) ∧ P (Function.update τ b σ))
      = avB fun (v : {x // x ∈ S b}) (w : {y // y ∈ T b}) => Bl D τ b v.1 w.1 := by
    unfold avB
    refine filter_congr fun σ _ => ?_
    rw [avD_update hD, hP]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨hg.1, h⟩, hg.2⟩⟩
  have e2 : (univ.filter fun σ => (AvD D (Function.update τ b σ) ∧ P (Function.update τ b σ)) ∧
      Has (Function.update τ b σ b) x y)
      = (avB fun (v : {x // x ∈ S b}) (w : {y // y ∈ T b}) => Bl D τ b v.1 w.1).filter
          fun σ => σ ⟨x, hx.1⟩ = ⟨y, hx.2⟩ := by
    rw [← e1, filter_filter]
    simp only [Function.update_self, has_iff _ hx.1 hx.2]
  rw [e1, e2]
  have := (edge_estimate (l := Fintype.card ι) (x := ⟨x, hx.1⟩) (y := ⟨y, hx.2⟩)
    (bl_deg (D := D) τ b) (bl_deg' (D := D) τ b) (by rw [Fintype.card_coe]; exact hm b)).1
  rw [Fintype.card_coe] at this
  exact this

/-- Conditional lower bound for the presence of an allowed pair in cell `b`. -/
lemma cell_lower (hD : D ⊆ Ev S T) (b : ι) {x : α} {y : β} (hx : x ∈ S b) (hy : y ∈ T b) (P : Tup S T → Prop)
    (hP : ∀ τ σ, P (Function.update τ b σ) ↔ P τ) :
    lo S b * (univ.filter fun τ : Tup S T => (AvD D τ ∧ P τ) ∧ ¬ Bl D τ b x y).card
      ≤ ((univ.filter fun τ : Tup S T => (AvD D τ ∧ P τ) ∧ Has (τ b) x y).card : ℝ) := by
  have h0 := lo_nonneg (hm b)
  have key : ((univ.filter fun τ : Tup S T => (AvD D τ ∧ P τ) ∧ ¬ Bl D τ b x y).card : ℝ) * lo S b
      ≤ ((univ.filter fun τ : Tup S T => (AvD D τ ∧ P τ) ∧ Has (τ b) x y).card : ℝ) := by
    rcases h0.lt_or_eq with hpos | hz
    swap
    · rw [← hz, mul_zero]; exact Nat.cast_nonneg _
    rw [← le_div_iff₀ hpos, div_eq_inv_mul]
    refine fiber_le (b := b) (P := fun τ => (AvD D τ ∧ P τ) ∧ ¬ Bl D τ b x y)
      (Q := fun τ => (AvD D τ ∧ P τ) ∧ Has (τ b) x y) fun τ => ?_
    rw [← div_eq_inv_mul, le_div_iff₀ hpos]
    by_cases hg : (AvD (D.filter fun t => t.1 ≠ b ∧ t.2.1 ≠ b) τ ∧ P τ) ∧ ¬ Bl D τ b x y
    swap
    · have : (univ.filter fun σ => (AvD D (Function.update τ b σ) ∧ P (Function.update τ b σ)) ∧
          ¬ Bl D (Function.update τ b σ) b x y) = ∅ := by
        refine filter_eq_empty_iff.2 fun σ _ h => hg ?_
        rw [bl_update] at h
        exact ⟨⟨((avD_update hD).1 h.1.1).1, (hP _ _).1 h.1.2⟩, h.2⟩
      rw [this]
      simp
    have e1 : (univ.filter fun σ => (AvD D (Function.update τ b σ) ∧ P (Function.update τ b σ)) ∧
        ¬ Bl D (Function.update τ b σ) b x y)
        = avB fun (v : {x // x ∈ S b}) (w : {y // y ∈ T b}) => Bl D τ b v.1 w.1 := by
      unfold avB
      refine filter_congr fun σ _ => ?_
      rw [avD_update hD, hP, bl_update]
      exact ⟨fun h => h.1.1.2, fun h => ⟨⟨⟨hg.1.1, h⟩, hg.1.2⟩, hg.2⟩⟩
    have e2 : (univ.filter fun σ => (AvD D (Function.update τ b σ) ∧ P (Function.update τ b σ)) ∧
        Has (Function.update τ b σ b) x y)
        = (avB fun (v : {x // x ∈ S b}) (w : {y // y ∈ T b}) => Bl D τ b v.1 w.1).filter
          fun σ => σ ⟨x, hx⟩ = ⟨y, hy⟩ := by
      unfold avB
      rw [filter_filter]
      refine filter_congr fun σ _ => ?_
      rw [Function.update_self, avD_update hD, hP, has_iff _ hx hy]
      exact ⟨fun h => ⟨h.1.1.2, h.2⟩, fun h => ⟨⟨⟨hg.1.1, h.1⟩, hg.1.2⟩, h.2⟩⟩
    rw [e1, e2, mul_comm]
    have := (edge_estimate (l := Fintype.card ι) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (bl_deg (D := D) τ b) (bl_deg' (D := D) τ b) (by rw [Fintype.card_coe]; exact hm b)).2 hg.2
    rw [Fintype.card_coe] at this
    exact this
  rwa [mul_comm]

variable {μ : ℝ} (hμ : 2 * (Fintype.card ι : ℝ) ≤ μ) (hμS : ∀ c, μ ≤ (S c).card)
include hμ hμS

lemma hi_le (c : ι) : hi S c ≤ 2 / μ ∨ Fintype.card ι = 0 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · exact Or.inr h
  left
  have hk : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h
  have h8 : 8 * ((Fintype.card ι : ℝ) + 1) ≤ (S c).card := by exact_mod_cast hm c
  have h0 : (0 : ℝ) < (S c).card := by linarith
  have hμ0 : 0 < μ := by linarith
  have h1 : hi S c ≤ 2 / (S c).card := by
    have e : (2 : ℝ) / (S c).card - hi S c = ((S c).card - 4 * (Fintype.card ι + 1)) / ((S c).card : ℝ) ^ 2 := by
      unfold hi; field_simp; ring
    have : 0 ≤ (2 : ℝ) / (S c).card - hi S c := by
      rw [e]; exact div_nonneg (by linarith) (by positivity)
    linarith
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hμ0 (hμS c))

lemma sum_hi_le (s : Finset ι) : ∑ c ∈ s, hi S c ≤ 2 * Fintype.card ι / μ := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · have : s = ∅ := by
      have := card_le_univ s
      exact card_eq_zero.1 (by omega)
    simp [this, h]
  have hk : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h
  have hμ0 : 0 < μ := by linarith
  refine (sum_le_sum (g := fun _ => 2 / μ) fun c _ => (hi_le hm hμ hμS c).resolve_right h.ne').trans ?_
  rw [sum_const, nsmul_eq_mul]
  have : (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ s
  calc (s.card : ℝ) * (2 / μ) ≤ Fintype.card ι * (2 / μ) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

omit hm hμ hμS in
lemma card_split {γ : Type*} (X : Finset γ) (p : γ → Prop) (s : Finset ι) (r : ι → γ → Prop)
    (h : ∀ z ∈ X, p z → ∃ c ∈ s, r c z) :
    (X.card : ℝ) ≤ (X.filter fun z => ¬ p z).card + ∑ c ∈ s, ((X.filter (r c)).card : ℝ) := by
  have h1 : X ⊆ (X.filter fun z => ¬ p z) ∪ s.biUnion fun c => X.filter (r c) := by
    intro z hz
    rw [mem_union, mem_filter, mem_biUnion]
    by_cases hp : p z
    · obtain ⟨c, hc, hr⟩ := h z hz hp
      exact Or.inr ⟨c, hc, mem_filter.2 ⟨hz, hr⟩⟩
    · exact Or.inl ⟨hz, hp⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := h2.trans (Nat.add_le_add_left card_biUnion_le _)
  exact_mod_cast h3

/-- One step: the probability of the next event, given that the previous ones did not occur. -/
lemma step (hD : D ⊆ Ev S T) {a c : ι} {x : α} {y : β} (ht : (a, c, x, y) ∈ Ev S T) (htD : (a, c, x, y) ∉ D) :
    lo S a * lo S c * (1 - 2 * Fintype.card ι / μ) ^ 2 * (univ.filter (AvD (S := S) (T := T) D)).card
      ≤ (((univ.filter (AvD (S := S) (T := T) D)).filter fun τ => Has (τ a) x y ∧ Has (τ c) x y).card : ℝ) := by
  obtain ⟨hac, ⟨hxa, hxc⟩, hya, hyc⟩ := mem_Ev.1 ht
  have hθ : 0 ≤ 1 - 2 * (Fintype.card ι : ℝ) / μ := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).lt_or_eq with h | h
    · have hμ0 : 0 < μ := by linarith
      rw [sub_nonneg, div_le_one hμ0]; exact hμ
    · rw [← h]; simp
  set θ := 1 - 2 * (Fintype.card ι : ℝ) / μ with hθdef
  set XD := univ.filter (AvD (S := S) (T := T) D) with hXD
  have eX : XD = univ.filter fun τ : Tup S T => AvD D τ ∧ True := by rw [hXD]; simp
  -- step 1: the pair in cell `c`
  set Y1 := univ.filter fun τ : Tup S T => (AvD D τ ∧ True) ∧ Has (τ c) x y with hY1
  have s1 : lo S c * θ * XD.card ≤ (Y1.card : ℝ) := by
    have l := cell_lower hm hD c hxc hyc (fun _ => True) (fun _ _ => Iff.rfl)
    have hsp := card_split XD (fun τ => Bl D τ c x y) (univ.erase c)
      (fun c' τ => Has (τ c') x y) (fun τ _ ⟨c', hc', _, h⟩ => ⟨c', mem_erase.2 ⟨hc', mem_univ _⟩, h⟩)
    have hu : ∀ c' ∈ univ.erase c, ((XD.filter fun τ => Has (τ c') x y).card : ℝ) ≤ hi S c' * XD.card := by
      intro c' _
      have := cell_upper hm hD c' x y (fun _ => True) (fun _ _ => Iff.rfl)
      rw [eX, filter_filter]
      convert this
    have hsum := (sum_le_sum hu).trans_eq (sum_mul _ _ _).symm
    have hb := mul_le_mul_of_nonneg_right (sum_hi_le hm hμ hμS (univ.erase c)) (Nat.cast_nonneg (α := ℝ) XD.card)
    have h1 : θ * XD.card ≤ ((XD.filter fun τ => ¬ Bl D τ c x y).card : ℝ) := by
      rw [hθdef, sub_mul, one_mul]
      linarith
    have l' : lo S c * ((XD.filter fun τ => ¬ Bl D τ c x y).card : ℝ) ≤ Y1.card := by
      rw [eX, filter_filter, hY1]
      convert l
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 (lo_nonneg (hm c))).trans l'
  -- step 2: the pair in cell `a`
  have s2 : lo S a * θ * (Y1.card : ℝ)
      ≤ ((univ.filter fun τ : Tup S T => (AvD D τ ∧ Has (τ c) x y) ∧ Has (τ a) x y).card : ℝ) := by
    have eY : Y1 = univ.filter fun τ : Tup S T => AvD D τ ∧ Has (τ c) x y := by rw [hY1]; simp
    have inv : ∀ (b : ι), c ≠ b → ∀ (τ : Tup S T) (σ : {x // x ∈ S b} ≃ {y // y ∈ T b}),
        Has (Function.update τ b σ c) x y ↔ Has (τ c) x y := by
      intro b hb τ σ
      rw [Function.update_of_ne hb]
    have l := cell_lower hm hD a hxa hya (fun τ => Has (τ c) x y) (inv a hac.ne')
    have hsp := card_split Y1 (fun τ => Bl D τ a x y) ((univ.erase a).erase c)
      (fun c' τ => Has (τ c') x y) (fun τ _ ⟨c', hc', hmem, h⟩ => by
        refine ⟨c', mem_erase.2 ⟨?_, mem_erase.2 ⟨hc', mem_univ _⟩⟩, h⟩
        rintro rfl
        rw [min_eq_left hac.le, max_eq_right hac.le] at hmem
        exact htD hmem)
    have hu : ∀ c' ∈ (univ.erase a).erase c, ((Y1.filter fun τ => Has (τ c') x y).card : ℝ)
        ≤ hi S c' * Y1.card := by
      intro c' hc'
      have := cell_upper hm hD c' x y (fun τ => Has (τ c) x y) (inv c' (mem_erase.1 hc').1.symm)
      rw [eY, filter_filter]
      convert this
    have hsum := (sum_le_sum hu).trans_eq (sum_mul _ _ _).symm
    have hb := mul_le_mul_of_nonneg_right (sum_hi_le hm hμ hμS ((univ.erase a).erase c))
      (Nat.cast_nonneg (α := ℝ) Y1.card)
    have h1 : θ * Y1.card ≤ ((Y1.filter fun τ => ¬ Bl D τ a x y).card : ℝ) := by
      rw [hθdef, sub_mul, one_mul]
      linarith
    have l' : lo S a * ((Y1.filter fun τ => ¬ Bl D τ a x y).card : ℝ)
        ≤ ((univ.filter fun τ : Tup S T => (AvD D τ ∧ Has (τ c) x y) ∧ Has (τ a) x y).card : ℝ) := by
      rw [eY, filter_filter]
      convert l
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 (lo_nonneg (hm a))).trans l'
  have e3 : (XD.filter fun τ => Has (τ a) x y ∧ Has (τ c) x y)
      = univ.filter fun τ : Tup S T => (AvD D τ ∧ Has (τ c) x y) ∧ Has (τ a) x y := by
    rw [hXD, filter_filter]
    exact filter_congr fun τ _ => ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  rw [e3]
  refine le_trans ?_ s2
  have := mul_le_mul_of_nonneg_left s1 (mul_nonneg (lo_nonneg (hm a)) hθ)
  refine le_trans (le_of_eq ?_) this
  ring

lemma card_XD_le (D : Finset (ι × ι × α × β)) (hD : D ⊆ Ev S T) :
    ((univ.filter (AvD (S := S) (T := T) D)).card : ℝ) ≤ Real.exp (-∑ t ∈ D,
        lo S t.1 * lo S t.2.1 * (1 - 2 * Fintype.card ι / μ) ^ 2) * Fintype.card (Tup S T) := by
  induction D using Finset.induction with
  | empty =>
    simp only [sum_empty, neg_zero, Real.exp_zero, one_mul]
    exact_mod_cast card_le_univ _
  | insert t D htD ih =>
    obtain ⟨htE, hDE⟩ := insert_subset_iff.1 hD
    specialize ih hDE
    obtain ⟨a, c, x, y⟩ := t
    have s := step hm hμ hμS hDE htE htD
    set XD := univ.filter (AvD (S := S) (T := T) D) with hXD
    have hsplit : (univ.filter (AvD (S := S) (T := T) (insert (a, c, x, y) D))).card +
        (XD.filter fun τ => Has (τ a) x y ∧ Has (τ c) x y).card = XD.card := by
      have h1 : univ.filter (AvD (S := S) (T := T) (insert (a, c, x, y) D))
          = XD.filter fun τ => ¬ (Has (τ a) x y ∧ Has (τ c) x y) := by
        ext τ
        rw [hXD, filter_filter, mem_filter, mem_filter]
        unfold AvD
        rw [forall_mem_insert]
        exact and_congr_right fun _ => and_comm
      rw [h1, add_comm]
      exact card_filter_add_card_filter_not (s := XD) (fun τ => Has (τ a) x y ∧ Has (τ c) x y)
    have hR : ((univ.filter (AvD (S := S) (T := T) (insert (a, c, x, y) D))).card : ℝ) = XD.card
        - (XD.filter fun τ => Has (τ a) x y ∧ Has (τ c) x y).card := by
      rw [← hsplit]; push_cast; ring
    rw [sum_insert htD, neg_add, Real.exp_add, mul_assoc, hR]
    dsimp only
    set q := lo S a * lo S c * (1 - 2 * (Fintype.card ι : ℝ) / μ) ^ 2 with hq
    have h2 : 1 - q ≤ Real.exp (-q) := by
      have := Real.add_one_le_exp (-q); linarith
    have hX : (0 : ℝ) ≤ XD.card := Nat.cast_nonneg _
    calc (XD.card : ℝ) - (XD.filter fun τ => Has (τ a) x y ∧ Has (τ c) x y).card
        ≤ (1 - q) * XD.card := by rw [sub_mul, one_mul]; linarith
      _ ≤ Real.exp (-q) * XD.card := mul_le_mul_of_nonneg_right h2 hX
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

omit hm hμ hμS in
lemma sum_Ev (f : ι → ι → ℝ) :
    ∑ t ∈ Ev S T, f t.1 t.2.1 = ∑ p ∈ (univ : Finset (ι × ι)).filter (fun p => p.1 < p.2),
      ((S p.1 ∩ S p.2).card * (T p.1 ∩ T p.2).card : ℝ) * f p.1 p.2 := by
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (ι × ι)).filter fun p => p.1 < p.2)
    (g := fun t : ι × ι × α × β => (t.1, t.2.1))]
  swap
  · intro t ht
    obtain ⟨a, c, x, y⟩ := t
    exact mem_filter.2 ⟨mem_univ _, (mem_Ev.1 ht).1⟩
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨a, c⟩ := p
  have hac := (mem_filter.1 hp).2
  have e1 : ((Ev S T).filter fun t => (t.1, t.2.1) = (a, c))
      = ((S a ∩ S c) ×ˢ (T a ∩ T c)).image fun e => (a, c, e.1, e.2) := by
    ext ⟨a', c', x, y⟩
    simp only [mem_filter, mem_image, Prod.mk.injEq, mem_product, mem_inter, mem_Ev, Prod.exists]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, rfl, rfl⟩
      exact ⟨x, y, ⟨h1, h2⟩, rfl, rfl, rfl, rfl⟩
    · rintro ⟨x', y', ⟨h1, h2⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨hac, h1, h2⟩, rfl, rfl⟩
  have e2 : ∀ t ∈ (Ev S T).filter (fun t => (t.1, t.2.1) = (a, c)), f t.1 t.2.1 = f a c := by
    intro t ht
    have := (mem_filter.1 ht).2
    rw [Prod.mk.injEq] at this
    rw [this.1, this.2]
  rw [sum_congr rfl e2, sum_const, nsmul_eq_mul, e1,
    card_image_of_injective _ (fun _ _ h => by simpa [Prod.ext_iff] using h), card_product]
  push_cast; rfl

/-- **Upper bound.** The tuples in which no two cells share a pair are few. -/
theorem card_disjoint_le :
    ((univ.filter fun τ : Tup S T => ∀ a c, a < c → ∀ x y, ¬ (Has (τ a) x y ∧ Has (τ c) x y)).card : ℝ) ≤
      Real.exp (-∑ p ∈ (univ : Finset (ι × ι)).filter (fun p => p.1 < p.2),
        ((S p.1 ∩ S p.2).card * (T p.1 ∩ T p.2).card : ℝ) *
          (lo S p.1 * lo S p.2 * (1 - 2 * Fintype.card ι / μ) ^ 2)) * Fintype.card (Tup S T) := by
  have h1 : (univ.filter fun τ : Tup S T => ∀ a c, a < c → ∀ x y, ¬ (Has (τ a) x y ∧ Has (τ c) x y)) ⊆
      univ.filter (AvD (Ev S T)) := by
    intro τ hτ
    rw [mem_filter] at hτ ⊢
    refine ⟨mem_univ _, fun t ht => ?_⟩
    obtain ⟨a, c, x, y⟩ := t
    exact hτ.2 a c (mem_Ev.1 ht).1 x y
  have h2 := card_XD_le hm hμ hμS (Ev S T) Finset.Subset.rfl
  rw [sum_Ev (S := S) (T := T) (fun a c => lo S a * lo S c * (1 - 2 * (Fintype.card ι : ℝ) / μ) ^ 2)] at h2
  exact le_trans (by exact_mod_cast card_le_card h1) h2

end

end LatinSeq.SmallBlock
