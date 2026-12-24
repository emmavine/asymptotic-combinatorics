module

public import OneFactorizations.Common.Matchings

@[expose] public section

/-!
# Several independent matchings with no common edge (upper bound)

Cells `c : ι`, vertex sets `S c`, independent uniform matchings `τ c ∈ mOn (S c)`.
`card_disjoint_le`: if `8 (K+1) ≤ |S c|` (`K` = number of cells) and `2 K ≤ μ ≤ |S c|`, then the
proportion of tuples without a common edge is at most
`exp (-∑_{a<c} C(|S a ∩ S c|, 2) · lo a · lo c · (1 - 2K/μ)²)`,
where `lo c = 1/|S c| - 4 (K+1)/|S c|²`.
The events "edge `e` is in the two cells `a` and `c`" are excluded one at a time.
-/

namespace OneFactorizations.Common

open Finset Equiv
open scoped Classical

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- All tuples of matchings, one on each cell. -/
def Om (S : ι → Finset α) : Finset (ι → Perm α) := Fintype.piFinset fun c => mOn (S c)

/-- The matching `σ` contains the edge `e`. -/
def Has (σ : Perm α) (e : Sym2 α) : Prop := ∀ v ∈ e, σ v ∈ e ∧ σ v ≠ v

lemma has_iff {T : Finset α} {σ : Perm α} (h : σ ∈ mOn T) {x y : α} (hxy : x ≠ y) :
    Has σ s(x, y) ↔ σ x = y := by
  constructor
  · intro H
    obtain ⟨h1, h2⟩ := H x (Sym2.mem_mk_left _ _)
    rcases Sym2.mem_iff.1 h1 with e | e
    exacts [absurd e h2, e]
  · intro e v hv
    have e' : σ y = x := (mOn_eq_iff h).1 e
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · rw [e]; exact ⟨Sym2.mem_mk_right _ _, hxy.symm⟩
    · rw [e']; exact ⟨Sym2.mem_mk_left _ _, hxy⟩

/-- The events: a pair of cells `a < c` and an edge inside `S a ∩ S c`. -/
def Ev (S : ι → Finset α) : Finset (ι × ι × Sym2 α) :=
  univ.filter fun t => t.1 < t.2.1 ∧ ¬ t.2.2.IsDiag ∧ ∀ v ∈ t.2.2, v ∈ S t.1 ∧ v ∈ S t.2.1

/-- None of the events of `D` occurs. -/
def AvD (D : Finset (ι × ι × Sym2 α)) (τ : ι → Perm α) : Prop :=
  ∀ t ∈ D, ¬ (Has (τ t.1) t.2.2 ∧ Has (τ t.2.1) t.2.2)

def XD (S : ι → Finset α) (D : Finset (ι × ι × Sym2 α)) : Finset (ι → Perm α) :=
  (Om S).filter (AvD D)

/-- The edges which the matching of cell `b` may not use, given the other cells. -/
def Bl (D : Finset (ι × ι × Sym2 α)) (τ : ι → Perm α) (b : ι) (x y : α) : Prop :=
  ∃ c, c ≠ b ∧ (min b c, max b c, s(x, y)) ∈ D ∧ Has (τ c) s(x, y)

def lo (S : ι → Finset α) (c : ι) : ℝ :=
  1 / (S c).card - 4 * (Fintype.card ι + 1) / ((S c).card : ℝ) ^ 2

def hi (S : ι → Finset α) (c : ι) : ℝ :=
  1 / (S c).card + 4 * (Fintype.card ι + 1) / ((S c).card : ℝ) ^ 2

variable {S : ι → Finset α} {D : Finset (ι × ι × Sym2 α)}

lemma mem_Om {τ : ι → Perm α} : τ ∈ Om S ↔ ∀ c, τ c ∈ mOn (S c) := by simp [Om]

lemma sum_fiber (b : ι) (P : (ι → Perm α) → Prop) [DecidablePred P] :
    ∑ τ ∈ Om S, ((mOn (S b)).filter fun σ => P (Function.update τ b σ)).card
      = (mOn (S b)).card * ((Om S).filter P).card := by
  rw [mul_comm, ← card_product, ← card_sigma]
  have upd : ∀ τ ∈ Om S, ∀ σ ∈ mOn (S b), Function.update τ b σ ∈ Om S := by
    intro τ hτ σ hσ
    rw [mem_Om] at hτ ⊢
    intro c
    rcases eq_or_ne c b with rfl | h
    · simpa using hσ
    · rw [Function.update_of_ne h]; exact hτ c
  refine card_bij' (fun z _ => (Function.update z.1 b z.2, z.1 b))
    (fun w _ => ⟨Function.update w.1 b w.2, w.1 b⟩) (fun z hz => ?_) (fun w hw => ?_)
    (fun z _ => ?_) (fun w _ => ?_)
  · rw [mem_sigma, mem_filter] at hz
    rw [mem_product, mem_filter]
    exact ⟨⟨upd _ hz.1 _ hz.2.1, hz.2.2⟩, mem_Om.1 hz.1 b⟩
  · rw [mem_product, mem_filter] at hw
    rw [mem_sigma, mem_filter]
    refine ⟨upd _ hw.1.1 _ hw.2, mem_Om.1 hw.1.1 b, ?_⟩
    simpa using hw.1.2
  · simp
  · simp

lemma fiber_le {b : ι} {P Q : (ι → Perm α) → Prop} [DecidablePred P] [DecidablePred Q] {r : ℝ}
    (h : ∀ τ ∈ Om S, (((mOn (S b)).filter fun σ => P (Function.update τ b σ)).card : ℝ)
      ≤ r * ((mOn (S b)).filter fun σ => Q (Function.update τ b σ)).card) :
    (((Om S).filter P).card : ℝ) ≤ r * ((Om S).filter Q).card := by
  rcases (mOn (S b)).eq_empty_or_nonempty with he | hne
  · have : Om S = ∅ := by
      refine eq_empty_of_forall_notMem fun τ hτ => ?_
      have := mem_Om.1 hτ b
      rw [he] at this
      exact notMem_empty _ this
    simp [this]
  have hc : (0 : ℝ) < (mOn (S b)).card := by exact_mod_cast hne.card_pos
  have h1 := sum_le_sum h
  rw [← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_fiber, sum_fiber] at h1
  push_cast at h1
  refine le_of_mul_le_mul_left ?_ hc
  linarith

lemma mem_Ev {a c : ι} {e : Sym2 α} : (a, c, e) ∈ Ev S ↔
    a < c ∧ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S a ∧ v ∈ S c := by
  simp [Ev]

lemma avD_update (hD : D ⊆ Ev S) {b : ι} {τ : ι → Perm α} {σ : Perm α} (hσ : σ ∈ mOn (S b)) :
    AvD D (Function.update τ b σ) ↔
      AvD (D.filter fun t => t.1 ≠ b ∧ t.2.1 ≠ b) τ ∧ ∀ v, ¬ Bl D τ b v (σ v) := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun v ⟨c, hc, hmem, hhas⟩ => ?_⟩
    · rw [mem_filter] at ht
      have := h t ht.1
      rwa [Function.update_of_ne ht.2.1, Function.update_of_ne ht.2.2] at this
    · have hne : v ≠ σ v := fun e => (mem_Ev.1 (hD hmem)).2.1 (Sym2.mk_isDiag_iff.2 e)
      have hs : Has σ s(v, σ v) := (has_iff hσ hne).2 rfl
      have := h _ hmem
      rcases lt_or_gt_of_ne hc with hlt | hlt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at this
        exact this (by simpa [Function.update_of_ne hc] using ⟨hhas, hs⟩)
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at this
        exact this (by simpa [Function.update_of_ne hc] using ⟨hs, hhas⟩)
  · rintro ⟨h1, h2⟩ ⟨a, c, e⟩ ht
    obtain ⟨hac, hd, _⟩ := mem_Ev.1 (hD ht)
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun h => hd (Sym2.mk_isDiag_iff.2 h)
      dsimp only
      rintro ⟨ha, hc⟩
      by_cases hab : a = b
      · subst hab
        rw [Function.update_self] at ha
        rw [Function.update_of_ne hac.ne'] at hc
        have e := (has_iff hσ hxy).1 ha
        refine h2 x ⟨c, hac.ne', ?_, ?_⟩
        · rwa [e, min_eq_left hac.le, max_eq_right hac.le]
        · rwa [e]
      by_cases hcb : c = b
      · subst hcb
        rw [Function.update_self] at hc
        rw [Function.update_of_ne hab] at ha
        have e := (has_iff hσ hxy).1 hc
        refine h2 x ⟨a, hab, ?_, ?_⟩
        · rwa [e, min_eq_right hac.le, max_eq_left hac.le]
        · rwa [e]
      rw [Function.update_of_ne hab] at ha
      rw [Function.update_of_ne hcb] at hc
      exact h1 (a, c, s(x, y)) (mem_filter.2 ⟨ht, hab, hcb⟩) ⟨ha, hc⟩

lemma bl_update {b : ι} {τ : ι → Perm α} {σ : Perm α} {x y : α} :
    Bl D (Function.update τ b σ) b x y ↔ Bl D τ b x y := by
  refine exists_congr fun c => and_congr_right fun hc => ?_
  rw [Function.update_of_ne hc]

lemma bl_symm (τ : ι → Perm α) (b : ι) (v w : α) (h : Bl D τ b v w) : Bl D τ b w v := by
  unfold Bl at h ⊢
  rwa [Sym2.eq_swap]

lemma bl_deg (hD : D ⊆ Ev S) (τ : ι → Perm α) (b : ι) (T : Finset α) (v : α) :
    (T.filter (Bl D τ b v)).card ≤ Fintype.card ι := by
  have : T.filter (Bl D τ b v) ⊆ univ.image fun c => τ c v := by
    intro y hy
    obtain ⟨_, c, _, hmem, hhas⟩ := mem_filter.1 hy
    have hne : v ≠ y := fun e => (mem_Ev.1 (hD hmem)).2.1 (Sym2.mk_isDiag_iff.2 e)
    obtain ⟨h1, h2⟩ := hhas v (Sym2.mem_mk_left _ _)
    rcases Sym2.mem_iff.1 h1 with e | e
    · exact absurd e h2
    · exact mem_image.2 ⟨c, mem_univ _, e⟩
  exact (card_le_card this).trans (card_image_le.trans_eq card_univ)

lemma lo_nonneg {c : ι} (hm : 8 * (Fintype.card ι + 1) ≤ (S c).card) : 0 ≤ lo S c := by
  have h : 8 * ((Fintype.card ι : ℝ) + 1) ≤ (S c).card := by exact_mod_cast hm
  have h0 : (0 : ℝ) < (S c).card := by
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  unfold lo
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) h0, one_mul, sq]
  refine mul_le_mul_of_nonneg_right ?_ h0.le
  have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  linarith

variable (hm : ∀ c, 8 * (Fintype.card ι + 1) ≤ (S c).card)
include hm

/-- Conditional upper bound for the presence of an edge in cell `b`. -/
lemma cell_upper (hD : D ⊆ Ev S) (b : ι) {x y : α} (hxy : x ≠ y) (P : (ι → Perm α) → Prop)
    (hP : ∀ τ σ, P (Function.update τ b σ) ↔ P τ) :
    (((Om S).filter fun τ => (AvD D τ ∧ P τ) ∧ τ b x = y).card : ℝ)
      ≤ hi S b * ((Om S).filter fun τ => AvD D τ ∧ P τ).card := by
  have hhi : 0 ≤ hi S b := by unfold hi; positivity
  refine fiber_le (b := b) (P := fun τ => (AvD D τ ∧ P τ) ∧ τ b x = y)
    (Q := fun τ => AvD D τ ∧ P τ) fun τ _ => ?_
  by_cases hx : x ∈ S b ∧ y ∈ S b
  swap
  · have : ((mOn (S b)).filter fun σ => (AvD D (Function.update τ b σ) ∧
        P (Function.update τ b σ)) ∧ Function.update τ b σ b x = y) = ∅ := by
      refine filter_eq_empty_iff.2 fun σ hσ h => ?_
      rw [Function.update_self] at h
      have hxS : x ∈ S b := ((mem_mOn.1 hσ).2 x).1 (by rw [h.2]; exact hxy.symm)
      exact hx ⟨hxS, h.2 ▸ mOn_apply_mem hσ hxS⟩
    rw [this]
    simp only [card_empty, Nat.cast_zero]
    exact mul_nonneg hhi (Nat.cast_nonneg _)
  by_cases hg : AvD (D.filter fun t => t.1 ≠ b ∧ t.2.1 ≠ b) τ ∧ P τ
  swap
  · have : ((mOn (S b)).filter fun σ => (AvD D (Function.update τ b σ) ∧
        P (Function.update τ b σ)) ∧ Function.update τ b σ b x = y) = ∅ := by
      refine filter_eq_empty_iff.2 fun σ hσ h => hg ?_
      exact ⟨((avD_update hD hσ).1 h.1.1).1, (hP _ _).1 h.1.2⟩
    rw [this]
    simp only [card_empty, Nat.cast_zero]
    exact mul_nonneg hhi (Nat.cast_nonneg _)
  have e1 : ((mOn (S b)).filter fun σ => AvD D (Function.update τ b σ) ∧
      P (Function.update τ b σ)) = avB (S b) (Bl D τ b) := by
    refine filter_congr fun σ hσ => ?_
    rw [avD_update hD hσ, hP]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨hg.1, h⟩, hg.2⟩⟩
  have e2 : ((mOn (S b)).filter fun σ => (AvD D (Function.update τ b σ) ∧
      P (Function.update τ b σ)) ∧ Function.update τ b σ b x = y)
      = (avB (S b) (Bl D τ b)).filter fun σ => σ x = y := by
    rw [← e1, filter_filter]
    simp only [Function.update_self]
  rw [e1, e2]
  exact (edge_estimate (B := Bl D τ b) (l := Fintype.card ι) (bl_symm τ b)
    (fun v => bl_deg hD τ b (S b) v) (hm b) hxy hx.1 hx.2).1

/-- Conditional lower bound for the presence of an allowed edge in cell `b`. -/
lemma cell_lower (hD : D ⊆ Ev S) (b : ι) {x y : α} (hxy : x ≠ y) (hx : x ∈ S b) (hy : y ∈ S b)
    (P : (ι → Perm α) → Prop) (hP : ∀ τ σ, P (Function.update τ b σ) ↔ P τ) :
    lo S b * ((Om S).filter fun τ => (AvD D τ ∧ P τ) ∧ ¬ Bl D τ b x y).card
      ≤ (((Om S).filter fun τ => (AvD D τ ∧ P τ) ∧ τ b x = y).card : ℝ) := by
  have h0 := lo_nonneg (hm b)
  have key : (((Om S).filter fun τ => (AvD D τ ∧ P τ) ∧ ¬ Bl D τ b x y).card : ℝ) * lo S b
      ≤ (((Om S).filter fun τ => (AvD D τ ∧ P τ) ∧ τ b x = y).card : ℝ) := by
    rcases h0.lt_or_eq with hpos | hz
    swap
    · rw [← hz, mul_zero]; exact Nat.cast_nonneg _
    rw [← le_div_iff₀ hpos, div_eq_inv_mul]
    refine fiber_le (b := b) (P := fun τ => (AvD D τ ∧ P τ) ∧ ¬ Bl D τ b x y)
      (Q := fun τ => (AvD D τ ∧ P τ) ∧ τ b x = y) fun τ _ => ?_
    rw [← div_eq_inv_mul, le_div_iff₀ hpos]
    by_cases hg : (AvD (D.filter fun t => t.1 ≠ b ∧ t.2.1 ≠ b) τ ∧ P τ) ∧ ¬ Bl D τ b x y
    swap
    · have : ((mOn (S b)).filter fun σ => (AvD D (Function.update τ b σ) ∧
          P (Function.update τ b σ)) ∧ ¬ Bl D (Function.update τ b σ) b x y) = ∅ := by
        refine filter_eq_empty_iff.2 fun σ hσ h => hg ?_
        rw [bl_update] at h
        exact ⟨⟨((avD_update hD hσ).1 h.1.1).1, (hP _ _).1 h.1.2⟩, h.2⟩
      rw [this]
      simp
    have e1 : ((mOn (S b)).filter fun σ => (AvD D (Function.update τ b σ) ∧
        P (Function.update τ b σ)) ∧ ¬ Bl D (Function.update τ b σ) b x y)
        = avB (S b) (Bl D τ b) := by
      refine filter_congr fun σ hσ => ?_
      rw [avD_update hD hσ, hP, bl_update]
      exact ⟨fun h => h.1.1.2, fun h => ⟨⟨⟨hg.1.1, h⟩, hg.1.2⟩, hg.2⟩⟩
    have e2 : ((mOn (S b)).filter fun σ => (AvD D (Function.update τ b σ) ∧
        P (Function.update τ b σ)) ∧ Function.update τ b σ b x = y)
        = (avB (S b) (Bl D τ b)).filter fun σ => σ x = y := by
      unfold avB
      rw [filter_filter]
      refine filter_congr fun σ hσ => ?_
      rw [Function.update_self, avD_update hD hσ, hP]
      exact ⟨fun h => ⟨h.1.1.2, h.2⟩, fun h => ⟨⟨⟨hg.1.1, h.1⟩, hg.1.2⟩, h.2⟩⟩
    rw [e1, e2, mul_comm]
    exact (edge_estimate (B := Bl D τ b) (l := Fintype.card ι) (bl_symm τ b)
      (fun v => bl_deg hD τ b (S b) v) (hm b) hxy hx hy).2 hg.2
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
    have e : (2 : ℝ) / (S c).card - hi S c
        = ((S c).card - 4 * (Fintype.card ι + 1)) / ((S c).card : ℝ) ^ 2 := by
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
  refine (sum_le_sum (g := fun _ => 2 / μ) fun c _ =>
    (hi_le hm hμ hμS c).resolve_right h.ne').trans ?_
  rw [sum_const, nsmul_eq_mul]
  have : (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ s
  calc (s.card : ℝ) * (2 / μ) ≤ Fintype.card ι * (2 / μ) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

omit hm hμ hμS in
lemma card_split {β : Type*} (X : Finset β) (p : β → Prop) (s : Finset ι) (r : ι → β → Prop)
    [DecidablePred p] [∀ c, DecidablePred (r c)] [DecidablePred fun z => ¬ p z]
    (h : ∀ z ∈ X, p z → ∃ c ∈ s, r c z) :
    (X.card : ℝ) ≤ (X.filter fun z => ¬ p z).card + ∑ c ∈ s, ((X.filter (r c)).card : ℝ) := by
  classical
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
lemma step (hD : D ⊆ Ev S) {a c : ι} {e : Sym2 α} (ht : (a, c, e) ∈ Ev S) (htD : (a, c, e) ∉ D) :
    lo S a * lo S c * (1 - 2 * Fintype.card ι / μ) ^ 2 * (XD S D).card
      ≤ (((XD S D).filter fun τ => Has (τ a) e ∧ Has (τ c) e).card : ℝ) := by
  obtain ⟨hac, hd, hv⟩ := mem_Ev.1 ht
  induction e using Sym2.ind with
  | _ x y =>
  have hxy : x ≠ y := fun h => hd (Sym2.mk_isDiag_iff.2 h)
  have hxa := (hv x (Sym2.mem_mk_left _ _)).1
  have hxc := (hv x (Sym2.mem_mk_left _ _)).2
  have hya := (hv y (Sym2.mem_mk_right _ _)).1
  have hyc := (hv y (Sym2.mem_mk_right _ _)).2
  have hhas : ∀ τ ∈ Om S, ∀ b, Has (τ b) s(x, y) ↔ τ b x = y := fun τ hτ b =>
    has_iff (mem_Om.1 hτ b) hxy
  have hθ : 0 ≤ 1 - 2 * (Fintype.card ι : ℝ) / μ := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).lt_or_eq with h | h
    · have hμ0 : 0 < μ := by linarith
      rw [sub_nonneg, div_le_one hμ0]; exact hμ
    · rw [← h]; simp
  set θ := 1 - 2 * (Fintype.card ι : ℝ) / μ with hθdef
  have eX : XD S D = (Om S).filter fun τ => AvD D τ ∧ True := by
    unfold XD; simp
  -- step 1: the edge in cell `c`
  set Y1 := (Om S).filter fun τ => (AvD D τ ∧ True) ∧ τ c x = y with hY1
  have s1 : lo S c * θ * (XD S D).card ≤ (Y1.card : ℝ) := by
    have l := cell_lower hm hD c hxy hxc hyc (fun _ => True) (fun _ _ => Iff.rfl)
    have hsp := card_split (XD S D) (fun τ => Bl D τ c x y) (univ.erase c)
      (fun c' τ => τ c' x = y) (fun τ hτ ⟨c', hc', _, h⟩ =>
        ⟨c', mem_erase.2 ⟨hc', mem_univ _⟩, (hhas τ (mem_filter.1 hτ).1 c').1 h⟩)
    have hu : ∀ c' ∈ univ.erase c, (((XD S D).filter fun τ => τ c' x = y).card : ℝ)
        ≤ hi S c' * (XD S D).card := by
      intro c' _
      have := cell_upper hm hD c' hxy (fun _ => True) (fun _ _ => Iff.rfl)
      rw [eX, filter_filter]
      convert this
    have hsum := (sum_le_sum hu).trans_eq (sum_mul _ _ _).symm
    have hb := mul_le_mul_of_nonneg_right (sum_hi_le hm hμ hμS (univ.erase c))
      (Nat.cast_nonneg (α := ℝ) (XD S D).card)
    have h1 : θ * (XD S D).card ≤ (((XD S D).filter fun τ => ¬ Bl D τ c x y).card : ℝ) := by
      rw [hθdef, sub_mul, one_mul]
      linarith
    have l' : lo S c * (((XD S D).filter fun τ => ¬ Bl D τ c x y).card : ℝ) ≤ Y1.card := by
      rw [eX, filter_filter, hY1]
      convert l
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 (lo_nonneg (hm c))).trans l'
  -- step 2: the edge in cell `a`
  have s2 : lo S a * θ * (Y1.card : ℝ)
      ≤ (((Om S).filter fun τ => (AvD D τ ∧ τ c x = y) ∧ τ a x = y).card : ℝ) := by
    have eY : Y1 = (Om S).filter fun τ => AvD D τ ∧ τ c x = y := by
      rw [hY1]; simp
    have inv : ∀ (b : ι), c ≠ b → ∀ (τ : ι → Perm α) (σ : Perm α),
        Function.update τ b σ c x = y ↔ τ c x = y := by
      intro b hb τ σ
      rw [Function.update_of_ne hb]
    have l := cell_lower hm hD a hxy hxa hya (fun τ => τ c x = y) (inv a hac.ne')
    have hsp := card_split Y1 (fun τ => Bl D τ a x y) ((univ.erase a).erase c)
      (fun c' τ => τ c' x = y) (fun τ hτ ⟨c', hc', hmem, h⟩ => by
        have hτ' : τ ∈ Om S := (mem_filter.1 hτ).1
        refine ⟨c', mem_erase.2 ⟨?_, mem_erase.2 ⟨hc', mem_univ _⟩⟩, (hhas τ hτ' c').1 h⟩
        rintro rfl
        rw [min_eq_left hac.le, max_eq_right hac.le] at hmem
        exact htD hmem)
    have hu : ∀ c' ∈ (univ.erase a).erase c, ((Y1.filter fun τ => τ c' x = y).card : ℝ)
        ≤ hi S c' * Y1.card := by
      intro c' hc'
      have := cell_upper hm hD c' hxy (fun τ => τ c x = y) (inv c' (mem_erase.1 hc').1.symm)
      rw [eY, filter_filter]
      convert this
    have hsum := (sum_le_sum hu).trans_eq (sum_mul _ _ _).symm
    have hb := mul_le_mul_of_nonneg_right (sum_hi_le hm hμ hμS ((univ.erase a).erase c))
      (Nat.cast_nonneg (α := ℝ) Y1.card)
    have h1 : θ * Y1.card ≤ ((Y1.filter fun τ => ¬ Bl D τ a x y).card : ℝ) := by
      rw [hθdef, sub_mul, one_mul]
      linarith
    have l' : lo S a * ((Y1.filter fun τ => ¬ Bl D τ a x y).card : ℝ)
        ≤ (((Om S).filter fun τ => (AvD D τ ∧ τ c x = y) ∧ τ a x = y).card : ℝ) := by
      rw [eY, filter_filter]
      convert l
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 (lo_nonneg (hm a))).trans l'
  have e3 : ((XD S D).filter fun τ => Has (τ a) s(x, y) ∧ Has (τ c) s(x, y))
      = (Om S).filter fun τ => (AvD D τ ∧ τ c x = y) ∧ τ a x = y := by
    unfold XD
    rw [filter_filter]
    refine filter_congr fun τ hτ => ?_
    rw [hhas τ hτ, hhas τ hτ]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  rw [e3]
  refine le_trans ?_ s2
  have := mul_le_mul_of_nonneg_left s1 (mul_nonneg (lo_nonneg (hm a)) hθ)
  refine le_trans (le_of_eq ?_) this
  ring

lemma card_XD_le (D : Finset (ι × ι × Sym2 α)) (hD : D ⊆ Ev S) :
    ((XD S D).card : ℝ) ≤ Real.exp (-∑ t ∈ D,
        lo S t.1 * lo S t.2.1 * (1 - 2 * Fintype.card ι / μ) ^ 2) * (Om S).card := by
  induction D using Finset.induction with
  | empty => simpa [XD] using card_filter_le (Om S) (AvD (∅ : Finset (ι × ι × Sym2 α)))
  | insert t D htD ih =>
    obtain ⟨htE, hDE⟩ := insert_subset_iff.1 hD
    specialize ih hDE
    obtain ⟨a, c, e⟩ := t
    have s := step hm hμ hμS hDE htE htD
    have hsplit : (XD S (insert (a, c, e) D)).card +
        ((XD S D).filter fun τ => Has (τ a) e ∧ Has (τ c) e).card = (XD S D).card := by
      have h1 : XD S (insert (a, c, e) D)
          = (XD S D).filter fun τ => ¬ (Has (τ a) e ∧ Has (τ c) e) := by
        ext τ
        unfold XD AvD
        simp only [mem_filter, forall_mem_insert]
        tauto
      rw [h1, add_comm]
      exact card_filter_add_card_filter_not (s := XD S D) (fun τ => Has (τ a) e ∧ Has (τ c) e)
    have hR : ((XD S (insert (a, c, e) D)).card : ℝ) = (XD S D).card
        - ((XD S D).filter fun τ => Has (τ a) e ∧ Has (τ c) e).card := by
      rw [← hsplit]; push_cast; ring
    rw [sum_insert htD, neg_add, Real.exp_add, mul_assoc, hR]
    dsimp only
    set q := lo S a * lo S c * (1 - 2 * (Fintype.card ι : ℝ) / μ) ^ 2 with hq
    have hq0 : 0 ≤ q := by
      rw [hq]
      exact mul_nonneg (mul_nonneg (lo_nonneg (hm a)) (lo_nonneg (hm c))) (sq_nonneg _)
    have h2 : 1 - q ≤ Real.exp (-q) := by
      have := Real.add_one_le_exp (-q); linarith
    have hX : (0 : ℝ) ≤ (XD S D).card := Nat.cast_nonneg _
    calc ((XD S D).card : ℝ) - ((XD S D).filter fun τ => Has (τ a) e ∧ Has (τ c) e).card
        ≤ (1 - q) * (XD S D).card := by rw [sub_mul, one_mul]; linarith
      _ ≤ Real.exp (-q) * (XD S D).card := mul_le_mul_of_nonneg_right h2 hX
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

omit hm hμ hμS in
lemma sum_Ev (f : ι → ι → ℝ) :
    ∑ t ∈ Ev S, f t.1 t.2.1 = ∑ p ∈ (univ : Finset (ι × ι)).filter (fun p => p.1 < p.2),
      ((S p.1 ∩ S p.2).card.choose 2 : ℝ) * f p.1 p.2 := by
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (ι × ι)).filter fun p => p.1 < p.2)
    (g := fun t : ι × ι × Sym2 α => (t.1, t.2.1))]
  swap
  · intro t ht
    obtain ⟨a, c, e⟩ := t
    exact mem_filter.2 ⟨mem_univ _, (mem_Ev.1 ht).1⟩
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨a, c⟩ := p
  have hac := (mem_filter.1 hp).2
  have e1 : ((Ev S).filter fun t => (t.1, t.2.1) = (a, c))
      = ((S a ∩ S c).offDiag.image Sym2.mk.uncurry).image fun e => (a, c, e) := by
    ext ⟨a', c', e⟩
    simp only [mem_filter, mem_image, Prod.mk.injEq]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · rintro ⟨h, rfl, rfl⟩
        obtain ⟨_, hd, hv⟩ := mem_Ev.1 h
        refine ⟨s(x, y), ⟨(x, y), mem_offDiag.2 ⟨?_, ?_, ?_⟩, rfl⟩, rfl, rfl, rfl⟩
        · exact mem_inter.2 (hv x (Sym2.mem_mk_left _ _))
        · exact mem_inter.2 (hv y (Sym2.mem_mk_right _ _))
        · exact fun h => hd (Sym2.mk_isDiag_iff.2 h)
      · rintro ⟨e', ⟨⟨u, v⟩, huv, rfl⟩, rfl, rfl, h⟩
        rw [mem_offDiag, mem_inter, mem_inter] at huv
        change s(u, v) = s(x, y) at h
        refine ⟨mem_Ev.2 ⟨hac, ?_, ?_⟩, rfl, rfl⟩
        · rw [← h]; exact fun hd => huv.2.2 (Sym2.mk_isDiag_iff.1 hd)
        · rw [← h]
          intro w hw
          rcases Sym2.mem_iff.1 hw with rfl | rfl
          exacts [huv.1, huv.2.1]
  have e2 : ∀ t ∈ (Ev S).filter (fun t => (t.1, t.2.1) = (a, c)), f t.1 t.2.1 = f a c := by
    intro t ht
    have := (mem_filter.1 ht).2
    rw [Prod.mk.injEq] at this
    rw [this.1, this.2]
  rw [sum_congr rfl e2, sum_const, nsmul_eq_mul, e1,
    card_image_of_injective _ (fun _ _ h => by simpa using h)]
  congr 2
  exact Sym2.card_image_offDiag _

/-- **Upper bound.** Any set of tuples in which no two cells share an edge is small. -/
theorem card_disjoint_le (G : Finset (ι → Perm α)) (hG : G ⊆ Om S)
    (hdis : ∀ τ ∈ G, ∀ a c, a < c → ∀ v ∈ S a, v ∈ S c → τ a v ≠ τ c v) :
    (G.card : ℝ) ≤ Real.exp (-∑ p ∈ (univ : Finset (ι × ι)).filter (fun p => p.1 < p.2),
        ((S p.1 ∩ S p.2).card.choose 2 : ℝ) *
          (lo S p.1 * lo S p.2 * (1 - 2 * Fintype.card ι / μ) ^ 2)) * (Om S).card := by
  have h1 : G ⊆ XD S (Ev S) := by
    intro τ hτ
    have hO := hG hτ
    refine mem_filter.2 ⟨hO, fun t ht => ?_⟩
    obtain ⟨a, c, e⟩ := t
    obtain ⟨hac, hd, hv⟩ := mem_Ev.1 ht
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun h => hd (Sym2.mk_isDiag_iff.2 h)
      dsimp only
      rw [has_iff (mem_Om.1 hO a) hxy, has_iff (mem_Om.1 hO c) hxy]
      rintro ⟨h1, h2⟩
      have := hv x (Sym2.mem_mk_left _ _)
      exact hdis τ hτ a c hac x this.1 this.2 (h1.trans h2.symm)
  have h2 := card_XD_le hm hμ hμS (Ev S) Finset.Subset.rfl
  rw [sum_Ev (S := S) (fun a c => lo S a * lo S c * (1 - 2 * (Fintype.card ι : ℝ) / μ) ^ 2)] at h2
  exact le_trans (by exact_mod_cast card_le_card h1) h2

end

end OneFactorizations.Common
