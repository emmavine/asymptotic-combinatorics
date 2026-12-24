module

public import HamiltonDecompositions.DecPath
public import HamiltonDecompositions.CrossSum

/-!
# Rows of one tuple, columns of a mixture

`ZU U τ' τ`: the rows of `τ` and the columns of `mix U τ τ'` (the cells of `U` from `τ`, the others from `τ'`) are Hamilton
cycles. `zu_fibre`: the dependence on one cell of `τ`; `edge_prob`: in a fibre an edge has probability `O(1/κ)` given other
edges; `hits`: hence the paths of a row rarely arrive at a point given by the columns.
-/

@[expose] public section

namespace HamiltonDecompositions.Crs

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff Om mem_Om fiber_le)
open TwoFactorizations (profiles)
open TwoFactorizations.Cell (cellsH Fl mem_Fl Fl_eq Fl_Fl fiber_le')
open HamiltonDecompositions.LH
open scoped Classical

noncomputable section

variable {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {L U : Finset (Ce k)} {τ τ' : Ce k → Perm (Fin N × Fin 2)}
  {b c : Ce k} {σ σ' : Perm (Fin N × Fin 2)}

/-- The rows of `τ`, the columns of the mixture. -/
def ZU (U : Finset (Ce k)) (τ' τ : Ce k → Perm (Fin N × Fin 2)) : Prop := ERow τ ∧ ECol (mix U τ τ')

theorem mix_in (hc : c ∈ U) : mix U (Function.update τ c σ) τ' = Function.update (mix U τ τ') c σ := by
  funext d; unfold mix
  by_cases hd : d = c
  · subst hd; rw [if_pos hc, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hd, Function.update_of_ne hd]

theorem mix_out (hc : c ∉ U) : mix U (Function.update τ c σ) τ' = mix U τ τ' := by
  funext d; unfold mix
  split_ifs with h
  · exact Function.update_of_ne (fun e => hc (by rw [← e]; exact h)) _ _
  · rfl

theorem mix_right (hb : b ∉ U) : mix U (Function.update τ b σ) (Function.update τ' b σ') = Function.update (mix U τ τ') b σ' := by
  rw [mix_out hb]
  funext d; unfold mix
  by_cases hd : d = b
  · subst hd; rw [if_neg hb, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hd, Function.update_of_ne hd]

theorem mix_insert (hb : b ∉ U) :
    mix (insert b U) (Function.update τ b σ) (Function.update τ' b σ') = Function.update (mix U τ τ') b σ := by
  funext d; unfold mix
  by_cases hd : d = b
  · subst hd; rw [if_pos (mem_insert_self _ _), Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hd, Function.update_of_ne hd, Function.update_of_ne hd]
    simp only [mem_insert, hd, false_or]

/-- The other rows, the other columns. -/
def OffR (c : Ce k) (τ : Ce k → Perm (Fin N × Fin 2)) : Prop := ∀ i, i ≠ (ofLex c).1 → projG (rowL i) τ ∈ hams N
def OffC (c : Ce k) (τ : Ce k → Perm (Fin N × Fin 2)) : Prop := ∀ j, j ≠ (ofLex c).2 → projG (colL j) τ ∈ hams N

theorem erow_update : ERow (Function.update τ c σ) ↔ OffR c τ ∧ projG (rL c) (Function.update τ c σ) ∈ hams N := by
  have hr : ∀ i, i ≠ (ofLex c).1 → projG (rowL i) (Function.update τ c σ) = projG (rowL i) τ := fun i hi =>
    projG_congr fun d hd => Function.update_of_ne (fun e => hi (by rw [← (mem_filter.1 hd).2, e])) _ _
  constructor
  · exact fun h => ⟨fun i hi => hr i hi ▸ h i, h _⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i = (ofLex c).1
    · subst hi; exact h2
    · show projG (rowL i) _ ∈ hams N; rw [hr i hi]; exact h1 i hi

theorem ecol_update : ECol (Function.update τ c σ) ↔ OffC c τ ∧ projG (cL c) (Function.update τ c σ) ∈ hams N := by
  have hr : ∀ i, i ≠ (ofLex c).2 → projG (colL i) (Function.update τ c σ) = projG (colL i) τ := fun i hi =>
    projG_congr fun d hd => Function.update_of_ne (fun e => hi (by rw [← (mem_filter.1 hd).2, e])) _ _
  constructor
  · exact fun h => ⟨fun i hi => hr i hi ▸ h i, h _⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i = (ofLex c).2
    · subst hi; exact h2
    · show projG (colL i) _ ∈ hams N; rw [hr i hi]; exact h1 i hi

/-- **The fibre of one cell of `τ`.** -/
theorem zu_fibre (hN : 3 ≤ N) (hA : A ∈ profiles N k) (hτ : τ ∈ Om (cellsH A)) (hτ' : τ' ∈ Om (cellsH A))
    (hc : (cellsH A c).Nonempty) (U : Finset (Ce k)) :
    (∀ σ ∈ mOn (cellsH A c), ¬ZU U τ' (Function.update τ c σ)) ∨
      ∃ M₁ ∈ mOn (Bc A c), ∃ M₂ ∈ mOn (Bc A c), ∀ σ ∈ mOn (cellsH A c),
        (ZU U τ' (Function.update τ c σ) ↔ One (Bc A c) M₁ (lf c σ) ∧ One (Bc A c) M₂ (lf c σ)) := by
  have hμ : mix U τ τ' ∈ Om (cellsH A) := mix_mem hτ hτ'
  by_cases h0 : OffR c τ
  swap
  · exact Or.inl fun σ _ h => h0 (erow_update.1 h.1).1
  rcases rest_line hN (isLine_row hA _) (mem_rL.2 rfl : c ∈ rL c) hc hτ with h1 | ⟨m1, h1, _⟩
  · exact Or.inl fun σ hσ h => h1 σ hσ (erow_update.1 h.1).2
  by_cases hcU : c ∈ U
  · by_cases h0' : OffC c (mix U τ τ')
    swap
    · refine Or.inl fun σ _ h => h0' ?_
      have := h.2; rw [mix_in hcU] at this; exact (ecol_update.1 this).1
    rcases rest_line hN (isLine_col hA _) (mem_cL.2 rfl : c ∈ cL c) hc hμ with h2 | ⟨m2, h2, _⟩
    · refine Or.inl fun σ hσ h => h2 σ hσ ?_
      have := h.2; rw [mix_in hcU] at this; exact (ecol_update.1 this).2
    · refine Or.inr ⟨_, m1, _, m2, fun σ hσ => ?_⟩
      unfold ZU
      rw [mix_in hcU, erow_update, ecol_update, h1 σ hσ, h2 σ hσ]
      exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨h0, h.1⟩, h0', h.2⟩⟩
  · by_cases h0' : ECol (mix U τ τ')
    swap
    · refine Or.inl fun σ _ h => h0' ?_
      have := h.2; rwa [mix_out hcU] at this
    · refine Or.inr ⟨_, m1, _, m1, fun σ hσ => ?_⟩
      unfold ZU
      rw [mix_out hcU, erow_update, h1 σ hσ]
      exact ⟨fun h => ⟨h.1.2, h.1.2⟩, fun h => ⟨⟨h0, h.1⟩, h0'⟩⟩

/-- The tuples `τ` for which the columns give the matching `M'` at the cell `b`. -/
def ZM (A : Fin N → Fin k → Fin k → Fin 3) (U : Finset (Ce k)) (b : Ce k) (τ' : Ce k → Perm (Fin N × Fin 2))
    (M' : Perm (HE N k)) : Finset (Ce k → Perm (Fin N × Fin 2)) :=
  Fl (Om (cellsH A)) fun τ => ZU U τ' τ ∧ Mr A (cL b) b (mix U τ τ') = M'

theorem Fl_empty {β : Type*} {s : Finset β} {P : β → Prop} (h : ∀ x ∈ s, ¬P x) : Fl s P = ∅ :=
  eq_empty_of_forall_notMem fun x hx => h x (mem_Fl.1 hx).1 (mem_Fl.1 hx).2

/-- `hit_le` from the start of a path. -/
theorem hit_start {α : Type} [Fintype α] [DecidableEq α] {V : Perm α} {B S : Finset α} {β : Type*} {Z : Finset β}
    {Gf : β → Perm α} {δ : ℝ} {ℓ : ℕ} (hδ : 0 ≤ δ) (hV : V ∈ mOn S) (hG : ∀ τ ∈ Z, Gf τ ∈ mOn (S \ B))
    (hEP : EP Z Gf (S \ B) δ ℓ) (h₀ : α) (y : α) (hy : Inv V B S [] y) :
    ((Fl Z fun τ => hitP V (Gf τ) B h₀ ℓ y).card : ℝ) ≤ ℓ * δ * Z.card := by
  have h := hit_le hδ hV hG hEP h₀ ℓ [] y (by simp) hy
  refine le_trans (Nat.cast_le.2 (card_le_card fun τ hτ => ?_)) (h.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (card_le_card (filter_subset _ _))) (mul_nonneg (Nat.cast_nonneg _) hδ)))
  obtain ⟨h1, h2⟩ := mem_Fl.1 hτ
  exact mem_filter.2 ⟨h1, fun e he => absurd he List.not_mem_nil, h2⟩

theorem cnt_zero {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M₁ M₂ : Perm α} {l : List (α × α)}
    (h : ∀ G ∈ HH S M₁ M₂, ¬∀ e ∈ l, G e.1 = e.2) : cnt S M₁ M₂ l = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun G hG => h G hG

theorem EP_of {α : Type} [Fintype α] [DecidableEq α] {β : Type*} {Z : Finset β} {Gf : β → Perm α} {T : Finset α} {δ : ℝ} {ℓ : ℕ}
    (h : ∀ (l : List (α × α)) (y z : α), l.length < ℓ → l.Pairwise Dj → (∀ e ∈ l, e.1 ∈ T ∧ e.2 ∈ T ∧ e.1 ≠ e.2) → y ∈ T →
      z ∈ T → y ≠ z → (∀ e ∈ l, Dj (y, z) e) →
        ((Fl Z fun τ => ∀ e ∈ (y, z) :: l, Gf τ e.1 = e.2).card : ℝ) ≤ δ * (Fl Z fun τ => ∀ e ∈ l, Gf τ e.1 = e.2).card) :
    EP Z Gf T δ ℓ := by
  intro l y z h1 h2 h3 h4 h5 h6 h7
  rw [Fl_eq, Fl_eq]
  exact h l y z h1 h2 h3 h4 h5 h6 h7

/-- **An edge of the row of `b` has a small probability given other edges.** -/
theorem edge_prob : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {τ' : Ce k → Perm (Fin N × Fin 2)}
    {b : Ce k} {ℓ : ℕ} {Km : ℝ} (U : Finset (Ce k)) (M' : Perm (HE N k)), 3 ≤ N → A ∈ profiles N k → τ' ∈ Om (cellsH A) →
      0 < Km → (∀ c, Km ≤ (cellsH A c).card) → (∀ c, 4 * ℓ + 8 ≤ (cellsH A c).card) →
      EP (ZM A U b τ' M') (TL ((rL b).erase b)) (HL A (rL b) \ Bc A b) (C / Km) ℓ := by
  obtain ⟨C, hC, hel⟩ := edge_list
  refine ⟨2 * C, by positivity, ?_⟩
  intro N k A τ' b ℓ Km U M' hN hA hτ' hKm hK hℓ
  refine EP_of fun l y z hl hdj hpts hy hz hyz hnew => ?_
  have hbL : b ∈ rL b := mem_rL.2 rfl
  rw [HL_erase hbL] at hpts hy hz
  set L := (rL b).erase b with hL
  obtain ⟨c, hc⟩ : ∃ c, c = y.1 := ⟨_, rfl⟩
  have hcL : c ∈ L := hc ▸ (mem_HL.1 hy).1
  have hcb : c ≠ b := (mem_erase.1 hcL).1
  have hccol : c ∉ cL b := by
    intro h
    refine hcb ?_
    have h1 := mem_rL.1 (mem_erase.1 hcL).2
    have h2 := mem_cL.1 h
    have : ofLex c = ofLex b := Prod.ext h1 h2
    exact ofLex.injective this
  have hKc : 4 * ℓ + 8 ≤ (cellsH A c).card := hℓ c
  have hSne : (cellsH A c).Nonempty := card_pos.1 (by omega)
  -- the edge stays in its cell
  by_cases hzc : z.1 = c
  swap
  · have : Fl (ZM A U b τ' M') (fun τ => ∀ e ∈ (y, z) :: l, TL L τ e.1 = e.2) = ∅ := by
      refine Fl_empty fun τ _ h => ?_
      have h1 := h _ List.mem_cons_self
      dsimp only at h1
      rw [TL_apply] at h1
      exact hzc (by rw [← h1, hc])
    rw [this, card_empty, Nat.cast_zero]
    positivity
  unfold ZM
  rw [Fl_Fl, Fl_Fl]
  refine fiber_le' (b := c) fun τ hτ => ?_
  -- the edges of `l` in the cell `c`
  set lc := l.filter fun e => decide (e.1.1 = c) with hlc
  have hTL : ∀ σ, ∀ e : HE N k × HE N k, e.1.1 = c → TL L (Function.update τ c σ) e.1 = lf c σ e.1 := by
    intro σ e he
    rw [TL_apply, lf_apply, if_pos (he ▸ hcL), if_pos he, he, Function.update_self]
  have hTL' : ∀ σ, ∀ e : HE N k × HE N k, e.1.1 ≠ c → TL L (Function.update τ c σ) e.1 = TL L τ e.1 := by
    intro σ e he
    rw [TL_apply, TL_apply, Function.update_of_ne he]
  have hMr : ∀ σ, Mr A (cL b) b (mix U (Function.update τ c σ) τ') = Mr A (cL b) b (mix U τ τ') := by
    intro σ
    refine Mr_congr fun d hd => ?_
    have hdc : d ≠ c := fun e => hccol (by rw [← e]; exact (mem_erase.1 hd).2)
    unfold mix
    rw [Function.update_of_ne hdc]
  have hempty : (∀ σ ∈ mOn (cellsH A c), ¬(ZU U τ' (Function.update τ c σ) ∧
      Mr A (cL b) b (mix U (Function.update τ c σ) τ') = M' ∧ ∀ e ∈ l, TL L (Function.update τ c σ) e.1 = e.2)) →
      ((Fl (mOn (cellsH A c)) fun σ => (ZU U τ' (Function.update τ c σ) ∧
        Mr A (cL b) b (mix U (Function.update τ c σ) τ') = M') ∧
          ∀ e ∈ (y, z) :: l, TL L (Function.update τ c σ) e.1 = e.2).card : ℝ) ≤
        2 * C / Km * (Fl (mOn (cellsH A c)) fun σ => (ZU U τ' (Function.update τ c σ) ∧
          Mr A (cL b) b (mix U (Function.update τ c σ) τ') = M') ∧ ∀ e ∈ l, TL L (Function.update τ c σ) e.1 = e.2).card := by
    intro h
    rw [Fl_empty (P := fun σ => (ZU U τ' (Function.update τ c σ) ∧ Mr A (cL b) b (mix U (Function.update τ c σ) τ') = M') ∧
      ∀ e ∈ (y, z) :: l, TL L (Function.update τ c σ) e.1 = e.2) fun σ hσ hh => h σ hσ ⟨hh.1.1, hh.1.2, fun e he => hh.2 e (List.mem_cons_of_mem _ he)⟩,
      card_empty, Nat.cast_zero]
    positivity
  by_cases hM : Mr A (cL b) b (mix U τ τ') = M'
  swap
  · exact hempty fun σ _ h => hM (by rw [← hMr σ]; exact h.2.1)
  by_cases hlo : ∀ e ∈ l, e.1.1 ≠ c → TL L τ e.1 = e.2
  swap
  · refine hempty fun σ _ h => hlo fun e he hec => ?_
    rw [← hTL' σ e hec]; exact h.2.2 e he
  rcases zu_fibre hN hA hτ hτ' hSne U with h0 | ⟨M₁, m1, M₂, m2, h0⟩
  · exact hempty fun σ hσ h => h0 σ hσ h.1
  -- the two counts
  have hcount : ∀ (l' : List (HE N k × HE N k)), (∀ e ∈ l', e.1.1 ≠ c → TL L τ e.1 = e.2) →
      (Fl (mOn (cellsH A c)) fun σ => (ZU U τ' (Function.update τ c σ) ∧
        Mr A (cL b) b (mix U (Function.update τ c σ) τ') = M') ∧ ∀ e ∈ l', TL L (Function.update τ c σ) e.1 = e.2).card =
        cnt (Bc A c) M₁ M₂ (l'.filter fun e => decide (e.1.1 = c)) := by
    intro l' hl'
    have h1 := card_lift (A := A) (b := c) fun G => (One (Bc A c) M₁ G ∧ One (Bc A c) M₂ G) ∧
      ∀ e ∈ l'.filter fun e => decide (e.1.1 = c), G e.1 = e.2
    unfold cnt HH TwoFactorizations.Cell.Fl
    rw [filter_filter]
    refine Eq.trans ?_ (h1.trans (card_filter_iff fun _ _ => Iff.rfl))
    refine card_filter_iff fun σ hσ => ?_
    rw [h0 σ hσ, hMr σ]
    constructor
    · rintro ⟨⟨h2, _⟩, h3⟩
      refine ⟨h2, fun e he => ?_⟩
      obtain ⟨he, hec⟩ := List.mem_filter.1 he
      rw [← hTL σ e (of_decide_eq_true hec)]; exact h3 e he
    · rintro ⟨h2, h3⟩
      refine ⟨⟨h2, hM⟩, fun e he => ?_⟩
      by_cases hec : e.1.1 = c
      · rw [hTL σ e hec]; exact h3 e (List.mem_filter.2 ⟨he, decide_eq_true hec⟩)
      · rw [hTL' σ e hec]; exact hl' e he hec
  have hlcl : lc.length ≤ l.length := List.length_filter_le _ _
  have hcons : ((y, z) :: l).filter (fun e => decide (e.1.1 = c)) = (y, z) :: lc := by
    have : decide (((y, z) : HE N k × HE N k).1.1 = c) = true := decide_eq_true hc.symm
    rw [List.filter_cons, if_pos this]
  have c1 := hcount ((y, z) :: l) fun e he hec => by
    rcases List.mem_cons.1 he with rfl | he
    exacts [absurd hc.symm hec, hlo e he hec]
  have c2 := hcount l hlo
  rw [hcons] at c1
  rw [c1, c2]
  -- the estimate for one edge
  have hcard : (Bc A c).card = (cellsH A c).card := card_Bc
  obtain ⟨j, hj⟩ : ∃ j, (Bc A c).card = 2 * (j + 2) + 2 * lc.length := by
    obtain ⟨r, hr⟩ := card_even m1
    exact ⟨r - 2 - lc.length, by omega⟩
  have hinBc : ∀ x : HE N k, x ∈ HL A L → x.1 = c → x ∈ Bc A c := fun x hx hxc =>
    mem_Bc.2 ⟨hxc, by have := (mem_HL.1 hx).2; rwa [hxc] at this⟩
  -- the second end of an edge of `lc` is in the same cell, or there is no matching at all
  by_cases hsame : ∀ e ∈ lc, e.2.1 = c
  swap
  · have : cnt (Bc A c) M₁ M₂ ((y, z) :: lc) = 0 := by
      push Not at hsame
      obtain ⟨e, he, hec⟩ := hsame
      have he' := of_decide_eq_true (List.mem_filter.1 he).2
      refine cnt_zero fun G hG h => ?_
      have h1 := h e (List.mem_cons_of_mem _ he)
      have h2 := mOn_apply_mem (mem_HH.1 hG).1 (hinBc _ (hpts e (List.mem_filter.1 he).1).1 he')
      rw [h1] at h2
      exact hec (mem_Bc.1 h2).1
    rw [this, Nat.cast_zero]
    positivity
  have h2 := hel lc m1 m2 hj (hdj.sublist List.filter_sublist) (fun e he => by
      obtain ⟨he', hec⟩ := List.mem_filter.1 he
      obtain ⟨p1, p2, p3⟩ := hpts e he'
      exact ⟨hinBc _ p1 (of_decide_eq_true hec), hinBc _ p2 (hsame e he), p3⟩) (hinBc y hy hc.symm) (hinBc z hz hzc) hyz
    fun e he => hnew e (List.mem_filter.1 he).1
  set a : ℝ := ((cnt (Bc A c) M₁ M₂ ((y, z) :: lc) : ℕ) : ℝ) with ha
  set d : ℝ := ((cnt (Bc A c) M₁ M₂ lc : ℕ) : ℝ) with hd
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have h3 : Km / 2 ≤ 2 * ((j : ℝ) + 1) := by
    have h4 : (cellsH A c).card ≤ 4 * (j + 1) := by omega
    have h5 : ((cellsH A c).card : ℝ) ≤ 4 * (j + 1) := by exact_mod_cast h4
    linarith [hK c]
  rw [div_mul_eq_mul_div, le_div_iff₀ hKm]
  nlinarith

/-- **The number of the accidental common points, for the short paths.** -/
theorem hits {δ : ℝ} {ℓ : ℕ} (hδ : 0 ≤ δ) (hA : A ∈ profiles N k) (b : Ce k) (U : Finset (Ce k))
    (hEP : ∀ M', EP (ZM A U b τ' M') (TL ((rL b).erase b)) (HL A (rL b) \ Bc A b) δ ℓ) :
    ∑ τ ∈ Fl (Om (cellsH A)) (ZU U τ'), ((((Bc A b).filter fun p => VL (isLine_row hA (ofLex b).1) p ∉ Bc A b ∧
      hitP (VL (isLine_row hA (ofLex b).1)) (TL ((rL b).erase b) τ) (Bc A b)
        (VL (isLine_row hA (ofLex b).1) (Mr A (cL b) b (mix U τ τ') p)) ℓ (VL (isLine_row hA (ofLex b).1) p)).card : ℕ) : ℝ) ≤
      (Bc A b).card * (ℓ * δ) * (Fl (Om (cellsH A)) (ZU U τ')).card := by
  set V := VL (isLine_row hA (ofLex b).1) with hVd
  set B := Bc A b with hB
  set Z := Fl (Om (cellsH A)) (ZU U τ') with hZ
  have hbL : b ∈ rL b := mem_rL.2 rfl
  have hV : V ∈ mOn (HL A (rL b)) := VL_mem _
  have hBS : B ⊆ HL A (rL b) := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_Bc.1 hp
    exact mem_HL.2 ⟨h1 ▸ hbL, h1 ▸ h2⟩
  have hfib : ∀ M', Z.filter (fun τ => Mr A (cL b) b (mix U τ τ') = M') = ZM A U b τ' M' := by
    intro M'
    rw [hZ, Fl_eq, Fl_Fl]; rfl
  -- one value of the matching of the columns
  have hone : ∀ M', ∑ τ ∈ ZM A U b τ' M', (((B.filter fun p => V p ∉ B ∧
      hitP V (TL ((rL b).erase b) τ) B (V (Mr A (cL b) b (mix U τ τ') p)) ℓ (V p)).card : ℕ) : ℝ) ≤
      B.card * (ℓ * δ) * (ZM A U b τ' M').card := by
    intro M'
    have h1 : ∀ τ ∈ ZM A U b τ' M', (((B.filter fun p => V p ∉ B ∧
        hitP V (TL ((rL b).erase b) τ) B (V (Mr A (cL b) b (mix U τ τ') p)) ℓ (V p)).card : ℕ) : ℝ) =
        ∑ p ∈ B, if V p ∉ B ∧ hitP V (TL ((rL b).erase b) τ) B (V (M' p)) ℓ (V p) then (1 : ℝ) else 0 := by
      intro τ hτ
      rw [(mem_Fl.1 hτ).2.2, card_filter]; push_cast; rfl
    rw [sum_congr rfl h1, sum_comm, mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    by_cases hVp : V p ∉ B
    · have h2 := hit_start (Z := ZM A U b τ' M') hδ hV (fun τ hτ => by
        rw [HL_erase hbL]; exact TL_mem (mem_Fl.1 hτ).1) (hEP M') (V (M' p)) (V p) (Inv.start hV hBS hp hVp)
      refine le_trans (le_of_eq ?_) h2
      unfold TwoFactorizations.Cell.Fl
      rw [card_filter]; push_cast
      exact sum_congr rfl fun τ _ => if_congr ⟨fun h => h.2, fun h => ⟨hVp, h⟩⟩ rfl rfl
    · rw [sum_eq_zero fun τ _ => if_neg fun h => hVp h.1]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) (Nat.cast_nonneg _)
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Perm (HE N k)))) (g := fun τ => Mr A (cL b) b (mix U τ τ'))
    fun _ _ => mem_univ _]
  have hcard : (Z.card : ℝ) = ∑ M' : Perm (HE N k), ((ZM A U b τ' M').card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun τ => Mr A (cL b) b (mix U τ τ')) (t := univ) fun _ _ => mem_univ _]
    push_cast
    exact sum_congr rfl fun M' _ => by rw [hfib]
  rw [hcard, mul_sum]
  refine sum_le_sum fun M' _ => ?_
  rw [hfib]
  exact hone M'

end

end HamiltonDecompositions.Crs
