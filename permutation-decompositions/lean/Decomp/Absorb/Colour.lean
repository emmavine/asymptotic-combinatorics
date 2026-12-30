module

public import Decomp.Absorb.Path
public import Decomp.Absorb.Finite
public import Decomp.Absorb.Blocks

@[expose] public section

/-!
# One colour: from exact boxes and sectors between them to a circuit
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Decomp.Color Decomp.Sector Decomp.Extract Realization Realization.Slicing

noncomputable section

section

variable {V : Type} {k : ℕ} (lv : V → Fin (k + 1)) (box : V → Name k)

/-- What starts in a vertex. -/
def srcOf (x : V) : Part (Fin (k + 1) × Name k) := if box x = .A (lv x) then .forced else if lv x = Fin.last k then .close else .mat (lv x, box x)

/-- What ends in a vertex. -/
def tgtOf (y : V) : Part (Fin (k + 1) × Name k) := if box y = .B (lv y) then .forced else if lv y = 0 then .close else .mat (lv y - 1, box y)

/-- The rank of a vertex. -/
def rkOf (x : V) : ℕ := match box x with
  | .B _ => k + 1 + lv x
  | _ => lv x

variable {lv box}

lemma src_forced {x : V} : srcOf lv box x = .forced ↔ box x = .A (lv x) := by unfold srcOf; split_ifs <;> simp_all

lemma tgt_forced {y : V} : tgtOf lv box y = .forced ↔ box y = .B (lv y) := by unfold tgtOf; split_ifs <;> simp_all

lemma src_close {x : V} : srcOf lv box x = .close ↔ box x ≠ .A (Fin.last k) ∧ lv x = Fin.last k := by
  unfold srcOf
  split_ifs with h1 h2
  · simp only [reduceCtorEq, false_iff, not_and]; intro h3 h4; exact h3 (h4 ▸ h1)
  · simp only [true_iff]; exact ⟨h2 ▸ h1, h2⟩
  · simp [h2]

lemma tgt_close {y : V} : tgtOf lv box y = .close ↔ box y ≠ .B 0 ∧ lv y = 0 := by
  unfold tgtOf
  split_ifs with h1 h2
  · simp only [reduceCtorEq, false_iff, not_and]; intro h3 h4; exact h3 (h4 ▸ h1)
  · simp only [true_iff]; exact ⟨h2 ▸ h1, h2⟩
  · simp [h2]

lemma src_mat {x : V} {i : Fin (k + 1)} {ν : Name k} : srcOf lv box x = .mat (i, ν) ↔ i ≠ Fin.last k ∧ ν ≠ .A i ∧ box x = ν ∧ lv x = i := by
  unfold srcOf
  split_ifs with h1 h2
  · simp only [reduceCtorEq, false_iff, not_and]; rintro - h3 rfl rfl; exact h3 h1
  · simp only [reduceCtorEq, false_iff, not_and]; rintro h3 - - rfl; exact h3 h2
  · simp only [Part.mat.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨h2, h1, rfl, rfl⟩
    · rintro ⟨_, _, h3, h4⟩; exact ⟨h4, h3⟩

lemma tgt_mat {y : V} {i : Fin (k + 1)} {ν : Name k} : tgtOf lv box y = .mat (i, ν) ↔ i ≠ Fin.last k ∧ ν ≠ .B (i + 1) ∧ box y = ν ∧ lv y = i + 1 := by
  have last0 : i = Fin.last k ↔ i + 1 = 0 := by
    constructor
    · rintro rfl; exact Fin.last_add_one k
    · intro h
      by_contra c
      have := lt_succ c
      rw [h] at this; exact absurd this (Fin.not_lt_zero i)
  unfold tgtOf
  split_ifs with h1 h2
  · simp only [reduceCtorEq, false_iff, not_and]; rintro - h3 rfl h4; exact h3 (h4 ▸ h1)
  · simp only [reduceCtorEq, false_iff, not_and]; rintro h3 - - h4; exact h3 (last0.2 (h4.symm.trans h2))
  · simp only [Part.mat.injEq, Prod.mk.injEq, sub_eq_iff_eq_add]
    constructor
    · rintro ⟨h3, rfl⟩; exact ⟨fun c => h2 (h3.trans (last0.1 c)), h3 ▸ h1, rfl, h3⟩
    · rintro ⟨_, _, h3, h4⟩; exact ⟨h4, h3⟩

lemma trans_src {i : Fin (k + 1)} {ν : Name k} (h1 : OkAt i ν) (h2 : ν ≠ .A i) : Trans i ν := by
  cases ν with
  | A j => exact lt_of_le_of_ne h1 fun c => h2 (by rw [c])
  | B j => exact h1
  | N => trivial

lemma trans_tgt {i : Fin (k + 1)} {ν : Name k} (hi : i ≠ Fin.last k) (h1 : OkAt (i + 1) ν) (h2 : ν ≠ .B (i + 1)) : Trans i ν := by
  cases ν with
  | A j => exact lt_of_lt_of_le (lt_succ hi) h1
  | B j =>
    by_contra c
    exact h2 (by rw [le_antisymm h1 (succ_le hi (not_le.1 c))])
  | N => trivial

lemma ranked (g : Src (srcOf lv box) .forced ≃ Tgt (tgtOf lv box) .forced) : Ranked (srcOf lv box) (tgtOf lv box) g (rkOf lv box) := by
  refine ⟨?_, fun x => ?_, ?_⟩
  · rintro ⟨i, ν⟩ x y h1 h2
    obtain ⟨a1, _, a3, a4⟩ := src_mat.1 h1
    obtain ⟨_, _, b3, b4⟩ := tgt_mat.1 h2
    have := lt_succ a1
    rw [Fin.lt_def, ← b4, ← a4] at this
    unfold rkOf
    rw [a3, b3]
    cases ν <;> simp only <;> omega
  · have h1 := src_forced.1 x.2
    have h2 := tgt_forced.1 (g x).2
    unfold rkOf
    rw [h1, h2]
    simp only
    have := (lv x).2; omega
  · rintro ⟨i, ν⟩ x y h1 h2
    obtain ⟨_, _, a3, a4⟩ := src_mat.1 h1
    obtain ⟨_, _, b3, b4⟩ := src_mat.1 h2
    unfold rkOf
    rw [a3, b3, a4, b4]

end

lemma isSector_of_empty {α β : Type} [Fintype α] [Fintype β] [IsEmpty α] [IsEmpty β] (Y : α → β → ℝ) (a B D F : ℝ) (nn : ℕ → ℕ) (n : ℕ) :
    IsSector a B D F nn n Y := by
  refine ⟨⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun f => ⟨0, by simp [En]⟩, ?_, fun C _ S T _ _ f g => ?_⟩, fun x => isEmptyElim x⟩
  · simpa using (Real.exp_pos _).le
  · rw [Finset.eq_empty_of_isEmpty S, Finset.eq_empty_of_isEmpty T]; simp

section

variable {V U E S κ : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ] {k : ℕ}

/-- The condition which defines the active real vertices of a restriction. -/
def Cond (lv : V → Fin (k + 1)) (box : V → Name k) : Idx k → V → Prop
  | .inl p, x => box x = p.1.2
  | .inr _, x => box x ≠ (if lv x = Fin.last k then .A (Fin.last k) else .B 0)

open Classical in
/-- The final active places: real vertices only. -/
def realS (lev : V ⊕ U → Fin (k + 1)) (box : V → Name k) (t : Idx k) : Finset (Lev lev (lvl t) ⊕ Lev lev (lvl t + 1)) :=
  univ.filter fun z => ∃ x : V, pl lev (lvl t) z = .inl x ∧ Cond (fun x => lev (.inl x)) box t x

/-- The rows of a restriction. -/
lemma rowsEquiv {lev : V ⊕ U → Fin (k + 1)} {box : V → Name k} (t : Idx k) (P : V → Prop)
    (h : ∀ x, P x ↔ lev (.inl x) = lvl t ∧ Cond (fun x => lev (.inl x)) box t x) :
    ∃ e : {x // P x} ≃ Mask.Rows (realS lev box t), ∀ x, ((e x : Lev lev (lvl t)) : V ⊕ U) = .inl x.1 := by
  classical
  let f : {x // P x} → Mask.Rows (realS lev box t) := fun x => ⟨⟨.inl x.1, ((h _).1 x.2).1⟩, mem_filter.2 ⟨mem_univ _, x.1, rfl, ((h _).1 x.2).2⟩⟩
  refine ⟨Equiv.ofBijective f ⟨fun x y e => ?_, fun ⟨⟨w, hw⟩, hz⟩ => ?_⟩, fun x => rfl⟩
  · exact Subtype.ext (Sum.inl_injective (congrArg (fun z : Mask.Rows (realS lev box t) => ((z : Lev lev (lvl t)) : V ⊕ U)) e))
  · obtain ⟨x, hx, hc⟩ := (mem_filter.1 hz).2
    have hx : w = .inl x := hx
    subst hx
    exact ⟨⟨x, (h x).2 ⟨hw, hc⟩⟩, rfl⟩

/-- The columns of a restriction. -/
lemma colsEquiv {lev : V ⊕ U → Fin (k + 1)} {box : V → Name k} (t : Idx k) (P : V → Prop)
    (h : ∀ x, P x ↔ lev (.inl x) = lvl t + 1 ∧ Cond (fun x => lev (.inl x)) box t x) :
    ∃ e : {x // P x} ≃ Mask.Cols (realS lev box t), ∀ x, ((e x : Lev lev (lvl t + 1)) : V ⊕ U) = .inl x.1 := by
  classical
  let f : {x // P x} → Mask.Cols (realS lev box t) := fun x => ⟨⟨.inl x.1, ((h _).1 x.2).1⟩, mem_filter.2 ⟨mem_univ _, x.1, rfl, ((h _).1 x.2).2⟩⟩
  refine ⟨Equiv.ofBijective f ⟨fun x y e => ?_, fun ⟨⟨w, hw⟩, hz⟩ => ?_⟩, fun x => rfl⟩
  · exact Subtype.ext (Sum.inl_injective (congrArg (fun z : Mask.Cols (realS lev box t) => ((z : Lev lev (lvl t + 1)) : V ⊕ U)) e))
  · obtain ⟨x, hx, hc⟩ := (mem_filter.1 hz).2
    have hx : w = .inl x := hx
    subst hx
    exact ⟨⟨x, (h x).2 ⟨hw, hc⟩⟩, rfl⟩

/-- **The sector between two boxes**, with entries in the support of the private sector. -/
lemma box_sector {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ} {lev : V ⊕ U → Fin (k + 1)} {box : V → Name k} {Y : V ⊕ U → V ⊕ U → ℝ} {p₀ pₛ : ℝ} (t : Idx k)
    (H : Mask.Restricted a B D F nn n (stepBlk lev Y (lvl t)) p₀ pₛ (realS lev box t)) (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ x, P x ↔ lev (.inl x) = lvl t ∧ Cond (fun x => lev (.inl x)) box t x)
    (hQ : ∀ x, Q x ↔ lev (.inl x) = lvl t + 1 ∧ Cond (fun x => lev (.inl x)) box t x) (hc : #{x | P x} = #{x | Q x}) :
    ∃ Z : {x // P x} → {x // Q x} → ℝ, IsSector (a / 2) (B + a / 100) D (F + 1) nn n Z ∧ ∀ u v, Z u v ≠ 0 → Y (.inl u.1) (.inl v.1) ≠ 0 := by
  obtain ⟨e, he⟩ := rowsEquiv (lev := lev) (box := box) t P hP
  obtain ⟨e', he'⟩ := colsEquiv (lev := lev) (box := box) t Q hQ
  have hc' : Fintype.card (Mask.Rows (realS lev box t)) = Fintype.card (Mask.Cols (realS lev box t)) := by
    rw [← Fintype.card_congr e, ← Fintype.card_congr e', Fintype.card_subtype, Fintype.card_subtype, hc]
  obtain ⟨Z, h1, h2⟩ := H.sector hc'
  refine ⟨fun u v => Z (e u) (e' v), h2.reindex e e', fun u v huv hY => huv ?_⟩
  have h3 := h1 (e u) (e' v)
  have h4 : cut (stepBlk lev Y (lvl t)) (realS lev box t) (e u : Lev lev (lvl t)) (e' v : Lev lev (lvl t + 1)) = 0 := by
    unfold cut
    split_ifs
    · change Y ((e u : Lev lev (lvl t)) : V ⊕ U) ((e' v : Lev lev (lvl t + 1)) : V ⊕ U) = 0
      rw [he, he']; exact hY
    · rfl
  rw [h4, zero_div, mul_zero, sub_zero] at h3
  exact abs_nonpos_iff.1 h3

variable {G : OGraph V E} {tl hd : S → V} {sc : S → κ}

/-- The forced arcs of one colour, as a bijection. -/
lemma forcedEquiv {lv : V → Fin (k + 1)} {φ : E → κ} (h : Fine G tl hd sc φ) (hs : Injective (Sum.elim tl hd)) (c : κ) {box : V → Name k}
    (ho : ∀ x, box x = .A (lv x) ↔ Outs G tl sc φ c x) (hi : ∀ x, box x = .B (lv x) ↔ Inns G hd sc φ c x) :
    ∃ g : Src (srcOf lv box) .forced ≃ Tgt (tgtOf lv box) .forced, ∀ x : Src (srcOf lv box) .forced, (∃ e, φ e = c ∧ G.tail e = x ∧ G.head e = g x) ∨ ∃ s, sc s = c ∧ tl s = x ∧ hd s = g x := by
  let I := {e // φ e = c} ⊕ {s // sc s = c}
  let f1 : I → V := Sum.elim (fun e => G.tail e.1) fun s => tl s.1
  let f2 : I → V := Sum.elim (fun e => G.head e.1) fun s => hd s.1
  have m1 : ∀ i, srcOf lv box (f1 i) = .forced := fun i => src_forced.2 ((ho _).2 (by
    rcases i with e | s
    · exact .inl ⟨e.1, rfl, e.2⟩
    · exact .inr ⟨s.1, rfl, s.2⟩))
  have m2 : ∀ i, tgtOf lv box (f2 i) = .forced := fun i => tgt_forced.2 ((hi _).2 (by
    rcases i with e | s
    · exact .inl ⟨e.1, rfl, e.2⟩
    · exact .inr ⟨s.1, rfl, s.2⟩))
  have b1 : Bijective (fun i => (⟨f1 i, m1 i⟩ : Src (srcOf lv box) .forced)) := by
    constructor
    · rintro (e | s) (e' | s') hh
      · have hh : G.tail e.1 = G.tail e'.1 := congrArg Subtype.val hh
        by_contra k1
        exact h.proper e.1 e'.1 ⟨fun k2 => k1 (congrArg _ (Subtype.ext k2)), _, .inl rfl, .inl hh.symm⟩ (e.2.trans e'.2.symm)
      · have hh : G.tail e.1 = tl s'.1 := congrArg Subtype.val hh
        exact absurd (.inl hh) (h.skip e.1 s'.1 (e.2.trans s'.2.symm)).1
      · have hh : tl s.1 = G.tail e'.1 := congrArg Subtype.val hh
        exact absurd (.inl hh.symm) (h.skip e'.1 s.1 (e'.2.trans s.2.symm)).1
      · have hh : tl s.1 = tl s'.1 := congrArg Subtype.val hh
        exact congrArg _ (Subtype.ext (Sum.inl_injective (hs (a₁ := .inl s.1) (a₂ := .inl s'.1) hh)))
    · rintro ⟨x, hx⟩
      rcases (ho x).1 (src_forced.1 hx) with ⟨e, h1, h2⟩ | ⟨s, h1, h2⟩
      · exact ⟨.inl ⟨e, h2⟩, Subtype.ext h1⟩
      · exact ⟨.inr ⟨s, h2⟩, Subtype.ext h1⟩
  have b2 : Bijective (fun i => (⟨f2 i, m2 i⟩ : Tgt (tgtOf lv box) .forced)) := by
    constructor
    · rintro (e | s) (e' | s') hh
      · have hh : G.head e.1 = G.head e'.1 := congrArg Subtype.val hh
        by_contra k1
        exact h.proper e.1 e'.1 ⟨fun k2 => k1 (congrArg _ (Subtype.ext k2)), _, .inr rfl, .inr hh.symm⟩ (e.2.trans e'.2.symm)
      · have hh : G.head e.1 = hd s'.1 := congrArg Subtype.val hh
        exact absurd (.inr hh) (h.skip e.1 s'.1 (e.2.trans s'.2.symm)).2
      · have hh : hd s.1 = G.head e'.1 := congrArg Subtype.val hh
        exact absurd (.inr hh.symm) (h.skip e'.1 s.1 (e'.2.trans s.2.symm)).2
      · have hh : hd s.1 = hd s'.1 := congrArg Subtype.val hh
        exact congrArg _ (Subtype.ext (Sum.inr_injective (hs (a₁ := .inr s.1) (a₂ := .inr s'.1) hh)))
    · rintro ⟨x, hx⟩
      rcases (hi x).1 (tgt_forced.1 hx) with ⟨e, h1, h2⟩ | ⟨s, h1, h2⟩
      · exact ⟨.inl ⟨e, h2⟩, Subtype.ext h1⟩
      · exact ⟨.inr ⟨s, h2⟩, Subtype.ext h1⟩
  refine ⟨(Equiv.ofBijective _ b1).symm.trans (Equiv.ofBijective _ b2), fun x => ?_⟩
  obtain ⟨i, rfl⟩ := (Equiv.ofBijective _ b1).surjective x
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases i with e | s
  · exact .inl ⟨e.1, e.2, rfl, rfl⟩
  · exact .inr ⟨s.1, s.2, rfl, rfl⟩

end

/-- **One colour.** -/
theorem close_colour (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V U E S κ : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]
      [Fintype κ] [DecidableEq κ] (k : ℕ) (lev : V ⊕ U → Fin (k + 1)) (G : OGraph V E) (tl hd : S → V) (sc : S → κ) (φ : E → κ) (c : κ)
      (box : V → Name k) (Y : V ⊕ U → V ⊕ U → ℝ) (d : Idx k → ℝ), 1 ≤ k → k + 1 ≤ n →
      60 * (((k + 1) * (2 * (k + 1) + 1) : ℕ) : ℝ) * (n : ℝ) ^ (-(a / 2)) ≤ 1 → Fine G tl hd sc φ → Injective (Sum.elim tl hd) →
      (∀ x, box x = .A (lev (.inl x)) ↔ Outs G tl sc φ c x) → (∀ x, box x = .B (lev (.inl x)) ↔ Inns G hd sc φ c x) →
      (∀ x, OkAt (lev (.inl x)) (box x)) →
      (∀ i ν, i ≠ Fin.last k → Trans i ν → cB (fun x => lev (.inl x)) box i ν = cB (fun x => lev (.inl x)) box (i + 1) ν) →
      (#{x | box x ≠ .A (Fin.last k) ∧ lev (.inl x) = Fin.last k} = #{x | box x ≠ .B 0 ∧ lev (.inl x) = 0}) →
      (∀ t, Mask.Restricted a B D F nn n (stepBlk lev Y (lvl t)) (d t) (d t) (realS lev box t)) →
      (∀ e, Y (.inl (G.head e)) (.inl (G.tail e)) = 0) → (∀ s, Y (.inl (hd s)) (.inl (tl s)) = 0) →
      ∃ σ : Equiv.Perm V, Decomp.IsCircuit σ ∧ ∀ x, (∃ e, φ e = c ∧ G.tail e = x ∧ G.head e = σ x) ∨ (∃ s, sc s = c ∧ tl s = x ∧ hd s = σ x) ∨
        (tgtOf (fun x => lev (.inl x)) box (σ x) ≠ .forced ∧ srcOf (fun x => lev (.inl x)) box x ≠ .forced ∧ Y (.inl x) (.inl (σ x)) ≠ 0) := by
  obtain ⟨n₁, h1⟩ := close_paths (a / 2) (B + a / 100) D (F + 1) 3 (by linarith) (by linarith) hD (by linarith) (by norm_num) nn
  refine ⟨max 5 (max n₁ (nn 0)), fun n hn V U E S κ _ _ _ _ _ _ _ _ _ _ k lev G tl hd sc φ c box Y d hk hkn hη hφ hs ho hi hok hst hla hR zE zS => ?_⟩
  have n5 : 5 ≤ n := (le_max_left _ _).trans hn
  have n1 : 1 ≤ n := by omega
  have g1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnn : nn 0 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  set lv : V → Fin (k + 1) := fun x => lev (.inl x) with hlv
  obtain ⟨g, hg⟩ := forcedEquiv hφ hs c ho hi
  -- the sectors between the boxes
  have sec : ∀ q : Fin (k + 1) × Name k, ∃ Z : Src (srcOf lv box) (.mat q) → Tgt (tgtOf lv box) (.mat q) → ℝ,
      IsSector (a / 2) (B + a / 100) D (F + 1) nn n Z ∧ ∀ u v, Z u v ≠ 0 → Y (.inl u.1) (.inl v.1) ≠ 0 := by
    rintro ⟨i, ν⟩
    by_cases h : i ≠ Fin.last k ∧ Trans i ν
    · have nA : ν ≠ .A i := fun e => by have := h.2; rw [e] at this; exact lt_irrefl i this
      have nB : ν ≠ .B (i + 1) := fun e => by have := h.2; rw [e] at this; exact absurd (show i + 1 ≤ i from this) (not_le.2 (lt_succ h.1))
      refine box_sector (.inl ⟨(i, ν), h⟩) (hR _) _ _ (fun x => ?_) (fun x => ?_) ?_
      · rw [src_mat]; exact ⟨fun h' => ⟨h'.2.2.2, h'.2.2.1⟩, fun h' => ⟨h.1, nA, h'.2, h'.1⟩⟩
      · rw [tgt_mat]; exact ⟨fun h' => ⟨h'.2.2.2, h'.2.2.1⟩, fun h' => ⟨h.1, nB, h'.2, h'.1⟩⟩
      · have h2 := hst i ν h.1 h.2
        unfold cB at h2
        refine Eq.trans (congrArg card (filter_congr fun x _ => ?_)) (h2.trans (congrArg card (filter_congr fun x _ => ?_)))
        · rw [src_mat]; exact ⟨fun h' => h'.2.2, fun h' => ⟨h.1, nA, h'⟩⟩
        · rw [tgt_mat]; exact ⟨fun h' => ⟨h.1, nB, h'⟩, fun h' => h'.2.2⟩
    · have : IsEmpty (Src (srcOf lv box) (.mat (i, ν))) := ⟨fun ⟨x, hx⟩ => by
        obtain ⟨a1, a2, a3, a4⟩ := src_mat.1 hx
        exact h ⟨a1, trans_src (a4 ▸ a3 ▸ hok x) a2⟩⟩
      have : IsEmpty (Tgt (tgtOf lv box) (.mat (i, ν))) := ⟨fun ⟨x, hx⟩ => by
        obtain ⟨a1, a2, a3, a4⟩ := tgt_mat.1 hx
        exact h ⟨a1, trans_tgt a1 (a4 ▸ a3 ▸ hok x) a2⟩⟩
      exact ⟨fun _ _ => 0, isSector_of_empty _ _ _ _ _ _ _, fun u => isEmptyElim u⟩
  have hlast0 : (0 : Fin (k + 1)) ≠ Fin.last k := fun h => by have := congrArg Fin.val h; simp at this; omega
  obtain ⟨Z, hZ, hZY⟩ : ∃ Z : Src (srcOf lv box) .close → Tgt (tgtOf lv box) .close → ℝ,
      IsSector (a / 2) (B + a / 100) D (F + 1) nn n Z ∧ ∀ u v, Z u v ≠ 0 → Y (.inl u.1) (.inl v.1) ≠ 0 := by
    refine box_sector (.inr ()) (hR _) _ _ (fun x => ?_) (fun x => ?_) ?_
    · rw [src_close]
      constructor
      · rintro ⟨h2, h3⟩; exact ⟨h3, by change box x ≠ if lv x = _ then _ else _; rw [if_pos h3]; exact h2⟩
      · rintro ⟨h2, h3⟩
        have h2 : lv x = Fin.last k := h2
        change box x ≠ if lv x = _ then _ else _ at h3
        rw [if_pos h2] at h3; exact ⟨h3, h2⟩
    · rw [tgt_close]
      have e0 : lvl (Sum.inr () : Idx k) + 1 = 0 := Fin.last_add_one k
      rw [e0]
      constructor
      · rintro ⟨h2, h3⟩; exact ⟨h3, by change box x ≠ if lv x = _ then _ else _; rw [if_neg (by rw [h3]; exact hlast0)]; exact h2⟩
      · rintro ⟨h2, h3⟩
        have h2 : lv x = 0 := h2
        change box x ≠ if lv x = _ then _ else _ at h3
        rw [if_neg (by rw [h2]; exact hlast0)] at h3; exact ⟨h3, h2⟩
    · refine Eq.trans (congrArg card (filter_congr fun x _ => ?_)) (hla.trans (congrArg card (filter_congr fun x _ => ?_)))
      · exact src_close
      · exact (tgt_close (lv := lv) (box := box)).symm
  choose Yq hYq hYY using sec
  have cQ : Fintype.card (Fin (k + 1) × Name k) = (k + 1) * (2 * (k + 1) + 1) := by rw [Fintype.card_prod, Fintype.card_fin, card_name]
  obtain ⟨m, N, m1, m2, m3⟩ := h1 n g1 V (Fin (k + 1) × Name k) (srcOf lv box) (tgtOf lv box) g (rkOf lv box) Yq Z ((n : ℝ) ^ (-(a / 2))) (ranked g) (by
    rw [cQ]
    have : (k + 1) * (2 * (k + 1) + 1) ≤ n ^ 3 := by
      calc (k + 1) * (2 * (k + 1) + 1) ≤ n * (2 * n + 1) := by gcongr
        _ ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul_right (n ^ 2) n5]
    exact_mod_cast this) hYq hZ (rpow_pos n1 _) (fun q u v => (hYq q).entry_le n1 hnn u v) (fun u v => hZ.entry_le n1 hnn u v) (by rw [cQ]; exact hη)
    (fun y h2 h3 => hlast0 ((tgt_close.1 h2).2.symm.trans (src_close.1 h3).2)) (fun x h2 => by
      have h3 := src_forced.1 h2
      rw [tgt_forced.1 (g x).2] at h3; simp at h3) (fun y hy hz => by
      by_contra h2
      refine hZY _ _ h2 ?_
      rcases hg ⟨y, hy⟩ with ⟨e, _, e1, e2⟩ | ⟨s, _, e1, e2⟩
      · have := zE e; rw [e1, e2] at this; exact this
      · have := zS s; rw [e1, e2] at this; exact this)
  refine ⟨glue m g N, m3, fun x => ?_⟩
  have h2 := tgt_glue (m := m) (g := g) (N := N) x
  rcases h3 : srcOf lv box x with q | _ | _
  · refine .inr (.inr ⟨by rw [h2, h3]; simp, by simp, ?_⟩)
    rw [glue_mat h3]
    exact hYY q _ _ (m1 q ⟨x, h3⟩)
  · rw [glue_forced h3]
    rcases hg ⟨x, h3⟩ with h4 | h4
    · exact .inl h4
    · exact .inr (.inl h4)
  · refine .inr (.inr ⟨by rw [h2, h3]; simp, by simp, ?_⟩)
    rw [glue_close h3]
    exact hZY _ _ (m2 ⟨x, h3⟩)

end

end Decomp.Absorb
