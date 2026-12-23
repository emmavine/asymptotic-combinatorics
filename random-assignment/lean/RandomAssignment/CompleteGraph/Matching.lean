module

public import Mathlib

/-!
# Minimum cost partial matchings: nesting of the optimal row sets

A partial matching is a function `α → Option β`, injective where defined.
-/

@[expose] public section

open Finset

namespace RandomAssignment.CompleteGraph

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def IsMatch (M : α → Option β) : Prop := ∀ a a' b, M a = some b → M a' = some b → a = a'

def rows (M : α → Option β) : Finset α := {a | (M a).isSome}

def cost (w : α → β → ℝ) (M : α → Option β) : ℝ := ∑ a, (M a).elim 0 (w a)

lemma mem_rows {M : α → Option β} {a : α} : a ∈ rows M ↔ ∃ b, M a = some b := by
  simp [rows, Option.isSome_iff_exists]

lemma notMem_rows {M : α → Option β} {a : α} : a ∉ rows M ↔ M a = none := by
  simp [rows]

open Classical in
/-- Matchings with row set `S` and columns in `T`. -/
noncomputable def mset (S : Finset α) (T : Finset β) : Finset (α → Option β) :=
  {M | IsMatch M ∧ rows M = S ∧ ∀ a b, M a = some b → b ∈ T}

lemma mem_mset {S : Finset α} {T : Finset β} {M : α → Option β} :
    M ∈ mset S T ↔ IsMatch M ∧ rows M = S ∧ ∀ a b, M a = some b → b ∈ T := by
  simp [mset]

lemma mset_nonempty {S : Finset α} {T : Finset β} (h : S.card ≤ T.card) :
    (mset S T).Nonempty := by
  obtain ⟨f⟩ : Nonempty (S ↪ T) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨fun a => if h : a ∈ S then some (f ⟨a, h⟩ : β) else none, mem_mset.2 ⟨?_, ?_, ?_⟩⟩
  · intro a a' b h1 h2
    dsimp only at h1 h2
    split_ifs at h1 h2 with ha ha'
    have : f ⟨a, ha⟩ = f ⟨a', ha'⟩ :=
      Subtype.ext ((Option.some_inj.1 h1).trans (Option.some_inj.1 h2).symm)
    exact congrArg Subtype.val (f.injective this)
  · ext a
    rw [mem_rows]
    split_ifs with ha <;> simp [ha]
  · intro a b hab
    split_ifs at hab with ha
    exact Option.some_inj.1 hab ▸ (f ⟨a, ha⟩).2

/-- Least cost of matching all the rows of `S` into `T` (`0` if impossible). -/
noncomputable def c (w : α → β → ℝ) (S : Finset α) (T : Finset β) : ℝ :=
  if h : (mset S T).Nonempty then (mset S T).inf' h (cost w) else 0

lemma c_le {w : α → β → ℝ} {S : Finset α} {T : Finset β} {M : α → Option β}
    (hM : M ∈ mset S T) : c w S T ≤ cost w M := by
  rw [c, dif_pos ⟨M, hM⟩]
  exact inf'_le _ hM

lemma exists_c (w : α → β → ℝ) {S : Finset α} {T : Finset β} (h : S.card ≤ T.card) :
    ∃ M ∈ mset S T, cost w M = c w S T := by
  have hne := mset_nonempty h
  obtain ⟨M, hM, he⟩ := exists_mem_eq_inf' hne (cost w)
  exact ⟨M, hM, by rw [c, dif_pos hne, he]⟩

lemma le_c {w : α → β → ℝ} {S : Finset α} {T : Finset β} (h : S.card ≤ T.card) {t : ℝ}
    (ht : ∀ M ∈ mset S T, t ≤ cost w M) : t ≤ c w S T := by
  obtain ⟨M, hM, he⟩ := exists_c w h
  exact he ▸ ht M hM

/-- `C_r`, the least cost of a matching of size `r` with columns in `T`. -/
noncomputable def cmin (w : α → β → ℝ) (r : ℕ) (T : Finset β) : ℝ :=
  if h : (powersetCard r (univ : Finset α)).Nonempty then
    (powersetCard r univ).inf' h fun S => c w S T
  else 0

lemma cmin_le {w : α → β → ℝ} {r : ℕ} {S : Finset α} {T : Finset β} (hS : S.card = r) :
    cmin w r T ≤ c w S T := by
  have hm : S ∈ powersetCard r (univ : Finset α) := mem_powersetCard.2 ⟨subset_univ _, hS⟩
  rw [cmin, dif_pos ⟨S, hm⟩]
  exact inf'_le (fun S => c w S T) hm

lemma exists_cmin (w : α → β → ℝ) {r : ℕ} (hr : r ≤ Fintype.card α) (T : Finset β) :
    ∃ S : Finset α, S.card = r ∧ c w S T = cmin w r T := by
  have hne : (powersetCard r (univ : Finset α)).Nonempty :=
    powersetCard_nonempty.2 (by simpa using hr)
  obtain ⟨S, hS, he⟩ := exists_mem_eq_inf' hne fun S => c w S T
  exact ⟨S, (mem_powersetCard.1 hS).2, by rw [cmin, dif_pos hne, he]⟩

/-! ## The exchange along an alternating path -/

/-- Given matchings `M` and `N` with `N` larger, the edges can be redistributed so that
`M` gains exactly one row. -/
lemma exchange {M N : α → Option β} (hM : IsMatch M) (hN : IsMatch N)
    (hcard : (rows M).card < (rows N).card) :
    ∃ a₀ ∉ rows M, ∃ O : Finset α,
      IsMatch (fun a => if a ∈ O then N a else M a) ∧
      IsMatch (fun a => if a ∈ O then M a else N a) ∧
      rows (fun a => if a ∈ O then N a else M a) = insert a₀ (rows M) ∧
      rows (fun a => if a ∈ O then M a else N a) = (rows N).erase a₀ := by
  classical
  -- one step along the path: from a row, take its `N` column, then the `M` partner
  let g : α → α → Prop := fun a a' => ∃ b, N a = some b ∧ M a' = some b
  have guniq : ∀ a x y, g a x → g a y → x = y := by
    rintro a x y ⟨b, h1, h2⟩ ⟨b', h3, h4⟩
    obtain rfl : b = b' := Option.some_inj.1 (h1.symm.trans h3)
    exact hM _ _ _ h2 h4
  have ginj : ∀ x y a, g x a → g y a → x = y := by
    rintro x y a ⟨b, h1, h2⟩ ⟨b', h3, h4⟩
    obtain rfl : b = b' := Option.some_inj.1 (h2.symm.trans h4)
    exact hN _ _ _ h1 h3
  have gM : ∀ x a, g x a → a ∈ rows M := by
    rintro x a ⟨b, _, h2⟩
    exact mem_rows.2 ⟨b, h2⟩
  let O : α → Finset α := fun a₀ => {a | Relation.ReflTransGen g a₀ a}
  have memO : ∀ a₀ a, a ∈ O a₀ ↔ Relation.ReflTransGen g a₀ a := fun a₀ a => by simp [O]
  -- two starting points outside `rows M` with a common point coincide
  have start : ∀ x y, x ∉ rows M → y ∉ rows M → ∀ a, Relation.ReflTransGen g x a →
      Relation.ReflTransGen g y a → x = y := by
    intro x y hx hy a ha
    induction ha with
    | refl =>
      intro h
      cases h with
      | refl => rfl
      | tail _ h => exact absurd (gM _ _ h) hx
    | tail _ hstep ih =>
      intro h
      cases h with
      | refl => exact absurd (gM _ _ hstep) hy
      | tail h' hstep' =>
        obtain rfl := ginj _ _ _ hstep hstep'
        exact ih h'
  -- some path starting in `rows N \ rows M` stays inside `rows N`
  have key : ∃ a₀ ∈ rows N \ rows M, O a₀ ⊆ rows N := by
    by_contra hcon
    push Not at hcon
    have hex : ∀ a₀ ∈ rows N \ rows M, ∃ a, a ∈ O a₀ ∧ a ∉ rows N := fun a₀ h =>
      Finset.not_subset.1 (hcon a₀ h)
    choose! f hf using hex
    have hmaps : ∀ a₀ ∈ rows N \ rows M, f a₀ ∈ rows M \ rows N := by
      intro a₀ h
      obtain ⟨h1, h2⟩ := hf a₀ h
      refine mem_sdiff.2 ⟨?_, h2⟩
      rcases ((memO _ _).1 h1).cases_tail with h3 | ⟨x, _, h3⟩
      · exact absurd (show f a₀ ∈ rows N by rw [h3]; exact (mem_sdiff.1 h).1) h2
      · exact gM _ _ h3
    have hinj : Set.InjOn f (rows N \ rows M : Finset α) := by
      intro x hx y hy hxy
      have hx' := mem_coe.1 hx
      have hy' := mem_coe.1 hy
      exact start x y (mem_sdiff.1 hx').2 (mem_sdiff.1 hy').2 (f x) ((memO _ _).1 (hf x hx').1)
        (hxy ▸ (memO _ _).1 (hf y hy').1)
    have h := card_le_card_of_injOn f hmaps hinj
    have h1 := card_sdiff_add_card_inter (rows N) (rows M)
    have h2 := card_sdiff_add_card_inter (rows M) (rows N)
    rw [inter_comm] at h2
    omega
  obtain ⟨a₀, ha₀, hsub⟩ := key
  obtain ⟨ha₀N, ha₀M⟩ := mem_sdiff.1 ha₀
  have closed : ∀ a a', a ∈ O a₀ → g a a' → a' ∈ O a₀ := fun a a' h h' =>
    (memO _ _).2 (((memO _ _).1 h).tail h')
  have self : a₀ ∈ O a₀ := (memO _ _).2 .refl
  have other : ∀ a ∈ O a₀, a ≠ a₀ → a ∈ rows M := by
    intro a ha hne
    rcases ((memO _ _).1 ha).cases_tail with h | ⟨x, _, h⟩
    · exact absurd h hne
    · exact gM _ _ h
  -- no column is used twice
  have cross1 : ∀ a a' b, a ∈ O a₀ → a' ∉ O a₀ → N a = some b → M a' = some b → False :=
    fun a a' b ha ha' h1 h2 => ha' (closed a a' ha ⟨b, h1, h2⟩)
  have cross2 : ∀ a a' b, a ∈ O a₀ → a' ∉ O a₀ → M a = some b → N a' = some b → False := by
    intro a a' b ha ha' h1 h2
    rcases ((memO _ _).1 ha).cases_tail with h | ⟨x, hx, b', h3, h4⟩
    · subst h
      exact ha₀M (mem_rows.2 ⟨b, h1⟩)
    · obtain rfl : b = b' := Option.some_inj.1 (h1.symm.trans h4)
      exact ha' (hN _ _ _ h3 h2 ▸ (memO _ _).2 hx)
  refine ⟨a₀, ha₀M, O a₀, ?_, ?_, ?_, ?_⟩
  · intro a a' b h1 h2
    dsimp only at h1 h2
    split_ifs at h1 h2 with ha ha' ha'
    · exact hN _ _ _ h1 h2
    · exact (cross1 a a' b ha ha' h1 h2).elim
    · exact (cross1 a' a b ha' ha h2 h1).elim
    · exact hM _ _ _ h1 h2
  · intro a a' b h1 h2
    dsimp only at h1 h2
    split_ifs at h1 h2 with ha ha' ha'
    · exact hM _ _ _ h1 h2
    · exact (cross2 a a' b ha ha' h1 h2).elim
    · exact (cross2 a' a b ha' ha h2 h1).elim
    · exact hN _ _ _ h1 h2
  · ext a
    have e : a ∈ rows (fun a => if a ∈ O a₀ then N a else M a) ↔
        (a ∈ O a₀ ∧ a ∈ rows N) ∨ (a ∉ O a₀ ∧ a ∈ rows M) := by
      simp only [rows, mem_filter, mem_univ, true_and]
      split_ifs with h <;> simp [h]
    rw [e, mem_insert]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · by_cases hne : a = a₀
        · exact .inl hne
        · exact .inr (other a h hne)
      · exact .inr h
    · rintro (rfl | h)
      · exact .inl ⟨self, ha₀N⟩
      · by_cases ha : a ∈ O a₀
        · exact .inl ⟨ha, hsub ha⟩
        · exact .inr ⟨ha, h⟩
  · ext a
    have e : a ∈ rows (fun a => if a ∈ O a₀ then M a else N a) ↔
        (a ∈ O a₀ ∧ a ∈ rows M) ∨ (a ∉ O a₀ ∧ a ∈ rows N) := by
      simp only [rows, mem_filter, mem_univ, true_and]
      split_ifs with h <;> simp [h]
    rw [e, mem_erase]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨fun hc => ha₀M (hc ▸ h'), hsub h⟩
      · exact ⟨fun hc => h (hc ▸ self), h'⟩
    · rintro ⟨hne, h⟩
      by_cases ha : a ∈ O a₀
      · exact .inl ⟨ha, other a ha hne⟩
      · exact .inr ⟨ha, h⟩

/-- **Nesting**: an optimal row set of size `r` is contained in an optimal one of size `r + 1`. -/
lemma nesting (w : α → β → ℝ) {r : ℕ} {S : Finset α} {T : Finset β} (hS : S.card = r)
    (hα : r + 1 ≤ Fintype.card α) (hT : r + 1 ≤ T.card) (hopt : c w S T = cmin w r T) :
    ∃ a ∉ S, c w (insert a S) T = cmin w (r + 1) T := by
  obtain ⟨M, hM, hMc⟩ := exists_c w (S := S) (T := T) (by omega)
  obtain ⟨S', hS', hS'c⟩ := exists_cmin w hα T
  obtain ⟨N, hN, hNc⟩ := exists_c w (S := S') (T := T) (by omega)
  rw [mem_mset] at hM hN
  obtain ⟨a₀, ha₀, O, hm1, hm2, hr1, hr2⟩ := exchange hM.1 hN.1 (by rw [hM.2.1, hN.2.1]; omega)
  rw [hM.2.1] at ha₀ hr1
  rw [hN.2.1] at hr2
  set M' := fun a => if a ∈ O then N a else M a with hM'
  set N' := fun a => if a ∈ O then M a else N a with hN'
  have hsum : cost w M' + cost w N' = cost w M + cost w N := by
    simp only [cost, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [hM', hN']
    split_ifs
    · exact add_comm _ _
    · rfl
  have col1 : ∀ a b, M' a = some b → b ∈ T := by
    intro a b h
    simp only [hM'] at h
    split_ifs at h
    · exact hN.2.2 a b h
    · exact hM.2.2 a b h
  have col2 : ∀ a b, N' a = some b → b ∈ T := by
    intro a b h
    simp only [hN'] at h
    split_ifs at h
    · exact hM.2.2 a b h
    · exact hN.2.2 a b h
  have hmem1 : M' ∈ mset (insert a₀ S) T := mem_mset.2 ⟨hm1, hr1, col1⟩
  have hmem2 : N' ∈ mset (rows N') T := mem_mset.2 ⟨hm2, rfl, col2⟩
  have hcard2 : (rows N').card = r := by
    have hcard1 : (rows M').card = r + 1 := by
      rw [hr1, card_insert_of_notMem ha₀, hS]
    have : (rows M').card ≤ S'.card + 0 := by omega
    have hmemS : a₀ ∈ S' := by
      by_contra hc
      rw [erase_eq_of_notMem hc] at hr2
      -- the two sizes add up to `|M| + |N|`
      have key : (rows M').card + (rows N').card = (rows M).card + (rows N).card := by
        simp only [rows, card_filter, ← sum_add_distrib]
        refine sum_congr rfl fun a _ => ?_
        simp only [hM', hN']
        split_ifs <;> omega
      rw [hr2, hM.2.1, hN.2.1] at key
      omega
    rw [hr2, card_erase_of_mem hmemS, hS']
    omega
  have h2 : cmin w r T ≤ cost w N' := (cmin_le hcard2).trans (c_le hmem2)
  refine ⟨a₀, ha₀, le_antisymm ?_ (cmin_le (by rw [card_insert_of_notMem ha₀, hS]))⟩
  have h1 := c_le (w := w) hmem1
  rw [hMc, hNc, hopt, hS'c] at hsum
  linarith

/-! ## Adding one row, monotonicity, renaming -/

/-- The new row takes a column `b`, the old ones use the others. -/
lemma c_insert (w : α → β → ℝ) {S : Finset α} {T : Finset β} {a : α} (ha : a ∉ S)
    (h : S.card + 1 ≤ T.card) (hT : T.Nonempty) :
    c w (insert a S) T = T.inf' hT fun b => w a b + c w S (T.erase b) := by
  have hcard : (insert a S).card ≤ T.card := by rw [card_insert_of_notMem ha]; omega
  refine le_antisymm (le_inf' _ _ fun b hb => ?_) ?_
  · obtain ⟨M, hM, hMc⟩ := exists_c w (S := S) (T := T.erase b)
      (by rw [card_erase_of_mem hb]; omega)
    rw [mem_mset] at hM
    obtain ⟨hMm, hMr, hMT⟩ := hM
    have hMa : M a = none := notMem_rows.1 (hMr ▸ ha)
    have hmem : Function.update M a (some b) ∈ mset (insert a S) T := by
      refine mem_mset.2 ⟨?_, ?_, ?_⟩
      · intro x y z hx hy
        rw [Function.update_apply] at hx hy
        split_ifs at hx hy with h1 h2 h2
        · rw [h1, h2]
        · obtain rfl : b = z := Option.some_inj.1 hx
          exact absurd (hMT y b hy) (notMem_erase b T)
        · obtain rfl : b = z := Option.some_inj.1 hy
          exact absurd (hMT x b hx) (notMem_erase b T)
        · exact hMm x y z hx hy
      · ext x
        rw [mem_rows, mem_insert, ← hMr, mem_rows, Function.update_apply]
        split_ifs with h1 <;> simp [h1]
      · intro x y hx
        rw [Function.update_apply] at hx
        split_ifs at hx
        · exact Option.some_inj.1 hx ▸ hb
        · exact mem_of_mem_erase (hMT x y hx)
    refine (c_le hmem).trans (le_of_eq ?_)
    rw [← hMc, cost, cost, ← add_sum_erase _ _ (mem_univ a),
      ← add_sum_erase _ (fun x => (M x).elim 0 (w x)) (mem_univ a), hMa]
    simp only [Function.update_self, Option.elim_some, Option.elim_none, zero_add]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hx)]
  · refine le_c hcard fun M hM => ?_
    rw [mem_mset] at hM
    obtain ⟨hMm, hMr, hMT⟩ := hM
    obtain ⟨b, hb⟩ := mem_rows.1 (hMr ▸ mem_insert_self a S)
    have hmem : Function.update M a none ∈ mset S (T.erase b) := by
      refine mem_mset.2 ⟨?_, ?_, ?_⟩
      · intro x y z hx hy
        rw [Function.update_apply] at hx hy
        split_ifs at hx hy
        exact hMm x y z hx hy
      · ext x
        rw [mem_rows, Function.update_apply]
        split_ifs with h1
        · simp [h1, ha]
        · rw [← mem_rows, hMr, mem_insert]
          simp [h1]
      · intro x y hx
        rw [Function.update_apply] at hx
        split_ifs at hx with h1
        refine mem_erase.2 ⟨?_, hMT x y hx⟩
        rintro rfl
        exact h1 (hMm x a y hx hb)
    refine (inf'_le _ (hMT a b hb)).trans ?_
    refine (add_le_add_right (c_le hmem) _).trans (le_of_eq ?_)
    rw [cost, cost, ← add_sum_erase _ _ (mem_univ a),
      ← add_sum_erase _ (fun x => (M x).elim 0 (w x)) (mem_univ a), hb]
    simp only [Function.update_self, Option.elim_some, Option.elim_none, zero_add]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hx)]

lemma c_mono_cols (w : α → β → ℝ) {S : Finset α} {T T' : Finset β} (h : S.card ≤ T'.card)
    (hT : T' ⊆ T) : c w S T ≤ c w S T' := by
  refine le_c h fun M hM => c_le ?_
  rw [mem_mset] at hM ⊢
  exact ⟨hM.1, hM.2.1, fun a b hab => hT (hM.2.2 a b hab)⟩

lemma cost_nonneg {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) (M : α → Option β) : 0 ≤ cost w M :=
  sum_nonneg fun a _ => by cases M a <;> simp [hw]

lemma cost_le_total {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) (M : α → Option β) :
    cost w M ≤ ∑ a, ∑ b, w a b := by
  refine sum_le_sum fun a _ => ?_
  cases M a with
  | none => exact sum_nonneg fun b _ => hw a b
  | some b => exact single_le_sum (fun b _ => hw a b) (mem_univ b)

lemma c_nonneg {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) (S : Finset α) (T : Finset β) :
    0 ≤ c w S T := by
  unfold c
  split_ifs with h
  · exact le_inf' _ _ fun M _ => cost_nonneg hw M
  · exact le_rfl

lemma c_le_total {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) (S : Finset α) (T : Finset β) :
    c w S T ≤ ∑ a, ∑ b, w a b := by
  unfold c
  split_ifs with h
  · obtain ⟨M, hM⟩ := h
    exact (inf'_le _ hM).trans (cost_le_total hw M)
  · exact sum_nonneg fun a _ => sum_nonneg fun b _ => hw a b

lemma cmin_nonneg {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) (r : ℕ) (T : Finset β) :
    0 ≤ cmin w r T := by
  unfold cmin
  split_ifs with h
  · exact le_inf' _ _ fun S _ => c_nonneg hw S T
  · exact le_rfl

lemma cmin_le_total {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) (r : ℕ) (T : Finset β) :
    cmin w r T ≤ ∑ a, ∑ b, w a b := by
  unfold cmin
  split_ifs with h
  · obtain ⟨S, hS⟩ := h
    exact (inf'_le _ hS).trans (c_le_total hw S T)
  · exact sum_nonneg fun a _ => sum_nonneg fun b _ => hw a b

lemma cmin_zero (w : α → β → ℝ) (T : Finset β) : cmin w 0 T = 0 := by
  have h : c w ∅ T = 0 := by
    have hmem : (fun _ => none : α → Option β) ∈ mset ∅ T := by
      refine mem_mset.2 ⟨fun a a' b h => by simp at h, by simp [rows], fun a b h => by simp at h⟩
    have h0 : cost w (fun _ => none) = 0 := by simp [cost]
    refine le_antisymm (h0 ▸ c_le hmem) (le_c (by simp) fun M hM => ?_)
    rw [mem_mset] at hM
    have : M = fun _ => none := funext fun a => notMem_rows.1 (hM.2.1 ▸ notMem_empty a)
    rw [this, h0]
  unfold cmin
  rw [dif_pos (powersetCard_nonempty.2 (Nat.zero_le _))]
  simp [powersetCard_zero, h]

/-- Removing one edge of a matching of size `r`, and freeing the column `b`. -/
lemma cmin_erase_le {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) {r : ℕ} (hr : r + 1 ≤ Fintype.card α)
    {T : Finset β} (hT : r + 1 ≤ T.card) (b : β) :
    cmin w r (T.erase b) ≤ cmin w (r + 1) T := by
  obtain ⟨S, hS, hSc⟩ := exists_cmin w hr T
  obtain ⟨M, hM, hMc⟩ := exists_c w (S := S) (T := T) (by omega)
  rw [mem_mset] at hM
  obtain ⟨hMm, hMr, hMT⟩ := hM
  obtain ⟨a, haS, hab⟩ : ∃ a ∈ S, ∀ x ∈ S, x ≠ a → M x ≠ some b := by
    by_cases h : ∃ a ∈ S, M a = some b
    · obtain ⟨a, ha, hb⟩ := h
      exact ⟨a, ha, fun x _ hne hx => hne (hMm x a b hx hb)⟩
    · push Not at h
      obtain ⟨a, ha⟩ := card_pos.1 (show 0 < S.card by omega)
      exact ⟨a, ha, fun x hx _ => h x hx⟩
  have hmem : Function.update M a none ∈ mset (S.erase a) (T.erase b) := by
    refine mem_mset.2 ⟨?_, ?_, ?_⟩
    · intro x y z hx hy
      rw [Function.update_apply] at hx hy
      split_ifs at hx hy
      exact hMm x y z hx hy
    · ext x
      rw [mem_rows, mem_erase, ← hMr, mem_rows, Function.update_apply]
      split_ifs with h1 <;> simp [h1]
    · intro x y hx
      rw [Function.update_apply] at hx
      split_ifs at hx with h1
      refine mem_erase.2 ⟨?_, hMT x y hx⟩
      rintro rfl
      exact hab x (hMr ▸ mem_rows.2 ⟨y, hx⟩) h1 hx
  have hcard : (S.erase a).card = r := by rw [card_erase_of_mem haS]; omega
  refine (cmin_le hcard).trans ((c_le hmem).trans ?_)
  rw [← hSc, ← hMc]
  refine sum_le_sum fun x _ => ?_
  rw [Function.update_apply]
  split_ifs
  · cases M x <;> simp [hw]
  · exact le_rfl

section rename

variable {α' β' : Type*} [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']

lemma c_map (w : α → β → ℝ) (e : α' ↪ α) (g : β' ↪ β) {S : Finset α'} {T : Finset β'}
    (h : S.card ≤ T.card) :
    c w (S.map e) (T.map g) = c (fun a b => w (e a) (g b)) S T := by
  classical
  refine le_antisymm (le_c h fun M hM => ?_) (le_c (by simpa using h) fun M hM => ?_)
  · rw [mem_mset] at hM
    obtain ⟨hMm, hMr, hMT⟩ := hM
    let M' : α → Option β := fun a =>
      if h : ∃ x, e x = a then (M h.choose).map g else none
    have hM'e : ∀ x, M' (e x) = (M x).map g := by
      intro x
      have hx : ∃ y, e y = e x := ⟨x, rfl⟩
      simp only [M', dif_pos hx]
      rw [e.injective hx.choose_spec]
    have hsome : ∀ a b, M' a = some b → ∃ x y, e x = a ∧ g y = b ∧ M x = some y := by
      intro a b hab
      simp only [M'] at hab
      split_ifs at hab with hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hab
      exact ⟨_, y, hx.choose_spec, rfl, hy⟩
    have hmem : M' ∈ mset (S.map e) (T.map g) := by
      refine mem_mset.2 ⟨?_, ?_, ?_⟩
      · intro a a' b h1 h2
        obtain ⟨x, y, rfl, rfl, hxy⟩ := hsome _ _ h1
        obtain ⟨x', y', rfl, hyy, hxy'⟩ := hsome _ _ h2
        obtain rfl := g.injective hyy
        rw [hMm _ _ _ hxy hxy']
      · ext a
        rw [mem_rows, mem_map]
        constructor
        · rintro ⟨b, hb⟩
          obtain ⟨x, y, rfl, _, hxy⟩ := hsome _ _ hb
          exact ⟨x, hMr ▸ mem_rows.2 ⟨y, hxy⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨y, hy⟩ := mem_rows.1 (hMr.symm ▸ hx)
          exact ⟨g y, by rw [hM'e, hy, Option.map_some]⟩
      · intro a b hab
        obtain ⟨x, y, _, rfl, hxy⟩ := hsome _ _ hab
        exact mem_map_of_mem _ (hMT _ _ hxy)
    refine (c_le hmem).trans (le_of_eq ?_)
    unfold cost
    rw [← sum_subset (subset_univ (univ.map e)), sum_map]
    · refine sum_congr rfl fun x _ => ?_
      rw [hM'e]
      cases M x <;> rfl
    · intro a _ ha
      have : ¬ ∃ x, e x = a := fun ⟨x, hx⟩ => ha (mem_map.2 ⟨x, mem_univ _, hx⟩)
      simp only [M', dif_neg this, Option.elim_none]
  · rw [mem_mset] at hM
    obtain ⟨hMm, hMr, hMT⟩ := hM
    have hex : ∀ x, ∃ o : Option β', o.map g = M (e x) := by
      intro x
      cases hx : M (e x) with
      | none => exact ⟨none, rfl⟩
      | some b =>
        obtain ⟨y, _, rfl⟩ := mem_map.1 (hMT _ _ hx)
        exact ⟨some y, rfl⟩
    choose M' hM' using hex
    have hsome : ∀ x y, M' x = some y → M (e x) = some (g y) := by
      intro x y hxy
      rw [← hM' x, hxy, Option.map_some]
    have hmem : M' ∈ mset S T := by
      refine mem_mset.2 ⟨?_, ?_, ?_⟩
      · intro x x' y h1 h2
        exact e.injective (hMm _ _ _ (hsome _ _ h1) (hsome _ _ h2))
      · ext x
        have h1 : (M' x).isSome = (M (e x)).isSome := by rw [← hM' x, Option.isSome_map]
        have h2 : x ∈ rows M' ↔ e x ∈ rows M := by simp [rows, h1]
        rw [h2, hMr, mem_map' e]
      · intro x y hxy
        exact (mem_map' g).1 (hMT _ _ (hsome _ _ hxy))
    refine (c_le hmem).trans (le_of_eq ?_)
    unfold cost
    rw [← sum_subset (subset_univ (univ.map e)) (f := fun a => (M a).elim 0 (w a)), sum_map]
    · refine sum_congr rfl fun x _ => ?_
      rw [← hM' x]
      cases M' x <;> rfl
    · intro a _ ha
      have : M a = none := by
        refine notMem_rows.1 (fun hc => ha ?_)
        rw [hMr] at hc
        obtain ⟨x, _, rfl⟩ := mem_map.1 hc
        exact mem_map_of_mem _ (mem_univ _)
      rw [this]
      rfl

end rename

end RandomAssignment.CompleteGraph
