module

public import RibbonTilings.UpperBound

/-!
# Legal histories of words, and the regions they tile

A word lists, from left to right, the colours of the ribbons covering a band of `n * m` consecutive
cells on one level; the colour of a ribbon is its starting level modulo `n`. This is the description
of the article (with colours shifted by a constant).

The main statement, `exists_region`, turns the legal histories of a fixed schedule into tilings of
one finite region (a staircase-like band). No closing of the sides is needed.
-/

@[expose] public section

open scoped Real Topology
open Finset

namespace RibbonTilings

abbrev BWord (n m : ℕ) := Fin (n * m) → Fin n

/-- Each colour occurs exactly `m` times. -/
def Balanced {n m : ℕ} (w : BWord n m) : Prop := ∀ r : Fin n, (univ.filter fun j => w j = r).card = m

/-- A step of the history: the letters of the active colour `a` disappear and reappear; the other
letters keep their order and each moves by `0` or `+1` (if `d = false`), resp. `0` or `-1`
(if `d = true`). -/
def LegalStep {n m : ℕ} (d : Bool) (a : ℕ) (w w' : BWord n m) : Prop :=
  ∃ f : Fin (n * m) → Fin (n * m),
    (∀ j, (w j).val ≠ a → (w' (f j)).val = (w j).val) ∧
    (∀ j, (w j).val ≠ a → if d then (f j).val = j.val ∨ (f j).val + 1 = j.val
      else (f j).val = j.val ∨ (f j).val = j.val + 1) ∧
    StrictMonoOn f {j | (w j).val ≠ a}

/-- Legal histories of `t` steps for the schedule `δ`. -/
def IsHistory {n m : ℕ} (δ : ℕ → Bool) (t : ℕ) (h : Fin (t + 1) → BWord n m) : Prop :=
  (∀ i, Balanced (h i)) ∧ ∀ i : Fin t, LegalStep (δ i) (i.val % n) (h i.castSucc) (h i.succ)

open Classical in
noncomputable def histories (n m : ℕ) (δ : ℕ → Bool) (t : ℕ) : Finset (Fin (t + 1) → BWord n m) :=
  univ.filter (IsHistory δ t)

/-- Number of legal histories. -/
noncomputable def L (n m : ℕ) (δ : ℕ → Bool) (t : ℕ) : ℕ := (histories n m δ t).card

lemma mem_histories {n m : ℕ} {δ : ℕ → Bool} {t : ℕ} {h : Fin (t + 1) → BWord n m} :
    h ∈ histories n m δ t ↔ IsHistory δ t h := by
  classical
  simp [histories]

section Construction

variable {n m t : ℕ} (δ : ℕ → Bool)

/-- Abscissa of the left end of the band after `i` steps. -/
def shift (i : ℕ) : ℕ := ((range i).filter fun k => δ k = true).card

lemma shift_succ (i : ℕ) : shift δ (i + 1) = shift δ i + if δ i = true then 1 else 0 := by
  unfold shift
  rw [range_add_one, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp)]
  · simp

/-- Position of the `e`-th occurrence of the colour `r` in a balanced word. -/
noncomputable def occ (w : BWord n m) (r : Fin n) (e : Fin m) : Fin (n * m) :=
  if h : (univ.filter fun j => w j = r).card = m then
    (univ.filter fun j => w j = r).orderEmbOfFin h e
  else ⟨r.val * 0, Nat.mul_pos r.pos e.pos⟩

lemma occ_eq {w : BWord n m} (hw : Balanced w) (r : Fin n) (e : Fin m) :
    occ w r e = (univ.filter fun j => w j = r).orderEmbOfFin (hw r) e := dif_pos (hw r)

lemma colour_occ {w : BWord n m} (hw : Balanced w) (r : Fin n) (e : Fin m) : w (occ w r e) = r := by
  have h := orderEmbOfFin_mem _ (hw r) e
  rw [← occ_eq hw] at h
  exact (mem_filter.1 h).2

lemma occ_inj {w : BWord n m} (hw : Balanced w) {r r' : Fin n} {e e' : Fin m}
    (h : occ w r e = occ w r' e') : r = r' ∧ e = e' := by
  have hr : r = r' := by rw [← colour_occ hw r e, h, colour_occ hw]
  subst hr
  rw [occ_eq hw, occ_eq hw] at h
  exact ⟨rfl, (orderEmbOfFin _ (hw r)).injective h⟩

lemma exists_occ {w : BWord n m} (hw : Balanced w) (j : Fin (n * m)) :
    ∃ e, occ w (w j) e = j := by
  have : j ∈ Set.range ((univ.filter fun k => w k = w j).orderEmbOfFin (hw (w j))) := by
    rw [range_orderEmbOfFin]; simp
  obtain ⟨e, he⟩ := this
  exact ⟨e, by rw [occ_eq hw, he]⟩

/-- A legal step carries the `e`-th occurrence of a surviving colour to the `e`-th occurrence. -/
lemma occ_step {d : Bool} {a : ℕ} {w w' : BWord n m} (hw : Balanced w) (hw' : Balanced w')
    (h : LegalStep d a w w') (r : Fin n) (hr : r.val ≠ a) (e : Fin m) :
    if d then (occ w' r e).val = (occ w r e).val ∨ (occ w' r e).val + 1 = (occ w r e).val
    else (occ w' r e).val = (occ w r e).val ∨ (occ w' r e).val = (occ w r e).val + 1 := by
  obtain ⟨f, hc, hs, hm⟩ := h
  have ne : ∀ j, w j = r → (w j).val ≠ a := fun j hj => hj ▸ hr
  have key : (fun e => f (occ w r e))
      = ((univ.filter fun j => w' j = r).orderEmbOfFin (hw' r)) := by
    refine orderEmbOfFin_unique _ (fun e => mem_filter.2 ⟨mem_univ _, ?_⟩) fun e e' he => ?_
    · apply Fin.ext
      rw [hc _ (ne _ (colour_occ hw r e)), colour_occ hw]
    · refine hm (ne _ (colour_occ hw r e)) (ne _ (colour_occ hw r e')) ?_
      rw [occ_eq hw, occ_eq hw]
      exact (orderEmbOfFin _ (hw r)).strictMono he
  have e1 : occ w' r e = f (occ w r e) := by
    rw [occ_eq hw']; exact (congrFun key e).symm
  rw [e1]
  exact hs _ (ne _ (colour_occ hw r e))

variable (h : Fin (t + 1) → BWord n m)

/-- The word after `i` steps (constant after the last step). -/
def wordAt (i : ℕ) : BWord n m := h ⟨min i t, by omega⟩

/-- Abscissa of the `e`-th cell of colour `r` after `i` steps. -/
noncomputable def abscissa (i : ℕ) (r : Fin n) (e : Fin m) : ℕ :=
  shift δ (min i t) + (occ (wordAt h i) r e).val

/-- The cell of the ribbon `(k, e)` at its `a`-th level. -/
noncomputable def ribbonCell (hn : 0 < n) (k : ℕ) (e : Fin m) (a : ℕ) : Cell :=
  cellAt ((k + a : ℕ) : ℤ)
    (abscissa δ h (k + a - (n - 1)) ⟨k % n, Nat.mod_lt _ hn⟩ e : ℤ)

noncomputable def ribbon (hn : 0 < n) (k : ℕ) (e : Fin m) : Finset Cell :=
  univ.image fun a : Fin n => ribbonCell δ h hn k e a.val

noncomputable def tiling (hn : 0 < n) : Finset (Finset Cell) :=
  univ.image fun p : Fin (n + t) × Fin m => ribbon δ h hn p.1.val p.2

noncomputable def region (hn : 0 < n) : Finset Cell := (tiling δ h hn).biUnion id

lemma level_ribbonCell (hn : 0 < n) (k : ℕ) (e : Fin m) (a : ℕ) :
    level (ribbonCell δ h hn k e a) = ((k + a : ℕ) : ℤ) := level_cellAt _ _

variable {δ h}

lemma bal (hh : IsHistory δ t h) (i : ℕ) : Balanced (wordAt h i) := hh.1 _

lemma abscissa_step (hh : IsHistory δ t h) (i : ℕ) (r : Fin n) (e : Fin m)
    (hr : i < t → r.val ≠ i % n) :
    abscissa δ h (i + 1) r e = abscissa δ h i r e ∨
      abscissa δ h (i + 1) r e = abscissa δ h i r e + 1 := by
  by_cases hi : i < t
  · have h1 := hh.2 ⟨i, hi⟩
    have e0 : h (⟨i, hi⟩ : Fin t).castSucc = wordAt h i := by
      unfold wordAt; congr 1; exact Fin.ext (by simp; omega)
    have e1 : h (⟨i, hi⟩ : Fin t).succ = wordAt h (i + 1) := by
      unfold wordAt; congr 1; exact Fin.ext (by simp; omega)
    rw [e0, e1] at h1
    have h2 := occ_step (bal hh i) (bal hh (i + 1)) h1 r (hr hi) e
    have m0 : min i t = i := by omega
    have m1 : min (i + 1) t = i + 1 := by omega
    unfold abscissa
    rw [m0, m1, shift_succ]
    simp only at h2
    cases hd : δ i <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at h2 ⊢ <;> omega
  · left
    have m0 : min i t = t := by omega
    have m1 : min (i + 1) t = t := by omega
    have : wordAt h (i + 1) = wordAt h i := by
      unfold wordAt; congr 1; exact Fin.ext (by simp [m0, m1])
    unfold abscissa
    rw [this, m0, m1]

lemma isRibbon_ribbon (hh : IsHistory δ t h) (hn : 0 < n) (k : ℕ) (e : Fin m) :
    IsRibbon n (ribbon δ h hn k e) := by
  refine ⟨fun a => ribbonCell δ h hn k e a.val, fun a ha => ?_, rfl⟩
  have lev : ((k + (a.val + 1) : ℕ) : ℤ) = ((k + a.val : ℕ) : ℤ) + 1 := by push_cast; ring
  have step : abscissa δ h (k + (a.val + 1) - (n - 1)) ⟨k % n, Nat.mod_lt _ hn⟩ e
        = abscissa δ h (k + a.val - (n - 1)) ⟨k % n, Nat.mod_lt _ hn⟩ e ∨
      abscissa δ h (k + (a.val + 1) - (n - 1)) ⟨k % n, Nat.mod_lt _ hn⟩ e
        = abscissa δ h (k + a.val - (n - 1)) ⟨k % n, Nat.mod_lt _ hn⟩ e + 1 := by
    by_cases hc : n - 1 ≤ k + a.val
    · have e1 : k + (a.val + 1) - (n - 1) = (k + a.val - (n - 1)) + 1 := by omega
      rw [e1]
      refine abscissa_step hh _ _ e fun _ hbad => ?_
      set i := k + a.val - (n - 1) with hi
      have hik : i < k := by omega
      have hmod : k % n = i % n := hbad
      have h1 : (k - i) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq hmod
      have h2 : k - i < n := by omega
      rw [Nat.mod_eq_of_lt h2] at h1
      omega
    · left
      have e1 : k + (a.val + 1) - (n - 1) = k + a.val - (n - 1) := by omega
      rw [e1]
  unfold Step ribbonCell cellAt
  dsimp only
  rcases step with s | s <;> rw [s, lev]
  · right
    refine Prod.ext rfl ?_
    simp only; ring
  · left
    refine Prod.ext (by simp) ?_
    simp only; push_cast; ring

/-- Two ribbons of the construction sharing a cell are equal. -/
lemma ribbon_disjoint (hh : IsHistory δ t h) (hn : 0 < n) {k k' : ℕ} {e e' : Fin m} {c : Cell}
    (hc : c ∈ ribbon δ h hn k e) (hc' : c ∈ ribbon δ h hn k' e') : k = k' ∧ e = e' := by
  obtain ⟨a, -, rfl⟩ := mem_image.1 hc
  obtain ⟨a', -, hcc⟩ := mem_image.1 hc'
  have hl := congrArg level hcc
  rw [level_ribbonCell, level_ribbonCell] at hl
  have hl' : k' + a'.val = k + a.val := by exact_mod_cast hl
  have hx := congrArg Prod.fst hcc
  simp only [ribbonCell, cellAt, hl', Nat.cast_inj] at hx
  unfold abscissa at hx
  have := occ_inj (bal hh _) (Fin.ext (Nat.add_left_cancel hx))
  obtain ⟨hr, he⟩ := this
  have hmod : k' % n = k % n := congrArg Fin.val hr
  have ha := a.isLt
  have ha' := a'.isLt
  have key : ∀ p q : ℕ, p ≤ q → q < p + n → p % n = q % n → p = q := by
    intro p q h1 h2 h3
    have h4 : (q - p) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq h3.symm
    rw [Nat.mod_eq_of_lt (by omega)] at h4
    omega
  refine ⟨?_, he.symm⟩
  rcases le_total k k' with hk | hk
  · exact key k k' hk (by omega) hmod.symm
  · exact (key k' k hk (by omega) hmod).symm

lemma isTiling_tiling (hh : IsHistory δ t h) (hn : 0 < n) :
    IsTiling n (region δ h hn) (tiling δ h hn) := by
  refine ⟨fun s hs => ?_, fun s hs s' hs' hne => ?_, rfl⟩
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hs
    exact isRibbon_ribbon hh hn _ _
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hs
    obtain ⟨p', -, rfl⟩ := mem_image.1 hs'
    refine disjoint_left.2 fun c hc hc' => hne ?_
    obtain ⟨h1, h2⟩ := ribbon_disjoint hh hn hc hc'
    simp only [h1, h2]

lemma card_region (hh : IsHistory δ t h) (hn : 0 < n) :
    (region δ h hn).card = n * (m * (n + t)) := by
  rw [tiling_card (isTiling_tiling hh hn)]
  have : (tiling δ h hn).card = (n + t) * m := by
    unfold tiling
    rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    intro p p' hpp
    have hpp' : ribbon δ h hn p.1.val p.2 = ribbon δ h hn p'.1.val p'.2 := hpp
    have hmem : ribbonCell δ h hn p.1.val p.2 0 ∈ ribbon δ h hn p.1.val p.2 :=
      mem_image.2 ⟨⟨0, hn⟩, mem_univ _, rfl⟩
    obtain ⟨h1, h2⟩ := ribbon_disjoint hh hn hmem (hpp' ▸ hmem)
    exact Prod.ext (Fin.ext h1) h2
  rw [this]; ring

/-- The tiling determines the history. -/
lemma tiling_injective {h' : Fin (t + 1) → BWord n m} (hh : IsHistory δ t h)
    (hh' : IsHistory δ t h') (hn : 0 < n) (heq : tiling δ h hn = tiling δ h' hn) : h = h' := by
  -- ribbons are identified by their starting level
  have cell : ∀ (k : ℕ) (e : Fin m), k < n + t → ∀ a < n, ∃ e' : Fin m,
      ribbonCell δ h hn k e a = ribbonCell δ h' hn k e' a := by
    intro k e hk a ha
    have hmem : ribbon δ h hn k e ∈ tiling δ h' hn :=
      heq ▸ mem_image.2 ⟨(⟨k, hk⟩, e), mem_univ _, rfl⟩
    obtain ⟨⟨k', e'⟩, -, hr⟩ := mem_image.1 hmem
    simp only at hr
    have start : ∀ (g : Fin (t + 1) → BWord n m) (k : ℕ) (e : Fin m),
        (∀ c ∈ ribbon δ g hn k e, (k : ℤ) ≤ level c) ∧
        ∃ c ∈ ribbon δ g hn k e, level c = (k : ℤ) := by
      intro g k e
      refine ⟨fun c hc => ?_, ribbonCell δ g hn k e 0, mem_image.2 ⟨⟨0, hn⟩, mem_univ _, rfl⟩,
        by rw [level_ribbonCell]; simp⟩
      obtain ⟨a, -, rfl⟩ := mem_image.1 hc
      rw [level_ribbonCell]; push_cast; omega
    have hkk : k' = k := by
      obtain ⟨c, hc, hcl⟩ := (start h k e).2
      obtain ⟨c', hc', hcl'⟩ := (start h' k' e').2
      have h1 := (start h' k' e').1 c (hr ▸ hc)
      have h2 := (start h k e).1 c' (hr ▸ hc')
      omega
    subst hkk
    refine ⟨e', ?_⟩
    have : ribbonCell δ h hn k' e a ∈ ribbon δ h' hn k' e' :=
      hr ▸ mem_image.2 ⟨⟨a, ha⟩, mem_univ _, rfl⟩
    obtain ⟨b, -, hb⟩ := mem_image.1 this
    have hl := congrArg level hb
    rw [level_ribbonCell, level_ribbonCell] at hl
    have : b.val = a := by
      have : k' + b.val = k' + a := by exact_mod_cast hl
      omega
    rw [this] at hb
    exact hb.symm
  funext i
  funext j
  have hi : min i.val t = i.val := by have := i.isLt; omega
  have hw : ∀ g : Fin (t + 1) → BWord n m, wordAt g i.val = g i := by
    intro g; unfold wordAt; congr 1; exact Fin.ext hi
  have hb : Balanced (h i) := hh.1 i
  obtain ⟨e, he⟩ := exists_occ hb j
  set r := h i j with hr
  -- the ribbon of colour `r` alive on the level of time `i`
  obtain ⟨a, ha, hka⟩ : ∃ a < n, ∃ k, k + a = n - 1 + i.val ∧ k < n + t ∧ k % n = r.val := by
    have hrn := r.isLt
    have hi' := i.isLt
    set k := i.val + (r.val + n - i.val % n) % n with hk
    have h1 : (r.val + n - i.val % n) % n < n := Nat.mod_lt _ hn
    have h2 : k % n = r.val := by
      have h3 : i.val % n < n := Nat.mod_lt _ hn
      rw [hk, Nat.add_mod_mod]
      have h4 : i.val + (r.val + n - i.val % n) = r.val + n * (i.val / n + 1) := by
        have := Nat.mod_add_div i.val n
        rw [mul_add, mul_one]; omega
      rw [h4, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hrn]
    exact ⟨n - 1 + i.val - k, by omega, k, by omega, by omega, h2⟩
  obtain ⟨k, hsum, hk, hkr⟩ := hka
  obtain ⟨e', hcell⟩ := cell k e hk a ha
  have htime : k + a - (n - 1) = i.val := by omega
  have hres : (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n) = r := Fin.ext hkr
  have hx := congrArg Prod.fst hcell
  simp only [ribbonCell, cellAt, htime, hres, Nat.cast_inj, abscissa, hw, hi] at hx
  have hj : (occ (h' i) r e').val = j.val := by
    rw [← he]; omega
  have : occ (h' i) r e' = j := Fin.ext hj
  rw [← this, colour_occ (hh'.1 i)]

/-- **Realisation.** The legal histories of a schedule give tilings of at most `(n ^ (n m)) ^ 2`
regions, each with `m (n + t)` ribbons. Hence one region has many tilings. -/
theorem exists_region (hn : 0 < n) (hm : 0 < m) (δ : ℕ → Bool) (t : ℕ) (hL : 0 < L n m δ t) :
    ∃ R : Finset Cell, R.card = n * (m * (n + t)) ∧
      L n m δ t ≤ Fintype.card (BWord n m) ^ 2 * tilingCount n R := by
  classical
  -- the region only depends on the first and last words
  have regeq : ∀ h h' : Fin (t + 1) → BWord n m, IsHistory δ t h → IsHistory δ t h' →
      h 0 = h' 0 → h (Fin.last t) = h' (Fin.last t) → region δ h hn ⊆ region δ h' hn := by
    intro h h' hh hh' h0 hlast c hc
    obtain ⟨s, hs, hcs⟩ := mem_biUnion.1 hc
    obtain ⟨⟨k, e⟩, -, rfl⟩ := mem_image.1 hs
    obtain ⟨a, -, rfl⟩ := mem_image.1 (show c ∈ ribbon δ h hn k.val e from hcs)
    set i := k.val + a.val - (n - 1) with hi
    have mem : ∀ (k' : ℕ) (e' : Fin m), k' < n + t → ∀ b < n,
        ribbonCell δ h hn k.val e a.val = ribbonCell δ h' hn k' e' b →
        ribbonCell δ h hn k.val e a.val ∈ region δ h' hn := by
      intro k' e' hk' b hb heq
      refine mem_biUnion.2 ⟨_, mem_image.2 ⟨(⟨k', hk'⟩, e'), mem_univ _, rfl⟩, ?_⟩
      exact mem_image.2 ⟨⟨b, hb⟩, mem_univ _, heq.symm⟩
    set r : Fin n := ⟨k.val % n, Nat.mod_lt _ hn⟩ with hr
    -- same word at the relevant time: nothing to change
    have same : wordAt h i = wordAt h' i → ribbonCell δ h hn k.val e a.val ∈ region δ h' hn := by
      intro hw
      refine mem k.val e k.isLt a.val a.isLt ?_
      unfold ribbonCell abscissa
      rw [← hi, hw]
    by_cases h1 : i = 0
    · refine same ?_
      unfold wordAt
      have : (⟨min i t, by omega⟩ : Fin (t + 1)) = 0 := Fin.ext (by simp [h1])
      rw [this, h0]
    by_cases h2 : t ≤ i
    · refine same ?_
      unfold wordAt
      have : (⟨min i t, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext (by simp [h2])
      rw [this, hlast]
    -- in the middle of the band every position is occupied
    push Not at h2
    set j := occ (wordAt h i) r e with hj
    obtain ⟨e', he'⟩ := exists_occ (bal hh' i) j
    set r' := wordAt h' i j with hr'
    have hrn := r'.isLt
    obtain ⟨b, hb, k', hsum, hk', hkr⟩ :
        ∃ b < n, ∃ k', k' + b = k.val + a.val ∧ k' < n + t ∧ k' % n = r'.val := by
      set k' := i + (r'.val + n - i % n) % n with hk
      have h3 : (r'.val + n - i % n) % n < n := Nat.mod_lt _ hn
      have h4 : k' % n = r'.val := by
        have h5 : i % n < n := Nat.mod_lt _ hn
        rw [hk, Nat.add_mod_mod]
        have h6 : i + (r'.val + n - i % n) = r'.val + n * (i / n + 1) := by
          have := Nat.mod_add_div i n
          rw [mul_add, mul_one]; omega
        rw [h6, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hrn]
      exact ⟨k.val + a.val - k', by omega, k', by omega, by omega, h4⟩
    refine mem k' e' hk' b hb ?_
    have htime : k' + b - (n - 1) = i := by omega
    have hres : (⟨k' % n, Nat.mod_lt _ hn⟩ : Fin n) = r' := Fin.ext hkr
    unfold ribbonCell abscissa
    rw [htime, hsum, hres, he', ← hi]
  -- pigeonhole on the first and last words
  set X := histories n m δ t with hX
  set key : (Fin (t + 1) → BWord n m) → BWord n m × BWord n m := fun h => (h 0, h (Fin.last t))
    with hkey
  have hXne : X.Nonempty := card_pos.1 hL
  obtain ⟨y, -, hy⟩ : ∃ y ∈ X.image key, ∀ z ∈ X.image key,
      (X.filter fun h => key h = z).card ≤ (X.filter fun h => key h = y).card :=
    exists_max_image _ _ (hXne.image key)
  have bound : X.card ≤ (X.image key).card * (X.filter fun h => key h = y).card := by
    rw [card_eq_sum_card_image key X]
    exact (sum_le_card_nsmul _ _ _ hy).trans_eq (smul_eq_mul _ _)
  have keys : (X.image key).card ≤ Fintype.card (BWord n m) ^ 2 := by
    refine (card_le_univ _).trans_eq ?_
    rw [Fintype.card_prod, sq]
  have : (X.filter fun h => key h = y).Nonempty := by
    rw [← card_pos]
    by_contra h0
    rw [Nat.le_zero.1 (not_lt.1 h0), mul_zero] at bound
    have := card_pos.2 hXne
    omega
  obtain ⟨h₀, hh₀⟩ := this
  obtain ⟨h0X, h0y⟩ := mem_filter.1 hh₀
  have hh0 := mem_histories.1 h0X
  refine ⟨region δ h₀ hn, card_region hh0 hn, ?_⟩
  refine bound.trans (Nat.mul_le_mul keys ?_)
  refine card_le_card_of_injOn (fun h => tiling δ h hn) (fun h hh => ?_) (fun h hh h' hh' he => ?_)
  · obtain ⟨hX', hk⟩ := mem_filter.1 hh
    have hist := mem_histories.1 hX'
    have e := hk.trans h0y.symm
    simp only [hkey, Prod.mk.injEq] at e
    have : region δ h hn = region δ h₀ hn :=
      Subset.antisymm (regeq _ _ hist hh0 e.1 e.2) (regeq _ _ hh0 hist e.1.symm e.2.symm)
    rw [mem_coe, mem_tilings, ← this]
    exact isTiling_tiling hist hn
  · rw [mem_coe, mem_filter] at hh hh'
    exact tiling_injective (mem_histories.1 hh.1) (mem_histories.1 hh'.1) hn he

end Construction

end RibbonTilings
