module

public import RibbonTilings.Lower

/-!
# From a band of constant width to a rectangle

A sequence of legal steps with `δ = 0` on words of length `n M`, starting and ending with the word
of the tiling by vertical ribbons, gives a tiling of an `n M × (n M + T + 3 n)` rectangle.
-/

@[expose] public section

open scoped Real
open Finset

namespace RibbonTilings

/-- The word of the vertical tiling. -/
def vword (n M : ℕ) (hn : 0 < n) : BWord n M := fun j => ⟨j.val % n, Nat.mod_lt _ hn⟩

open Classical in
/-- Histories of `T` steps with `δ = 0` from the vertical word to itself. -/
noncomputable def loops (n M : ℕ) (hn : 0 < n) (T : ℕ) : Finset (Fin (T + 1) → BWord n M) :=
  univ.filter fun h => IsHistory (fun _ => false) T h ∧ h 0 = vword n M hn ∧
    h (Fin.last T) = vword n M hn

lemma balanced_vword (n M : ℕ) (hn : 0 < n) : Balanced (vword n M hn) := by
  intro r
  have : (univ.filter fun j => vword n M hn j = r)
      = univ.image fun e : Fin M => (⟨r.val + n * e.val, by
          have h1 := e.isLt
          have h2 := r.isLt
          have : n * (e.val + 1) ≤ n * M := Nat.mul_le_mul_left _ h1
          rw [Nat.mul_add, Nat.mul_one] at this
          omega⟩ : Fin (n * M)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      have h' : j.val % n = r.val := congrArg Fin.val h
      refine ⟨⟨j.val / n, Nat.div_lt_of_lt_mul j.isLt⟩, Fin.ext ?_⟩
      simp only
      rw [← h', Nat.mod_add_div]
    · rintro ⟨e, rfl⟩
      apply Fin.ext
      simp only [vword]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
  intro a b h
  have := congrArg Fin.val h
  simp only [add_right_inj] at this
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn this)

section Construction

variable {n M s : ℕ} (hn : 0 < n)

/-- First level of the window where the words move. -/
def base (n M : ℕ) : ℕ := n * M + 2 * n - 1

def height (n M s : ℕ) : ℕ := n * M + n * s + 3 * n

variable (h : Fin (n * s + 1) → BWord n M)

/-- The word on level `ℓ`. -/
def rword (ℓ : ℕ) : BWord n M := h ⟨min (ℓ - base n M) (n * s), by omega⟩

noncomputable def rcell (k : ℕ) (e : Fin M) (a : ℕ) : Cell :=
  cellAt ((k + a : ℕ) : ℤ) ((occ (rword h (k + a)) ⟨k % n, Nat.mod_lt _ hn⟩ e).val : ℤ)

noncomputable def rrib (k : ℕ) (e : Fin M) : Finset Cell :=
  univ.image fun a : Fin n => rcell hn h k e a.val

noncomputable def rtiling : Finset (Finset Cell) :=
  ((range (height n M s + n * M) ×ˢ (univ : Finset (Fin M))).image fun p => rrib hn h p.1 p.2).filter
    (· ⊆ rect (n * M) (height n M s))

variable {h}

lemma level_rcell (k : ℕ) (e : Fin M) (a : ℕ) : level (rcell hn h k e a) = ((k + a : ℕ) : ℤ) :=
  level_cellAt _ _

lemma rbal (hh : h ∈ loops n M hn (n * s)) (ℓ : ℕ) : Balanced (rword h ℓ) := by
  classical
  exact (mem_filter.1 hh).2.1.1 _

lemma rword_outside (hh : h ∈ loops n M hn (n * s)) {ℓ : ℕ}
    (hℓ : ℓ ≤ base n M ∨ base n M + n * s ≤ ℓ) : rword h ℓ = vword n M hn := by
  classical
  obtain ⟨-, -, h0, hlast⟩ := mem_filter.1 hh
  unfold rword
  rcases hℓ with h1 | h1
  · rw [← h0]; congr 1; exact Fin.ext (by simp [Nat.sub_eq_zero_of_le h1])
  · rw [← hlast]
    congr 1
    refine Fin.ext ?_
    simp only [Fin.val_last]
    omega

lemma rstep (hh : h ∈ loops n M hn (n * s)) (k : ℕ) (e : Fin M) (a : ℕ) (ha : a + 1 < n) :
    Step (rcell hn h k e a) (rcell hn h k e (a + 1)) := by
  classical
  set r : Fin n := ⟨k % n, Nat.mod_lt _ hn⟩ with hr
  have x : (occ (rword h (k + (a + 1))) r e).val = (occ (rword h (k + a)) r e).val ∨
      (occ (rword h (k + (a + 1))) r e).val = (occ (rword h (k + a)) r e).val + 1 := by
    by_cases hw : base n M ≤ k + a ∧ k + a < base n M + n * s
    · set i := k + a - base n M with hi
      have hit : i < n * s := by omega
      have hist := (mem_filter.1 hh).2.1.2 ⟨i, hit⟩
      have e0 : h (⟨i, hit⟩ : Fin (n * s)).castSucc = rword h (k + a) := by
        unfold rword; congr 1; exact Fin.ext (by simp; omega)
      have e1 : h (⟨i, hit⟩ : Fin (n * s)).succ = rword h (k + (a + 1)) := by
        unfold rword; congr 1; exact Fin.ext (by simp; omega)
      rw [e0, e1] at hist
      have ne : r.val ≠ i % n := by
        intro hc
        have hk : k + a + 1 = i + n * (M + 2) := by
          have : base n M + 1 = n * (M + 2) := by
            unfold base; rw [Nat.mul_add, Nat.mul_comm n 2]; omega
          omega
        have h1 : (k + (a + 1)) % n = i % n := by
          rw [← Nat.add_assoc, hk, Nat.add_mul_mod_self_left]
        have h2 : k % n = (k + (a + 1)) % n := by
          rw [h1]; exact hc
        have h3 : (k + (a + 1) - k) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq h2.symm
        rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt ha] at h3
        omega
      have := occ_step (rbal hn hh (k + a)) (rbal hn hh (k + (a + 1))) hist r ne e
      simpa using this
    · left
      have : rword h (k + (a + 1)) = rword h (k + a) := by
        rcases not_and_or.1 hw with h1 | h1
        · rw [rword_outside hn hh (Or.inl (by omega)), rword_outside hn hh (Or.inl (by omega))]
        · rw [rword_outside hn hh (Or.inr (by omega)), rword_outside hn hh (Or.inr (by omega))]
      rw [this]
  have lev : ((k + (a + 1) : ℕ) : ℤ) = ((k + a : ℕ) : ℤ) + 1 := by push_cast; ring
  unfold Step rcell cellAt
  rw [← hr]
  rcases x with x | x <;> rw [x, lev]
  · right
    refine Prod.ext rfl ?_
    simp only; ring
  · left
    refine Prod.ext (by simp) ?_
    simp only; push_cast; ring

lemma rdisjoint (hh : h ∈ loops n M hn (n * s)) {k k' : ℕ} {e e' : Fin M} {c : Cell}
    (hc : c ∈ rrib hn h k e) (hc' : c ∈ rrib hn h k' e') : k = k' ∧ e = e' := by
  obtain ⟨a, -, rfl⟩ := mem_image.1 hc
  obtain ⟨a', -, hcc⟩ := mem_image.1 hc'
  have hl := congrArg level hcc
  rw [level_rcell, level_rcell] at hl
  have hl' : k' + a'.val = k + a.val := by exact_mod_cast hl
  have hx := congrArg Prod.fst hcc
  simp only [rcell, cellAt, hl', Nat.cast_inj] at hx
  obtain ⟨hr, he⟩ := occ_inj (rbal hn hh _) (Fin.ext hx)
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

lemma mem_rect {c : Cell} {a b : ℕ} :
    c ∈ rect a b ↔ (0 ≤ c.1 ∧ c.1 < a) ∧ (0 ≤ c.2 ∧ c.2 < b) := by
  simp [rect, mem_product]

/-- Every cell of the rectangle is covered by a ribbon contained in the rectangle. -/
lemma rcover (hh : h ∈ loops n M hn (n * s)) {c : Cell} (hc : c ∈ rect (n * M) (height n M s)) :
    ∃ (k : ℕ) (e : Fin M), k < height n M s + n * M ∧ c ∈ rrib hn h k e ∧
      rrib hn h k e ⊆ rect (n * M) (height n M s) := by
  obtain ⟨⟨x0, x1⟩, y0, y1⟩ := mem_rect.1 hc
  obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = c.1 := ⟨c.1.toNat, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = c.2 := ⟨c.2.toNat, by omega⟩
  have xX : x < n * M := by omega
  have yY : y < height n M s := by omega
  set ℓ := x + y with hℓ
  set j : Fin (n * M) := ⟨x, xX⟩ with hj
  set r := rword h ℓ j with hr
  obtain ⟨e, he⟩ := exists_occ (rbal hn hh ℓ) j
  rw [← hr] at he
  have rn := r.isLt
  have hbase : base n M = n * M + 2 * n - 1 := rfl
  have hheight : height n M s = n * M + n * s + 3 * n := rfl
  -- the colour `r` has a ribbon starting at most `n - 1` levels below
  obtain ⟨k, a, ha, hka, hkr⟩ : ∃ k a : ℕ, a < n ∧ k + a = ℓ ∧ k % n = r.val := by
    have low : r.val ≤ ℓ ∨ n ≤ ℓ + 1 := by
      by_cases hw : ℓ ≤ base n M
      · left
        have : r = vword n M hn j := by rw [hr, rword_outside hn hh (Or.inl hw)]
        rw [this]
        exact (Nat.mod_le _ _).trans (Nat.le_add_right _ _)
      · right; omega
    set a := (ℓ + n - r.val) % n with ha
    have han : a < n := Nat.mod_lt _ hn
    have hdiv := Nat.mod_add_div (ℓ + n - r.val) n
    rw [← ha] at hdiv
    have aℓ : a ≤ ℓ := by
      rcases low with h1 | h1
      · have : ℓ + n - r.val = (ℓ - r.val) + n := by omega
        rw [ha, this, Nat.add_mod_right]
        exact (Nat.mod_le _ _).trans (Nat.sub_le _ _)
      · omega
    refine ⟨ℓ - a, a, han, by omega, ?_⟩
    have q1 : 1 ≤ (ℓ + n - r.val) / n := (Nat.le_div_iff_mul_le hn).2 (by omega)
    obtain ⟨q, hq⟩ : ∃ q, (ℓ + n - r.val) / n = q + 1 := ⟨(ℓ + n - r.val) / n - 1, by omega⟩
    rw [hq, Nat.mul_add, Nat.mul_one] at hdiv
    have : ℓ - a = r.val + n * q := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rn]
  have kr : (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n) = r := Fin.ext hkr
  have cmem : c ∈ rrib hn h k e := by
    refine mem_image.2 ⟨⟨a, ha⟩, mem_univ _, ?_⟩
    unfold rcell
    simp only [hka, kr, he, hj]
    unfold cellAt
    refine Prod.ext hx ?_
    simp only [hℓ]; push_cast; omega
  refine ⟨k, e, by omega, cmem, fun d hd => ?_⟩
  obtain ⟨b, -, rfl⟩ := mem_image.1 hd
  have bn := b.isLt
  unfold rcell
  rw [kr, mem_rect]
  unfold cellAt
  simp only
  set z := (occ (rword h (k + b.val)) r e).val with hz
  have zX : z < n * M := (occ (rword h (k + b.val)) r e).isLt
  refine ⟨⟨by positivity, by exact_mod_cast zX⟩, ?_⟩
  by_cases hw : base n M < k + n - 1 ∧ k < base n M + n * s
  · omega
  · have out : ∀ b' < n, rword h (k + b') = vword n M hn := by
      intro b' hb'
      refine rword_outside hn hh ?_
      rcases not_and_or.1 hw with h1 | h1
      · left; omega
      · right; omega
    have zx : z = x := by
      have e1 : occ (vword n M hn) r e = j := by
        have := he
        rwa [show rword h ℓ = vword n M hn by rw [← hka]; exact out a ha] at this
      rw [hz, out b.val bn, e1]
    have xr : x % n = k % n := by
      have h1 := colour_occ (rbal hn hh ℓ) r e
      rw [he] at h1
      have h2 : rword h ℓ = vword n M hn := by rw [← hka]; exact out a ha
      rw [h2] at h1
      rw [hkr]; exact congrArg Fin.val h1
    -- the ribbon is vertical and its cells fill a block of height `n`
    have xk : x ≤ k := by
      by_contra hc'
      have h1 : (x - k) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq xr
      have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
      omega
    obtain ⟨q, hq⟩ : n ∣ k - x := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq xr.symm)
    have Hn : height n M s = n * (M + s + 3) := by
      rw [hheight]; ring
    have qlt : q < M + s + 3 := by
      refine Nat.lt_of_mul_lt_mul_left (a := n) ?_
      omega
    have : n * q + n ≤ height n M s := by
      rw [Hn, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ qlt
    rw [zx]
    omega

lemma isTiling_rtiling (hh : h ∈ loops n M hn (n * s)) :
    IsTiling n (rect (n * M) (height n M s)) (rtiling hn h) := by
  have mem : ∀ t ∈ rtiling hn h, ∃ (k : ℕ) (e : Fin M), t = rrib hn h k e ∧
      t ⊆ rect (n * M) (height n M s) := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨p, -, rfl⟩ := mem_image.1 h1
    exact ⟨p.1, p.2, rfl, h2⟩
  refine ⟨fun t ht => ?_, fun t ht t' ht' hne => ?_, ?_⟩
  · obtain ⟨k, e, rfl, -⟩ := mem t ht
    exact ⟨fun a => rcell hn h k e a.val, fun a ha => rstep hn hh k e a.val ha, rfl⟩
  · obtain ⟨k, e, rfl, -⟩ := mem t ht
    obtain ⟨k', e', rfl, -⟩ := mem t' ht'
    refine disjoint_left.2 fun c hc hc' => hne ?_
    obtain ⟨h1, h2⟩ := rdisjoint hn hh hc hc'
    rw [h1, h2]
  · ext c
    rw [mem_biUnion]
    constructor
    · rintro ⟨t, ht, hc⟩
      obtain ⟨k, e, -, hsub⟩ := mem t ht
      exact hsub hc
    · intro hc
      obtain ⟨k, e, hk, hmem, hsub⟩ := rcover hn hh hc
      refine ⟨rrib hn h k e, mem_filter.2 ⟨mem_image.2 ⟨(k, e), ?_, rfl⟩, hsub⟩, hmem⟩
      exact mem_product.2 ⟨mem_range.2 hk, mem_univ _⟩

/-- The tiling determines the words. -/
lemma rtiling_injective {h' : Fin (n * s + 1) → BWord n M} (hh : h ∈ loops n M hn (n * s))
    (hh' : h' ∈ loops n M hn (n * s)) (heq : rtiling hn h = rtiling hn h') : h = h' := by
  have hbase : base n M = n * M + 2 * n - 1 := rfl
  have hheight : height n M s = n * M + n * s + 3 * n := rfl
  funext i j
  have hi := i.isLt
  have jX := j.isLt
  set ℓ := base n M + i.val with hℓ
  have word : ∀ g : Fin (n * s + 1) → BWord n M, rword g ℓ = g i := by
    intro g
    unfold rword
    congr 1
    exact Fin.ext (by simp only [hℓ]; omega)
  set c : Cell := ((j.val : ℤ), ((ℓ - j.val : ℕ) : ℤ)) with hc
  have cR : c ∈ rect (n * M) (height n M s) := by
    rw [mem_rect]
    simp only [hc]
    omega
  obtain ⟨k, e, -, hmem, hsub⟩ := rcover hn hh cR
  have ht : rrib hn h k e ∈ rtiling hn h' := by
    rw [← heq]
    obtain ⟨k0, e0, hk0, hm0, hs0⟩ := rcover hn hh cR
    refine mem_filter.2 ⟨mem_image.2 ⟨(k, e), mem_product.2 ⟨mem_range.2 ?_, mem_univ _⟩, rfl⟩, hsub⟩
    have : rrib hn h k e = rrib hn h k0 e0 := by
      obtain ⟨h1, h2⟩ := rdisjoint hn hh hmem hm0
      rw [h1, h2]
    obtain ⟨h1, -⟩ := rdisjoint hn hh hmem hm0
    omega
  obtain ⟨h1, -⟩ := mem_filter.1 ht
  obtain ⟨⟨k', e'⟩, -, hr⟩ := mem_image.1 h1
  simp only at hr
  -- the ribbons start at the same level
  have start : ∀ (g : Fin (n * s + 1) → BWord n M) (k : ℕ) (e : Fin M),
      (∀ d ∈ rrib hn g k e, (k : ℤ) ≤ level d) ∧ ∃ d ∈ rrib hn g k e, level d = (k : ℤ) := by
    intro g k e
    refine ⟨fun d hd => ?_, rcell hn g k e 0, mem_image.2 ⟨⟨0, hn⟩, mem_univ _, rfl⟩,
      by rw [level_rcell]; simp⟩
    obtain ⟨a, -, rfl⟩ := mem_image.1 hd
    rw [level_rcell]; push_cast; omega
  have kk : k' = k := by
    obtain ⟨d, hd, hdl⟩ := (start h k e).2
    obtain ⟨d', hd', hdl'⟩ := (start h' k' e').2
    have h2 := (start h' k' e').1 d (hr.symm ▸ hd)
    have h3 := (start h k e).1 d' (hr ▸ hd')
    omega
  have colour : ∀ (g : Fin (n * s + 1) → BWord n M), g ∈ loops n M hn (n * s) → ∀ (k : ℕ) (e : Fin M),
      c ∈ rrib hn g k e → (g i j).val = k % n := by
    intro g hg k e hcm
    obtain ⟨a, -, ha⟩ := mem_image.1 hcm
    have hl := congrArg level ha
    rw [level_rcell] at hl
    have hl' : k + a.val = ℓ := by
      have : level c = (ℓ : ℤ) := by
        simp only [hc, level]
        have : j.val ≤ ℓ := by omega
        push_cast [this]; ring
      rw [this] at hl
      exact_mod_cast hl
    have hx := congrArg Prod.fst ha
    simp only [rcell, cellAt, hl', hc, Nat.cast_inj, word] at hx
    have e1 : occ (g i) ⟨k % n, Nat.mod_lt _ hn⟩ e = j := Fin.ext hx
    have := colour_occ (word g ▸ rbal hn hg ℓ) ⟨k % n, Nat.mod_lt _ hn⟩ e
    rw [e1] at this
    exact congrArg Fin.val this
  apply Fin.ext
  rw [colour h hh k e hmem, colour h' hh' k e' (by rw [← kk, hr]; exact hmem)]

/-- The loops give tilings of the rectangle. -/
theorem card_loops_le (n M s : ℕ) (hn : 0 < n) :
    (loops n M hn (n * s)).card ≤ tilingCount n (rect (n * M) (height n M s)) := by
  refine card_le_card_of_injOn (fun h => rtiling hn h) (fun h hh => ?_) fun h hh h' hh' e => ?_
  · rw [mem_coe, mem_tilings]
    exact isTiling_rtiling hn hh
  · exact rtiling_injective hn hh hh' e

end Construction

end RibbonTilings
