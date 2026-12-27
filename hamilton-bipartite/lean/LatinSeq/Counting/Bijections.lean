module

public import Mathlib

@[expose] public section

/-!
# Uniform bijections avoiding a relation: switching

`X`, `Y` are finite types with `m` elements (for a perfect matching of `K_{n,n}`, `X = Y = Fin n`; for a cell,
`X` and `Y` are subtypes).

* `edge_estimate`: if the forbidden relation `B` has degree `≤ l` on both sides and `8 (l+1) ≤ m`, an allowed pair
  `(x, y)` has probability `1/m ± 4 (l+1)/m²` in a uniform bijection avoiding `B`;
* `avoid_estimate`: the probability of avoiding a set `E` of pairs of maximal degree `≤ l` is
  `exp (-|E|/m ± 9 |E| (l+1)/m²)`.

Everything is stated in counting form (no positivity assumption is needed).
-/

namespace LatinSeq.Counting

open Finset Equiv
open scoped Classical

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Bijections avoiding the forbidden relation `B`. -/
def avB (B : X → Y → Prop) : Finset (X ≃ Y) := univ.filter fun σ => ∀ x, ¬ B x (σ x)

lemma mem_avB {B : X → Y → Prop} {σ : X ≃ Y} : σ ∈ avB B ↔ ∀ x, ¬ B x (σ x) := by simp [avB]

variable {B : X → Y → Prop} {x : X} {y : Y} {l : ℕ}

/-- `σ` with the values at `a` and `b` exchanged. -/
def sw (a b : X) (σ : X ≃ Y) : X ≃ Y := (swap a b).trans σ

lemma sw_apply (a b : X) (σ : X ≃ Y) (v : X) : sw a b σ v = σ (swap a b v) := rfl

lemma sw_left (a b : X) (σ : X ≃ Y) : sw a b σ a = σ b := by simp [sw_apply]

lemma sw_right (a b : X) (σ : X ≃ Y) : sw a b σ b = σ a := by simp [sw_apply]

lemma sw_ne {a b v : X} (σ : X ≃ Y) (ha : v ≠ a) (hb : v ≠ b) : sw a b σ v = σ v := by
  rw [sw_apply, swap_apply_of_ne_of_ne ha hb]

lemma sw_sw (a b : X) (σ : X ≃ Y) : sw a b (sw a b σ) = σ := by ext v; simp [sw_apply]

/-- It is enough to check the two new pairs. -/
lemma sw_mem {a b : X} {σ : X ≃ Y} (hσ : σ ∈ avB B) (ha : ¬ B a (σ b)) (hb : ¬ B b (σ a)) : sw a b σ ∈ avB B := by
  rw [mem_avB] at hσ ⊢
  intro v
  by_cases h1 : v = a
  · rw [h1, sw_left]; exact ha
  by_cases h2 : v = b
  · rw [h2, sw_right]; exact hb
  rw [sw_ne σ h1 h2]; exact hσ v

lemma switch_one (hX : ∀ x, (univ.filter (B x)).card ≤ l) (hY : ∀ y, (univ.filter fun x => B x y).card ≤ l) :
    ((avB B).filter fun σ => σ x = y).card * (Fintype.card X - 1 - 2 * l) ≤ ((avB B).filter fun σ => σ x ≠ y).card := by
  set good : (X ≃ Y) → Finset X := fun σ =>
    univ \ ({x} ∪ (univ.filter (B x)).image σ.symm ∪ univ.filter fun u => B u y) with hg
  have hgood : ∀ σ, Fintype.card X - 1 - 2 * l ≤ (good σ).card := by
    intro σ
    refine le_trans ?_ (le_card_sdiff _ _)
    have h1 := card_union_le ({x} ∪ (univ.filter (B x)).image σ.symm) (univ.filter fun u => B u y)
    have h2 := card_union_le {x} ((univ.filter (B x)).image σ.symm)
    have h3 := card_image_le (s := univ.filter (B x)) (f := σ.symm)
    have h4 := hX x
    have h5 := hY y
    rw [card_singleton] at h2
    rw [card_univ]
    omega
  have h1 : ((avB B).filter fun σ => σ x = y).card * (Fintype.card X - 1 - 2 * l)
      ≤ (((avB B).filter fun σ => σ x = y).sigma good).card := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ _ => hgood σ
  have key : ∀ z : (_ : X ≃ Y) × X, z ∈ ((avB B).filter fun σ => σ x = y).sigma good →
      z.1 ∈ avB B ∧ z.1 x = y ∧ z.2 ≠ x ∧ ¬ B x (z.1 z.2) ∧ ¬ B z.2 y := by
    rintro ⟨σ, u⟩ hz
    rw [mem_sigma, mem_filter] at hz
    obtain ⟨⟨hσ, hσx⟩, hu⟩ := hz
    simp only [hg, mem_sdiff, mem_univ, true_and, mem_union, mem_singleton, not_or] at hu
    obtain ⟨⟨hux, himg⟩, hB⟩ := hu
    exact ⟨hσ, hσx, hux, fun h => himg (mem_image.2 ⟨σ u, mem_filter.2 ⟨mem_univ _, h⟩, by simp⟩),
      fun h => hB (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  refine h1.trans (card_le_card_of_injOn (fun z => sw x z.2 z.1) (fun z hz => ?_) fun a ha b hb h => ?_)
  · obtain ⟨hσ, hσx, hux, h3, h4⟩ := key z hz
    rw [mem_coe, mem_filter]
    refine ⟨sw_mem hσ h3 (by rwa [hσx]), ?_⟩
    rw [sw_left, ← hσx]
    exact fun e => hux (z.1.injective e)
  · obtain ⟨_, h2, _⟩ := key a ha
    obtain ⟨_, h2', _⟩ := key b hb
    obtain ⟨σ, u⟩ := a
    obtain ⟨σ', u'⟩ := b
    dsimp only at h h2 h2'
    have e : u = u' := by
      have e1 : sw x u σ u = y := by rw [sw_right, h2]
      have e2 : sw x u σ u' = y := by rw [h, sw_right, h2']
      exact (sw x u σ).injective (e1.trans e2.symm)
    subst e
    have := congrArg (sw x u) h
    rw [sw_sw, sw_sw] at this
    rw [this]

lemma switch_bad (hX : ∀ x, (univ.filter (B x)).card ≤ l) (hY : ∀ y, (univ.filter fun x => B x y).card ≤ l) :
    (((avB B).filter fun σ => σ x ≠ y).filter fun σ => B (σ.symm y) (σ x)).card * (Fintype.card X - 2 - 2 * l)
      ≤ ((avB B).filter fun σ => σ x ≠ y).card * l := by
  set F := (avB B).filter fun σ => σ x ≠ y with hF
  set bad := F.filter fun σ => B (σ.symm y) (σ x) with hbad
  set good : (X ≃ Y) → Finset X := fun σ =>
    univ \ ({x, σ.symm y} ∪ (univ.filter fun u => B u y) ∪ (univ.filter (B (σ.symm y))).image σ.symm) with hg
  have hgood : ∀ σ, Fintype.card X - 2 - 2 * l ≤ (good σ).card := by
    intro σ
    refine le_trans ?_ (le_card_sdiff _ _)
    have h1 := card_union_le ({x, σ.symm y} ∪ (univ.filter fun u => B u y)) ((univ.filter (B (σ.symm y))).image σ.symm)
    have h2 := card_union_le {x, σ.symm y} (univ.filter fun u => B u y)
    have h3 := card_image_le (s := univ.filter (B (σ.symm y))) (f := σ.symm)
    have h4 := hX (σ.symm y)
    have h5 := hY y
    have h6 := card_le_two (a := x) (b := σ.symm y)
    rw [card_univ]
    omega
  have h1 : bad.card * (Fintype.card X - 2 - 2 * l) ≤ (bad.sigma good).card := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ _ => hgood σ
  have h2 : (F.sigma fun σ => univ.filter fun u => B u (σ x)).card ≤ F.card * l := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ _ => hY _
  refine h1.trans (le_trans ?_ h2)
  have key : ∀ z : (_ : X ≃ Y) × X, z ∈ bad.sigma good →
      z.1 ∈ avB B ∧ z.1 x ≠ y ∧ B (z.1.symm y) (z.1 x) ∧ z.2 ≠ x ∧ z.2 ≠ z.1.symm y ∧ ¬ B z.2 y ∧
        ¬ B (z.1.symm y) (z.1 z.2) := by
    rintro ⟨σ, w⟩ hz
    rw [mem_sigma, hbad, mem_filter, hF, mem_filter] at hz
    obtain ⟨⟨⟨hσ, hσx⟩, hB⟩, hw⟩ := hz
    simp only [hg, mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_singleton, not_or] at hw
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hw
    exact ⟨hσ, hσx, hB, h1, h2, fun h => h3 (mem_filter.2 ⟨mem_univ _, h⟩),
      fun h => h4 (mem_image.2 ⟨σ w, mem_filter.2 ⟨mem_univ _, h⟩, by simp⟩)⟩
  have hxy : ∀ σ : X ≃ Y, σ x ≠ y → x ≠ σ.symm y := fun σ h e => h (by rw [e, apply_symm_apply])
  refine card_le_card_of_injOn (fun z => ⟨sw (z.1.symm y) z.2 z.1, z.1.symm y⟩) (fun z hz => ?_) fun a ha b hb h => ?_
  · obtain ⟨hσ, hσx, hB, h1, h2, h3, h4⟩ := key z hz
    have hx : sw (z.1.symm y) z.2 z.1 x = z.1 x := sw_ne _ (hxy _ hσx) (Ne.symm h1)
    rw [mem_coe, mem_sigma]
    dsimp only
    refine ⟨mem_filter.2 ⟨sw_mem hσ h4 (by rwa [apply_symm_apply]), by rwa [hx]⟩, ?_⟩
    rw [hx]
    exact mem_filter.2 ⟨mem_univ _, hB⟩
  · obtain ⟨σ, w⟩ := a
    obtain ⟨σ', w'⟩ := b
    simp only [Sigma.mk.injEq] at h
    obtain ⟨e1, e2⟩ := h
    have e2' : σ.symm y = σ'.symm y := eq_of_heq e2
    rw [← e2'] at e1
    have hw : w = w' := by
      have a1 : sw (σ.symm y) w σ w = y := by rw [sw_right, apply_symm_apply]
      have a2 : sw (σ.symm y) w σ w' = y := by rw [e1, sw_right, e2', apply_symm_apply]
      exact (sw (σ.symm y) w σ).injective (a1.trans a2.symm)
    subst hw
    have := congrArg (sw (σ.symm y) w) e1
    rw [sw_sw, sw_sw] at this
    rw [this]

lemma switch_back (hB : ¬ B x y) :
    (((avB B).filter fun σ => σ x ≠ y).filter fun σ => ¬ B (σ.symm y) (σ x)).card
      ≤ ((avB B).filter fun σ => σ x = y).card * (Fintype.card X - 1) := by
  have h2 : (((avB B).filter fun σ => σ x = y) ×ˢ (univ.erase x)).card
      = ((avB B).filter fun σ => σ x = y).card * (Fintype.card X - 1) := by
    rw [card_product, card_erase_of_mem (mem_univ _), card_univ]
  rw [← h2]
  refine card_le_card_of_injOn (fun σ => (sw x (σ.symm y) σ, σ.symm y)) (fun σ hσ => ?_) fun a _ b _ h => ?_
  · rw [mem_coe, mem_filter, mem_filter] at hσ
    obtain ⟨⟨hσ, hσx⟩, hn⟩ := hσ
    rw [mem_coe, mem_product, mem_filter, mem_erase]
    refine ⟨⟨sw_mem hσ (by rwa [apply_symm_apply]) hn, by rw [sw_left, apply_symm_apply]⟩, ?_, mem_univ _⟩
    intro e
    exact hσx (by rw [← e, apply_symm_apply])
  · simp only [Prod.mk.injEq] at h
    obtain ⟨e1, e2⟩ := h
    rw [e2] at e1
    have := congrArg (sw x (b.symm y)) e1
    rwa [sw_sw, sw_sw] at this

/-- Probability of an allowed pair in a uniform bijection avoiding `B`. -/
theorem edge_estimate (hX : ∀ x, (univ.filter (B x)).card ≤ l) (hY : ∀ y, (univ.filter fun x => B x y).card ≤ l)
    (hm : 8 * (l + 1) ≤ Fintype.card X) :
    (((avB B).filter fun σ => σ x = y).card : ℝ)
        ≤ (1 / Fintype.card X + 4 * (l + 1) / (Fintype.card X : ℝ) ^ 2) * (avB B).card ∧
      (¬ B x y → (1 / Fintype.card X - 4 * (l + 1) / (Fintype.card X : ℝ) ^ 2) * (avB B).card
        ≤ (((avB B).filter fun σ => σ x = y).card : ℝ)) := by
  have c1 := switch_one (x := x) (y := y) hX hY
  have c2 := switch_bad (x := x) (y := y) hX hY
  have c3 := switch_back (B := B) (x := x) (y := y)
  have hT : ((avB B).filter fun σ => σ x = y).card + ((avB B).filter fun σ => σ x ≠ y).card = (avB B).card :=
    card_filter_add_card_filter_not (s := avB B) (fun σ => σ x = y)
  have hF : (((avB B).filter fun σ => σ x ≠ y).filter fun σ => B (σ.symm y) (σ x)).card +
      (((avB B).filter fun σ => σ x ≠ y).filter fun σ => ¬ B (σ.symm y) (σ x)).card
      = ((avB B).filter fun σ => σ x ≠ y).card :=
    card_filter_add_card_filter_not (s := (avB B).filter fun σ => σ x ≠ y) (fun σ => B (σ.symm y) (σ x))
  rw [← hT]
  set E := ((avB B).filter fun σ => σ x = y).card
  set F := ((avB B).filter fun σ => σ x ≠ y).card
  set Bd := (((avB B).filter fun σ => σ x ≠ y).filter fun σ => B (σ.symm y) (σ x)).card
  set Gd := (((avB B).filter fun σ => σ x ≠ y).filter fun σ => ¬ B (σ.symm y) (σ x)).card
  set m := Fintype.card X
  have m1 : ((m - 1 - 2 * l : ℕ) : ℝ) = (m : ℝ) - 1 - 2 * l := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have m2 : ((m - 2 - 2 * l : ℕ) : ℝ) = (m : ℝ) - 2 - 2 * l := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have m3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have d1 : (E : ℝ) * ((m : ℝ) - 1 - 2 * l) ≤ F := by rw [← m1]; exact_mod_cast c1
  have d2 : (Bd : ℝ) * ((m : ℝ) - 2 - 2 * l) ≤ F * l := by rw [← m2]; exact_mod_cast c2
  have dF : (Bd : ℝ) + Gd = F := by exact_mod_cast hF
  have hmr : 8 * ((l : ℝ) + 1) ≤ m := by exact_mod_cast hm
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hm0 : (0 : ℝ) < m := by linarith
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have up : (1 / (m : ℝ) + 4 * (l + 1) / (m : ℝ) ^ 2) = ((m : ℝ) + 4 * (l + 1)) / m ^ 2 := by field_simp
  have lw : (1 / (m : ℝ) - 4 * (l + 1) / (m : ℝ) ^ 2) = ((m : ℝ) - 4 * (l + 1)) / m ^ 2 := by field_simp
  push_cast
  constructor
  · rw [up, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 : (E : ℝ) * ((m : ℝ) - 2 * l) ≤ E + F := by linarith
    have h2 : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 4 * (l + 1)) * ((m : ℝ) - 2 * l) := by
      nlinarith [mul_le_mul_of_nonneg_left hmr (show (0 : ℝ) ≤ 2 * l + 4 by positivity)]
    calc (E : ℝ) * (m : ℝ) ^ 2 ≤ E * (((m : ℝ) + 4 * (l + 1)) * ((m : ℝ) - 2 * l)) :=
          mul_le_mul_of_nonneg_left h2 hE
      _ = ((m : ℝ) + 4 * (l + 1)) * (E * ((m : ℝ) - 2 * l)) := by ring
      _ ≤ ((m : ℝ) + 4 * (l + 1)) * (E + F) := mul_le_mul_of_nonneg_left h1 (by positivity)
  · intro hB
    have d3 : (Gd : ℝ) ≤ E * ((m : ℝ) - 1) := by rw [← m3]; exact_mod_cast c3 hB
    rw [lw, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hb : (0 : ℝ) < (m : ℝ) - 2 - 2 * l := by linarith
    have ha : (0 : ℝ) < (m : ℝ) - 2 - 3 * l := by linarith
    have h1 : (F : ℝ) * ((m : ℝ) - 2 - 3 * l) ≤ E * ((m : ℝ) - 1) * ((m : ℝ) - 2 - 2 * l) := by
      have h3 := mul_le_mul_of_nonneg_right d3 hb.le
      have e : (F : ℝ) * ((m : ℝ) - 2 - 3 * l) =
          Gd * ((m : ℝ) - 2 - 2 * l) + (Bd * ((m : ℝ) - 2 - 2 * l) - F * l) := by rw [← dF]; ring
      linarith
    have h2 : ((E : ℝ) + F) * ((m : ℝ) - 2 - 3 * l) ≤ E * ((m : ℝ) ^ 2 - (2 + 2 * l) * m - l) := by
      have e : (E : ℝ) * ((m : ℝ) ^ 2 - (2 + 2 * l) * m - l) =
          E * ((m : ℝ) - 1) * ((m : ℝ) - 2 - 2 * l) + E * ((m : ℝ) - 2 - 3 * l) := by ring
      linarith
    have h3 : ((m : ℝ) - 4 * (l + 1)) * ((m : ℝ) ^ 2 - (2 + 2 * l) * m - l)
        ≤ ((m : ℝ) - 2 - 3 * l) * m ^ 2 := by
      have k1 := mul_le_mul_of_nonneg_left hmr (show (0 : ℝ) ≤ (4 + 3 * l) * m by positivity)
      nlinarith [mul_nonneg hl hm0.le, mul_nonneg (mul_nonneg hl hl) hm0.le, mul_nonneg hl hl,
        mul_le_mul_of_nonneg_left hmr hl]
    have h4 : (0 : ℝ) ≤ (m : ℝ) - 4 * (l + 1) := by linarith
    refine le_of_mul_le_mul_right ?_ ha
    calc ((m : ℝ) - 4 * (l + 1)) * (E + F) * ((m : ℝ) - 2 - 3 * l)
        = ((m : ℝ) - 4 * (l + 1)) * ((E + F) * ((m : ℝ) - 2 - 3 * l)) := by ring
      _ ≤ ((m : ℝ) - 4 * (l + 1)) * (E * ((m : ℝ) ^ 2 - (2 + 2 * l) * m - l)) := mul_le_mul_of_nonneg_left h2 h4
      _ = E * (((m : ℝ) - 4 * (l + 1)) * ((m : ℝ) ^ 2 - (2 + 2 * l) * m - l)) := by ring
      _ ≤ E * (((m : ℝ) - 2 - 3 * l) * m ^ 2) := mul_le_mul_of_nonneg_left h3 hE
      _ = E * (m : ℝ) ^ 2 * ((m : ℝ) - 2 - 3 * l) := by ring

/-! ## Avoiding a set of pairs -/

/-- Bijections using no pair of `E`. -/
def avE (E : Finset (X × Y)) : Finset (X ≃ Y) := avB fun x y => (x, y) ∈ E

lemma mem_avE {E : Finset (X × Y)} {σ : X ≃ Y} : σ ∈ avE E ↔ ∀ x, (x, σ x) ∉ E := mem_avB

/-- Avoiding a set of pairs of maximal degree `≤ l`. -/
theorem avoid_estimate (E : Finset (X × Y)) (hX : ∀ x, (univ.filter fun y => (x, y) ∈ E).card ≤ l)
    (hY : ∀ y, (univ.filter fun x => (x, y) ∈ E).card ≤ l) (hm : 8 * (l + 1) ≤ Fintype.card X) :
    Real.exp (-((E.card : ℝ) / Fintype.card X) - E.card * (9 * (l + 1) / (Fintype.card X : ℝ) ^ 2)) *
        Fintype.card (X ≃ Y) ≤ (avE E).card ∧
      ((avE E).card : ℝ) ≤
        Real.exp (-((E.card : ℝ) / Fintype.card X) + E.card * (9 * (l + 1) / (Fintype.card X : ℝ) ^ 2)) *
          Fintype.card (X ≃ Y) := by
  set m : ℝ := (Fintype.card X : ℝ) with hmdef
  have hmr : 8 * ((l : ℝ) + 1) ≤ m := by rw [hmdef]; exact_mod_cast hm
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hm0 : (0 : ℝ) < m := by linarith
  set δ : ℝ := 9 * (l + 1) / m ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have main : ∀ F : Finset (X × Y), F ⊆ E →
      Real.exp (F.card * (-(1 / m) - δ)) * Fintype.card (X ≃ Y) ≤ (avE F).card ∧
      ((avE F).card : ℝ) ≤ Real.exp (F.card * (-(1 / m) + δ)) * Fintype.card (X ≃ Y) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      intro _
      have : avE (∅ : Finset (X × Y)) = univ := by ext σ; simp [mem_avE]
      simp [this, card_univ]
    | insert e F heF ih =>
      intro hsub
      obtain ⟨heE, hFE⟩ := insert_subset_iff.1 hsub
      obtain ⟨il, iu⟩ := ih hFE
      obtain ⟨a, b⟩ := e
      obtain ⟨eu, el⟩ := edge_estimate (B := fun x y => (x, y) ∈ F) (x := a) (y := b) (l := l)
        (fun x => (card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hFE hy).trans
          (hX x))
        (fun y => (card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hFE hx).trans
          (hY y)) hm
      replace el := el heF
      change _ ≤ _ * ((avE F).card : ℝ) at eu
      change _ * ((avE F).card : ℝ) ≤ _ at el
      set Q := (avE F).filter fun σ => σ a = b with hQ
      change (Q.card : ℝ) ≤ _ at eu
      change _ ≤ (Q.card : ℝ) at el
      have hsplit : (avE (insert (a, b) F)).card + Q.card = (avE F).card := by
        have h1 : avE (insert (a, b) F) = (avE F).filter fun σ => ¬ σ a = b := by
          ext σ
          simp only [mem_filter, mem_avE, mem_insert, not_or, Prod.mk.injEq]
          constructor
          · intro h
            exact ⟨fun v => (h v).2, fun e => (h a).1 ⟨rfl, e⟩⟩
          · rintro ⟨h, hab⟩ v
            exact ⟨fun e => hab (by rw [← e.1]; exact e.2), h v⟩
        rw [h1, hQ, add_comm]
        exact card_filter_add_card_filter_not (s := avE F) (fun σ => σ a = b)
      have hR : ((avE (insert (a, b) F)).card : ℝ) = (avE F).card - Q.card := by rw [← hsplit]; push_cast; ring
      set q : ℝ := 4 * (l + 1) / m ^ 2 with hq
      change (Q.card : ℝ) ≤ (1 / m + q) * _ at eu
      change (1 / m - q) * _ ≤ (Q.card : ℝ) at el
      have hq0 : 0 ≤ q := by positivity
      have hqm : q ≤ 1 / (2 * m) := by
        rw [hq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hmr hm0.le]
      have hmi : 1 / m ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h2m : 1 / (2 * m) = 1 / m / 2 := by ring
      set p := 1 / m + q with hp
      have hp1 : p ≤ 1 / 4 := by rw [hp]; linarith
      have hp0 : 0 ≤ p := by positivity
      have lower : Real.exp (-(1 / m) - δ) ≤ 1 - p := by
        have h1 : Real.exp (-(p / (1 - p))) ≤ 1 - p := by
          have hp' : 0 < 1 - p := by linarith
          have := Real.add_one_le_exp (p / (1 - p))
          have e : p / (1 - p) + 1 = (1 - p)⁻¹ := by field_simp; ring
          rw [e] at this
          rw [Real.exp_neg]
          exact inv_le_of_inv_le₀ hp' this
        refine le_trans (Real.exp_le_exp.2 ?_) h1
        have h2 : p / (1 - p) ≤ p + 2 * p ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hp0 hp0) (show 0 ≤ 1 - 2 * p by linarith)]
        have h3 : p ≤ 3 / 2 * (1 / m) := by rw [hp]; linarith
        have h4 : p ^ 2 ≤ (3 / 2 * (1 / m)) ^ 2 := pow_le_pow_left₀ hp0 h3 2
        have h5 : q + 2 * (3 / 2 * (1 / m)) ^ 2 ≤ δ := by
          have e : q + 2 * (3 / 2 * (1 / m)) ^ 2 = (4 * (l + 1) + 9 / 2) / m ^ 2 := by rw [hq]; field_simp; ring
          rw [e, hδ]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        rw [hp] at h2 h4 ⊢
        linarith
      have upper : 1 - (1 / m - q) ≤ Real.exp (-(1 / m) + δ) := by
        have h1 := Real.add_one_le_exp (-(1 / m - q))
        have h2 : -(1 / m - q) ≤ -(1 / m) + δ := by
          have : q ≤ δ := by
            rw [hq, hδ]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        have := h1.trans (Real.exp_le_exp.2 h2)
        linarith
      have hA : (0 : ℝ) ≤ (avE F).card := Nat.cast_nonneg _
      have hA' : (0 : ℝ) ≤ Fintype.card (X ≃ Y) := Nat.cast_nonneg _
      rw [card_insert_of_notMem heF, hR]
      push_cast
      constructor
      · rw [add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _) (Real.exp _), mul_assoc]
        refine le_trans (mul_le_mul lower il (mul_nonneg (Real.exp_pos _).le hA') (by linarith)) ?_
        nlinarith [eu]
      · rw [add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _) (Real.exp _), mul_assoc]
        refine le_trans ?_ (mul_le_mul upper iu hA (Real.exp_pos _).le)
        nlinarith [el]
  obtain ⟨l1, u1⟩ := main E Finset.Subset.rfl
  have e1 : (E.card : ℝ) * (-(1 / m) - δ) = -((E.card : ℝ) / m) - E.card * δ := by ring
  have e2 : (E.card : ℝ) * (-(1 / m) + δ) = -((E.card : ℝ) / m) + E.card * δ := by ring
  rw [e1] at l1
  rw [e2] at u1
  exact ⟨l1, u1⟩

end

end LatinSeq.Counting
