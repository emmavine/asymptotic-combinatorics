module

public import Decomp.Round.Loss
public import Decomp.Sector.Asymp

@[expose] public section

/-!
# Removal of few places (Lemma 5.6 of the article)

`removal : Removal`: the sector on the remaining rectangle, with the same threshold function.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ}

lemma sum_out {γ : Type} [Fintype γ] [DecidableEq γ] (S : Finset γ) {φ : γ → ℝ} (h : ∀ x ∈ S, φ x = 0) : ∑ x : {x // x ∉ S}, φ x = ∑ x, φ x := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ S) φ, sum_eq_zero (s := (univ : Finset {x // ¬ x ∉ S})) fun x _ => h x (not_not.1 x.2), add_zero]

/-- What follows from a small loss: the energy of centred functions which vanish on the removed places. -/
lemma En_core {S : Finset α} {T : Finset β} {δ : ℝ} (hY : ∀ x y, 0 ≤ Y x y) (δ1 : δ ≤ 1 / 4) (hL : LossLE Y (gone S T) δ) {f : α ⊕ β → ℝ}
    (hf : ∀ z ∈ gone S T, f z = 0) (f0 : ∑ z, f z = 0) : En Y f ≤ 4 / 3 * En (rest Y S T) f := by
  have h1 := hL f f0
  have h2 := En_rest (Y := Y) S T hf
  have h3 := mul_le_mul_of_nonneg_right δ1 (En_nonneg hY f)
  linarith

/-- The local norm on subtypes. -/
lemma localNorm_subtype {V : α → β → ℝ} {p : α → Prop} {q : β → Prop} {S : Finset {x // p x}} {T : Finset {y // q y}} {b : ℝ}
    (h : LocalNormLE V (S.map (Function.Embedding.subtype p)) (T.map (Function.Embedding.subtype q)) b) :
    LocalNormLE (fun x y => V x.1 y.1) S T b := by
  classical
  intro f k
  obtain ⟨F, hF⟩ : ∃ F : α → ℝ, ∀ x : {x // p x}, F x.1 = f x := ⟨fun x => if c : p x then f ⟨x, c⟩ else 0, fun x => dif_pos x.2⟩
  obtain ⟨G, hG⟩ : ∃ G : β → ℝ, ∀ y : {y // q y}, G y.1 = k y := ⟨fun y => if c : q y then k ⟨y, c⟩ else 0, fun y => dif_pos y.2⟩
  have h1 := h F G
  simp only [sum_map, Function.Embedding.subtype_apply, hF, hG] at h1
  exact h1

/-- The thresholds for `t` removed places on each side, `t ≤ n ^ θ`. -/
lemma loss_small {a B D F θ : ℝ} {nn : ℕ → ℕ} {n : ℕ} (hY : IsSector a B D F nn n Y) (hn : 2 ≤ n) (ha : 0 < a) (hF : 0 ≤ F) (h0 : nn 0 ≤ n)
    (hnn : nn ⌈(F + 1) * (radR a B + 1 : ℕ)⌉₊ ≤ n) {R : Finset (α ⊕ β)} (hR : (#R : ℝ) ≤ 2 * (n : ℝ) ^ θ) :
    LossLE Y R (2 * constR a B * (n : ℝ) ^ (θ - a)) := fun f f0 => by
  have n1 : 1 ≤ n := by omega
  have r0 : (0 : ℝ) < n := by exact_mod_cast n1
  refine (loss hY hn ha hF h0 hnn R f0).trans (mul_le_mul_of_nonneg_right ?_ (En_nonneg hY.bisto.nonneg f))
  have c0 : 0 ≤ constR a B := by unfold constR; positivity
  have h1 := mul_le_mul_of_nonneg_right hR (rpow_pos n1 (-a)).le
  rw [mul_assoc, rpow_mul_rpow n1, ← sub_eq_add_neg] at h1
  exact (mul_le_mul_of_nonneg_left h1 c0).trans (le_of_eq (by ring))

/-- **Removal of few places.** -/
theorem removal : Removal := by
  intro a B D F θ ha hB hD hF hθ hθa
  have c0 : 0 < constR a B := by unfold constR; positivity
  refine ⟨16 * constR a B, by positivity, fun nn => ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (max 2 (max (nn 0) (nn ⌈(F + 1) * (radR a B + 1 : ℕ)⌉₊)))).and
    ((ev_ge (128 * constR a B) (show 0 < a - θ by linarith)).and (ev_ge 2 (show 0 < a / 2 by linarith))))
  refine ⟨n₀, fun n hn α β _ _ _ _ Y S T hY hST hS => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hn₀ n hn
  have n2 : 2 ≤ n := (le_max_left _ _).trans h1
  have nn0 := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have nn1 := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have r0 : (0 : ℝ) < n := by linarith
  have pp := fun x : ℝ => rpow_pos n1 x
  set δ := 2 * constR a B * (n : ℝ) ^ (θ - a) with hδ
  have δ0 : 0 ≤ δ := by have := pp (θ - a); positivity
  have δ1 : δ ≤ 1 / 64 := by
    have : constR a B * (n : ℝ) ^ (θ - a) ≤ 1 / 128 := by
      rw [show θ - a = -(a - θ) by ring, Real.rpow_neg r0.le, ← div_eq_mul_inv, div_le_iff₀ (pp _)]; linarith
    linarith
  have hL : LossLE Y (gone S T) δ := loss_small hY n2 ha hF nn0 nn1 (by rw [card_gone, ← hST]; push_cast; linarith)
  obtain ⟨Z, hZ, Zr, Zc⟩ := removal_core hY.bisto hST δ0 (by linarith) hL
  have Y0 := hY.bisto.nonneg
  have W0 := rest_nonneg Y0 S T
  have d8 : ∀ x y, 8 * δ * rest Y S T x y ≤ 1 / 8 * rest Y S T x y := fun x y => mul_le_mul_of_nonneg_right (by linarith) (W0 x y)
  have low : ∀ x y, 7 / 8 * rest Y S T x y ≤ Z x y := fun x y => by linarith [(abs_le.1 (hZ x y)).1, d8 x y]
  have up : ∀ x y, Z x y ≤ 2 * rest Y S T x y := fun x y => by linarith [(abs_le.1 (hZ x y)).2, d8 x y, W0 x y]
  have Z0 : ∀ x y, rest Y S T x y = 0 → Z x y = 0 := fun x y h => by have a1 := low x y; have a2 := up x y; rw [h] at a1 a2; linarith
  have ZS : ∀ x ∈ S, ∀ y, Z x y = 0 := fun x hx y => Z0 x y (if_neg fun h => h.1 hx)
  have ZT : ∀ y ∈ T, ∀ x, Z x y = 0 := fun y hy x => Z0 x y (if_neg fun h => h.2 hy)
  have on : ∀ (x : {x // x ∉ S}) (y : {y // y ∉ T}), rest Y S T x y = Y x y := fun x y => if_pos ⟨x.2, y.2⟩
  -- energies of functions on the remaining places
  have EZ : ∀ f : α ⊕ β → ℝ, En (fun (x : {x // x ∉ S}) (y : {y // y ∉ T}) => Z x y) (Sum.elim (fun x => f (.inl x)) fun y => f (.inr y)) = En Z f := fun f => by
    unfold En
    rw [← sum_out S fun x hx => sum_eq_zero fun y _ => by rw [ZS x hx]; ring]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_out T fun y hy => by rw [ZT y hy]; ring]
    rfl
  have big : ∀ f : α ⊕ β → ℝ, (∀ z ∈ gone S T, f z = 0) → ∑ z, f z = 0 → En Y f ≤ 2 * En Z f := fun f hf f0 => by
    have a1 := En_core Y0 (by linarith) hL hf f0
    have a2 := En_mono low f
    rw [En_smul] at a2
    have a3 := En_nonneg W0 f
    linarith
  refine ⟨fun x y => Z x y, fun x y => ?_, ⟨⟨⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩, fun g => ?_, ?_, fun C hC S' T' hS' hT' => ?_⟩, fun x y hxy => ?_⟩,
    fun f f1 f2 f0 => ?_⟩
  · have := hZ x y
    rw [on] at this
    refine this.trans (le_of_eq ?_)
    rw [hδ]; ring
  · exact (mul_nonneg (by norm_num) (W0 _ _)).trans (low x y)
  · rw [sum_out T fun y hy => ZT y hy x]; exact Zr x x.2
  · rw [sum_out S (φ := fun x => Z x y) fun x hx => ZS x hx y]; exact Zc y y.2
  · -- the gap
    obtain ⟨m, hm⟩ : ∃ m : ℝ, ∑ z, (g z - m) = 0 := by
      rcases isEmpty_or_nonempty ({x // x ∉ S} ⊕ {y // y ∉ T}) with he | he
      · exact ⟨0, by simp⟩
      · refine ⟨(∑ z, g z) / Fintype.card ({x // x ∉ S} ⊕ {y // y ∉ T}), ?_⟩
        have : (Fintype.card ({x // x ∉ S} ⊕ {y // y ∉ T}) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
    refine ⟨m, ?_⟩
    set f : α ⊕ β → ℝ := Sum.elim (fun x => if c : x ∉ S then g (.inl ⟨x, c⟩) - m else 0) (fun y => if c : y ∉ T then g (.inr ⟨y, c⟩) - m else 0) with hf
    have fl : ∀ x : {x // x ∉ S}, f (.inl x) = g (.inl x) - m := fun x => dif_pos x.2
    have fr : ∀ y : {y // y ∉ T}, f (.inr y) = g (.inr y) - m := fun y => dif_pos y.2
    have fS : ∀ x ∈ S, f (.inl x) = 0 := fun x hx => dif_neg (not_not.2 hx)
    have fT : ∀ y ∈ T, f (.inr y) = 0 := fun y hy => dif_neg (not_not.2 hy)
    have tr : ∀ ψ : ℝ → ℝ, ψ 0 = 0 → ∑ z, ψ (f z) = ∑ z, ψ (g z - m) := fun ψ hψ => by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_out S (φ := fun x => ψ (f (.inl x))) fun x hx => by rw [fS x hx, hψ],
        ← sum_out T (φ := fun y => ψ (f (.inr y))) fun y hy => by rw [fT y hy, hψ]]
      simp only [fl, fr]
    have f0 : ∑ z, f z = 0 := (tr (fun r => r) rfl).trans hm
    have a1 := big f (fun z hz => by
      rcases z with x | y
      · exact fS x (mem_gone_inl.1 hz)
      · exact fT y (mem_gone_inr.1 hz)) f0
    have a2 := hY.centred n1 f0
    rw [tr (fun r => r ^ 2) (by norm_num)] at a2
    have a3 : En Z f = En (fun (x : {x // x ∉ S}) (y : {y // y ∉ T}) => Z x y) g := by
      rw [← EZ f]
      have : (Sum.elim (fun x : {x // x ∉ S} => f (.inl x)) fun y : {y // y ∉ T} => f (.inr y)) = fun z => g z - m := by
        funext z; rcases z with x | y; exacts [fl x, fr y]
      rw [this, En_shift]
    rw [a3] at a1
    have E0 : 0 ≤ En (fun (x : {x // x ∉ S}) (y : {y // y ∉ T}) => Z x y) g :=
      En_nonneg (M := fun (x : {x // x ∉ S}) (y : {y // y ∉ T}) => Z x y) (fun x y => (mul_nonneg (by norm_num) (W0 _ _)).trans (low x y)) g
    have a4 : ∑ z, (g z - m) ^ 2 ≤ (n : ℝ) ^ B * (2 * En (fun (x : {x // x ∉ S}) (y : {y // y ∉ T}) => Z x y) g) :=
      a2.trans (mul_le_mul_of_nonneg_left a1 (pp B).le)
    refine (mul_le_mul_of_nonneg_left a4 (pp _).le).trans ?_
    rw [← mul_assoc, rpow_mul_rpow n1, show -(B + 1) + B = -1 by ring, Real.rpow_neg_one]
    have a5 : (n : ℝ)⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ r0]; linarith
    calc (n : ℝ)⁻¹ * (2 * En (fun (x : {x // x ∉ S}) (y : {y // y ∉ T}) => Z x y) g) = (n : ℝ)⁻¹ * 2 * En (fun (x : {x // x ∉ S}) (y : {y // y ∉ T}) => Z x y) g := by ring
      _ ≤ _ := mul_le_of_le_one_left E0 a5
  · refine le_trans ?_ hY.size
    refine Nat.cast_le.2 ?_
    rw [Fintype.card_sum, Fintype.card_sum]
    exact Nat.add_le_add (Fintype.card_subtype_le _) (Fintype.card_subtype_le _)
  · have a1 := hY.dispersion C hC (S'.map (Function.Embedding.subtype _)) (T'.map (Function.Embedding.subtype _)) (by rw [card_map]; exact hS') (by rw [card_map]; exact hT')
    have a2 := localNorm_dom (V := Z) (V₂ := fun _ _ => 0) (b₂ := 0) (c := 2) a1 (fun f k => by simp) (pp _).le le_rfl zero_le_two
      (fun x y => (mul_nonneg (by norm_num) (W0 _ _)).trans (low x y)) fun x y => by
        rw [add_zero]; exact (up x y).trans (mul_le_mul_of_nonneg_left (rest_le Y0 S T x y) zero_le_two)
    have a3 := localNorm_subtype a2
    intro f k
    refine (a3 f k).trans ?_
    have a4 : 2 * ((n : ℝ) ^ (-a) + 0) ≤ (n : ℝ) ^ (-(a / 2)) := by
      rw [add_zero, show -(a / 2) = a / 2 + -a by ring, ← rpow_mul_rpow n1]
      exact mul_le_mul_of_nonneg_right h3 (pp _).le
    have := pow_le_pow_left₀ (by have := pp (-a); linarith) a4 2
    gcongr
  · have a1 := low x y
    rw [on] at a1
    have ne : Y x y ≠ 0 := fun c => hxy (Z0 x y (by rw [on]; exact c))
    have a2 := hY.floor _ _ ne
    rw [neg_add, Real.rpow_add r0, Real.rpow_neg_one]
    have a3 : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos r2
    have a4 := mul_le_mul a2 a3 (inv_nonneg.2 r0.le) ((pp _).le.trans a2)
    linarith [Y0 x y]
  · rw [EZ f]
    refine big f (fun z hz => ?_) f0
    rcases z with x | y
    · exact f1 x (mem_gone_inl.1 hz)
    · exact f2 y (mem_gone_inr.1 hz)

end

end Decomp.Thin
