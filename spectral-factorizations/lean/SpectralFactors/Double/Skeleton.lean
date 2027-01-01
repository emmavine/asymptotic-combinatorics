module

public import SpectralFactors.Double.Statement

@[expose] public section

/-! The two boundary comparisons and the two projections. -/

namespace SpectralFactors.Double

open Finset Real
open scoped Classical

noncomputable section

def Slices : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {d : ℕ}, Simple G → Regular G d →
  ∀ S : Finset (V × Bool), ∃ X I W : Finset V,
    I ⊆ W ∧ I.card + W.card = S.card ∧
    (cut G I).card + (cut G W).card ≤ (cut (copies G) S).card ∧
    2 * (G \ cut G X).card ≤ (cut (copies G) S).card +
      2 * (I.card * d + (univ \ W).card * d)

def TubeBoundary : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {U : Finset V},
    Simple G → Carried G U → ∀ S ⊆ U,
    (tube S ⊆ tube U) ∧ (tube S).card = 2 * S.card ∧
    (tube U).card - (tube S).card = 2 * (U \ S).card ∧
    (cut (copies G) (tube S)).card = 2 * (cut G S).card

def TransversalBoundary : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {U A : Finset V},
    Simple G → Carried G U → ∀ S ⊆ U,
    transversal S A ⊆ transversal U A ∧ (transversal S A).card = S.card ∧
    (transversal U A).card - (transversal S A).card = (U \ S).card ∧
    (cut (induced (copies G) (transversal U A)) (transversal S A)).card =
      (cut (cut G A) S).card

lemma expand_card {W : Type} {H : Edges W} {U S : Finset W} {b : ℝ}
    (h : Expands H U b) (hs : S ⊆ U) :
    b * (min S.card (U.card - S.card) : ℕ) ≤ (cut H S).card := by
  simpa only [card_sdiff_of_subset hs] using h S hs

lemma small_card {W : Type} [Fintype W] {S : Finset W}
    (h : S.card ≤ (univ \ S).card) : S.card + S.card ≤ Fintype.card W := by
  simpa only [card_sdiff_add_card_eq_card (subset_univ S),card_univ] using
    Nat.add_le_add_right h S.card

theorem descend_of_boundary (h : TubeBoundary) : Descent := by
  intro V _ G U b hs hu he S hS
  obtain ⟨hl,h₁,h₂,h₃⟩ := h hs hu S hS
  have hh := expand_card he hl
  rw [h₂,h₁,h₃,show min (2*S.card) (2*(U \ S).card) =
    2 * min S.card (U \ S).card by omega,Nat.cast_mul,Nat.cast_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith

theorem transfer_of_boundary (h : TransversalBoundary) : Transfer := by
  intro V _ G U A b hs hu he S hS
  obtain ⟨hl,h₁,h₂,h₃⟩ := h (A := A) hs hu S hS
  have hh := expand_card he hl
  rw [h₂,h₁,h₃] at hh
  exact hh

variable {V : Type} [Fintype V] {G : Edges V} {d : ℕ} {u : ℝ}

lemma lower_numeric {n s i w b e y : ℕ}
    (hu : 0 < u) (hu' : u ≤ 1) (hs : s ≤ n) (hi : i ≤ w) (ht : i + w = s)
    (h₁ : u*d/2 * (min i (n-i) : ℕ) + u*d/2 * (min w (n-w) : ℕ) ≤ (b:ℝ))
    (h₂ : 2*e ≤ b + 2*(i*d + (n-w)*d)) (h₃ : u*y ≤ (e:ℝ))
    (h₄ : n*d = 2*y) : u^2*d/8*s ≤ (b:ℝ) := by
  have hb : (0:ℝ) ≤ b := by positivity
  have hs' : (s:ℝ) ≤ n := by exact_mod_cast hs
  rw [min_eq_left (show i ≤ n-i by omega)] at h₁
  rcases le_total w (n-w) with hl | hr
  · rw [min_eq_left hl] at h₁
    rw [← ht,Nat.cast_add]
    have h := mul_le_mul_of_nonneg_left h₁ hu.le
    linarith only [h,hb,mul_le_of_le_one_left hb hu']
  rw [min_eq_right hr] at h₁
  have h₂' : (2:ℝ)*e ≤ b + 2*(i*d + ((n-w:ℕ):ℝ)*d) := by exact_mod_cast h₂
  have h₄' : (n:ℝ)*d = 2*y := by exact_mod_cast h₄
  have hn : u*(n*d) ≤ (b:ℝ) + 2*((i:ℝ)*d + ((n-w:ℕ):ℝ)*d) := by
    rw [h₄']
    linarith only [h₂',h₃]
  have hsn := mul_le_mul_of_nonneg_left hs' (show 0 ≤ u^2*d by positivity)
  linarith only [mul_le_mul_of_nonneg_left hn hu.le,h₁,hb,
    mul_le_of_le_one_left hb hu',hsn]

theorem lower_of_slices (h : Slices)
    (hcopy : ∀ {W : Type} {H : Edges W}, Simple H → Simple (copies H)) : LowerBound := by
  intro V _ G d u hs hr hu hu' he hn
  apply (expands_small (hcopy hs) (carried_univ _)).mpr
  intro S _ hS
  obtain ⟨X,I,W,hi,ht,h₁,h₂⟩ := h hs hr S
  have hc := small_card hS
  rw [Fintype.card_prod,Fintype.card_bool] at hc
  have hsmall : S.card ≤ Fintype.card V := by omega
  have hl := add_le_add (he I (subset_univ _)) (he W (subset_univ _))
  have hl' := hl.trans (show ((cut G I).card : ℝ) + (cut G W).card ≤
    (cut (copies G) S).card by exact_mod_cast h₁)
  have hy : u*G.card ≤ ((G \ cut G X).card : ℝ) :=
    (lt_of_not_ge (fun hh => hn ⟨X,hh⟩)).le
  rw [card_sdiff_of_subset (subset_univ I),card_sdiff_of_subset (subset_univ W),
    card_univ] at hl'
  rw [card_sdiff_of_subset (subset_univ W),card_univ] at h₂
  exact lower_numeric hu hu' hsmall (card_le_card hi) ht hl' h₂ hy (hs.size hr)
end

end SpectralFactors.Double
