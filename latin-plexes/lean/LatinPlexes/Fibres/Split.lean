module

public import LatinPlexes.Fibres.Diagonal

@[expose] public section

/-! Small fibres, doubled cells and recovery of simple projections. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot Tensor

namespace Fibres

variable {n r k : ℕ} {L : Square n} {D : Finset (Entry (r*n))}

def Small (D : Finset (Entry (r*n))) : Prop := ∀ c : Cell n, (fibre D c).card ≤ 2

def doubles (D : Finset (Entry (r*n))) : ℕ :=
  (univ.filter fun c : Cell n => (fibre D c).card = 2).card

theorem single_iff :
    Set.InjOn cell (↑D : Set (Entry (r*n))) ↔ ∀ c : Cell n, (fibre D c).card ≤ 1 := by
  constructor
  · intro h c
    refine card_le_one.mpr (fun x hx y hy => ?_)
    obtain ⟨hx,hxc⟩ := mem_filter.mp hx
    obtain ⟨hy,hyc⟩ := mem_filter.mp hy
    exact h hx hy (hxc.trans hyc.symm)
  · intro h x hx y hy he
    exact card_le_one.mp (h (cell y)) x (mem_filter.mpr ⟨hx,he⟩)
      y (mem_filter.mpr ⟨hy,rfl⟩)

theorem clean_iff :
    Set.InjOn cell (↑D : Set (Entry (r*n))) ↔ Small D ∧ doubles D = 0 := by
  rw [single_iff]
  constructor
  · intro h
    refine ⟨fun c => le_trans (h c) (by decide),card_eq_zero.mpr ?_⟩
    exact filter_eq_empty_iff.mpr fun c _ => (Nat.lt_succ_of_le (h c)).ne
  · rintro ⟨h,hz⟩ c
    have hc : (fibre D c).card ≠ 2 :=
      filter_eq_empty_iff.mp (card_eq_zero.mp hz) (mem_univ c)
    have hle := h c
    omega

def product (t : ℝ) (D : Finset (Entry (r*n))) : ℝ := ∏ c : Cell n, block t (fibre D c)

@[simp] theorem product_zero (D : Finset (Entry (r*n))) : product 0 D = 1 := by
  simp [product]

theorem product_small (h : Small D) (t : ℝ) :
    product t D = (1-t^2)^doubles D := prod_small _ h

theorem product_nonneg (hr : 1 ≤ r) (h : D ∈ lifted L r k) {t : ℝ}
    (ht : |t| < radius r) : 0 ≤ product t D :=
  prod_nonneg fun c _ => Pivot.nonneg (free h c) hr ht

theorem change_sign (hr : 1 ≤ r) (h : D ∈ lifted L r k) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < radius r) : product t D ≤ product (-t) D :=
  Pivot.prod_mono ht _ fun c => Pivot.nonneg (free h c) hr (by rwa [abs_of_nonneg ht])

theorem change_large (hr : 1 ≤ r) (h : D ∈ lifted L r k) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < radius r) (hs : ¬Small D) :
    (1+16*t^3) * product t D ≤ product (-t) D := by
  unfold Small at hs
  push Not at hs
  obtain ⟨c,hc⟩ := hs
  exact Pivot.prod_large ht _ (fun j => Pivot.nonneg (free h j) hr (by rwa [abs_of_nonneg ht])) c hc

end Fibres

end

end LatinPlexes
