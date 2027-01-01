module

public import PlexMaximum.Edits.PairLifts
public import ArrayPermanents.Main

@[expose] public section

/-! A restricted permanent bounds the number of simple lifts with two fixed entries. -/

namespace PlexMaximum.Edits

open Finset LatinPlexes LatinPlexes.Fibres
open NearTransversals (Entry Array3 raw putEquiv latinFactor)
open ArrayPermanents (expand)
open scoped Classical

noncomputable section

variable {m n r : ℕ} {L : Square n}

def restricted (T : Array3 m) (x y : Entry m) : ℝ :=
  ∑ S ∈ (ArrayPermanents.diagonals 3 m m).filter
    (fun S => putEquiv m 0 x ∈ S ∧ putEquiv m 0 y ∈ S), ∏ e ∈ S, raw T e

theorem cubic_scale (hm : 0 < m) : ArrayPermanents.scale 3 m = m * latinFactor m m := by
  have hp : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  simp only [ArrayPermanents.scale,latinFactor,NearTransversals.falling,Nat.descFactorial_self]
  norm_num
  field_simp

theorem restricted_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ m ≥ N, ∀ T : Array3 m,
    NearTransversals.Polystochastic T → ∀ x y, x ≠ y →
      restricted T x y ≤ C * T x.1 x.2.1 x.2.2 * T y.1 y.2.1 y.2.2 *
        (m * latinFactor m m) / (m:ℝ)^2 := by
  obtain ⟨C,hC,N,hN,h⟩ := ArrayPermanents.two_cells (d:=3) le_rfl
  refine ⟨C,hC,N,hN,?_⟩
  intro m hm T hT x y hxy
  have he := h m hm (raw T) (ArrayPermanents.raw_valid.mpr hT)
    (putEquiv m 0 x) (putEquiv m 0 y) ((putEquiv m 0).injective.ne hxy)
  rw [cubic_scale (by omega : 0 < m),show 3-2 = (1:ℕ) by decide,pow_one] at he
  exact he

theorem flat_valid (hr : 1 ≤ r) (hL : IsLatin L) :
    NearTransversals.Polystochastic (flat L r) := by
  let i : Fin r := ⟨0,hr⟩
  let A : Tensor.Pattern n r := fun _ => (i,i,i)
  have ht : |(0:ℝ)| < Pivot.radius r := by simpa using Pivot.radius_pos hr
  rw [← Tensor.at_zero L A]
  exact Tensor.stochastic hL ht A

theorem flat_entry {e : Entry (r*n)} (h : above L e) :
    flat L r e.1 e.2.1 e.2.2 = 1/(r:ℝ) := if_pos h

theorem flat_product {D : Finset (Entry (r*n))} (hd : D ∈ simple L r (r*n)) :
    ∏ e ∈ expand D, raw (flat L r) e = (1/(r:ℝ))^(r*n) := by
  obtain ⟨hc,_,ha⟩ := mem_lift.mp (mem_simple.mp hd).1
  unfold expand
  rw [prod_map]
  change (∏ e ∈ D, flat L r e.1 e.2.1 e.2.2) = _
  rw [prod_congr rfl (fun e he => flat_entry (ha e he)),prod_const,hc]

theorem pinned_le (hr : 1 ≤ r) (hL : IsLatin L) (x y : Entry (r*n)) :
    ((pinned L r x y).card : ℝ) * (1/(r:ℝ))^(r*n) ≤ restricted (flat L r) x y := by
  calc
    _ = ∑ _D ∈ pinned L r x y, (1/(r:ℝ))^(r*n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      unfold restricted
      have hi : Function.Injective (expand (n:=r*n)) := map_injective _
      refine sum_le_sum_of_injOn expand hi.injOn ?_ ?_ ?_
      · intro S hS
        obtain ⟨D,hd,rfl⟩ := mem_image.mp hS
        obtain ⟨hs,hx,hy⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨(ArrayPermanents.expand_mem _ _).mpr
          (mem_filter.mp (mem_simple.mp hs).1).1,
          mem_map.mpr ⟨x,hx,rfl⟩,mem_map.mpr ⟨y,hy,rfl⟩⟩
      · intro D hd
        exact (flat_product (mem_filter.mp hd).1).symm.le
      · intro S _ _
        exact prod_nonneg fun _ _ => (flat_valid hr hL).raw_nonneg _

end

end PlexMaximum.Edits

