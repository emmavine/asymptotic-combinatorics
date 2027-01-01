module

public import SpectralFactors.Tiles.Pack

@[expose] public section

/-! Rounding desired block sizes with a prescribed integral sum. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Tiles

variable {V : Type} {A S T : Finset V} {B k : ℕ}

lemma round_sum {I : Type} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = (k:ℝ)) :
    ∃ r : I → ℕ, ∑ i, r i = k ∧ ∀ i, |(r i : ℝ) - p i| ≤ 1 := by
  let f (i : I) := ⌊p i⌋₊
  have hl (i : I) : (f i : ℝ) ≤ p i := Nat.floor_le (hp i)
  have hu (i : I) : p i ≤ (f i : ℝ) + 1 := (Nat.lt_floor_add_one (p i)).le
  have hl' : ∑ i, f i ≤ k := by
    have hh := sum_le_sum (s:=univ) (fun i _ => hl i)
    rw [hs] at hh
    exact_mod_cast hh
  have hu' : k ≤ ∑ i, f i + (univ : Finset I).card := by
    have hh := sum_le_sum (s:=univ) (fun i _ => hu i)
    rw [hs,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
    exact_mod_cast hh
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq
    (show k - ∑ i, f i ≤ (univ : Finset I).card by omega)
  refine ⟨fun i => f i + if i ∈ T then 1 else 0,?_,?_⟩
  · rw [sum_add_distrib,← sum_filter]
    simp [ht, Nat.add_sub_of_le hl']
  · intro i
    by_cases h : i ∈ T <;> simp only [h, if_true, if_false, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, abs_le] <;> constructor <;> linarith [hl i,hu i]

namespace Layout

variable [Fintype V] (L : Layout A B)

lemma sum_tiles {R : Type} [AddCommMonoid R] (p : V → R) :
    (∑ i : L.tiles, ∑ x ∈ i.val, p x) = ∑ x, p x := by
  have h := Finset.sum_fiberwise univ L.key p
  simp_rw [L.fiber] at h
  exact h

structure Quota (p : V → ℝ) (k : ℕ) where
  value : L.tiles → ℕ
  total : ∑ i, value i = k
  close : ∀ i, |(value i : ℝ) - ∑ x ∈ i.val, p x| ≤ 1
  bound : ∀ i, value i ≤ i.val.card

theorem quota (p : V → ℝ) {η : ℝ} (hB : 1 ≤ η*B) (hη : 0 ≤ η)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1-η) (hs : ∑ x, p x = (k:ℝ)) :
    Nonempty (L.Quota p k) := by
  obtain ⟨q,hq,hc⟩ := round_sum (fun i : L.tiles => ∑ x ∈ i.val, p x)
    (fun _ => sum_nonneg (fun x _ => (hp x).1)) ((L.sum_tiles p).trans hs)
  refine ⟨⟨q,hq,hc,?_⟩⟩
  intro i
  have hu := sum_le_sum (s:=i.val) (fun x _ => (hp x).2)
  rw [sum_const,nsmul_eq_mul] at hu
  have hn := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (L.bounds i).1) hη
  have hh : (q i : ℝ) ≤ i.val.card := by
    linarith only [hu,hn,hB,(abs_le.mp (hc i)).2]
  exact_mod_cast hh

end Layout

end Tiles

end

end SpectralFactors
