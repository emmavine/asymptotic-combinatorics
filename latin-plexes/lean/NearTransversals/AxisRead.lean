module

public import NearTransversals.MonomialRead

@[expose] public section

/-! Completing a retained word by powers of a linear form along the axis. -/

namespace NearTransversals

open Contour Finset Moments
open scoped ComplexConjugate Classical

noncomputable section

variable {n : ℕ}

def axial (a z : Plane n) := ∑ x, (conj (a x)/n) * letter z x

def completeWord (a : Plane n) (t : Multiset (Fin n)) (m : ℕ) (z : Plane n) :=
  letters t z * axial a z ^ m

theorem axial_poly (a : Plane n) : Contour.Poly (axial a) := by
  unfold axial letter
  apply Contour.Poly.sum
  exact fun _ _ => (Contour.Poly.const _).mul ((Contour.Poly.const _).mul (Contour.Poly.coord _))

theorem completeWord_poly (a : Plane n) (t : Multiset (Fin n)) (m : ℕ) :
    Contour.Poly (completeWord a t m) := (letters_poly t).mul ((axial_poly a).pow m)

theorem read_next (a : Plane n) (t : Multiset (Fin n)) (m : ℕ) :
    reading (completeWord a t (m+1)) =
      ∑ x, (conj (a x)/n) * reading (completeWord a (x ::ₘ t) m) := by
  rw [← reading_sum _ _ _ (fun x _ => completeWord_poly a (x ::ₘ t) m)]
  congr 1
  funext z
  simp only [completeWord,letters_cons,pow_succ,axial,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem complete_sum (a : Plane n) (t : Multiset (Fin n)) (h : t.Nodup)
    (ht : Multiset.card t < n) :
    ∑ x, (conj (a x)/n) * (if (x ::ₘ t).Nodup then
      weight n (Multiset.card (x ::ₘ t)) * ∏ y ∈ univ \ (x ::ₘ t).toFinset, conj (a y)
      else 0) = weight n (Multiset.card t) * ∏ y ∈ univ \ t.toFinset, conj (a y) := by
  let S := (univ : Finset (Fin n)) \ t.toFinset
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt ht).ne'
  have hc : (S.card:ℂ) = n - (Multiset.card t:ℂ) := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin,Multiset.toFinset_card_of_nodup h,Nat.cast_sub ht.le]
  trans ∑ _x ∈ S, (weight n (Multiset.card t+1)/n) * ∏ y ∈ S, conj (a y)
  · refine (sum_subset (subset_univ S) ?_).symm.trans ?_
    · intro x _ hx
      have hh : x ∈ t := by simpa [S] using hx
      simp [hh]
    refine sum_congr rfl fun x hx => ?_
    have hh : x ∉ t := by simpa [S] using hx
    rw [if_pos (Multiset.nodup_cons.mpr ⟨hh,h⟩),Multiset.card_cons,
      Multiset.toFinset_cons,sdiff_insert,← mul_prod_erase S (fun y => conj (a y)) hx]
    dsimp [S]
    ring
  · rw [sum_const,nsmul_eq_mul,hc,← mul_assoc,← mul_div_assoc,weight_step ht,
      mul_div_cancel_left₀ _ hn]

theorem read_complete (a : Plane n) (t : Multiset (Fin n)) (m : ℕ)
    (ht : Multiset.card t + m = n) :
    reading (completeWord a t m) = if t.Nodup then
      weight n (Multiset.card t) * ∏ y ∈ univ \ t.toFinset, conj (a y) else 0 := by
  induction m generalizing t with
  | zero =>
    have he : Multiset.card t = n := by omega
    rw [show completeWord a t 0 = letters t by ext; simp [completeWord],reading_letters _ he]
    by_cases h : t.Nodup
    · have hh : t.toFinset = univ := eq_univ_of_card _
        (by rw [Multiset.toFinset_card_of_nodup h,he,Fintype.card_fin])
      simp [hh,h,he]
    · simp [h]
  | succ m ih =>
    rw [read_next]
    have hu (x : Fin n) : Multiset.card (x ::ₘ t) + m = n := by rw [Multiset.card_cons]; omega
    simp only [ih _ (hu _)]
    by_cases h : t.Nodup
    · rw [if_pos h]
      exact complete_sum a t h (by omega)
    · simp [h]

theorem read_retained {ι : Type*} (a : Plane n) (s : Finset ι) (f : ι → Fin n)
    (hs : s.card ≤ n) :
    reading (fun z => (∏ i ∈ s, letter z (f i)) * axial a z^(n-s.card)) =
      if Set.InjOn f (s : Set ι) then
        weight n s.card * ∏ x ∈ univ \ s.image f, conj (a x) else 0 := by
  have he (z : Plane n) : (∏ i ∈ s, letter z (f i)) = letters (s.val.map f) z := by
    rw [letters,Multiset.map_map]
    rfl
  have ht : (s.val.map f).toFinset = s.image f := by ext; simp
  simp only [he]
  have hc : Multiset.card (s.val.map f) = s.card := Multiset.card_map _ _
  change reading (completeWord a (s.val.map f) (n-s.card)) = _
  simpa only [hc,ht,nodup_map_iff_injOn] using
    read_complete a (s.val.map f) (n-s.card) (by omega)

end

end NearTransversals
