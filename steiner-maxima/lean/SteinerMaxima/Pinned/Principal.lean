module

public import SteinerMaxima.Pinned.Capture

@[expose] public section

/-! A possible principal term after introducing new marks. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed

namespace Pinned

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z p q : Fin n} {a : Tail n}

structure Resolved (t : Table n) (F G : Field n) (L : ℕ) (R : ℝ) : Prop where
  rn : 0 ≤ R
  many : ∀ H S : Site n, 4 ≤ S.card → H.card + S.card ≤ L → ‖F H S‖ ≤ R
  triple : ∀ H x y z, x ≠ y → x ≠ z → y ≠ z →
    x ∉ H → y ∉ H → z ∉ H → H.card + 3 ≤ L →
    ‖F H {x,y,z} - 6 * three t x y z * G (insert x (insert y (insert z H))) ∅‖ ≤ R

lemma many_enough (h : Small u F L C E) (g : ∀ I : Site n, I.card ≤ L → ‖G I ∅‖ ≤ C)
    (r : Resolved t F G L R) (ht : Sym3 (three t)) (hd : p ≠ q) (hp : p ∈ S) (hq : q ∈ S)
    (hs : Disjoint S H) (hc : Clear S (y :: suffix a)) (hl : H.card + S.card + 3 ≤ L) :
    ‖F H ((y :: suffix a).toFinset ∪ S)‖ ≤ R + 6 * C * onlyTwo t p q y a := by
  have hpq : ({p,q} : Site n) ⊆ S := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  have hcard : 2 ≤ S.card := (card_pair hd).symm.le.trans (card_le_card hpq)
  have he : ((y :: suffix a).toFinset ∪ S).card = (y :: suffix a).length + S.card := by
    rw [card_union_of_disjoint, List.toFinset_card_of_nodup hc.1]
    exact disjoint_left.mpr fun i hi => hc.2 i (List.mem_toFinset.mp hi)
  have hb := suffix_le a
  have hE := h.nonneg
  have ht' := onlyTwo_nonneg t p q y a
  by_cases hk : 4 ≤ ((y :: suffix a).toFinset ∪ S).card
  · simp only [List.length_cons] at he
    exact (r.many _ _ hk (by omega)).trans (le_add_of_nonneg_right (by positivity))
  simp only [List.length_cons] at he
  have hS : ({p,q} : Site n) = S :=
    eq_of_subset_of_card_le hpq (by rw [card_pair hd]; omega)
  have ha : a = none := by
    have h₀ : (suffix a).length = 0 := by omega
    rcases a with _|⟨z,w⟩
    · rfl
    simp [suffix] at h₀
  subst a
  have hx := disjoint_left.mp hs hp
  have hx' := disjoint_left.mp hs hq
  have hy := hc.split.1
  have hyp : y ≠ p := by rintro rfl; contradiction
  have hyq : y ≠ q := by rintro rfl; contradiction
  rw [← hS]
  simp only [suffix, List.toFinset_cons, List.toFinset_nil, insert_union, empty_union, onlyTwo, if_true]
  by_cases hh : y ∈ H
  · rw [h.compatible _ _ y hh (mem_insert_self _ _), norm_zero]
    have := r.rn
    positivity
  have hx₂ := r.triple H y p q hyp hyq hd hh hx hx' (by omega)
  rw [ht.swap y p, ht.tail p y q] at hx₂
  have hcard' : (insert y (insert p (insert q H))).card ≤ L := by
    have := card_insert_le y (insert p (insert q H))
    have := card_insert_le p (insert q H)
    have := card_insert_le q H
    omega
  refine (norm_split _ _).trans (add_le_add hx₂ ?_)
  rw [norm_mul, norm_mul, Complex.norm_ofNat, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g _ hcard') (by norm_num))
    (norm_nonneg _)

end Pinned

end

end SteinerMaxima
