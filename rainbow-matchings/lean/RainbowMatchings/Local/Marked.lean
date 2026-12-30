module

public import RainbowMatchings.Local.Packing

@[expose] public section

/-! Incidences of marked vertices and colours, with both orientations. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

lemma ordered_sum (f : Fin n → Fin n → ℝ)
    (hs : ∀ u v, f u v = f v u) (hd : ∀ u, f u u = 0) :
    2 * (∑ u, ∑ v, if u < v then f u v else 0) = ∑ u, ∑ v, f u v := by
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rcases lt_trichotomy u v with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, hd]
  · simp [h, not_lt.mpr h.le, hs v u]

lemma all_marks (h : Factorization s χ) (j : ℕ) (S : VSet n) (p : Tile n → ℝ)
    (hp : ∀ u v c, p (u,v,c) = p (v,u,c)) :
    2 * (∑ F ∈ packings s (j+1), (∑ e ∈ F, p e) * observe (vertices F) (W s χ F) S) =
      ∑ u, ∑ v, ∑ c, p (u,v,c) * (t s χ u v c * A u (A v (Z s χ j c)) S) := by
  let g (F : Family n) := observe (vertices F) (W s χ F) S
  have he (F : Family n) : (∑ e ∈ F, p e) * g F =
      ∑ e, if e ∈ F then p e * g F else 0 := by
    rw [sum_ite_mem, univ_inter, sum_mul]
  calc
    _ = 2 * ∑ e : Tile n, p e * (∑ F ∈ packings s (j+1) with e ∈ F, g F) := by
      change 2 * (∑ F ∈ packings s (j+1), (∑ e ∈ F, p e) * g F) = _
      congr 1
      simp_rw [he, sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
    _ = 2 * ∑ u, ∑ v, if u < v then
          ∑ c, p (u,v,c) * (t s χ u v c * A u (A v (Z s χ j c)) S) else 0 := by
      simp only [Fintype.sum_prod_type, g, sum_fixed]
      congr 1
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases huv : u < v <;> simp [huv]
    _ = _ := by
      apply ordered_sum
      · intro u v
        refine sum_congr rfl fun c _ => ?_
        rw [hp u v c, t_swap h u v c, AA_symm s χ j c u v]
      · intro u
        simp

variable {F : Family n} {j : ℕ}

lemma colour_mark (hf : F ∈ packings s j) (c : Fin n) :
    (∑ e ∈ F, if e.2.2 = c then (1:ℝ) else 0) = if c ∈ colours F then 1 else 0 := by
  by_cases hc : c ∈ colours F
  · rw [if_pos hc]
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    rw [sum_eq_single_of_mem e he]
    · simp
    · intro f hff hfe
      exact if_neg ((packing_iff.mp hf).2.2 hff he hfe).2
  · rw [if_neg hc]
    exact sum_eq_zero fun e he => if_neg fun h => hc (mem_image.mpr ⟨e,he,h⟩)

lemma vertex_mark (hf : F ∈ packings s j) (x : Fin n) :
    (∑ e ∈ F, if x ∈ ends e then (1:ℝ) else 0) = if x ∈ vertices F then 1 else 0 := by
  by_cases hx : x ∈ vertices F
  · rw [if_pos hx]
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    rw [sum_eq_single_of_mem e he]
    · simp [hx]
    · intro f hff hfe
      exact if_neg fun h => disjoint_left.mp ((packing_iff.mp hf).2.2 hff he hfe).1 h hx
  · rw [if_neg hx]
    exact sum_eq_zero fun e he => if_neg fun h => hx (mem_biUnion.mpr ⟨e,he,h⟩)

lemma Y_raw (h : Factorization s χ) (j : ℕ) (c : Fin n) (S : VSet n) :
    2 * Y s χ (j+1) c S = ∑ u, ∑ v, t s χ u v c * A u (A v (Z s χ j c)) S := by
  have he := all_marks h j S (fun e => if e.2.2 = c then 1 else 0) (by intros; rfl)
  refine Eq.trans ?_ (he.trans ?_)
  · unfold Y
    congr 1
    refine sum_congr rfl fun F hf => ?_
    rw [colour_mark hf]
    split <;> simp
  · simp [ite_mul]

lemma vertex_pair_sum (f : Fin n → Fin n → ℝ)
    (hs : ∀ u v, f u v = f v u) (hd : ∀ u, f u u = 0) (x : Fin n) :
    (∑ u, ∑ v, if x = u ∨ x = v then f u v else 0) = 2 * ∑ y, f x y := by
  calc
    _ = ∑ u, ∑ v, ((if x = u then f u v else 0) + if x = v then f u v else 0) := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases hu : x = u <;> by_cases hv : x = v
      · subst u; subst v; simp [hd]
      all_goals split_ifs <;> first | tauto | ring
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
        if_true, hs _ x, two_mul]

lemma X_raw (h : Factorization s χ) (j : ℕ) (x : Fin n) (S : VSet n) :
    X s χ (j+1) (insert x S) =
      ∑ y, ∑ c, t s χ x y c * A x (A y (Z s χ j c)) (insert x S) := by
  have he := all_marks h j (insert x S) (fun e => if x ∈ ends e then 1 else 0) (by
    intro u v c
    simp [ends, or_comm])
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  refine Eq.trans ?_ (he.trans ?_)
  · unfold X
    congr 1
    refine sum_congr rfl fun F hf => ?_
    rw [vertex_mark hf]
    by_cases hx : x ∈ vertices F <;> simp [hx, observe, insert_subset_iff]
  · simp only [ends, mem_insert, mem_singleton, ite_mul, one_mul, zero_mul,
      sum_ite_irrel, sum_const_zero]
    apply vertex_pair_sum
    · intro u v
      exact sum_congr rfl fun c _ => by rw [t_swap h u v c, AA_symm s χ j c u v]
    · intro u; simp

lemma count_Y (s : Fin n) (χ : Coloring n) (j : ℕ) :
    (∑ c, Y s χ j c ∅) = j * b s χ j := by
  unfold Y b
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun F hf => ?_
  have hi : Set.InjOn (fun e : Tile n => e.2.2) (F : Set (Tile n)) := by
    intro e he f hff hsame
    by_contra hne
    exact ((packing_iff.mp hf).2.2 he hff hne).2 hsame
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, colours, card_image_of_injOn hi,
    (packing_iff.mp hf).1]
  simp [observe, W]

lemma X_empty (s : Fin n) (χ : Coloring n) (j : ℕ) : X s χ j ∅ = b s χ j := by
  simp [X, observe, W, b]

lemma packs_zero (s : Fin n) : packings s 0 = {∅} := by
  simp [packings]

lemma b_zero (s : Fin n) (χ : Coloring n) : b s χ 0 = 1 := by
  simp [b, packs_zero]

lemma X_zero (s : Fin n) (χ : Coloring n) (S : VSet n) :
    X s χ 0 S = if S = ∅ then 1 else 0 := by
  simp [X, packs_zero, observe, vertices, W]

lemma Y_zero (s : Fin n) (χ : Coloring n) (c : Fin n) (S : VSet n) :
    Y s χ 0 c S = 0 := by
  simp [Y, packs_zero, colours]

end

end RainbowMatchings.Local
