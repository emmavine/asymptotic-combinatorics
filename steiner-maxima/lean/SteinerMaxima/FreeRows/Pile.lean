module

public import SteinerMaxima.FreeRows.Marginal

@[expose] public section

/-! Words without a singleton letter have small total mass. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace FreeRows

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R P : ℝ} {H : Site n}
  {l : List (Fin n)} {x y z w : Fin n} {a : Tail n}

def pile (x y : Fin n) (a : Tail n) : ℝ :=
  match a with
  | none => 0
  | some (z,none) => pairAt x x y z
  | some (z,some w) => pairAt x z y w + pairAt x y z w + pairAt x y w z

lemma pile_nonneg (x y : Fin n) (a : Tail n) : 0 ≤ pile x y a := by
  rcases a with _|⟨z, _|w⟩
  · exact le_rfl
  · exact pairAt_nonneg _ _ _ _
  · exact add_nonneg (add_nonneg (pairAt_nonneg _ _ _ _) (pairAt_nonneg _ _ _ _))
      (pairAt_nonneg _ _ _ _)

structure Piled (t : Table n) : Prop where
  three_eq : ∀ x, ‖three t x x x‖ ≤ 100000 / (n:ℝ)^2
  four_eq : ∀ x y, ‖four t x x y y‖ ≤ 100000 / (n:ℝ)^3

lemma pile_bound (ht : Sym4 (four t)) (hf : Piled t) (hn : 0 < n) :
    ∑ x, ∑ y, ∑ a, ‖t x y a‖ * pile x y a ≤ 400000 / (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have ha : ∑ x, ‖three t x x x‖ ≤ (n:ℝ)*(100000 / (n:ℝ)^2) := by
    simpa using sum_le_sum (s:=univ) (fun x _ => hf.three_eq x)
  have hb : ∑ x, ∑ y, ‖four t x x y y‖ ≤ (n:ℝ)*((n:ℝ)*(100000/(n:ℝ)^3)) := by
    simpa using sum_le_sum (s:=univ) (fun x _ =>
      sum_le_sum (s:=univ) (fun y _ => hf.four_eq x y))
  have he (x y : Fin n) : four t x y x y = four t x x y y := by rw [(ht.tail x).swap y x]
  have he' (x y : Fin n) : four t x y y x = four t x x y y := by
    rw [(ht.tail x).tail y y x, he]
  have eq :
      ∑ x, ∑ y, ∑ a, ‖t x y a‖ * pile x y a =
        ∑ x, ‖three t x x x‖ + 3 * ∑ x, ∑ y, ‖four t x x y y‖ := by
    simp only [Fintype.sum_option, Fintype.sum_prod_type, pile, pairAt, mul_add, mul_ite, mul_one,
      mul_zero, sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true,
      zero_add]
    have hh (x y : Fin n) : t x y (some (x, some y)) = t x x (some (y, some y)) := he x y
    have hh' (x y : Fin n) : t x y (some (y, some x)) = t x x (some (y, some y)) := he' x y
    have hq : (∑ x, ∑ y, ‖t x y (some (x, some y))‖) = ∑ x, ∑ y, ‖t x x (some (y, some y))‖ :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg norm (hh x y)
    have hq' : (∑ x, ∑ y, ‖t x y (some (y, some x))‖) = ∑ x, ∑ y, ‖t x x (some (y, some y))‖ :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg norm (hh' x y)
    simp only [four, three]
    rw [hq, hq']
    ring
  rw [eq]
  refine (add_le_add ha (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 3))).trans ?_
  exact le_of_eq (by field_simp; ring)

lemma single_or_pile (x y : Fin n) (a : Tail n) (ha : a ≠ none) :
    1 ≤ pile x y a ∨ ∃ z l, (row x y a).Perm (z::l) ∧ z ∉ l := by
  rcases a with _|⟨z, _|w⟩
  · exact (ha rfl).elim
  · change 1 ≤ pairAt x x y z ∨ ∃ r l, [x,y,z].Perm (r::l) ∧ r ∉ l
    by_cases h₁ : x ∉ [y,z]
    · exact .inr ⟨x, _, .refl _, h₁⟩
    by_cases h₂ : y ∉ [x,z]
    · exact .inr ⟨y, _, .swap y x [z], h₂⟩
    by_cases h₃ : z ∉ [x,y]
    · exact .inr ⟨z, _, ((List.Perm.swap z y []).cons x).trans (.swap z x _), h₃⟩
    left
    simp at h₁ h₂ h₃
    simp only [pairAt]
    split_ifs <;> grind
  · change 1 ≤ pairAt x z y w + pairAt x y z w + pairAt x y w z ∨
      ∃ r l, [x,y,z,w].Perm (r::l) ∧ r ∉ l
    by_cases h₁ : x ∉ [y,z,w]
    · exact .inr ⟨x, _, .refl _, h₁⟩
    by_cases h₂ : y ∉ [x,z,w]
    · exact .inr ⟨y, _, .swap y x [z,w], h₂⟩
    by_cases h₃ : z ∉ [x,y,w]
    · exact .inr ⟨z, _, ((List.Perm.swap z y [w]).cons x).trans (.swap z x _), h₃⟩
    by_cases h₄ : w ∉ [x,y,z]
    · exact .inr ⟨w, _, (((List.Perm.swap w z []).cons y).cons x).trans
        (((List.Perm.swap w y [z]).cons x).trans (.swap w x _)), h₄⟩
    left
    simp at h₁ h₂ h₃ h₄
    simp only [pairAt]
    split_ifs <;> first | norm_num; done | grind

end FreeRows

end

end SteinerMaxima
