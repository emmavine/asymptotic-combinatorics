module

public import SteinerMaxima.Equations.Basic

@[expose] public section

/-! Expanding the two lines into words on the original fields. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices

namespace Equations

variable {n : ℕ}
variable {t : Table n} {u : Phase n}

lemma stream_sum {ι : Type*} (s : Finset ι) (G : ι → Stream n) (b : ℕ) :
    (∑ i ∈ s, G i) b = ∑ i ∈ s, G i b := by
  exact Finset.sum_apply _ _ _

lemma field_sum {ι : Type*} (s : Finset ι) (G : ι → Field n) (H S : Site n) :
    (∑ i ∈ s, G i) H S = ∑ i ∈ s, G i H S := by
  simp only [Shift.Field, Site, Finset.sum_apply]

lemma apply_line (X : Fin n → Op n) (op : Fin n → Module.End ℂ (Field n))
    (h : ∀ x (F : Stream n) b, X x F b = op x (F (b+1)))
    (t : Table n) (F : Stream n) (b : ℕ) :
    line t X F b =
      ∑ x, ∑ y, ∑ a, t x y a • act op (row x y a) (F (b+len a)) := by
  simp only [line_sum, LinearMap.sum_apply, stream_sum, field_sum, LinearMap.smul_apply, Pi.smul_apply,
    word_apply X op h]
  rfl

lemma W_apply (t : Table n) (F : Stream n) (b : ℕ) :
    W t F b = ∑ x, ∑ y, ∑ a, t x y a • act N (row x y a) (F (b+len a)) :=
  apply_line Z N Z_apply t F b

lemma W_apply_D (h : Centered u t) (F : Stream n) (b : ℕ) :
    W t F b = ∑ x, ∑ y, ∑ a, t x y a • act (D u) (row x y a) (F (b+len a)) := by
  rw [W_eq h, apply_line _ _ (weighted_apply u)]

lemma apply_anchor (X : Fin n → Op n) (op : Fin n → Module.End ℂ (Field n))
    (h : ∀ x (F : Stream n) b, X x F b = op x (F (b+1)))
    (t : Table n) (F : Stream n) (b : ℕ) (x : Fin n) :
    anchored t X x F (b+1) =
      ∑ y, ∑ a, ((len a:ℂ) * t x y a) • act op (y :: suffix a) (F (b+len a)) := by
  simp only [anchored_sum, LinearMap.sum_apply, stream_sum, field_sum, LinearMap.smul_apply,
    Pi.smul_apply, word_apply X op h]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro a _
  rw [show b + 1 + (y :: suffix a).length = b + len a by
    simp only [len, List.length_cons]; omega]

lemma V_apply (t : Table n) (F : Stream n) (b : ℕ) (H S : Site n)
    (x : Fin n) (hh : x ∉ H) (hs : x ∈ S) :
    V t x F b H S =
      ∑ y, ∑ a, (len a:ℂ) * t x y a * act N (y :: suffix a) (F (b+len a)) (insert x H) (S.erase x) := by
  simp only [V, J, Module.End.mul_apply, M_apply, if_pos hs, Z_apply, N_apply, if_neg hh,
    apply_anchor _ _ Z_apply, stream_sum, field_sum, Pi.smul_apply, smul_eq_mul]

lemma V_apply_D (h : Centered u t) (F : Stream n) (b : ℕ) (H S : Site n)
    (x : Fin n) (hh : x ∉ H) (hs : x ∈ S) :
    V t x F b H S =
      pinRow u t (fun a => F (b+len a)) (insert x H) (S.erase x) x := by
  simp only [V_eq h, J, Module.End.mul_apply, M_apply, if_pos hs, Z_apply, N_apply, if_neg hh,
    apply_anchor _ _ (weighted_apply u), stream_sum, field_sum, Pi.smul_apply, smul_eq_mul, pinRow]

end Equations

end

end SteinerMaxima
