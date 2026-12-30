module

public import SteinerMaxima.Rigid.Cost

@[expose] public section

/-! Counting unordered exceptions via the genuine law. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling SteinerMatchings.Signs NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]
  {s : H → Column n} {a : Fin n → G} {C : G}

theorem genuine_word {k : ℕ} (hn : k+1 ≤ n) {x : Word (k+1) n}
    (hi : Function.Injective x) (hx : unordered x ∈ E) :
    (n.descFactorial k:ℝ) * Laws.genuine (k+1) E x = 1 := by
  have hn' : 0 < (n.descFactorial k:ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ n))
  have hm : 0 < ((n-k:ℕ):ℝ) := by exact_mod_cast (show 0 < n-k by omega)
  change univ.image x ∈ E at hx
  rw [Laws.genuine,if_pos hi,Laws.completion,if_pos hi,if_pos hx,Nat.descFactorial_succ,
    Nat.cast_mul,show n+1-(k+1) = n-k by omega]
  field_simp

theorem error_count (h : Rigid.Scale d n δ) (he : IsDesign d E)
    (a : Fin n → G) (C : G)
    (hv : (n:ℝ)*av (Laws.genuine d E) (changed a C) ≤ 100000000*δ) :
    ((errors E a C).card:ℝ) ≤ 100000000*δ*(n:ℝ)^(d-2) := by
  let B := errors E a C
  let P := univ.filter (fun x : Word d n => unordered x ∈ B)
  have hc (A) (hA : A ∈ B) : A.card = d := he.1 _ (mem_filter.mp hA).1
  have hm : (B.card:ℝ) ≤ (P.card:ℝ) := by
    have hh := ordering_sum (fun _ : Fin n => (1:ℝ)) B hc
    simp only [prod_const_one,sum_const,nsmul_eq_mul,mul_one] at hh
    change (P.card:ℝ) = _ at hh
    rw [hh]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ d.factorial from Nat.factorial_pos d))
  let q := Laws.genuine d E
  have hp (x : Word d n) :
      (if x ∈ P then (1:ℝ) else 0) ≤ (n.descFactorial (d-1):ℝ)*(q x*changed a C x) := by
    by_cases hx : x ∈ P
    · have hB : unordered x ∈ B := (mem_filter.mp hx).2
      have hi : Function.Injective x := (unordered_card x).mp (hc _ hB)
      have hs : total a x ≠ C := by
        have ha : ∑ i ∈ univ.image x, a i ≠ C := (mem_filter.mp hB).2
        rwa [sum_image hi.injOn] at ha
      rw [if_pos hx,changed,if_pos hs,mul_one]
      have hd := h.lo
      cases d with
      | zero => omega
      | succ k =>
        exact (genuine_word h.dn hi (mem_filter.mp hB).1).ge
    · rw [if_neg hx]
      have hq : 0 ≤ q x := (h.law he).nonneg x
      unfold changed
      split <;> positivity
  have hh := sum_le_sum (s := univ) (fun x _ => hp x)
  rw [← sum_filter,show univ.filter (fun x => x ∈ P) = P from by ext; simp,
    sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
  change _ ≤ (n.descFactorial (d-1):ℝ)*av q (changed a C) at hh
  refine (hm.trans hh).trans ?_
  have hq : 0 ≤ av q (changed a C) := by
    refine av_nonneg (h.law he) fun x => ?_
    unfold changed
    split <;> norm_num
  have hd : (n.descFactorial (d-1):ℝ) ≤ (n:ℝ)^(d-1) := by
    exact_mod_cast Nat.descFactorial_le_pow n (d-1)
  refine (mul_le_mul_of_nonneg_right hd hq).trans ?_
  rw [show d-1 = d-2+1 by have := h.lo; omega,pow_succ,mul_assoc,mul_comm (100000000*δ)]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

end

end SteinerMaxima.Rigid
