module

public import BlockLaws.Balance.Statement
public import BlockLaws.Core

@[expose] public section

namespace BlockLaws.Balance

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {A : Array3 n 1} {r : ℕ}

theorem incidence_simple {L : Square n} (h : Latin L) : Simple (incidence L) 1 := by
  refine ⟨h.lines,fun x y z => ?_⟩
  by_cases hx : L x y = z <;> simp [incidence,hx]

theorem Simple.bit (h : Simple A r) (x y z : Fin n) (d : Fin 1) :
    A x y z d = 0 ∨ A x y z d = 1 := by
  rw [Subsingleton.elim d 0]
  exact h.2 x y z

theorem Simple.weight (h : Simple A r) (x y z : Fin n) :
    BlockLaws.weight (A x y z) = (A x y z 0:ℝ) := by
  rw [BlockLaws.weight,Fintype.sum_unique]
  change |(A x y z 0:ℝ)| = _
  rcases h.2 x y z with hx|hx <;> simp [hx]

theorem Simple.bound (h : Simple A r) : Bounded A r := by
  refine ⟨fun y z => ?_,fun x z => ?_,fun x y => ?_⟩ <;> simp only [h.weight]
  · exact le_of_eq (by exact_mod_cast h.1.1 y z 0)
  · exact le_of_eq (by exact_mod_cast h.1.2.1 x z 0)
  · exact le_of_eq (by exact_mod_cast h.1.2.2 x y 0)

theorem Simple.total (h : Simple A r) (d : Fin 1) :
    ∑ x, ∑ y, ∑ z, (A x y z d:ℝ) = (n:ℝ)^2*r := by
  have hh (x y : Fin n) : ∑ z, (A x y z d:ℝ) = r := by
    exact_mod_cast h.1.2.2 x y d
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem Simple.gram_eq (h : Simple A r) (hn : 0 < n) :
    gram A = fun _ _ => (r:ℝ) := by
  funext d e
  have hm (x y z : Fin n) :
      (A x y z d:ℝ)*A x y z e = (A x y z d:ℝ) := by
    rw [Subsingleton.elim e d]
    rcases h.bit x y z d with hx|hx <;> simp [hx]
  simp only [gram,hm,h.total]
  field_simp

theorem Simple.gen (h : Simple A r) (hr : 1 ≤ r) : Generates A r 1 := by
  intro d
  refine ⟨1,fun _ _ => 1,fun _ => 1,?_,?_,?_⟩
  · intro _
    have hh (x y z : Fin n) :
        (if A x y z = (fun _ => 1) then (1:ℝ) else 0) = (A x y z 0:ℝ) := by
      have he : A x y z = (fun _ => 1) ↔ A x y z 0 = 1 :=
        ⟨fun H => congrFun H 0,fun H => funext (fun b => by rw [Subsingleton.elim b 0,H])⟩
      rcases h.2 x y z with hx|hx <;> simp [he,hx]
    simp only [occurrences,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,hh,
      h.total,one_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hr)
  · simp
    exact hr
  · intro e
    simp [Subsingleton.elim d e]

theorem simple_bound : SimpleBound := by
  intro r hr
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C,hC,N,hN,hU⟩ := universality 1 zero_lt_one r 1 hr' zero_lt_one
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn i j k s t u hs ht hu A B ha hb
  exact hU n hn s t u hs ht hu A B _ ha.bound ha.1 (ha.gen hr) hb.bound hb.1 (hb.gen hr)
    ((ha.gram_eq (hN.trans hn)).trans (hb.gram_eq (hN.trans hn)).symm)

end
end BlockLaws.Balance
