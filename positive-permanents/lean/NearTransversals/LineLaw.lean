module

public import NearTransversals.Triples

@[expose] public section

/-! Marginals of positive row weights from axial line bounds. -/

namespace NearTransversals

open Finset Reveal
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {w : Array3 n} {p : Box n → ℝ}

structure LineLaw (p : Box n → ℝ) : Prop where
  pos : 0 < n
  nonneg : ∀ v, 0 ≤ p v
  line : ∀ i y z, ∑ x, p (put i x y z) ≤ 6/(n:ℝ)^2

theorem Polystochastic.lineLaw (h : Polystochastic w) (hn : 0 < n) :
    LineLaw (probability w) where
  pos := hn
  nonneg := h.prob_nonneg
  line i y z := by rw [h.prob_line]; gcongr; norm_num

theorem LineLaw.of_uniform (hn : 0 < n) (hp : ∀ v, 0 ≤ p v)
    (hu : ∀ v, p v ≤ 6/(n:ℝ)^3) : LineLaw p where
  pos := hn
  nonneg := hp
  line i y z := by
    refine (sum_le_sum (s := univ) (fun x _ => hu (put i x y z))).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn' : 0 < (n:ℝ) := by positivity
    field_simp

theorem LineLaw.total (h : LineLaw p) : ∑ v, p v ≤ 6 := by
  rw [box_sum_last 0]
  refine (sum_le_sum (fun y _ => sum_le_sum (fun z _ => h.line 0 y z))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast h.pos
  field_simp

theorem LineLaw.two_cyclic (h : LineLaw p) (i : Fin 3) (a b : Fin n) :
    ∑ v, p v * flag (v (i+1) = a ∧ v (i+2) = b) ≤ 6/(n:ℝ)^2 := by
  rw [box_sum_last i]
  simp only [put_second,put_third, ← sum_mul]
  simp only [flag,ite_and,mul_ite,mul_one,mul_zero]
  simp [h.line]

theorem LineLaw.two (h : LineLaw p) {i j : Fin 3} (hij : i ≠ j) (a b : Fin n) :
    ∑ v, p v * flag (v i = a ∧ v j = b) ≤ 6/(n:ℝ)^2 := by
  have hh : ∃ t : Fin 3, (i = t+1 ∧ j = t+2) ∨ (i = t+2 ∧ j = t+1) := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  obtain ⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := hh
  · exact h.two_cyclic t a b
  · simpa only [and_comm] using h.two_cyclic t b a

theorem LineLaw.one (h : LineLaw p) (i : Fin 3) (a : Fin n) :
    ∑ v, p v * flag (v i = a) ≤ 6/n := by
  have hne : i ≠ i+1 := by fin_cases i <;> decide
  have ht := sum_le_sum (s := univ) (fun b _ => h.two hne a b)
  rw [sum_comm] at ht
  have he (v : Box n) :
      ∑ b, p v * flag (v i = a ∧ v (i+1) = b) = p v * flag (v i = a) := by
    by_cases e : v i = a <;> simp [flag,e]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  refine ht.trans_eq ?_
  have hn' : 0 < (n:ℝ) := by exact_mod_cast h.pos
  field_simp

end

end NearTransversals
