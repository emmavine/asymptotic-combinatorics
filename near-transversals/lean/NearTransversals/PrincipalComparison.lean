module

public import NearTransversals.PrincipalRate
public import NearTransversals.CoeffRecurrence

@[expose] public section

/-! Transfer of the error estimate from independent labelled triples to principal coefficients. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {B X Ω : Type*} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Fintype Ω]

structure RowSource (n : ℕ) (p : Ω → ℝ) (A : Ω → Finset (B × X)) (a b : ℝ) : Prop where
  blocks : Fintype.card B ≤ 3
  alphabet : Fintype.card (B × X) ≤ 3*n
  nonneg : ∀ v, 0 ≤ p v
  law : ∀ R : ℝ, 0 < R → Law n R 3 (push p A)
  main : SupportLaw n a b (push p A)

def wordMean (n : ℕ) (p : Ω → ℝ) (A : Ω → Finset (B × X)) (j : ℕ) :=
  ∑ v : Fin j → Ω, ((∏ i, p (v i):ℝ):ℂ) * blockWord n (fun _ => 1) (counts (A ∘ v))

def wordSum (n : ℕ) (p : Ω → ℝ) (A : Ω → Finset (B × X)) (k J : ℕ) :=
  ∑ j ∈ range (k+1), if j ≤ J then (k.choose j:ℂ)*wordMean n p A j else 0

variable {n k j J : ℕ} {a b α ε : ℝ} {p : Ω → ℝ} {A : Ω → Finset (B × X)} {s : Savings}

theorem probe_push (p : Ω → ℝ) (A : Ω → Finset (B × X)) (j : ℕ) :
    probeSum id (push p A) j =
      ∑ v : Fin j → Ω, ((∏ i, p (v i):ℝ):ℂ) * principalValue (A ∘ v) := by
  simp only [probeSum,draw,push,Fintype.prod_sum,Complex.ofReal_sum,sum_mul,id_eq]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single (A ∘ v)]
  · simp
  · intro S _ hS
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hS
    rw [prod_eq_zero (mem_univ i) (if_neg (Ne.symm hi)),Complex.ofReal_zero,zero_mul]
  · simp

theorem wordMean_zero (n : ℕ) (p : Ω → ℝ) (A : Ω → Finset (B × X)) :
    wordMean n p A 0 = 1 := by
  have hh (v : Fin 0 → Ω) (i : B) : slice (counts (A ∘ v)) i = fun _ => 0 := by
    funext x
    simp [slice,counts,Reveal.multiplicity,owners]
  simp [wordMean,blockWord,hh,Words.projected_empty,slice]

theorem RowSource.compare (h : RowSource n p A a b) (hs : s.Fits α ε) (he : 0 ≤ ε)
    (hj : j ≤ k) (hk : k ≤ n) (ht : (j:ℝ) ≤ 3*α*n) :
    ‖(k.choose j:ℂ) * wordMean n p A j - coeff (push p A) k j‖ ≤
      144*s.overhead/n * (1/2)^j := by
  have ho := s.overhead_pos
  by_cases hz : j = 0
  · subst j
    rw [wordMean_zero,coeff_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,sub_self,norm_zero]
    positivity
  have hb := hs.zero_budget h.main.single.pos (Nat.pos_of_ne_zero hz) ht he h.alphabet
  have hl := h.law (s.rate j) (zero_lt_one.trans_le (s.rate_one j))
  rw [coeff,observed,probe_push,← mul_sub,norm_mul,Complex.norm_natCast,wordMean,← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun v _ => ?_)) (Nat.cast_nonneg _)) (principal_rate p A h.blocks hl hb hj hk)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (prod_nonneg fun i _ => h.nonneg _)]

end

end NearTransversals.Reveal
