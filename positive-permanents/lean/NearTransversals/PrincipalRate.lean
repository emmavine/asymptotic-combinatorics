module

public import NearTransversals.PrincipalError
public import NearTransversals.ScaleSums

@[expose] public section

/-! A summable majorant for the replacement error, uniformly in the chosen size. -/

namespace NearTransversals

open Finset Reveal Real
open scoped BigOperators Classical

noncomputable section

variable {n j N k : ℕ} {β : ℝ} {s : Savings}

theorem Savings.parity_cost (s : Savings) (b : SmallScale n j β) (hj : j ≤ k) (hk : k ≤ n) :
    (k.choose j:ℝ) * ((2^32:ℝ)^j * (totalCost s β j * 65536^j / s.B^j)) ≤
      144*s.overhead/n * (1/2)^j := by
  have hn : (0:ℝ) < n := by exact_mod_cast b.order
  have hh := s.overhead_pos
  have hp := s.pos
  have h2 : (j:ℝ)^2 ≤ 4^j := by
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j)
      (show (j:ℝ) ≤ 2^j by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le) 2
    rwa [← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2 = 4 by norm_num] at hu
  have he : (k.choose j:ℝ) * (β^2)^j * (j:ℝ)^2 * (2^32:ℝ)^j * 65536^j * 2^j ≤ s.B^j := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul (b.choose hj hk) h2 (by positivity)
        (by positivity)) (by positivity : 0 ≤ (2^32:ℝ)^j))
          (by positivity : 0 ≤ (65536:ℝ)^j)) (by positivity : 0 ≤ (2:ℝ)^j)).trans ?_
    rw [← mul_pow,← mul_pow,← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_trans (by norm_num) s.plenty) _
  have hx : β^2 = (j:ℝ)/n := (eq_div_iff hn.ne').mpr b.square
  have hu := mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 144*s.overhead/(n*s.B^j*2^j) by positivity)
  refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
  · rw [totalCost,pow_succ (β^2) j]
    conv_lhs => rw [show (β^2)^j * β^2 = (β^2)^j * (j/n) by rw [hx]]
    field_simp
  · rw [div_pow,one_pow]
    field_simp

theorem Savings.Fits.zero_budget {α ε : ℝ} (hs : s.Fits α ε) (hn : 0 < n) (hj : 0 < j)
    (ht : (j:ℝ) ≤ 3*α*n) (he : 0 ≤ ε) {L : Type*} [Fintype L]
    (hl : Fintype.card L ≤ 3*n) :
    Budget n j (√((j:ℝ)/n)) (s.rate j) (fun _ : L => 0) := by
  have hr := hs.reserve hn hj ht le_rfl he
  exact ⟨⟨hr.scale.pos,hr.one,hr.small.trans (by norm_num),fun _ => le_rfl,fun _ => by norm_num⟩,
    hr.scale,hr.rle,hl,by simp; positivity⟩

namespace Reveal

variable {B X Ω : Type*} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Fintype Ω]

theorem principal_rate (p : Ω → ℝ) (A : Ω → Finset (B × X)) (hb : Fintype.card B ≤ 3)
    (hl : Law n (s.rate j) 3 (push p A))
    (h : Budget n j β (s.rate j) (fun _ : B × X => 0)) (hj : j ≤ k) (hk : k ≤ n) :
    (k.choose j:ℝ) * (∑ v : Fin j → Ω, (∏ i, p (v i)) *
      ‖blockWord n (fun _ => 1) (counts (A ∘ v)) - principalValue (A ∘ v)‖) ≤
      144*s.overhead/n * (1/2)^j := by
  have hh : Budget n (Fintype.card (Fin j)) β (s.rate (Fintype.card (Fin j)))
      (fun _ : B × X => 0) := by rwa [Fintype.card_fin]
  have hu := principal_mean_error hb (μ := fun _ : Fin j => push p A)
    (fun _ => by rw [Fintype.card_fin]; exact hl) hh
  rw [prod_push (fun _ : Fin j => p) (fun _ => A),Fintype.card_fin] at hu
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans (s.parity_cost h.scale hj hk)

end Reveal

end

end NearTransversals
