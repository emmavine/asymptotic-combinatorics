module

public import BlockLaws.Balance.Leading
public import BlockLaws.Parity.Statement

@[expose] public section

namespace BlockLaws.Balance

open Finset

variable {n D i j k : ℕ}

noncomputable section


/-- Simple arrays exist for every index at most the order. -/
theorem simple_exists [NeZero n] {r : ℕ} (hr : r ≤ n) : ∃ A : Array3 n 1, Simple A r := by
  let f (z : Fin n) : ℤ := if z.val < r then 1 else 0
  let e : Fin r ≃ {a : Fin n // a.val < r} := {
    toFun := fun a => ⟨⟨a.val,a.isLt.trans_le hr⟩,a.isLt⟩
    invFun := fun a => ⟨a.val.val,a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_subtype] at hc
  have hh : ∑ z, f z = r := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,← hc,mul_one]
  refine ⟨Parity.periodic f,?_,?_⟩
  · simpa only [hh] using Parity.periodic_lines f
  · intro x y z
    unfold Parity.periodic f
    split <;> simp

/-- Half-size subsets on all three axes for orders divisible by four. -/
def Halves : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : ℕ, n = 4*w → ∀ L : Square n, Latin L →
      let P := probability (incidence L) 1 (2*w) (2*w^2)
      let M := 8 / ((n:ℝ) * Real.sqrt (2 * Real.pi))
      0 < P ∧ |P-M| ≤ C / scale n ^ 21 * M

theorem main_halves (n : ℕ) :
    mainTerm n 1 1 = 8 / ((n:ℝ) * Real.sqrt (2 * Real.pi)) := by
  have hs : Real.sqrt 64 = 8 := by
    rw [show (64:ℝ) = 8^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 8)]
  norm_num [mainTerm,hs]

theorem halves : Halves := by
  obtain ⟨C,hC,N,hN,hU⟩ := balanced 1 le_rfl
  refine ⟨C,hC,max N (2^40),hN.trans (le_max_left ..),?_⟩
  intro n hn w hw L h
  have h₁ : n = (1+1)*(2*w) := by omega
  have h₂ : 1*n^2 = (1+1)^3*(2*w^2) := by rw [hw]; ring
  have hh := hU n ((le_max_left ..).trans hn) 1 (2*w) (2*w^2) le_rfl h₁
    ((le_max_right ..).trans hn) h₂ _ (incidence_simple h)
  rw [main_halves] at hh
  exact hh

end
end BlockLaws.Balance
