module

public import SteinerMatchings.Sectors.Selection

@[expose] public section

/-! Uniform estimates, including deletions, by finite degree filters. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n d : ℕ} {u v x y z : Vec (Fin n)} {D : Finset (Fin n)} {α : ℝ}

theorem extra_pos (D : Finset (Fin n)) : 0 < extra D := exp_pos _

theorem unit_bound (hx : energy x = 1) : ‖Laws.test D x‖ ≤ extra D := by
  simpa only [hx,sub_self,mul_zero,zero_div,exp_zero,mul_one] using test_bound D x

theorem kept_bound (ho : herm x y = 0) (he : energy x + energy y = 1) (l : ℕ) :
    ‖kept D x y l‖ ≤ (n+1)*extra D := by
  have hu (z : ℂ) (hz : ‖z‖ = exp 0) :
      ‖∑ S ∈ Dᶜ.powerset, z^S.card * chooseTerm D x y S‖ ≤ extra D := by
    rw [left]
    apply unit_bound
    have hh := energy_orth_scaled ho z 1
    simpa [hz, he] using hh
  have hb := degrees_bound (n := n) (fun j => j ≤ l) (d := Finset.card)
    (fun S _ => by simpa using S.card_le_univ) (extra_pos D).le hu
    (q := 0) (fun _ _ _ => by simp)
  simpa only [kept, neg_zero, exp_zero, one_mul, mul_one] using hb

theorem stretched (ho : herm x y = 0) (he : energy x + energy y = 1)
    (z : ℂ) (hz : ‖z‖ = exp 1) :
    ‖Laws.test D (z • x + y)‖ ≤ extra D * exp (4*n*energy x) := by
  have hh := energy_orth_scaled ho z 1
  simp only [one_smul, norm_one, one_pow, one_mul, hz] at hh
  refine (test_bound _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (extra_pos D).le)
  rw [hh]
  have hs : exp 1 ^ 2 ≤ 9 := by nlinarith [exp_one_lt_three, exp_pos 1]
  have ht := mul_le_mul_of_nonneg_right hs (energy_nonneg x)
  have he' : exp 1^2 * energy x + energy y - 1 ≤ 8 * energy x := by linarith
  linarith only [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) n)]

theorem pay {u : ℝ} (hu : u ≤ α/8) :
    extra D * exp (4*n*u) * exp (-(α*n)) ≤ extra D * exp (-(α*n/2)) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (stretch_pay hu) (extra_pos D).le

theorem high (ho : herm x y = 0) (he : energy x + energy y = 1)
    (hx : energy x ≤ α/8) :
    ‖Laws.test D (x+y) - kept D x y ⌊α*n⌋₊‖ ≤ (n+1 : ℝ) * (extra D * exp (-(α*n/2))) := by
  have hu (z : ℂ) (hz : ‖z‖ = exp 1) :
      ‖∑ S ∈ Dᶜ.powerset, z^S.card * chooseTerm D x y S‖ ≤
        extra D * exp (4*n*energy x) := by
    rw [left]
    exact stretched ho he _ hz
  have hd := extra_pos D
  have hb := degrees_bound (n := n) (fun j => ¬ j ≤ ⌊α*n⌋₊) (d := Finset.card)
    (fun S _ => by simpa using S.card_le_univ) (by positivity) hu (q := α*n)
    (fun k _ hk => by rw [mul_one]; exact (Nat.lt_of_floor_lt (not_le.mp hk)).le)
  rw [expand, kept, ← sum_filter_add_sum_filter_not
    (p := fun S : Finset (Fin n) => S.card ≤ ⌊α*n⌋₊), add_sub_cancel_left]
  exact hb.trans (mul_le_mul_of_nonneg_left (pay hx) (by positivity))

theorem low_far (ho : herm x y = 0) (he : energy x + energy y = 1)
    (hα : 0 ≤ α) (hα' : α ≤ 1/100) (hy : energy y ≤ α/8)
    (hd : 2*D.card ≤ n) :
    ‖kept D x y ⌊α*n⌋₊‖ ≤ (n+1 : ℝ) * (extra D * exp (-(α*n/2))) := by
  have hu (z : ℂ) (hz : ‖z‖ = exp 1) :
      ‖∑ S ∈ Dᶜ.powerset, z^(Dᶜ.card-S.card) * chooseTerm D x y S‖ ≤
        extra D * exp (4*n*energy y) := by
    rw [right, add_comm]
    exact stretched (by rw [herm_swap, ho, map_zero]) (by rwa [add_comm]) _ hz
  have he' : Dᶜ.card + D.card = n := by simp
  have hr : (n:ℝ) ≤ 2*Dᶜ.card := by exact_mod_cast (show n ≤ 2*Dᶜ.card by omega)
  have hq (k : ℕ) (hk : k ≤ Dᶜ.card) (hk' : Dᶜ.card-k ≤ ⌊α*n⌋₊) : α*n ≤ k*1 := by
    have hh := (Nat.le_floor_iff (by positivity : 0 ≤ α*(n:ℝ))).mp hk'
    rw [Nat.cast_sub hk] at hh
    linarith [mul_le_mul_of_nonneg_right hα' (Nat.cast_nonneg (α := ℝ) n)]
  have heD := extra_pos D
  have hb := degrees_bound (n := Dᶜ.card) (fun j => Dᶜ.card-j ≤ ⌊α*n⌋₊)
    (d := fun S : Finset (Fin n) => Dᶜ.card-S.card) (fun S _ => Nat.sub_le _ _)
    (by positivity) hu hq
  have hs : (Dᶜ.powerset.filter fun S => Dᶜ.card-(Dᶜ.card-S.card) ≤ ⌊α*n⌋₊) =
      (Dᶜ.powerset.filter fun S => S.card ≤ ⌊α*n⌋₊) := by
    refine filter_congr ?_
    intro S hS
    rw [Nat.sub_sub_self (card_le_card (mem_powerset.mp hS))]
  rw [hs] at hb
  refine hb.trans (mul_le_mul ?_ (pay hy) (by positivity) (by positivity))
  gcongr
  omega

end Sectors

end

end SteinerMatchings
