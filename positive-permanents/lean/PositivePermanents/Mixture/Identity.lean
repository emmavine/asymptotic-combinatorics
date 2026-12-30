module

public import PositivePermanents.Mixture.Basic
public import ArrayPermanents.Coefficients.Extraction

@[expose] public section

/-! Exact interpolation of all partial diagonals by a free polynomial factor. -/

namespace PositivePermanents.Mixture

open Finset ArrayPermanents
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents.Multi ArrayPermanents.Coefficients
open NearTransversals (letter axial)

variable {d n m : ℕ}

theorem uniform_main (hd : 0 < d) (hn : 0 < n) (z : Point d n) :
    main (fun _ : Cell d n => 1/(n:ℝ)) z = free z := by
  have he (x : Cell d n) : prob (fun _ => 1/(n:ℝ)) x = 1/(n:ℝ)^d := by
    rw [prob,div_div,← pow_succ',Nat.sub_add_cancel hd]
  rw [main_letters hd hn,free]
  simp only [he,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_natCast,← mul_sum]
  rw [one_div,inv_mul_eq_div]
  rw [uniform_product hn univ (fun j => letter (blocks z j))]
  refine prod_congr rfl fun j _ => ?_
  rw [← axis hn,axial]
  simp only [map_one,← mul_sum,one_div,inv_mul_eq_div,sum_div]

theorem mixture_main (hd : 0 < d) (hn : 0 < n) (w : Weights d n) (ρ : ℝ) (z : Point d n) :
    main (mix w ρ) z = (ρ:ℂ)*main w z + ((1-ρ:ℝ):ℂ)*free z := by
  rw [← uniform_main hd hn,main_letters hd hn,main_letters hd hn,main_letters hd hn,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have he : prob (mix w ρ) x = ρ * prob w x + (1-ρ)*prob (fun _ => 1/(n:ℝ)) x := by
    unfold prob mix
    ring
  rw [he,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem mixture_power (hd : 0 < d) (hn : 0 < n) (w : Weights d n) (ρ : ℝ) (hm : m ≤ n) :
    power (mix w ρ) m = fun z =>
      ∑ k ∈ range (m+1), (binomial m ρ k:ℂ) * power w k z := by
  funext z
  rw [power,mixture_main hd hn,add_pow,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [power,show n-k = (m-k)+(n-m) by omega,pow_add,binomial,mul_pow,mul_pow]
  push_cast
  ring

theorem normalized_zero (w : Weights d n) : normalized w 0 = 1 := by
  have he : Diagonal (∅ : Finset (Cell d n)) := fun i => by simp
  simp [normalized,permanent,diagonals,filter_singleton,he]

/-- Every length, including the full length, and arbitrary real entries and parameter. -/
theorem partial_identity (hd : 0 < d) (w : Weights d n) (ρ : ℝ) (hm : m ≤ n) :
    normalized (mix w ρ) m = ∑ k ∈ range (m+1), binomial m ρ k * normalized w k := by
  by_cases hn : 0 < n
  · apply Complex.ofReal_injective
    rw [← extraction hd n hn (mix w ρ) m hm,mixture_power hd hn w ρ hm,
      pair_sum _ (power w) _ (fun k _ => power_poly w k) test_poly,Complex.ofReal_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hm
    rw [extraction hd n hn w k hk',Complex.ofReal_mul]
  have hm' : m = 0 := by omega
  simp [hm',normalized_zero,binomial]

end

end PositivePermanents.Mixture
