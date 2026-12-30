module

public import PerfectCovers.Multiplicities.Skeleton
public import PerfectCovers.Rigidity.Moments

@[expose] public section

/-! Second moments of the integer counts of the fibers of each labeling. -/

namespace PerfectCovers.Labelling.Multiplicity

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half
open PerfectCovers.Rigidity (vertex badCells defect)
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {d M D ε : ℝ} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Coord n → G} {p : AddChar G ℂ → Point n} {χ : AddChar G ℂ}

theorem series_eq (a : Coord n → G) (i : Fin 3) (χ : AddChar G ℂ) :
    Rigidity.series (fun y => (fiber a i y:ℝ)) χ = coeff a χ i := by
  simp only [Rigidity.series,fiber,Complex.ofReal_natCast,← nsmul_eq_mul,← sum_const,sum_filter]
  rw [sum_comm]
  simp [coeff]

theorem total_fibers (a : Coord n → G) (i : Fin 3) : ∑ y, (fiber a i y:ℝ) = n := by
  have he := series_eq a i 0
  rw [coeff_trivial,Rigidity.series] at he
  simp only [AddChar.zero_apply,mul_one,← Complex.ofReal_sum] at he
  exact_mod_cast he

theorem fiber_mem (a : Coord n → G) (i : Fin 3) (y : G) :
    y ∈ support a i ↔ 0 < fiber a i y := by
  simp [support,fiber,card_pos,Finset.Nonempty]

theorem fiber_sq (k : ℕ) : (k:ℝ) ≤ k^2 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ k from h)) (by decide)

theorem integer_gap (k : ℕ) (hk : 0 < k) : 3*(k:ℝ) ≤ k^2+2 := by
  rcases eq_or_lt_of_le (show 1 ≤ k from hk) with h | h
  · rw [← h]
    norm_num
  have hu : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k from h)
  nlinarith

theorem second_lb (a : Coord n → G) (i : Fin 3) : (n:ℝ) ≤ second a i := by
  calc
    _ = ∑ y, (fiber a i y:ℝ) := (total_fibers a i).symm
    _ ≤ _ := sum_le_sum fun y _ => fiber_sq _

theorem second_support (a : Coord n → G) (i : Fin 3) :
    3*(n:ℝ) ≤ second a i + 2*(support a i).card := by
  have he (y : G) :
      3*(fiber a i y:ℝ) ≤ (fiber a i y:ℝ)^2 + (if y ∈ support a i then 2 else 0) := by
    by_cases h : 0 < fiber a i y
    · rw [if_pos ((fiber_mem a i y).mpr h)]
      exact integer_gap _ h
    rw [if_neg (mt (fiber_mem a i y).mp h),Nat.eq_zero_of_not_pos h]
    norm_num
  have hh := sum_le_sum (s := univ) (fun y _ => he y)
  rw [← mul_sum,total_fibers,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_comm _ (2:ℝ)] at hh
  exact hh

theorem second_upper (h : ∀ χ ≠ (0 : AddChar G ℂ), ∀ i, ‖coeff a χ i‖ ≤ 4*D)
    (i : Fin 3) :
    (Fintype.card G:ℝ)*second a i ≤ (n:ℝ)^2 + 16*(Fintype.card G:ℝ)*D^2 := by
  rw [second,← Rigidity.series_norm]
  calc
    _ ≤ ∑ χ : AddChar G ℂ, ((if χ = 0 then (n:ℝ)^2 else 0)+16*D^2) := by
      refine sum_le_sum fun χ _ => ?_
      rw [series_eq]
      by_cases he : χ = 0
      · rw [if_pos he,he,coeff_trivial,Complex.norm_natCast]
        exact le_add_of_nonneg_right (by positivity)
      rw [if_neg he,zero_add]
      exact (pow_le_pow_left₀ (norm_nonneg _) (h χ he i) 2).trans_eq (by ring)
    _ = _ := by
      rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,card_univ,
        AddChar.card_eq,nsmul_eq_mul]
      ring

end

end PerfectCovers.Labelling.Multiplicity
