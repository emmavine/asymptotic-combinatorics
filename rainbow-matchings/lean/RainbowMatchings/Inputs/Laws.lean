module

public import RainbowMatchings.Packing.Power
public import RainbowMatchings.Circle.Decay

@[expose] public section

/-! Combining the two orientations and the diagonal. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model Reading Packing

namespace Inputs

variable {n j m : ℕ} {s : Fin n} {χ : Coloring n}

abbrev Law (n : ℕ) := Fin n → Fin n → Fin n → ℂ

def symm (J : Law n) : Prop := ∀ a b c, J a b c = J b a c

def canon (J : Law n) (e : Tile n) : ℂ :=
  (if e.1 < e.2.1 then 2 else if e.1 = e.2.1 then 1 else 0) *
    J e.1 e.2.1 e.2.2 / (n:ℂ)^2

def raw (J : Law n) (u : PairVec n) :=
  ∑ a, ∑ b, ∑ c, J a b c / (n:ℂ)^2 *
    (letter (blocks u 0) a * letter (blocks u 0) b * letter (blocks u 1) c)

theorem double_sum (f : Fin n → Fin n → ℂ) :
    (∑ a, ∑ b, (f a b + f b a)) = 2 * ∑ a, ∑ b, f a b := by
  simp only [sum_add_distrib]
  conv_lhs => arg 2; rw [sum_comm]
  ring

theorem canon_eval {J : Law n} (hj : symm J) (u : PairVec n) :
    Packing.eval (canon J) u = raw J u := by
  unfold Packing.eval raw
  simp only [Fintype.sum_prod_type]
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← double_sum,← double_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [canon,hj b a c]
  rcases lt_trichotomy a b with hl|rfl|hl
  · rw [if_pos hl,if_neg (not_lt.mpr hl.le),if_neg hl.ne']
    ring
  · simp
  · rw [if_neg (not_lt.mpr hl.le),if_neg hl.ne',if_pos hl]
    ring

def exactLaw (χ : Coloring n) : Law n :=
  fun a b c => if χ a b = c then 1 else 0

def base (s : Fin n) : Law n :=
  fun _ _ c => if c = s then 0 else 1 / ((n:ℂ)-1)

def diff (s : Fin n) (χ : Coloring n) : Law n :=
  fun a b c => exactLaw χ a b c - base s a b c

theorem exact_symm (h : Factorization s χ) : symm (exactLaw χ) := by
  intro a b c
  rw [exactLaw,exactLaw,h.symm]

theorem diff_symm (h : Factorization s χ) : symm (diff s χ) := by
  intro a b c
  rw [diff,diff,exact_symm h a b c]
  rfl

theorem exact_eval (h : Factorization s χ) (u : PairVec n) :
    Packing.eval (canon (exactLaw χ)) u = colour χ u := by
  rw [canon_eval (exact_symm h),raw,colour,tr]
  have hr := Laws.root_ne (Fin.pos s)
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [exactLaw,ite_div,zero_div,ite_mul,zero_mul,letter,sum_ite_eq,mem_univ,if_true]
  rw [← Laws.root_sq n]
  field_simp

theorem base_eval (hn : 2 ≤ n) (s : Fin n) (u : PairVec n) :
    raw (base s) u = fixed s u := by
  let x := blocks u 0
  let w := blocks u 1
  have he : fixed s u =
      ∑ a, ∑ b, ∑ c, ((1/(n:ℂ)) * letter x a) * ((1/(n:ℂ)) * letter x b) *
        (conj (Reading.axis s c)/n * letter w c) := by
    change Laws.linear x^2 * alt s w = _
    rw [← plain (Fin.pos s) x,← axis_eq s w,pow_two,axial,axial,sum_mul,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    conv_lhs => arg 1; rw [mul_sum]
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    simp only [mul_sum,map_one]
  rw [raw,he]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (Fin.pos s).ne'
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  unfold x w
  by_cases hc : c = s
  · simp [base,Reading.axis,hc]
  rw [base,if_neg hc,Reading.axis,if_neg hc,conj_p,p]
  field_simp

theorem diff_eval (hn : 2 ≤ n) (h : Factorization s χ) (u : PairVec n) :
    Packing.eval (canon (diff s χ)) u = colour χ u - fixed s u := by
  rw [canon_eval (diff_symm h),← base_eval hn,← exact_eval h,canon_eval (exact_symm h)]
  simp only [raw,diff,sub_div,sub_mul,sum_sub_distrib]

end Inputs

end

end RainbowMatchings
