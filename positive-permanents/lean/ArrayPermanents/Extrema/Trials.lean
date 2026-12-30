module

public import ArrayPermanents.Extrema.Defects
public import ArrayPermanents.Law.Products

@[expose] public section

/-! Cell weights on the scale of a single star and their proper marginals. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {G : Type} [AddCommGroup G]

def toss (w : Weights d n) (x : Cell d n) := (n:ℝ) * prob w x

def vertex (x : Cell d n) (i : Fin d) : Coord d n := (i,x i)

def star (v : Coord d n) : Finset (Cell d n) := univ.filter (fun x => x v.1 = v.2)

def rate (w : Weights d n) (a : Labels d n G) (v : Coord d n) : ℝ :=
  ∑ x ∈ star v, toss w x * outside a x

theorem mem_star (v : Coord d n) (x : Cell d n) : x ∈ star v ↔ x v.1 = v.2 := by simp [star]

theorem vertex_star (x : Cell d n) (i : Fin d) : x ∈ star (vertex x i) :=
  (mem_star _ _).mpr rfl

theorem toss_nonneg (hw : Polystochastic w) (x : Cell d n) : 0 ≤ toss w x :=
  mul_nonneg (Nat.cast_nonneg _) (hw.prob_nonneg x)

theorem toss_total (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) :
    ∑ x, toss w x = (n:ℝ) := by
  simp only [toss,← mul_sum,hw.total hd hn,mul_one]

theorem toss_eq (hd : 2 ≤ d) (hn : 0 < n) (w : Weights d n) (x : Cell d n) :
    toss w x = w x / (n:ℝ)^(d-2) := by
  rw [toss,prob,show d - 1 = d - 2 + 1 by omega,pow_succ]
  field_simp

theorem toss_le (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (x : Cell d n) :
    toss w x ≤ 1 / (n:ℝ) := by
  rw [toss_eq (by omega) hn]
  refine (div_le_div_of_nonneg_right (hw.le_one (by omega) x) (by positivity)).trans ?_
  exact one_div_le_one_div_of_le (by positivity)
    (le_self_pow₀ (by exact_mod_cast (show 1 ≤ n from hn)) (by omega))

theorem cost_sum (hd : 2 ≤ d) (hn : 0 < n) (w : Weights d n) (a : Labels d n G) :
    cost w a = ∑ x, toss w x * outside a x := by
  simp only [cost,leakage,sum_div,toss_eq hd hn,div_mul_eq_mul_div,mul_comm (w _) (outside _ _)]

theorem toss_coordinate (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (i : Fin d)
    (f : Fin n → ℝ) : ∑ x, toss w x * f (x i) = ∑ t, f t := by
  simp only [toss,mul_assoc,← mul_sum,hw.one_real hd hn i f,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem star_total (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (v : Coord d n) :
    ∑ x ∈ star v, toss w x = 1 := by
  simpa [star,sum_filter] using toss_coordinate hd hn hw v.1
    (fun t => if t = v.2 then 1 else 0)

theorem sum_stars {T : Type*} [AddCommMonoid T] (f : Coord d n → Cell d n → T)
    (i : Fin d) : ∑ t, ∑ x ∈ star (i,t), f (i,t) x = ∑ x, f (i,x i) x := by
  simp only [star,sum_filter]
  rw [sum_comm]
  simp

theorem sum_all_stars {T : Type*} [AddCommMonoid T] (f : Coord d n → Cell d n → T) :
    ∑ v, ∑ x ∈ star v, f v x = ∑ x, ∑ i, f (vertex x i) x := by
  rw [Fintype.sum_prod_type]
  simp only [sum_stars f]
  rw [sum_comm]
  rfl

theorem rate_nonneg (hw : Polystochastic w) (a : Labels d n G) (v : Coord d n) :
    0 ≤ rate w a v := sum_nonneg fun x _ => mul_nonneg (toss_nonneg hw x) (outside_nonneg _ _)

theorem rate_part (hd : 2 ≤ d) (hn : 0 < n) (w : Weights d n) (a : Labels d n G)
    (i : Fin d) : ∑ t, rate w a (i,t) = cost w a :=
  (sum_stars (fun _ x => toss w x * outside a x) i).trans (cost_sum hd hn w a).symm

theorem rate_total (hd : 2 ≤ d) (hn : 0 < n) (w : Weights d n) (a : Labels d n G) :
    ∑ v, rate w a v = d * cost w a := by
  rw [Fintype.sum_prod_type]
  simp [rate_part hd hn]

end

end ArrayPermanents.Extrema
