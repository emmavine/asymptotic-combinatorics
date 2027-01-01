module

public import SpectralFactors.Bias.Total

@[expose] public section

/-! Two-symbol weights with prescribed first and second means. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}

def mate (h v : Bool) : Bool := if h then v else !v

def sign (v : Bool) : ℝ := if v then 1 else -1

def num (t : ℝ) (v : Bool) := (1+sign v*t)/2

def gain (x y : V) (t : ℝ) (v w : Bool) :=
  num t v / (side (f.p x) v * side (f.p y) w)

def coeff (h : Bool) (x y : V) (t : ℝ) (v w : Bool) :=
  if w = mate h v then f.gain x y t v w else 0

lemma sign_abs (v : Bool) : |sign v| = 1 := by cases v <;> norm_num [sign]

lemma num_sum (t : ℝ) : num t true + num t false = 1 := by
  simp only [num,sign,↓reduceIte,Bool.false_eq_true]
  ring

lemma num_neg (t : ℝ) (v : Bool) : num (-t) (!v) = num t v := by
  cases v <;> norm_num [num,sign]

lemma num_range (z : Large R d) (ht : |t| ≤ strength R) (v : Bool) :
    Scale.unit R/2 ≤ num t v ∧ num t v ≤ 1 := by
  have hh : |sign v*t| ≤ strength R := by rwa [abs_mul,sign_abs,one_mul]
  have h₁ := abs_le.mp hh
  unfold strength at h₁
  unfold num
  constructor <;> linarith only [h₁.1,h₁.2,z.unit_pos]

lemma side_pos (x : V) (v : Bool) : 0 < side (f.p x) v :=
  lt_of_lt_of_le (div_pos f.scale.unit_pos (by norm_num)) (f.interior x v)

lemma side_le (x : V) (v : Bool) : side (f.p x) v ≤ 1 :=
  (f.margin.both x v).2.trans (sub_le_self _ (f.scale.tiny_pos 150).le)

lemma strength_abs (z : Large R d) : |strength R| ≤ strength R :=
  (abs_of_pos (strength_pos z)).le

lemma denom_min (x y : V) (v w : Bool) :
    1 ≤ 16*(R:ℝ)^2*(side (f.p x) v * side (f.p y) w) := by
  have hu := f.scale.unit_pos
  have hh := mul_le_mul (f.interior x v) (f.interior y w) (by positivity) (f.side_pos x v).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  have := f.scale.pos
  unfold Scale.unit
  exact le_of_eq (by field_simp; norm_num)

lemma gain_range (ht : |t| ≤ strength R) (x y : V) (v w : Bool) :
    Scale.unit R/2 ≤ f.gain x y t v w ∧ f.gain x y t v w ≤ 16*(R:ℝ)^2 := by
  have h := mul_pos (f.side_pos x v) (f.side_pos y w)
  have he := num_range f.scale ht v
  have hh := mul_le_one₀ (f.side_le x v) (f.side_pos y w).le (f.side_le y w)
  rw [gain,le_div_iff₀ h,div_le_iff₀ h]
  exact ⟨(mul_le_of_le_one_right (div_nonneg f.scale.unit_pos.le (by norm_num)) hh).trans he.1,
    he.2.trans (f.denom_min x y v w)⟩

lemma coeff_range (ht : |t| ≤ strength R) (h : Bool) (x y : V) (v w : Bool) :
    0 ≤ f.coeff h x y t v w ∧ f.coeff h x y t v w ≤ weight R := by
  unfold coeff
  split
  · have hh := f.gain_range ht x y v w
    exact ⟨(div_nonneg f.scale.unit_pos.le (by norm_num)).trans hh.1,
      hh.2.trans f.scale.weight_cap⟩
  · exact ⟨le_rfl,f.scale.weight_pos.le⟩

lemma coeff_first (h : Bool) (x y : V) (t : ℝ) (v : Bool) :
    first (plain f.p) y (f.coeff h x y t v) = num t v / side (f.p x) v := by
  simp only [first,plain,coeff,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  have hp := f.side_pos x v
  have hq := f.side_pos y (mate h v)
  unfold gain
  field_simp

lemma coeff_second (h : Bool) (x y : V) (t : ℝ) :
    second (plain f.p) x y (f.coeff h x y t) = 1 := by
  have hp (v : Bool) : side (f.p x) v * (num t v / side (f.p x) v) = num t v :=
    mul_div_cancel₀ _ (f.side_pos x v).ne'
  simp only [second,f.coeff_first,plain,hp,Fintype.sum_bool,num_sum]

end Zero.Frame

end

end SpectralFactors
