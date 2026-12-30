module

public import PerfectCovers.Rigidity.Moments

@[expose] public section

/-! An atom above one half propagates backwards through every empirical factor. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

def mass (f : AddChar G ℂ → ℂ) (x : G) : ℝ :=
  (∑ χ, conj (χ x) * f χ).re / (Fintype.card G:ℝ)

structure Bounded (f : AddChar G ℂ → ℂ) : Prop where
  single : ∀ x, mass f x ≤ 1
  pair : ∀ x y, x ≠ y → mass f x + mass f y ≤ 1

variable {ι : Type} {s : Finset ι} {d : ι → G} {f : AddChar G ℂ → ℂ}

def empirical (s : Finset ι) (d : ι → G) (χ : AddChar G ℂ) : ℂ :=
  (∑ p ∈ s, χ (d p)) / (s.card:ℂ)

theorem mass_empty (x : G) : mass (fun _ => 1) x = if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · simp [hx,mass,show (Fintype.card G:ℝ) ≠ 0 by positivity]
  simp [mass,char_conj,AddChar.sum_apply_eq_ite,hx]

theorem bounded_empty : Bounded (G := G) (fun _ => 1) := by
  constructor
  · intro x
    rw [mass_empty]
    split <;> norm_num
  intro x y h
  by_cases hx : x = 0
  · simp [mass_empty,hx,show y ≠ 0 from fun e => h (hx.trans e.symm)]
  rw [mass_empty,mass_empty,if_neg hx]
  split <;> norm_num

theorem mass_mul (s : Finset ι) (d : ι → G) (f : AddChar G ℂ → ℂ) (x : G) :
    mass (fun χ => empirical s d χ * f χ) x = (∑ p ∈ s, mass f (x - d p)) / s.card := by
  have he (χ : AddChar G ℂ) :
      conj (χ x) * (empirical s d χ * f χ) =
        (∑ p ∈ s, conj (χ (x - d p)) * f χ) / (s.card:ℂ) := by
    simp only [empirical,div_mul_eq_mul_div,← mul_div_assoc, sum_mul,mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [char_conj,char_conj,neg_sub,sub_eq_neg_add,χ.map_add_eq_mul,mul_assoc]
  simp only [mass,he,← sum_div]
  rw [sum_comm,Complex.div_natCast_re,Complex.re_sum,div_right_comm]

theorem Bounded.mul (hf : Bounded f) (hs : 0 < s.card) (d : ι → G) :
    Bounded (fun χ => empirical s d χ * f χ) := by
  constructor
  · intro x
    rw [mass_mul,div_le_iff₀ (by positivity : 0 < (s.card:ℝ))]
    simpa using sum_le_sum (s := s) (fun p _ => hf.single (x - d p))
  intro x y h
  rw [mass_mul,mass_mul,← add_div,← sum_add_distrib,div_le_iff₀ (by positivity : 0 < (s.card:ℝ))]
  simpa using sum_le_sum (s := s) (fun p _ => hf.pair (x-d p) (y-d p) (by simpa using h))

theorem Bounded.extract (hf : Bounded f) (hδ : 0 < δ) (hs : 0 < s.card)
    (x : G) (hh : 1/2+δ ≤ mass (fun χ => empirical s d χ * f χ) x) :
    ∃ z : G, 1/2+δ ≤ mass f (x-z) ∧
      ((s.filter fun p => d p - z ≠ 0).card : ℝ) ≤ (1/2-δ)*s.card := by
  rw [mass_mul,le_div_iff₀ (by positivity : 0 < (s.card:ℝ))] at hh
  have hh' : ∑ _p ∈ s, (1/2+δ) ≤ ∑ p ∈ s, mass f (x-d p) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact hh
  obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le (card_pos.mp hs) hh'
  refine ⟨d j,hj',?_⟩
  let t := mass f (x - d j)
  let B := s.filter fun p => d p - d j ≠ 0
  have hu : ∑ p ∈ s, mass f (x-d p) ≤ (s.card:ℝ)*t - (B.card:ℝ)*(2*t-1) := by
    calc
      _ ≤ ∑ p ∈ s, (t - if d p - d j ≠ 0 then 2*t-1 else 0) := by
        refine sum_le_sum fun p _ => ?_
        by_cases h : d p = d j
        · simp [h,t]
        have e : x - d p ≠ x - d j := by simpa using h
        rw [if_pos (sub_ne_zero.mpr h)]
        unfold t
        linarith [hf.pair _ _ e]
      _ = _ := by
        rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have h1 : 0 < 2*t-1 := by unfold t; linarith
  have h2 : 2*t-1 ≤ 1 := by unfold t; linarith [hf.single (x-d j)]
  have he : δ*s.card ≤ (2*t-1)*((s.card:ℝ)/2-B.card) := by linarith only [hh,hu]
  have hb : 0 ≤ (s.card:ℝ)/2-B.card :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ δ*s.card).trans he) h1
  change (B.card:ℝ) ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right h2 hb]

end

end PerfectCovers.Rigidity
