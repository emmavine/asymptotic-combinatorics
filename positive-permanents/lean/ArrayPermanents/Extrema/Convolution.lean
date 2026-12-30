module

public import ArrayPermanents.Extrema.LocalLaw
public import PerfectCovers.Rigidity.Peaks

@[expose] public section

/-! Point masses of finite weighted convolutions. Adapted from PerfectCovers.Rigidity.Peaks. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open PerfectCovers.Rigidity (mass Bounded char_conj)

variable {G X : Type} [AddCommGroup G] [Fintype G]
  {S : Finset X} {t : X → ℝ} {a : X → G} {f : AddChar G ℂ → ℂ} {α : ℝ}

structure Sampling (S : Finset X) (t : X → ℝ) : Prop where
  nonneg : ∀ i ∈ S, 0 ≤ t i
  total : ∑ i ∈ S, t i = 1

def transform (S : Finset X) (t : X → ℝ) (a : X → G) (χ : AddChar G ℂ) : ℂ :=
  ∑ i ∈ S, (t i:ℂ) * χ (a i)

def miss (S : Finset X) (t : X → ℝ) (a : X → G) (z : G) : ℝ :=
  ∑ i ∈ S, t i * (if a i = z then 0 else 1)

theorem mass_step (S : Finset X) (t : X → ℝ) (a : X → G) (f : AddChar G ℂ → ℂ) (x : G) :
    mass (fun χ => transform S t a χ * f χ) x = ∑ i ∈ S, t i * mass f (x-a i) := by
  have he (χ : AddChar G ℂ) :
      conj (χ x) * (transform S t a χ * f χ) =
        ∑ i ∈ S, (t i:ℂ) * (conj (χ (x-a i))*f χ) := by
    simp only [transform,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [char_conj,char_conj,neg_sub,sub_eq_neg_add,χ.map_add_eq_mul]
    ring
  simp only [mass,he,← mul_div_assoc,← sum_div]
  rw [sum_comm,Complex.re_sum]
  simp only [← mul_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem sampling_bounded (hs : Sampling S t) (hf : Bounded f) (a : X → G) :
    Bounded (fun χ => transform S t a χ * f χ) := by
  constructor
  · intro x
    rw [mass_step]
    exact (sum_le_sum fun i hi => mul_le_of_le_one_right
      (hs.nonneg i hi) (hf.single _)).trans_eq hs.total
  intro x y he
  rw [mass_step,mass_step,← sum_add_distrib]
  refine (sum_le_sum (s:=S) ?_).trans_eq hs.total
  intro i hi
  rw [← mul_add]
  exact mul_le_of_le_one_right (hs.nonneg i hi) (hf.pair _ _ (by simpa using he))

theorem sampling_extract (hs : Sampling S t) (hf : Bounded f) (hα : 1/2 < α)
    (x : G) (hh : α ≤ mass (fun χ => transform S t a χ * f χ) x) :
    ∃ z : G, α ≤ mass f (x-z) ∧ miss S t a z ≤ 1-α ∧
      mass (fun χ => transform S t a χ * f χ) x + (2*α-1)*miss S t a z ≤ mass f (x-z) := by
  have hn : S.Nonempty := by
    by_contra hb
    have hu := hs.total
    rw [not_nonempty_iff_eq_empty.mp hb,sum_empty] at hu
    norm_num at hu
  obtain ⟨j,hj,hj'⟩ := exists_max_image S (fun i => mass f (x-a i)) hn
  let u := mass f (x-a j)
  let r := miss S t a (a j)
  have hp : 0 ≤ r := sum_nonneg fun i hi => mul_nonneg (hs.nonneg i hi)
    (by split <;> norm_num)
  rw [mass_step] at hh
  have hu : α ≤ u := by
    refine hh.trans ((sum_le_sum (s:=S) (fun i hi =>
      mul_le_mul_of_nonneg_left (hj' i hi) (hs.nonneg i hi))).trans_eq ?_)
    rw [← sum_mul,hs.total,one_mul]
  have hv : ∑ i ∈ S, t i * mass f (x-a i) ≤ u - (2*u-1)*r := by
    calc
      _ ≤ ∑ i ∈ S, (t i*u - (2*u-1)*(t i*(if a i = a j then 0 else 1))) := by
        refine sum_le_sum fun i hi => ?_
        by_cases he : a i = a j
        · simp [he,u]
        rw [if_neg he,mul_one]
        have ht : mass f (x-a i) + u ≤ 1 := hf.pair _ _ (by simpa using he)
        linarith [mul_le_mul_of_nonneg_left ht (hs.nonneg i hi)]
      _ = _ := by rw [sum_sub_distrib,← sum_mul,← mul_sum,hs.total,one_mul]; rfl
  have h1 : 0 < 2*u-1 := by linarith
  have h2 : 2*u-1 ≤ 1 := by unfold u; linarith [hf.single (x-a j)]
  have he : α-1/2 ≤ (2*u-1)*(1/2-r) := by linarith only [hh,hv]
  have hb : 0 ≤ 1/2-r := nonneg_of_mul_nonneg_right ((by linarith : 0 ≤ α-1/2).trans he) h1
  refine ⟨a j,hu,?_,?_⟩
  · change r ≤ 1-α
    linarith [mul_le_mul_of_nonneg_right h2 hb]
  rw [mass_step]
  change _ + (2*α-1)*r ≤ u
  linarith [mul_le_mul_of_nonneg_right hu hp]

end

end ArrayPermanents.Extrema
