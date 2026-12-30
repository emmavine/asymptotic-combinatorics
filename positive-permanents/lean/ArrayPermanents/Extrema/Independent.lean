module

public import ArrayPermanents.Extrema.Convolution

@[expose] public section

/-! Independent ordinary Bernoulli trials and full exceptional stars. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open PerfectCovers.Rigidity (mass Bounded bounded_empty mass_empty)

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)}

def coin (b : ℝ) (s : Bool) : ℝ := if s then b else 1-b

def outcome (z : G) (s : Bool) : G := if s then z else 0

def trialProduct (w : Weights d n) (a : Labels d n G) (S : Finset (Cell d n))
    (χ : AddChar G ℂ) : ℂ :=
  ∏ x ∈ S, (1+(toss w x:ℂ)*Local.drift (phase a χ) x)

def joint (w : Weights d n) (a : Labels d n G) (S : Finset (Cell d n))
    (E : Finset (Coord d n)) (χ : AddChar G ℂ) :=
  (∏ p ∈ E, (1+Local.center w (phase a χ) p))*trialProduct w a S χ

theorem law_mass (w : Weights d n) (a : Labels d n G) (E : Finset (Coord d n)) :
    law w a E = mass (joint w a (ordinary E) E) (balance a) := rfl

theorem toss_small (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w) (x : Cell d n) :
    toss w x ≤ 1/2 :=
  (toss_le hd (by omega) hw x).trans
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn))

theorem coin_sample (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w) (x : Cell d n) :
    Sampling univ (coin (toss w x)) := by
  constructor
  · intro s _
    unfold coin
    split
    · exact toss_nonneg hw x
    linarith [toss_small hd hn hw x]
  simp [Fintype.sum_bool,coin]

theorem trial_eq (w : Weights d n) (a : Labels d n G) {S : Finset (Cell d n)}
    {x : Cell d n} (hx : x ∉ S) : trialProduct w a (insert x S) =
      fun χ => transform univ (coin (toss w x)) (outcome (defect a x)) χ *
        trialProduct w a S χ := by
  funext χ
  rw [trialProduct,prod_insert hx,trialProduct]
  congr 1
  simp [transform,coin,outcome,Fintype.sum_bool,Local.drift,monomial,phase_defect]
  ring

theorem star_sample (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w) (p : Coord d n) :
    Sampling (star p) (toss w) :=
  ⟨fun x _ => toss_nonneg hw x,star_total (by omega) (by omega) hw p⟩

theorem star_factor (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (p : Coord d n) (χ : AddChar G ℂ) :
    1+Local.center w (phase a χ) p = transform (star p) (toss w) (defect a) χ := by
  have he := Local.moment_drift w (phase a χ) (star p)
  rw [(star_sample hd hn hw p).total,Complex.ofReal_one] at he
  exact he.symm.trans (by simp only [Local.moment,monomial,phase_defect,transform])

theorem joint_insert (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (S : Finset (Cell d n)) {p : Coord d n} (hp : p ∉ E) :
    joint w a S (insert p E) = fun χ => transform (star p) (toss w) (defect a) χ *
      joint w a S E χ := by
  funext χ
  rw [joint,prod_insert hp,star_factor hd hn hw a p,mul_assoc,joint]

theorem trial_bounded (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (S : Finset (Cell d n)) :
    Bounded (trialProduct w a S) ∧
      ∀ α : ℝ, 1/2 < α → ∀ z, α ≤ mass (trialProduct w a S) z → z = 0 ∧
        mass (trialProduct w a S) z + (2*α-1)*(∑ x ∈ S, toss w x * outside a x) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show trialProduct w a ∅ = fun _ => 1 by ext; simp [trialProduct]]
    refine ⟨bounded_empty,?_⟩
    intro α hα z hz
    by_cases h : z = 0
    · simp [mass_empty,h]
    rw [mass_empty,if_neg h] at hz
    linarith
  | @insert x S hx ih =>
    rw [trial_eq w a hx]
    have hs := coin_sample hd hn hw x
    refine ⟨sampling_bounded hs ih.1 _,?_⟩
    intro α hα z hz
    obtain ⟨r,hr,hr',hh⟩ := sampling_extract hs ih.1 hα z hz
    have hu : r = 0 := by
      by_contra hb
      have hl := toss_small hd hn hw x
      simp only [miss,Fintype.sum_bool,coin,outcome,Bool.false_eq_true,if_false,if_true,
        if_neg (Ne.symm hb),mul_one] at hr'
      split at hr' <;> linarith [toss_nonneg hw x]
    obtain ⟨h0,hp⟩ := ih.2 α hα _ hr
    refine ⟨sub_eq_zero.mp h0 |>.trans hu,?_⟩
    have he : miss univ (coin (toss w x)) (outcome (defect a x)) r = toss w x * outside a x := by
      simp [miss,coin,outcome,Fintype.sum_bool,hu,outside]
    rw [he] at hh
    rw [sum_insert hx]
    linarith

theorem joint_bounded (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (S : Finset (Cell d n)) (E : Finset (Coord d n)) :
    Bounded (joint w a S E) := by
  induction E using Finset.induction_on with
  | empty =>
    rw [show joint w a S ∅ = trialProduct w a S by funext; simp [joint]]
    exact (trial_bounded hd hn hw a S).1
  | @insert p E hp ih =>
    rw [joint_insert hd hn hw _ _ hp]
    exact sampling_bounded (star_sample hd hn hw p) ih _

theorem law_le (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (E : Finset (Coord d n)) : law w a E ≤ 1 :=
  (joint_bounded hd hn hw a (ordinary E) E).single _

end

end ArrayPermanents.Extrema
