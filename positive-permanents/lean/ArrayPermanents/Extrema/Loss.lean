module

public import ArrayPermanents.Extrema.Transport
public import ArrayPermanents.Extrema.Defects
public import ArrayPermanents.Extrema.Integral

@[expose] public section

/-! A linear penalty and a uniform quadratic error at an admissible model. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] {a : Labels d n G} {w : Weights d n} {C : ℝ}

theorem diagonal_loss (hd : 0 < d) (hw : Polystochastic w) (hb : balance a = 0)
    (S : Finset (Cell d n)) (hs : S ∈ diagonals d n n) :
    productOn w S + productOn (model a 1) S * (∑ x ∈ S, (1-w x)) ≤
      productOn (model a 1) S + productOn (model a 1) S * pairSum (fun x => 1-w x) S +
      productOn w S * pairSum (outside a) S := by
  by_cases hg : ∀ x ∈ S, defect a x = 0
  · have hp : productOn (model a 1) S = 1 :=
      prod_eq_one fun x hx => by simp [model,hg x hx]
    have hh := (product_bracket (fun x => 1-w x)
      (fun x => sub_nonneg.mpr (hw.le_one hd x))
      (fun x => sub_le_self _ (hw.nonneg x)) S).2
    rw [hp,one_mul,one_mul]
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (signs hw S) (pair_nonneg (outside_nonneg _) S)))
    simpa [productOn] using hh
  push Not at hg
  obtain ⟨x,hx,hx'⟩ := hg
  obtain ⟨y,hy,hne,hy'⟩ := no_single hb hs hx hx'
  have hp : productOn (model a 1) S = 0 := prod_eq_zero hx (by simp [model,hx'])
  rw [hp,zero_mul,zero_mul,add_zero,zero_add,zero_add]
  exact le_mul_of_one_le_right (signs hw S) (one_le_pairs_of_two (outside_nonneg _)
    hx hy hne (by simp [outside,hx']) (by simp [outside,hy']))

theorem linear_loss (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (ha : Regular a 1) :
    ∑ S ∈ diagonals d n n, productOn (model a 1) S * (∑ x ∈ S, (1-w x)) =
      permanent (model a 1) n * cost w a := by
  rw [visit_sum]
  simp only [through_model hd hn ha,← mul_assoc,← sum_mul,leakage_loss (by omega) hn hw ha]
  unfold cost
  ring

def PairBound (d n : ℕ) (C : ℝ) : Prop :=
  ∀ z : Weights d n, Polystochastic z → ∀ x y, x ≠ y →
    throughTwo z x y ≤ C * z x * z y * scale d n / ((n:ℝ)^(d-2))^2

theorem pair_cost (hn : 0 < n) (hC : 0 < C) (hpair : PairBound d n C)
    (hw : Polystochastic w) (f : Weights d n) (hf : ∀ x, 0 ≤ f x) :
    ∑ S ∈ diagonals d n n, productOn w S * pairSum f S ≤
      C * scale d n * ((∑ x, f x * w x) / (n:ℝ)^(d-2))^2 := by
  have hp := scale_pos d hn
  let D := C * scale d n / ((n:ℝ)^(d-2))^2
  have hd : 0 ≤ D := by unfold D; positivity
  have he (x y : Cell d n) (h : x ≠ y) : throughTwo w x y ≤ D * w x * w y := by
    refine (hpair w hw x y h).trans_eq ?_
    unfold D
    ring
  exact (pair_visit_bound hw hf hd he).trans_eq (by unfold D; ring)

theorem absolute_loss (hd : 2 ≤ d) (hn : 0 < n) (hC : 0 < C) (hpair : PairBound d n C)
    (hw : Polystochastic w) (ha : Regular a 1) (hb : balance a = 0) :
    value w + value (model a 1) * cost w a ≤ value (model a 1) + 2*C*cost w a ^ 2 := by
  have hd' : 0 < d := by omega
  have h := sum_le_sum (s:=diagonals d n n) (diagonal_loss hd' hw hb)
  rw [sum_add_distrib,linear_loss hd hn hw ha,product_total,sum_add_distrib,
    sum_add_distrib,product_total] at h
  have h₁ := pair_cost hn hC hpair (model_valid ha one_pos)
    (fun x => 1-w x) (fun x => sub_nonneg.mpr (hw.le_one hd' x))
  rw [leakage_loss hd' hn hw ha] at h₁
  have h₂ := pair_cost hn hC hpair hw (outside a) (outside_nonneg a)
  have he : permanent w n + permanent (model a 1) n * cost w a ≤
      permanent (model a 1) n + C*scale d n*cost w a ^ 2 + C*scale d n*cost w a ^ 2 :=
    h.trans (add_le_add (add_le_add le_rfl h₁) h₂)
  have hp := scale_pos d hn
  unfold value
  field_simp
  linarith

theorem strict_loss (hd : 2 ≤ d) (ht : TwoCells d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, IsMaximizer w → 1/4 ≤ value w →
      ∀ (G : Type) [AddCommGroup G] (a : Labels d n G), Regular a 1 → balance a = 0 →
        cost w a ≤ δ → w = model a 1 := by
  obtain ⟨C,hC,N,hN,h⟩ := ht
  refine ⟨min 1 (1/(16*C)),by positivity,N,by omega,?_⟩
  intro n hn w hw hv G _ a ha hb hc
  have hn' : 0 < n := by omega
  have hh := absolute_loss hd hn' hC (h n hn) hw.1 ha hb
  have hx := hw.2 _ (model_valid ha one_pos)
  have hp := cost_nonneg hw.1 a
  obtain ⟨hl,hc⟩ := le_min_iff.mp hc
  have hy : 2*C*cost w a ≤ 1/8 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 16*C)).mp hc]
  apply eq_of_cost_zero (by omega) hn' hw.1 ha
  nlinarith [mul_le_mul_of_nonneg_right hy hp,
    mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hl),mul_le_mul_of_nonneg_right hv hp]

end

end ArrayPermanents.Extrema
