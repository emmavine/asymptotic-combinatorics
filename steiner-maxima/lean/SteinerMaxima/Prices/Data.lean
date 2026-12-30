module

public import SteinerMaxima.Prices.Budget
public import SteinerMaxima.Shift.Mass

@[expose] public section

/-! The marked recurrence and the mean cost of an anchored pair. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift

namespace Prices

variable {n : ℕ}

abbrev Readings (n : ℕ) := ℕ → ℕ → Field n
abbrev Rows (n : ℕ) := Tail n → Field n

def freeRow (u : Phase n) (t : Table n) (Y : Rows n) (H S : Site n) :=
  ∑ x, ∑ y, ∑ a, t x y a * act (D u) (row x y a) (Y a) H S

def pinRow (u : Phase n) (t : Table n) (Y : Rows n) (H S : Site n) (x : Fin n) :=
  ∑ y, ∑ a, (len a : ℂ) * t x y a * act (D u) (y :: suffix a) (Y a) H S

def children (X : Readings n) (j b : ℕ) : Rows n := fun a => X j (b+len a)

structure Recurrence (u : Phase n) (t : Table n) (f : ℕ → ℂ) (X : Readings n) : Prop where
  start : ∀ b, X 0 b = f b • initial u
  fresh : ∀ j b, Fresh u (X j b)
  step : ∀ (j b : ℕ) H S, ((j:ℂ)+1) * X (j+1) b H S = freeRow u t (children X j b) H S
  pin : ∀ j b H S x, x ∉ H → x ∈ S →
    X (j+1) b H S = pinRow u t (children X j b) (insert x H) (S.erase x) x
  vanish : ∀ j b H S x, x ∈ H → x ∈ S → X j b H S = 0

def factor (t : Table n) (x : Fin n) : ℝ := 1 + 10^8 * rho t x

structure Control (u : Phase n) (t : Table n) (τ : ℝ) : Prop where
  pos : 0 ≤ τ
  unit : ∑ x, ‖u x‖^2 = (n:ℝ)
  bounded : ∀ x, ‖u x‖ ≤ 2
  total : ∑ x, |delta u x| ≤ 10 * n * τ
  rows : Mass t
  mean : ∑ x, rho t x ≤ (n:ℝ)/10^20

variable {u : Phase n} {t : Table n} {τ T : ℝ}

lemma factor_ge (t : Table n) (x : Fin n) : 1 ≤ factor t x := by
  unfold factor rho
  exact le_add_of_nonneg_right (by positivity)

lemma factor_pos (t : Table n) (x : Fin n) : 0 < factor t x :=
  lt_of_lt_of_le zero_lt_one (factor_ge t x)

lemma rho_le (h : Mass t) (hn : 0 < n) (x : Fin n) : rho t x ≤ 100000 := by
  refine le_trans ?_ (h.total hn x)
  exact sum_le_sum (fun y _ => single_le_sum (f:=fun a => ‖t x y a‖)
    (fun _ _ => norm_nonneg _) (mem_univ none))

lemma factor_le (h : Mass t) (hn : 0 < n) (x : Fin n) : factor t x ≤ ceiling := by
  unfold factor ceiling
  linarith only [rho_le h hn x]

lemma Control.factor_sum (h : Control u t τ) (hn : 0 < n) (x : Fin n) :
    ∑ y, ‖t x y none‖ * factor t y ≤ factor t x / 1000000 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hc : ∑ y, ‖t x y none‖ * rho t y ≤ 100000 / (n:ℝ) * ((n:ℝ)/10^20) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.mean (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    have hr : 0 ≤ rho t y := by unfold rho; positivity
    apply mul_le_mul_of_nonneg_right _ hr
    exact (single_le_sum (f:=fun a => ‖t x y a‖) (fun _ _ => norm_nonneg _)
      (mem_univ none)).trans (h.rows.pair x y)
  rw [show 100000 / (n:ℝ) * ((n:ℝ)/10^20) = 100000/(10:ℝ)^20 by field_simp] at hc
  have he (y : Fin n) : ‖t x y none‖ * factor t y =
      ‖t x y none‖ + 10^8 * (‖t x y none‖ * rho t y) := by unfold factor; ring
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,factor]
  change rho t x + _ ≤ _
  have hx : 0 ≤ rho t x := by unfold rho; positivity
  linarith

lemma Control.loss_sum (h : Control u t τ) (H : Site n)
    (ht : (H.card:ℝ) + n*τ ≤ T) : ∑ x, loss u H x ≤ 10*T := by
  have hcard : ∑ x : Fin n, (if x ∈ H then (1:ℝ) else 0) = (H.card:ℝ) := by
    rw [← sum_filter]
    simp
  simp only [loss,sum_add_distrib,hcard]
  linarith only [ht,h.total,Nat.cast_nonneg (α:=ℝ) H.card]

end Prices

end

end SteinerMaxima
