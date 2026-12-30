module

public import ArrayPermanents.Analytic
public import SteinerMatchings.Laws.Basic

@[expose] public section

/-! The law of a random cell and its proper marginals. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings

variable {d n : ℕ} {w : Weights d n}

def relative (w : Weights d n) : Laws.Table d n := fun x => (n:ℝ) * w x

theorem Polystochastic.balanced (h : Polystochastic w) : Laws.Balanced (relative w) where
  nonneg x := mul_nonneg (by positivity) (h.nonneg x)
  line i x := by simp only [relative, ← mul_sum, h.line, mul_one]

theorem prob_eq (hd : 0 < d) (hn : 0 < n) (w : Weights d n) (x : Cell d n) :
    prob w x = Laws.density (relative w) x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [prob, Laws.density, relative, Nat.succ_sub_one, pow_succ]
  field_simp

theorem Polystochastic.total (h : Polystochastic w) (hd : 0 < d) (hn : 0 < n) :
    ∑ x, prob w x = 1 := by
  simp only [prob_eq hd hn]
  exact h.balanced.total hd hn

theorem Polystochastic.mass (h : Polystochastic w) (hd : 0 < d) (hn : 0 < n) :
    ∑ x, w x = (n:ℝ)^(d-1) := by
  have ht := h.total hd hn
  rw [show prob w = fun x => w x / (n:ℝ)^(d-1) by rfl, ← sum_div,
    div_eq_iff (by positivity), one_mul] at ht
  exact ht

theorem Polystochastic.prob_nonneg (h : Polystochastic w) (x : Cell d n) :
    0 ≤ prob w x := div_nonneg (h.nonneg x) (by positivity)

theorem Polystochastic.le_one (h : Polystochastic w) (hd : 0 < d) (x : Cell d n) :
    w x ≤ 1 := by
  let i : Fin d := ⟨0,hd⟩
  have hp := single_le_sum (s := univ) (f := fun t => w (Function.update x i t))
    (fun t _ => h.nonneg _) (mem_univ (x i))
  rwa [Function.update_eq_self, h.line] at hp

theorem Polystochastic.density_nonneg (h : Polystochastic w) : 0 ≤ density w := by
  unfold density
  positivity

theorem Polystochastic.density_le_one (h : Polystochastic w) (hd : 0 < d) (hn : 0 < n) :
    density w ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^(d-1))).mpr
  rw [one_mul, ← h.mass hd hn]
  exact sum_le_sum fun x _ => pow_le_of_le_one (h.nonneg x) (h.le_one hd x) (by decide)

theorem Polystochastic.ignore (h : Polystochastic w) (hn : 0 < n)
    (i : Fin d) (f : Cell d n → ℝ) (hf : ∀ x t, f (Function.update x i t) = f x) :
    ∑ x, prob w x * f x = (∑ x, f x)/(n:ℝ)^d := by
  simp only [prob_eq (Fin.pos i) hn, Laws.density, div_mul_eq_mul_div, ← sum_div]
  rw [h.balanced.ignore i f hf]

theorem Polystochastic.proper (h : Polystochastic w) (hn : 0 < n)
    (i : Fin d) (f : Cell d n → ℂ) (hf : ∀ x t, f (Function.update x i t) = f x) :
    ∑ x, (prob w x:ℂ) * f x = (∑ x, f x)/(n:ℂ)^d := by
  simp only [prob_eq (Fin.pos i) hn, Laws.density, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, div_mul_eq_mul_div, ← sum_div]
  rw [h.balanced.proper i f hf]

end

end ArrayPermanents
