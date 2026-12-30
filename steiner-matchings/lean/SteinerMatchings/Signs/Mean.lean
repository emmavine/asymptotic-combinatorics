module

public import SteinerMatchings.Signs.Draw

@[expose] public section

/-! Basic expectation identities and the first two marginals. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {q : Word d n → ℝ}

/-- Real expectations with the given weights. -/
def av (q : Word d n → ℝ) (f : Word d n → ℝ) : ℝ := ∑ x, q x * f x

/-- Complex expectations with the given weights. -/
def cav (q : Word d n → ℝ) (f : Word d n → ℂ) : ℂ := ∑ x, (q x : ℂ) * f x

theorem av_const (hq : DistinctLaw q) (c : ℝ) : av q (fun _ => c) = c := by
  rw [av, ← sum_mul, hq.total, one_mul]

theorem av_congr {f g : Word d n → ℝ} (h : ∀ x, f x = g x) :
    av q f = av q g := congrArg (av q) (funext h)

theorem av_mono (hq : DistinctLaw q) {f g : Word d n → ℝ} (h : ∀ x, f x ≤ g x) :
    av q f ≤ av q g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hq.nonneg x)

theorem av_nonneg (hq : DistinctLaw q) {f : Word d n → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ av q f :=
  sum_nonneg fun x _ => mul_nonneg (hq.nonneg x) (h x)

theorem av_add (q : Word d n → ℝ) (f g : Word d n → ℝ) :
    av q (fun x => f x + g x) = av q f + av q g := by
  simp only [av, mul_add, sum_add_distrib]

theorem av_sub (q : Word d n → ℝ) (f g : Word d n → ℝ) :
    av q (fun x => f x - g x) = av q f - av q g := by
  simp only [av, mul_sub, sum_sub_distrib]

theorem av_mul (q : Word d n → ℝ) (a : ℝ) (f : Word d n → ℝ) :
    av q (fun x => a * f x) = a * av q f := by
  rw [av, av, mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem av_sum {ι : Type*} (q : Word d n → ℝ) (s : Finset ι) (f : Word d n → ι → ℝ) :
    av q (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, av q (fun x => f x i) := by
  simp only [av, mul_sum]
  exact sum_comm

theorem abs_av_le (hq : DistinctLaw q) (f : Word d n → ℝ) :
    |av q f| ≤ av q (fun x => |f x|) := by
  rw [av, av]
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ =>
    by rw [abs_mul, abs_of_nonneg (hq.nonneg x)])

theorem norm_cav_le (hq : DistinctLaw q) (f : Word d n → ℂ) :
    ‖cav q f‖ ≤ av q (fun x => ‖f x‖) := by
  rw [cav, av]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ =>
    by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq.nonneg x)])

theorem cav_re (q : Word d n → ℝ) (f : Word d n → ℂ) :
    (cav q f).re = av q (fun x => (f x).re) := by
  simp [cav, av, Complex.re_sum, Complex.mul_re]

theorem cav_add (q : Word d n → ℝ) (f g : Word d n → ℂ) :
    cav q (fun x => f x + g x) = cav q f + cav q g := by
  simp only [cav, mul_add, sum_add_distrib]

theorem cav_mul (q : Word d n → ℝ) (a : ℂ) (f : Word d n → ℂ) :
    cav q (fun x => a * f x) = a * cav q f := by
  rw [cav, cav, mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem av_slot (hq : DistinctLaw q) (hn : d ≤ n) (hd : 2 ≤ d) (a : Fin d) (g : Fin n → ℝ) :
    (n : ℝ) * av q (fun x => g (x a)) = ∑ z, g z := by
  have h := draw (RingHom.id ℝ) hq hn ∅ a (by simp) (by simp; omega)
    (fun _ => 1) (by intros; rfl) g
  simpa [av, ← sum_mul, hq.total] using h

theorem cav_slot (hq : DistinctLaw q) (hn : d ≤ n) (hd : 2 ≤ d) (a : Fin d) (g : Fin n → ℂ) :
    (n : ℂ) * cav q (fun x => g (x a)) = ∑ z, g z := by
  have h := draw Complex.ofRealHom hq hn ∅ a (by simp) (by simp; omega)
    (fun _ => 1) (by intros; rfl) g
  simpa [cav, ← sum_mul, ← Complex.ofReal_sum, hq.total] using h

theorem av_pair (hq : DistinctLaw q) (hn : d ≤ n) (hd : 3 ≤ d) (a b : Fin d) (hab : a ≠ b)
    (f g : Fin n → ℝ) :
    ((n : ℝ) - 1) * av q (fun x => f (x a) * g (x b)) =
      av q (fun x => f (x a) * ((∑ z, g z) - g (x a))) := by
  have h := draw (RingHom.id ℝ) hq hn {a} b (by simpa using hab.symm) (by simp; omega)
    (fun x => f (x a)) (fun x y h => congrArg f (h a (by simp))) g
  simpa [av] using h

theorem cav_pair (hq : DistinctLaw q) (hn : d ≤ n) (hd : 3 ≤ d) (a b : Fin d) (hab : a ≠ b)
    (f g : Fin n → ℂ) :
    ((n : ℂ) - 1) * cav q (fun x => f (x a) * g (x b)) =
      cav q (fun x => f (x a) * ((∑ z, g z) - g (x a))) := by
  have h := draw Complex.ofRealHom hq hn {a} b (by simpa using hab.symm) (by simp; omega)
    (fun x => f (x a)) (fun x y h => congrArg f (h a (by simp))) g
  simpa [cav] using h

theorem sum_sq_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa using s.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℝ)) f

end

end SteinerMatchings.Signs
