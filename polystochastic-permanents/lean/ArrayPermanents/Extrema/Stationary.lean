module

public import ArrayPermanents.Extrema.Projection

@[expose] public section

/-! The exact projected identities. The factorization is adapted from PerfectCovers.LocalLaw.Factorization. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

namespace Local

variable {w : Weights d n} {U v : Point d n} {C : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G} {χ : AddChar G ℂ}

def row (e : Point d n) (i : Fin d) (x : Cell d n) : ℂ := e (i,x i)

def factors (e : Point d n) (T : Finset (Fin d)) (x : Cell d n) : ℂ :=
  ∏ i ∈ T, (1-row e i x)

def drift (v : Point d n) (x : Cell d n) : ℂ := monomial v x - 1

def moment (w : Weights d n) (S : Finset (Cell d n)) (f : Cell d n → ℂ) : ℂ :=
  ∑ x ∈ S, (toss w x:ℂ) * f x

def center (w : Weights d n) (v : Point d n) (p : Coord d n) : ℂ :=
  moment w (star p) (drift v)

theorem moment_sub (w : Weights d n) (S : Finset (Cell d n)) (f g : Cell d n → ℂ) :
    moment w S f - moment w S g = moment w S (fun x => f x - g x) := by
  simp only [moment,mul_sub,sum_sub_distrib]

theorem moment_bound (hw : Polystochastic w) (S : Finset (Cell d n)) (f : Cell d n → ℂ) :
    ‖moment w S f‖ ≤ ∑ x ∈ S, toss w x * ‖f x‖ := by
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (toss_nonneg hw x)]

theorem moment_one (w : Weights d n) (S : Finset (Cell d n)) :
    moment w S (fun _ => 1) = ((∑ x ∈ S, toss w x : ℝ):ℂ) := by simp [moment]

theorem moment_drift (w : Weights d n) (v : Point d n) (S : Finset (Cell d n)) :
    moment w S (monomial v) = ((∑ x ∈ S, toss w x : ℝ):ℂ) + moment w S (drift v) := by
  rw [← moment_one,add_comm,← sub_eq_iff_eq_add,moment_sub]
  rfl

namespace Input

variable (h : Input w U v C)
include h

theorem proj_cancel (p : Coord d n) : mean U v p.1 * (1+ratio U v p) = conj (U p)*v p := by
  rw [ratio,add_sub_cancel,mul_div_cancel₀ _ (h.mean_ne p.1)]

theorem full_product :
    main U v (level w U) ^ n * ∏ p, (1+ratio U v p) = weight w U * ∏ p, v p := by
  have he : (∏ i, mean U v i)^n = ∏ p : Coord d n, mean U v p.1 := by
    rw [Fintype.prod_prod_type,← prod_pow]
    simp
  rw [main,mul_pow,he,mul_assoc,← prod_mul_distrib]
  simp only [h.proj_cancel,prod_mul_distrib,mul_assoc,weight]

theorem reduce (T : Finset (Fin d)) (x : Cell d n) :
    (∏ i ∈ T, v (i,x i)) * factors (error U v) T x =
      (∏ i ∈ T, mean U v i) * ∏ i ∈ T, U (i,x i) := by
  rw [factors,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [row,error,sub_sub_cancel,mul_left_comm,Complex.mul_conj',h.circle,
    Complex.ofReal_one,one_pow,mul_one]

theorem complete :
    moment w univ (fun x => monomial v x * factors (error U v) univ x) =
      (n:ℂ)*main U v (level w U) := by
  have he (x : Cell d n) :
      (toss w x:ℂ) * (monomial v x * factors (error U v) univ x) =
        ((n:ℂ)*∏ i, mean U v i) * ((prob w x:ℂ)*monomial U x) := by
    rw [monomial,h.reduce,toss,Complex.ofReal_mul,Complex.ofReal_natCast,monomial]
    ring
  simp only [moment,he,← mul_sum]
  change ((n:ℂ)*∏ i, mean U v i) * eval w U = _
  rw [h.peak.real,main]
  ring

theorem conditional (p : Coord d n) :
    moment w (star p) (fun x => monomial v x * factors (error U v) (univ.erase p.1) x) =
      main U v (level w U) * (1+ratio U v p) := by
  let T := univ.erase p.1
  let b := v p * ∏ i ∈ T, mean U v i
  have he (x : Cell d n) (hx : x ∈ star p) :
      (toss w x:ℂ) * (monomial v x * factors (error U v) T x) =
        b * (((n:ℂ)*(prob w x:ℂ)) * ∏ i ∈ T, U (i,x i)) := by
    have hh : monomial v x = v p * ∏ i ∈ T, v (i,x i) := by
      rw [monomial,← mul_prod_erase _ (fun i => v (i,x i)) (mem_univ p.1),(mem_star _ _).mp hx]
    rw [hh,mul_assoc (v p),h.reduce,toss,Complex.ofReal_mul,Complex.ofReal_natCast]
    unfold b
    ring
  rw [moment,sum_congr rfl he,← mul_sum]
  have hh := h.peak.coord p.1 p.2
  change _ * (∑ x ∈ star p, ((n:ℂ)*(prob w x:ℂ)) * ∏ i ∈ T, U (i,x i)) = _
  change (∑ x ∈ star p, ((n:ℂ)*(prob w x:ℂ)) * ∏ i ∈ T, U (i,x i)) =
    (level w U:ℂ) * conj (U p) at hh
  rw [hh,main,← mul_prod_erase _ (mean U v) (mem_univ p.1)]
  unfold b T
  linear_combination - (level w U:ℂ) * (∏ i ∈ univ.erase p.1, mean U v i) * h.proj_cancel p

theorem omitted (i : Fin d) :
    moment w univ (fun x => monomial v x * factors (error U v) (univ.erase i) x) =
      (n:ℂ)*main U v (level w U) := by
  have he := sum_congr (s₁:=univ) rfl (fun t _ => h.conditional (i,t))
  simp only [moment,← mul_sum,sum_add_distrib,h.centered,add_zero,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  rw [sum_stars (fun _ x => (toss w x:ℂ) *
    (monomial v x * factors (error U v) (univ.erase i) x)) i] at he
  exact he.trans (mul_comm _ _)

end Input

end Local

end

end ArrayPermanents.Extrema
