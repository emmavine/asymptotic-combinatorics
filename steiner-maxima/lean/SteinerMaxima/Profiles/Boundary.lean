module

public import SteinerMaxima.Profiles.Contribution
public import SteinerMaxima.Profiles.Characters
public import SteinerMaxima.Profiles.Normalization

@[expose] public section

/-! The boundary factors are positive and almost one on the imposed characters. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d p r : ℕ} {o : Bool} {x : Fin n → Fin r → ZMod p}
  {s z : Fin n → ℂ} {t a : ℝ} {E : System n}

theorem offset_nonneg (n : ℕ) (o : Bool) : 0 ≤ offset n o := by
  unfold offset
  split <;> positivity

theorem offset_small (n : ℕ) (o : Bool) : offset n o ≤ 1/n := by
  unfold offset
  split <;> first | exact le_rfl | positivity

theorem tiny (hn : 16 ≤ n) : 1/(n:ℝ) ≤ 1/8 := by
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 8 ≤ n by omega))

theorem offset_tiny (hn : 16 ≤ n) (o : Bool) : |offset n o| ≤ 1/8 := by
  rw [abs_of_nonneg (offset_nonneg _ _)]
  exact (offset_small _ _).trans (tiny hn)

theorem Pattern.factor (hp : Pattern s d t) (i : Fin n) :
    conj (s i + (t:ℂ)) = conj (s i) * ((1+t*(s i).re : ℝ):ℂ) := by
  cases hp with
  | ternary | binary => simp
  | projective hsq hr =>
    have hh : ((s i).re : ℂ) = s i := by
      rw [Complex.re_eq_add_conj,hr]
      ring
    rw [map_add,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_mul,hh,hr]
    linear_combination - ((1/n : ℝ):ℂ) * hsq i

theorem factor_lower (hn : 16 ≤ n) (hz : |t| ≤ 1/n) :
    Real.exp (t-2*(1/(n:ℝ))^2) ≤ 1+t := by
  have hh := hz.trans (tiny hn)
  have he : t^2 ≤ (1/(n:ℝ))^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  exact (Real.exp_le_exp.mpr (by linarith : t-2*(1/(n:ℝ))^2 ≤ t-2*t^2)).trans
    (exp_lower (by linarith [(abs_le.mp hh).1]))

theorem factor_sum (hn : 16 ≤ n) (hm : ∑ i, s i = -(n:ℂ)*t) (ht : 0 ≤ t) (ht' : t ≤ 1/n)
    (hu : ∀ i, ‖s i‖ = 1) {H : Finset (Fin n)} (hH : H.card ≤ 4) :
    -(7/(n:ℝ)) ≤ ∑ i ∈ Hᶜ, (t*(s i).re - 2*(1/(n:ℝ))^2) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hall : ∑ i, (s i).re = -(n:ℝ)*t := by
    rw [← Complex.re_sum,hm]
    simp
  have hh : ∑ i ∈ H, (s i).re ≤ 4 := by
    apply (sum_le_sum (s := H) fun i _ => (Complex.re_le_norm _).trans_eq (hu i)).trans
    simpa using (show (H.card : ℝ) ≤ 4 by exact_mod_cast hH)
  have hl : -5 ≤ ∑ i ∈ Hᶜ, (s i).re := by
    have := sum_add_sum_compl H (fun i => (s i).re)
    rw [hall] at this
    linarith [(le_div_iff₀ hpos).mp ht']
  have hc : ((Hᶜ).card:ℝ) ≤ n := by exact_mod_cast (card_le_univ Hᶜ).trans_eq (Fintype.card_fin n)
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hb : (n:ℝ)*(2*(1/(n:ℝ))^2) = 2/(n:ℝ) := by field_simp
  have ha := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*(1/(n:ℝ))^2)
  rw [hb] at ha
  simp only [div_eq_mul_inv] at ha ht' ⊢
  linarith [mul_le_mul_of_nonneg_left hl ht]

theorem boundary (hn : 16 ≤ n) (hp : Pattern s d t) (hm : ∑ i, s i = -(n:ℂ)*t)
    (ht : 0 ≤ t) (ht' : t ≤ 1/n) (hu : ∀ i, ‖s i‖ = 1) {H : Finset (Fin n)}
    (hH : H.card ≤ 4) (hprod : ∏ i ∈ Hᶜ, s i = 1) :
    Real.exp (-(7/(n:ℝ))) ≤ (∏ i ∈ Hᶜ, conj (Directions.scaled (vector s t) i)).re := by
  let f (i : Fin n) := gain t * (1+t*(s i).re)
  have he (i : Fin n) : conj (Directions.scaled (vector s t) i) = conj (s i) * (f i:ℂ) := by
    rw [vector_scaled (by omega),centered,map_mul,Complex.conj_ofReal,hp.factor]
    unfold f
    rw [Complex.ofReal_mul]
    ring
  have ha := (gain_bounds (t := t) (by rw [abs_of_nonneg ht]; linarith [tiny hn])).1
  simp only [he,prod_mul_distrib,← map_prod,hprod,map_one,one_mul,← Complex.ofReal_prod,
    Complex.ofReal_re]
  apply (Real.exp_le_exp.mpr (factor_sum hn hm ht ht' hu hH)).trans
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro i _
  have hx : |t*(s i).re| ≤ 1/n := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht ((Complex.abs_re_le_norm _).trans_eq (hu i))).trans ht'
  have hy := factor_lower hn hx
  exact hy.trans (le_mul_of_one_le_left ((Real.exp_pos _).le.trans hy) ha)

end

end SteinerMaxima.Profiles
