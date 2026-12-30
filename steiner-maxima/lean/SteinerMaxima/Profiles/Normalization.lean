module

public import SteinerMaxima.Profiles.Shift

@[expose] public section

/-! The unit vector associated to a centered character. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d p r : ℕ} {o : Bool} {x : Fin n → Fin r → ZMod p}
  {s z : Fin n → ℂ} {t a : ℝ} {E : System n}

def gain (t : ℝ) : ℝ := 1 / √(1-t^2)

def vector (s : Fin n → ℂ) (t : ℝ) : Vec (Fin n) :=
  fun i => centered s t (gain t) i / (√(n:ℝ):ℂ)

theorem gain_zero : gain 0 = 1 := by simp [gain]

theorem gain_nonneg (t : ℝ) : 0 ≤ gain t := by unfold gain; positivity

theorem gain_sq (ht : |t| ≤ 1/4) : gain t ^ 2 * (1-t^2) = 1 := by
  have hh : 0 < 1-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
  rw [gain,div_pow,one_pow,Real.sq_sqrt hh.le,div_mul_cancel₀ _ hh.ne']

theorem gain_bounds (ht : |t| ≤ 1/4) : 1 ≤ gain t ∧ gain t ^ 2 ≤ 2 := by
  have he := gain_sq ht
  have hh : t^2 ≤ 1/16 := by nlinarith [sq_abs t,abs_nonneg t]
  constructor
  · nlinarith [gain_nonneg t,mul_nonneg (sq_nonneg (gain t)) (sq_nonneg t)]
  · nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (gain t))]

theorem vector_scaled (hn : 0 < n) (s : Fin n → ℂ) (t : ℝ) :
    Directions.scaled (vector s t) = centered s t (gain t) := by
  funext i
  rw [Directions.scaled,vector,mul_div_cancel₀ _ (root_ne hn)]

theorem vector_linear (hs : ∑ i, s i = -(n:ℂ)*t) : Laws.linear (vector s t) = 0 := by
  simp only [Laws.linear,vector,centered,← sum_div,← mul_sum,sum_add_distrib,hs,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem scaled_herm (u v : Vec (Fin n)) :
    ∑ i, conj (Directions.scaled u i) * Directions.scaled v i = (n:ℂ)*herm u v := by
  rw [herm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Directions.scaled,Directions.scaled,map_mul,Complex.conj_ofReal,← root_sq n]
  ring

theorem vector_inner (hn : 0 < n) (hs : ∑ i, s i = -(n:ℂ)*t) (hz : ∑ i, z i = -(n:ℂ)*t) :
    (n:ℂ) * herm (vector s t) (vector z t) =
      (gain t:ℂ)^2 * ((∑ i, conj (s i) * z i) - (n:ℂ)*(t:ℂ)^2) := by
  rw [← scaled_herm,vector_scaled hn,vector_scaled hn]
  have he (i : Fin n) : conj (centered s t (gain t) i) * centered z t (gain t) i =
      (gain t:ℂ)^2 * (conj (s i)*z i + conj (s i)*t + z i*t + (t:ℂ)^2) := by
    rw [centered,centered,map_mul,map_add,Complex.conj_ofReal,Complex.conj_ofReal]
    ring
  simp only [he,← mul_sum,sum_add_distrib,← sum_mul,← map_sum,hs,hz,map_mul,map_neg,
    Complex.conj_ofReal,map_natCast,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem vector_unit (hn : 0 < n) (ht : |t| ≤ 1/4) (hs : ∑ i, s i = -(n:ℂ)*t)
    (hu : ∀ i, ‖s i‖ = 1) : energy (vector s t) = 1 := by
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (i : Fin n) : conj (s i)*s i = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ hne
  rw [← herm_self,vector_inner hn hs hs,Complex.ofReal_one]
  have hh : (gain t:ℂ)^2 * (1-(t:ℂ)^2) = 1 := by exact_mod_cast gain_sq ht
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination (n:ℂ) * hh

theorem vector_apart (hn : 0 < n) (ht : |t| ≤ 1/8) (hs : ∑ i, s i = -(n:ℂ)*t)
    (hz : ∑ i, z i = -(n:ℂ)*t) (hc : ∑ i, conj (s i)*z i = -(n:ℂ)*t) :
    ‖herm (vector s t) (vector z t)‖ ≤ 1/2 := by
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : herm (vector s t) (vector z t) = (gain t:ℂ)^2 * (-(t:ℂ) - (t:ℂ)^2) := by
    apply mul_left_cancel₀ hne
    rw [vector_inner hn hs hz,hc]
    ring
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans
  rw [norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have hp := (gain_bounds (t := t) (by linarith)).2
  have hh : |t|+|t|^2 ≤ 1/4 := by nlinarith [abs_nonneg t]
  exact (mul_le_mul hp hh (by positivity) (by norm_num)).trans (by norm_num)

end

end SteinerMaxima.Profiles
