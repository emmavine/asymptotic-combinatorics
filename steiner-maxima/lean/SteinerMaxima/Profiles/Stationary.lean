module

public import SteinerMaxima.Profiles.Conditional
public import SteinerMatchings.Saturation.Cost

@[expose] public section

/-! A pointwise conditional equation implies the full stationary equation. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {d n p r k : ℕ} {o : Bool} {E G : System n} {v u : Vec (Fin n)} {ε ξ δ γ τ : ℝ}

theorem form_moment (hn : 0 < n) (w : Table r n) (v : Vec (Fin n)) :
    Laws.form w v = moment w (Directions.scaled v) / (n:ℂ)^r := by
  rw [← SteinerMatchings.Saturation.form_scaled hn]
  simp only [Signs.cav,Laws.density,SteinerMatchings.Saturation.rowValue,moment,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,sum_div,div_mul_eq_mul_div]

theorem place_moment (hn : 0 < n) (i : Fin n) (u v : Vec (Fin n)) :
    (∑ y : Word r n, coefficient (completion (r+1) E) (Laws.cons i y) *
      (u (Laws.cons i y 0) * ∏ j : Fin r, v (Laws.cons i y j.succ))) =
    u i / (√(n:ℝ):ℂ) * Laws.form (fixed E i r) v := by
  simp only [Laws.form,evaluate,coefficient,fixed,cons_zero,cons_succ,
    Complex.ofReal_pow,Complex.ofReal_mul,pow_succ,mul_sum]
  have hw := root_ne hn
  apply sum_congr rfl
  intro y _
  field_simp

theorem stationary (hn : 0 < n) {a : ℝ} (hm : ∀ i, moment (fixed E i r) (Directions.scaled v) =
    (n:ℂ)^r * (a:ℂ) * conj (Directions.scaled v i)) (j : Fin (r+1)) (u : Vec (Fin n)) :
    atPlace (completion (r+1) E) j u v = (a:ℂ) * herm v u := by
  rw [interchange (Design.completion_symmetric _ _) j 0,cons_eval,Laws.sum_cons,herm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [place_moment hn,form_moment hn,hm,Directions.scaled,map_mul,Complex.conj_ofReal]
  have hw := root_ne hn
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem peak_of_rate (hd : 3 ≤ d) (hn : d ≤ n) {a : ℝ} (hv : energy v = 1)
    (hu : 1-ε ≤ a) (hm : ∀ i, moment (fixed E i (d-1)) (Directions.scaled v) =
      (n:ℂ)^(d-1) * (a:ℂ) * conj (Directions.scaled v i)) :
    Peak (completion d E) ε v ∧ value (completion d E) v = a := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+1 := ⟨d-1,by omega⟩
  have hh := stationary (r := r) (by omega : 0 < n) hm
  have he := hh 0 v
  rw [same,herm_self,hv,Complex.ofReal_one,mul_one] at he
  have ha : value (completion (r+1) E) v = a := by rw [value,he,Complex.ofReal_re]
  exact ⟨⟨hv,by rw [ha]; exact hu,by rw [ha]; exact he,by rw [ha]; exact hh⟩,ha⟩

end

end SteinerMaxima.Profiles
