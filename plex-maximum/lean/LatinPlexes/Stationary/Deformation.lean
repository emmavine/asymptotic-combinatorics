module

public import LatinPlexes.Endpoint.Estimate
public import LatinPlexes.Characters.Classification

@[expose] public section

/-! Passing from the flat array to every supported polystochastic perturbation. -/

namespace LatinPlexes.StationaryResults

open NearTransversals PerfectCovers Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

open LatinPlexes.Characters

section Reflection

variable {N : ℕ} {S T : Array3 N} {ε : ℝ} {u : Point N}

def reflected (T S : Array3 N) : Array3 N := fun x y z => 2 * T x y z - S x y z

theorem reflected_poly (ht : Polystochastic T) (hs : Polystochastic S)
    (h : ∀ x y z, S x y z ≤ 2 * T x y z) : Polystochastic (reflected T S) where
  nonneg x y z := sub_nonneg.mpr (h x y z)
  symbol x y := by
    simp only [reflected,sum_sub_distrib,← mul_sum,ht.symbol,hs.symbol]
    norm_num
  column x z := by
    simp only [reflected,sum_sub_distrib,← mul_sum,ht.column,hs.column]
    norm_num
  row y z := by
    simp only [reflected,sum_sub_distrib,← mul_sum,ht.row,hs.row]
    norm_num

theorem form_reflected (T S : Array3 N) (u : Point N) :
    form (reflected T S) u + form S u = 2 * form T u := by
  simp only [form,reflected,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,
    sub_mul,sum_sub_distrib,sub_div,sub_add_cancel,mul_div_assoc',mul_sum]
  simp only [mul_assoc]

theorem high_transfer (hn : 0 < N) (ht : Polystochastic T) (hs : Polystochastic S)
    (h : ∀ x y z, S x y z ≤ 2 * T x y z) (hu : High T ε u) : High S (2*ε) u := by
  have hb := (reflected_poly ht hs h).form_bound hn hu.1
  have hh := norm_add_le (form (reflected T S) u) (form S u)
  rw [form_reflected,norm_mul,Complex.norm_ofNat] at hh
  exact ⟨hu.1,by linarith [hu.2]⟩

end Reflection

variable {G : Type} [Group G] {n r : ℕ} {e : G ≃ Fin n} {T : Array3 (r*n)}
    {u : Point (r*n)} {p : Parameters}

/-- Uniqueness for the perturbed array only requires one large overlap. -/
theorem classify (hr : 0 < r) (ht : Polystochastic T) (hs : Supported (table e) r T)
    (hu : Peak T p.ε u) : ∃ χ : G →* Circle, Equivalent (axis e r χ) u := by
  have hn := order_pos e hr
  have hp := p.epsilon_pos
  have he : 0 ≤ 2*p.ε := by positivity
  have hflat := flat_poly e hr
  have hh := high_transfer hn ht hflat hs.2 hu.1
  obtain ⟨v,_,hv,hd⟩ := full_approximation hflat hn he (Endpoint.small p) u trivial hh
  obtain ⟨χ,hχ⟩ := first_overlap hr he (Endpoint.small p) hv
  have hm := pow_le_pow_left₀ (distance_nonneg _ _ _) (hd 0) 2
  rw [distance_sq hv.1.1 hu.1.1,hχ,mul_pow,Real.sq_sqrt he] at hm
  have hc : Peak T p.ε (axis e r χ) :=
    peak_of_stationary hn (stationary hr ht hs χ) (by linarith)
  refine ⟨χ,(Directions.unique ht hn hp.le p.tiny _ _ hc hu).mp ?_⟩
  intro h
  linarith only [h 0,hm,p.tiny]

end

end LatinPlexes.StationaryResults
