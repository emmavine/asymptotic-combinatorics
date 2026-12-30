module

public import ArrayPermanents.Extrema.Fibres

@[expose] public section

/-! Exact character classes on regular models, including all phase factors. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open PerfectCovers.Groups (product_character)

variable {m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Labels d n G} {w : Weights d n} {C : ℝ} {A : Finset (Point d n)}

def phase (a : Labels d n G) (χ : AddChar G ℂ) : Point d n :=
  fun p => χ (a p.1 p.2)

theorem phase_flat (a : Labels d n G) (χ : AddChar G ℂ) : flat (phase a χ) :=
  fun p => χ.norm_apply _

theorem phase_defect (a : Labels d n G) (χ : AddChar G ℂ) (x : Cell d n) :
    ∏ i, phase a χ (i,x i) = χ (defect a x) :=
  product_character χ _ _

theorem phase_total (a : Labels d n G) (χ : AddChar G ℂ) :
    ∏ p, phase a χ p = χ (balance a) := by
  rw [Fintype.prod_prod_type]
  simp only [phase,product_character,balance]

theorem model_eval (hd : 0 < d) (hn : 0 < n) (ha : Regular a m) (hm : 0 < m)
    (χ : AddChar G ℂ) : eval (model a m) (phase a χ) = 1 := by
  have he (x : Cell d n) : (prob (model a m) x:ℂ) * χ (defect a x) =
      (prob (model a m) x:ℂ) := by
    by_cases hz : defect a x = 0
    · rw [hz,χ.map_zero_eq_one,mul_one]
    simp [prob,model,hz]
  simp only [eval,phase_defect,he,← Complex.ofReal_sum,(model_valid ha hm).total hd hn,
    Complex.ofReal_one]

theorem eval_scaled {u v : Point d n} {c : Fin d → ℂ}
    (hu : ∀ i t, u (i,t) = c i * v (i,t)) :
    eval w u = (∏ i, c i) * eval w v := by
  simp only [eval,hu,prod_mul_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem exact_representative (hw : Family w C A) (hn : 0 < n)
    (v : Point d n) (hf : flat v) (he : eval w v = 1) :
    ∃ u ∈ keep w A 0, ∃ c : Fin d → ℂ, (∀ i, ‖c i‖ = 1) ∧ (∏ i, c i) = 1 ∧
      ∀ i t, u (i,t) = c i * v (i,t) := by
  obtain ⟨u,hu,hr⟩ := hw.round 0 le_rfl (by simp) v hf (by simp [he])
  choose c hc hl using hr
  have hu' (i : Fin d) (t : Fin n) : u (i,t) = c i * v (i,t) := by
    have hh := single_le_sum (s:=univ) (f:=fun x => ‖u (i,x) - c i * v (i,x)‖^2)
      (fun x _ => sq_nonneg _) (mem_univ t)
    have hz := le_antisymm (hh.trans (hl i)) (by rw [mul_zero]; exact sq_nonneg _)
    simpa [sub_eq_zero] using hz
  have hfr := hw.frame u (mem_filter.mp hu).1
  have h1 : level w u = 1 := by
    have hn' : 0 < (n:ℝ) := by positivity
    have ha := (mem_filter.mp hu).2
    exact le_antisymm hfr.le (by nlinarith)
  have hc' := hfr.real
  rw [h1,Complex.ofReal_one,eval_scaled hu',he,mul_one] at hc'
  exact ⟨u,hu,c,hc,hc',hu'⟩

theorem exact_weight {u : Point d n} {c : Fin d → ℂ}
    (hu : u ∈ keep w A 0) (hw : Family w C A) (χ : AddChar G ℂ) (hb : balance a = 0)
    (hc : ∏ i, c i = 1) (he : ∀ i t, u (i,t) = c i * phase a χ (i,t)) :
    weight w u = 1 := by
  have hfr := hw.frame u (mem_filter.mp hu).1
  have hn := hfr.size
  have h1 : level w u = 1 := by
    have hn' : 0 < (n:ℝ) := by positivity
    have ha := (mem_filter.mp hu).2
    exact le_antisymm hfr.le (by nlinarith)
  have hp : ∏ p, u p = 1 := by
    rw [Fintype.prod_prod_type]
    simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow,hc,
      one_pow,one_mul]
    rw [← Fintype.prod_prod_type,phase_total,hb,χ.map_zero_eq_one]
  rw [weight,h1,Complex.ofReal_one,one_pow,one_mul,← map_prod,hp,map_one]

theorem distinct_representatives (hd : 0 < d) (ha : Regular a m) (hm : 0 < m)
    {r : AddChar G ℂ → Point d n}
    (h : ∀ χ, ∃ c : Fin d → ℂ, (∀ i, ‖c i‖ = 1) ∧ (∏ i, c i) = 1 ∧
      ∀ i t, r χ (i,t) = c i * phase a χ (i,t)) :
    Function.Injective r := by
  intro χ ψ he
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨c,hc,_,hu⟩ := h χ
  obtain ⟨b,_,_,hv⟩ := h ψ
  have he' (y : G) : c i * χ y = b i * ψ y := by
    obtain ⟨t,rfl⟩ := ha.onto hm i y
    simpa only [phase,he] using (hu i t).symm.trans (by rw [he]; exact hv i t)
  have hz := he' 0
  rw [χ.map_zero_eq_one,ψ.map_zero_eq_one,mul_one,mul_one] at hz
  have hp : c i ≠ 0 := norm_ne_zero_iff.mp (by rw [hc i]; exact one_ne_zero)
  exact DFunLike.ext _ _ fun y => mul_left_cancel₀ hp (by rw [he' y,hz])

end

end ArrayPermanents.Extrema
