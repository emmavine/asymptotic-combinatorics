module

public import ArrayPermanents.Extrema.Characters

@[expose] public section

/-! Fourier expansion of the form on regular models and exclusion of extra classes. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Labels d n G} {C K : ℝ} {A : Finset (Point d n)}

theorem expanded_mass (hd : 0 < d) (hn : 0 < n) (ha : Regular a m) (hm : 0 < m)
    (x : Cell d n) :
    (n:ℂ)^d * (prob (model a m) x:ℂ) =
      ∑ χ : AddChar G ℂ, conj (χ (defect a x)) := by
  rw [← map_sum,AddChar.sum_apply_eq_ite]
  have he : (n:ℂ) = (m:ℂ) * (Fintype.card G:ℂ) := by exact_mod_cast ha.order hd
  rw [prob,model,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  split
  · rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,map_natCast]
    have hx : (n:ℂ)^d = (n:ℂ)^(d-1) * n := by
      rw [← pow_succ,Nat.sub_add_cancel hd]
    rw [hx]
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hn',hm']
    linear_combination he
  · simp

theorem expanded_eval (hd : 0 < d) (hn : 0 < n) (ha : Regular a m) (hm : 0 < m)
    (v : Point d n) :
    (n:ℂ)^d * eval (model a m) v =
      ∑ χ : AddChar G ℂ, ∏ i : Fin d, ∑ t : Fin n,
        conj (phase a χ (i,t)) * v (i,t) := by
  unfold eval
  rw [mul_sum]
  simp only [← mul_assoc,expanded_mass hd hn ha hm,sum_mul,← phase_defect,
    map_prod,Fintype.prod_sum,prod_mul_distrib]
  rw [sum_comm]

theorem match_of_regular (hd : 2 ≤ d) (hn : 0 < n) (ha : Regular a m) (hm : 0 < m)
    (hA : Family (model a m) C A) (hK : 0 ≤ K) (hn' : 2*(C*K)^d < n)
    (r : AddChar G ℂ → Point d n) (hr : ∀ χ, r χ ∈ keep (model a m) A 0)
    (hr' : ∀ χ, ∃ c : Fin d → ℂ, (∀ i, ‖c i‖ = 1) ∧ (∏ i, c i) = 1 ∧
      ∀ i t, r χ (i,t) = c i * phase a χ (i,t))
    (v : Point d n) (hv : v ∈ keep (model a m) A K) : ∃ χ, r χ = v := by
  by_contra hb
  push Not at hb
  have hc := hA.bound
  have hp : 0 ≤ C*K := mul_nonneg (by linarith) hK
  have hdh : 0 < d := by omega
  have hcard : (Fintype.card G:ℝ) ≤ n := by
    exact_mod_cast (show Fintype.card G ≤ n from
      (Nat.le_mul_of_pos_left _ hm).trans_eq (ha.order hdh).symm)
  have he (χ : AddChar G ℂ) (i : Fin d) :
      ‖∑ t, conj (phase a χ (i,t)) * v (i,t)‖ ≤ C*K := by
    obtain ⟨b,hb',_,hb''⟩ := hr' χ
    have hu : r χ ∈ keep (model a m) A K :=
      mem_filter.mpr ⟨(mem_filter.mp (hr χ)).1,(mem_filter.mp (hr χ)).2.trans hK⟩
    have hh := hA.close K hK _ hu _ hv (hb χ) i
    simpa only [hb'',map_mul,mul_assoc,← mul_sum,norm_mul,Complex.norm_conj,
      hb' i,one_mul] using hh
  have hle : (n:ℝ)^d * level (model a m) v ≤ n * (C*K)^d := by
    calc
      _ = ‖(n:ℂ)^d * eval (model a m) v‖ := by
        rw [norm_mul,norm_pow,Complex.norm_natCast,level]
      _ ≤ ∑ _χ : AddChar G ℂ, (C*K)^d := by
        rw [expanded_eval hdh hn ha hm]
        refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
        rw [norm_prod]
        have hprod := prod_le_prod₀ (s:=univ) (fun i _ => norm_nonneg _)
          (fun i _ => he χ i)
        simpa using hprod
      _ ≤ _ := by
        rw [sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hlarge := (hA.frame v (mem_filter.mp hv).1).large
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n:ℝ)^2 ≤ (n:ℝ)^d := pow_le_pow_right₀ hnn hd
  have h := mul_le_mul hpow hlarge (by norm_num) (by positivity)
  nlinarith [h.trans hle,mul_lt_mul_of_pos_left hn' (by positivity : 0 < (n:ℝ))]

theorem exact_threshold (hd : 2 ≤ d) (hn : 0 < n) (ha : Regular a m) (hm : 0 < m)
    (hA : Family (model a m) C A) (hK : 0 ≤ K) (hn' : 2*(C*K)^d < n)
    (hb : balance a = 0) :
    ∑ v ∈ keep (model a m) A K, weight (model a m) v = (Fintype.card G:ℂ) := by
  have hd' : 0 < d := by omega
  choose r hr hr' using fun χ : AddChar G ℂ =>
    exact_representative hA hn _ (phase_flat a χ) (model_eval hd' hn ha hm χ)
  have hi := distinct_representatives hd' ha hm hr'
  have he : keep (model a m) A K = univ.image r := by
    ext v
    constructor
    · intro hv
      obtain ⟨χ,hχ⟩ := match_of_regular hd hn ha hm hA hK hn' r hr hr' v hv
      exact mem_image.mpr ⟨χ,mem_univ _,hχ⟩
    · intro hv
      obtain ⟨χ,_,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨(mem_filter.mp (hr χ)).1,(mem_filter.mp (hr χ)).2.trans hK⟩
  have hw (χ : AddChar G ℂ) : weight (model a m) (r χ) = 1 := by
    obtain ⟨c,_,hc,he⟩ := hr' χ
    exact exact_weight (hr χ) hA χ hb hc he
  rw [he,sum_image hi.injOn]
  simp [hw,AddChar.card_eq]

end

end ArrayPermanents.Extrema
