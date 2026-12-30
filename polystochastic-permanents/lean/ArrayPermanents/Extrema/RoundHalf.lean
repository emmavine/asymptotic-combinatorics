module

public import ArrayPermanents.Extrema.LocalLaw
public import ArrayPermanents.Extrema.Density

@[expose] public section

/-! Rounding regular labels with small defect and discarding the remaining classes. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Labels d n G} {m : ℕ} {C K ε δ : ℝ} {A S T : Finset (Point d n)}

theorem regular_orthogonal (ha : Regular a m) {χ ψ : AddChar G ℂ} (h : χ ≠ ψ)
    (i : Fin d) : ∑ t, conj (phase a χ (i,t)) * phase a ψ (i,t) = 0 := by
  have he (t : Fin n) : conj (phase a χ (i,t)) * phase a ψ (i,t) =
      (ψ-χ) (a i t) := by
    rw [phase,phase,AddChar.sub_apply,PerfectCovers.Rigidity.char_conj,mul_comm]
  rw [sum_congr rfl fun t _ => he t,ha.sum i (ψ-χ),
    AddChar.sum_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr h.symm),smul_zero]

theorem round_regular (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hA : Family w C A) (hn' : 4*C < n) (ha : Regular a m) (hc : cost w a ≤ 1) :
    ∃ p : AddChar G ℂ → Point d n, Function.Injective p ∧
      (∀ χ, p χ ∈ keep w A 2) ∧ ∀ χ, Rays (C*2) (p χ) (phase a χ) := by
  have he (χ : AddChar G ℂ) : (n:ℝ)*(1-‖eval w (phase a χ)‖) ≤ 2 := by
    have hh := Local.drift_l1 hw a χ univ
    rw [← cost_sum hd hn] at hh
    have ht := (Local.moment_bound hw _ _).trans hh
    have hu := Local.moment_drift w (phase a χ) univ
    rw [toss_total (by omega) hn hw,Complex.ofReal_natCast] at hu
    have hv : Local.moment w univ (monomial (phase a χ)) = (n:ℂ)*eval w (phase a χ) := by
      simp only [Local.moment,toss,monomial,Complex.ofReal_mul,Complex.ofReal_natCast,
        mul_assoc,← mul_sum,eval]
    rw [hv,add_comm,← sub_eq_iff_eq_add] at hu
    rw [← hu] at ht
    have hr := norm_sub_norm_le (n:ℂ) ((n:ℂ)*eval w (phase a χ))
    rw [norm_mul,Complex.norm_natCast,norm_sub_rev] at hr
    linarith
  choose p hp hr using fun χ => hA.round 2 (by norm_num) (by linarith [hA.bound])
    _ (phase_flat a χ) (he χ)
  refine ⟨p,?_,hp,hr⟩
  intro χ ψ h
  by_contra hb
  have ht := hr χ
  rw [h] at ht
  have hu := ht.symm.trans (hr ψ)
  have he' (χ : AddChar G ℂ) (i : Fin d) : ∑ t, ‖phase a χ (i,t)‖^2 = (n:ℝ) := by
    simp [phase,AddChar.norm_apply]
  have hx := rays_correlation (he' χ) (he' ψ) hu ⟨0,by omega⟩
  rw [regular_orthogonal ha hb,norm_zero] at hx
  linarith

theorem discard_small (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (hA : Family w C A)
    (hT : T ⊆ S) (hS : S ⊆ A) (he : Approximation w S ε)
    (hc : (S.card:ℝ) - T.card ≤ δ*n) : Approximation w T (ε+δ) := by
  have hu : ‖∑ u ∈ S \ T, weight w u‖ ≤ δ*n := by
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun u hu => hA.mass u (hS (mem_sdiff.mp hu).1))).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hT,Nat.cast_sub (card_le_card hT)]
    exact hc
  obtain ⟨hp,hq⟩ := multiplier_range hw hd hn
  unfold Approximation at he ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he ?_)
  rw [← sub_div,← mul_sub,← sum_sdiff_eq_sub hT,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ multiplier w),Complex.norm_natCast]
  exact (div_le_iff₀ (by positivity)).mpr
    ((mul_le_of_le_one_left (norm_nonneg _) hq).trans hu)

end

end ArrayPermanents.Extrema
