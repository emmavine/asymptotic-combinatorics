module

public import ArrayPermanents.Extrema.LocalCompare

@[expose] public section

/-! A finite defect law, uniformly over labelled arrays at the prescribed counting cost. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {U : Point d n} {C : ℝ} {E : Finset (Coord d n)}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G}

def law (w : Weights d n) (a : Labels d n G) (E : Finset (Coord d n)) : ℝ :=
  (∑ χ, Local.term w a E χ).re / (Fintype.card G:ℝ)

def LocalEstimate (d : ℕ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ B : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n, Polystochastic w →
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (a : Labels d n G) (E : Finset (Coord d n)),
        cost w a ≤ C → E.card ≤ B → (∀ p ∉ E, rate w a p ≤ ρ) →
        ∀ (U : Point d n) (χ : AddChar G ℂ), Frame w U → Rays C U (phase a χ) →
          ‖weight w U - Local.term w a E χ‖ ≤ ε

theorem local_estimate (hd : 3 ≤ d) : LocalEstimate d := by
  intro C hc ε he
  let η := min 1 (ε/Local.price d C)
  have hp := Local.price_pos d hc
  have hη : 0 < η := by unfold η; positivity
  have hb : Local.price d C * η ≤ ε :=
    (mul_comm _ _).le.trans ((le_div_iff₀ hp).mp (min_le_right _ _))
  refine ⟨η/4,by positivity,?_⟩
  intro B
  obtain ⟨N,hN,hs⟩ := Local.thresholds d hc hη (min_le_left _ _) B
  refine ⟨N,hN,?_⟩
  intro n hn w hw G _ _ a E ha hE hl U χ hU hr
  have h : Local.Input w U (phase a χ) C :=
    ⟨hd,hw,hc,(hs n hn).large,hU,phase_flat _ _,hr⟩
  exact (Local.compare (hs n hn) h ha hE hl).trans hb

theorem law_transfer (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (a : Labels d n G) (E : Finset (Coord d n)) (p : AddChar G ℂ → Point d n)
    {ε δ : ℝ} (h : ‖(value w:ℂ) - (multiplier w:ℂ)*(∑ χ, weight w (p χ))/(n:ℂ)‖ ≤ ε)
    (hl : ∀ χ, ‖weight w (p χ) - Local.term w a E χ‖ ≤ δ) :
    |value w - multiplier w * (Fintype.card G / (n:ℝ)) * law w a E| ≤
      ε + (Fintype.card G / (n:ℝ))*δ := by
  obtain ⟨hp,hq⟩ := multiplier_range hw hd hn
  let z := ∑ χ, Local.term w a E χ
  have he : ‖(∑ χ, weight w (p χ)) - z‖ ≤ (Fintype.card G:ℝ)*δ := by
    unfold z
    rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun χ _ => hl χ).trans_eq
      (by simp [AddChar.card_eq]))
  have hf : ‖(value w:ℂ) - (multiplier w:ℂ)*z/(n:ℂ)‖ ≤
      ε + (Fintype.card G / (n:ℝ))*δ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h ?_)
    rw [← sub_div,← mul_sub,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ multiplier w),Complex.norm_natCast,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq).trans he) (Nat.cast_nonneg _)
  have hg := (Complex.abs_re_le_norm _).trans hf
  rw [Complex.sub_re,Complex.ofReal_re,Complex.div_natCast_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hg
  have hh : multiplier w * (Fintype.card G / (n:ℝ)) * law w a E =
      multiplier w * z.re / n := by
    unfold law z
    have hu : (Fintype.card G:ℝ) ≠ 0 := by positivity
    field_simp
  rwa [hh]

theorem law_empty (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (a : Labels d n G) (hb : balance a = 0) :
    |law w a ∅ - 1| ≤ 2*cost w a := by
  have he (χ : AddChar G ℂ) : ‖Local.term w a ∅ χ - 1‖ ≤ 2*cost w a := by
    let f := fun x => 1+(toss w x:ℂ)*Local.drift (phase a χ) x
    have ht (x : Cell d n) : ‖f x‖ ≤ 1 := by
      have hp := toss_nonneg hw x
      have hq : toss w x ≤ 1 := by
        let i : Fin d := ⟨0,by omega⟩
        exact (single_le_sum (f:=toss w) (fun y _ => toss_nonneg hw y)
          (vertex_star x i)).trans_eq (star_total hd hn hw _)
      have hh : f x = ((1-toss w x:ℝ):ℂ) + (toss w x:ℂ)*monomial (phase a χ) x := by
        unfold f Local.drift
        push_cast
        ring
      rw [hh]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,monomial_flat (phase_flat a χ),mul_one,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hq)]
      linarith
    have hu := telescope univ f (fun _ => 1) (show (1:ℝ) ≤ 1 from le_rfl) ht
      (fun _ => norm_one.le)
    simp only [prod_const_one,one_pow,one_mul] at hu
    have hs := Local.drift_l1 hw a χ univ
    rw [← cost_sum hd hn] at hs
    have hsum : ∑ x, ‖f x-1‖ ≤ 2*cost w a := by
      simpa only [f,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (toss_nonneg hw _)] using hs
    simpa [Local.term,Local.ordinaryProduct,hb,ordinary,f] using hu.trans hsum
  have hh : ‖(∑ χ, Local.term w a ∅ χ) - Fintype.card G‖ ≤
      (Fintype.card G:ℝ)*(2*cost w a) := by
    simpa only [sum_sub_distrib,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,mul_one] using
      (norm_sum_le univ (fun χ => Local.term w a ∅ χ - 1)).trans
        (sum_le_sum (fun χ _ => he χ))
  have hg := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re,Complex.natCast_re] at hg
  unfold law
  rw [div_sub_one (by positivity),abs_div,abs_of_pos (by positivity : 0 < (Fintype.card G:ℝ)),
    div_le_iff₀ (by positivity),mul_comm]
  exact hg

end

end ArrayPermanents.Extrema
