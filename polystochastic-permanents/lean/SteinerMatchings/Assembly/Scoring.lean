module

public import SteinerMatchings.Assembly.Estimates

@[expose] public section

/-! Saturation of the two-free upper bound for the deficit. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {ι : Type} {S : Finset ι} {t : ι → ℝ} {a η γ ε x : ℝ}

/-- Losing a fixed amount on a positive proportion of the directions suffices. -/
theorem sum_scores (ha : 0 < a) (hg : 0 < γ) (hg' : γ ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : (S.card : ℝ) ≤ (1+ε)*a) (ht : ∀ i ∈ S, |t i| ≤ 1+ε)
    (hx : |a*(1-x) - ∑ i ∈ S, t i| ≤ ε*a)
    (hw : ((S.filter fun i => 1-γ ≤ t i).card : ℝ) ≤ (1-η)*a) :
    γ*η - 4*ε ≤ x ∧ x ≤ 2+4*ε := by
  have hc : (1+ε)*(1+ε) ≤ 1+3*ε := by nlinarith
  have h₁ : ∑ i ∈ S, t i ≤ (1+3*ε-γ*η)*a := by
    calc
      _ ≤ ∑ i ∈ S, ((1+ε-γ) + if 1-γ ≤ t i then γ else 0) := by
        apply sum_le_sum
        intro i hi
        split_ifs with h
        · linarith [(abs_le.mp (ht i hi)).2]
        · linarith
      _ = (1+ε-γ)*S.card + γ*((S.filter fun i => 1-γ ≤ t i).card : ℝ) := by
        rw [sum_add_distrib,← sum_filter]
        simp [mul_comm]
        ring
      _ ≤ (1+ε-γ)*((1+ε)*a) + γ*((1-η)*a) :=
        add_le_add (mul_le_mul_of_nonneg_left hs (by linarith))
          (mul_le_mul_of_nonneg_left hw hg.le)
      _ ≤ _ := by
        rw [← mul_assoc,← mul_assoc,← add_mul]
        apply mul_le_mul_of_nonneg_right _ ha.le
        nlinarith
  have h₂ : -(∑ i ∈ S, t i) ≤ (1+3*ε)*a := by
    rw [← sum_neg_distrib]
    refine (sum_le_sum (g := fun _ => 1+ε) fun i hi => (neg_le_abs _).trans (ht i hi)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc ha.le)
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  constructor <;> apply (mul_le_mul_iff_right₀ ha).mp <;> linarith

theorem two_free_of_sectors (d : ℕ) (hd : 4 ≤ d) (h : BoundarySectors d)
    (hp : PhaseGap d) : TwoFree d := by
  obtain ⟨η,hη,M,_,hM⟩ := hp
  obtain ⟨γ,hg,hg',h⟩ := h η hη
  refine ⟨γ*η/2, by positivity, ?_⟩
  intro u hu
  let ε := min (min 1 η) (min (γ*η/8) (u/4))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨⟨he₁,he₂⟩,he₃,he₄⟩ :
      (ε ≤ 1 ∧ ε ≤ η) ∧ ε ≤ γ*η/8 ∧ ε ≤ u/4 := by
    have heq : ε ≤ min (min 1 η) (min (γ*η/8) (u/4)) := le_rfl
    simpa only [le_min_iff] using heq
  obtain ⟨N,hN,H⟩ := h ε he
  refine ⟨max N M,hN.trans (le_max_left _ _),?_⟩
  intro n hn E hE k hk
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨κ,T,f,hs,ht,hx,hw⟩ := H n hn₁ E hE k hk
  have ha : ((T.filter fun i => 1-γ ≤ f i).card : ℝ) ≤ (1-η)*n := by
    by_contra! hbig
    obtain ⟨q,hq,φ,hφ⟩ := hw
    have hm : n % d = 2 := by rw [hk,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    have hne : ((T.filter fun i => 1-γ ≤ f i).card : ℝ) ≤ (1+η)*n := by
      exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (hs.trans
        (mul_le_mul_of_nonneg_right (by linarith) hn'.le))
    exact hM n hn₂ hm q hq _ hbig.le hne φ hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2
  obtain ⟨hl,hu'⟩ := sum_scores hn' hg hg' he he₁ hs ht hx ha
  have hm := mainTerm_pos (r := 0) (k := k) (hN.trans hn₁) (by omega)
  exact ⟨(le_div_iff₀ hm).mp (le_trans (by linarith) hl),
    (div_le_iff₀ hm).mp (le_trans hu' (by linarith))⟩

end

end SteinerMatchings
