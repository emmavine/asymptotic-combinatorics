module

public import SteinerMaxima.Limit.Tannery

@[expose] public section

/-! Removing the auxiliary bound on the scaled defect. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Pinned Rank Decay Filter Topology

namespace Limit

variable {n : ℕ}
variable {d : ℕ} {α K : ℝ}

def Accurate (d N : ℕ) (α e : ℝ) : Prop :=
  ∀ n ≥ N, ∀ {k : ℕ} {u : Phase n} {t : Table n} {H : Site n} {τ : ℝ},
    Decay.Range n d k H.card α τ → Profile u t τ (d.choose 2) (Series.bonus d) →
    ‖total u t τ H k ⌊α*n⌋₊ - (Series.factor d:ℂ) * scale u τ H k‖ ≤ e

lemma wide (M : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, K ≤ x → M * Real.exp (-x/16) ≤ e := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul M
  rw [mul_zero] at h
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds he))
  refine ⟨16*max b 0,by positivity,fun x hx => ?_⟩
  rw [neg_div]
  exact (hb (x/16) (by linarith [le_max_left b (0:ℝ)])).le

theorem uniform (hd : 3 ≤ d) (hd' : d ≤ 4) (ha : 0 < α) {e : ℝ} (he : 0 < e) :
    ∃ N, Accurate d N α e := by
  obtain ⟨K,hK,hs⟩ := wide (2*big+‖(Series.factor d:ℂ)‖*2^8) he
  obtain ⟨N,hN⟩ := close_uniform hd hd' ha hK he
  refine ⟨N,?_⟩
  intro n hn k u t H τ p h
  by_cases hv : (n:ℝ)*τ ≤ K
  · exact hN ⟨n,k,H,u,t,τ,p,hv,h⟩ hn
  have hb := hs (n*τ) (le_of_not_ge hv)
  rw [← neg_mul,add_mul,mul_assoc ‖(Series.factor d:ℂ)‖] at hb
  refine (norm_sub_le _ _).trans (le_trans ?_ hb)
  rw [norm_mul]
  exact add_le_add (p.total_bound h.toRegular) (mul_le_mul_of_nonneg_left
    (p.scale_bound h.toRegular) (norm_nonneg _))

lemma simultaneous (ha : 0 < α) {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ d : ℕ, 3 ≤ d → d ≤ 4 → Accurate d N α e := by
  obtain ⟨M,hM⟩ := uniform (d:=3) le_rfl (by decide) ha he
  obtain ⟨N,hN⟩ := uniform (d:=4) (by decide) le_rfl ha he
  refine ⟨max M N,fun d hd hd' => ?_⟩
  interval_cases d
  · exact fun n hn => hM n (le_trans (le_max_left _ _) hn)
  · exact fun n hn => hN n (le_trans (le_max_right _ _) hn)

end Limit

end

end SteinerMaxima
