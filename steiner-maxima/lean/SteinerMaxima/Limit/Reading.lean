module

public import SteinerMaxima.Limit.Test

@[expose] public section

/-! Replacing the degree test and using the fixed-order profile. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Pinned Rank Decay Filter Topology

namespace Limit

variable {n : ℕ}
variable {d : ℕ} {α K : ℝ}

def observed (p : Sample d α K) (j : ℕ) := X p.u p.t (pick p) j 0 p.H ∅

def basic (d j : ℕ) : ℂ := Series.coef (d.choose 2) (Series.bonus d) j

lemma loss (p : Sample d α K) {A j : ℕ} {T δ : ℝ} (hd : 0 ≤ δ)
    (hb : Budget p.size T) (ht : (A:ℝ)+p.size*p.τ ≤ T) (hj : p.H.card+4*j ≤ A)
    (hf : ∀ i, i ≤ 4*j → ‖(pick p - 1) i‖ ≤ δ) :
    ‖observed p j - Y p.u p.t j p.H ∅‖ ≤ 2^8*Real.exp (room T)*δ := by
  have he : ((p.H.card + (∅ : Site p.size).card + 4*j:ℕ):ℝ) + p.size*p.τ ≤ T := by
    rw [card_empty,add_zero]
    exact le_trans (add_le_add (by exact_mod_cast hj) le_rfl) ht
  have hr := (recurrence p.profile.centered (pick p - 1)).term p.profile.control hb hd
    (H:=p.H) (S:=∅) (b:=0) he (fun i _ hi => hf i (by omega))
  rw [X_sub, Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,← Y] at hr
  rw [mul_assoc]
  exact hr.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) p.data.cut)
    (level_fixed hb.nonneg hd j) (level_nonneg hb.nonneg hd j) (by positivity))

theorem reading (ha : 0 < α) (hK : 0 ≤ K) (j : ℕ) :
    Tendsto (fun p : Sample d α K => observed p j - free p.u p.H * basic d j)
      (far d α K) (𝓝 0) := by
  let A := 8+4*j
  let T := (A:ℝ)+K
  have ht : 0 ≤ T := by unfold T; positivity
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hε := half_pos he
  let M := (2:ℝ)^8*Real.exp (room T)
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨N,hN⟩ := Rank.uniform A j T (d.choose 2) (Series.bonus d) (half_pos hε)
  filter_upwards [sizes.eventually (eventually_ge_atTop N),budget ht,
    test ha j (div_pos hε hm)] with p hn hb hf
  have ht' : (A:ℝ)+p.size*p.τ ≤ T := by unfold T; linarith only [p.close]
  have hj : p.H.card+4*j ≤ A := Nat.add_le_add_right p.data.cut _
  have hx := loss p (div_pos hε hm).le hb ht' hj hf
  change _ ≤ M*(ε/2/M) at hx
  rw [mul_div_cancel₀ _ hm.ne'] at hx
  have hy := hN _ hn _ _ _ p.profile hb ht' p.H hj
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (Y p.u p.t j p.H ∅) _) ?_
  exact lt_of_le_of_lt (add_le_add hx hy) (by linarith)

end Limit

end

end SteinerMaxima
