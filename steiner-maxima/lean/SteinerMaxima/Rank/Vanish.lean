module

public import SteinerMaxima.Rank.Induction

@[expose] public section

/-! The fixed-order error tends uniformly to zero. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned FreeRows Mean

namespace Rank

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ T c e : ℝ} {H : Site n} {A j : ℕ}

open Filter Topology

lemma div_vanish (x : ℝ) :
    Tendsto (fun n : ℕ => x/(n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma sqrt_vanish (x : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt (x/(n:ℝ))) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using (div_vanish x).sqrt

lemma rest_vanish (M P T : ℝ) :
    Tendsto (rest M P T) atTop (𝓝 0) := by
  unfold rest
  simpa only [mul_zero,add_zero] using
    (div_vanish (10^17 * (M * (1+10*T)^2 + P))).add
      ((sqrt_vanish T).const_mul (10^19 * M))

lemma cube_vanish (M T : ℝ) (A : ℕ) (b : ℝ) (D : ℕ → ℝ)
    (hd : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun n => cubeCost M T A b (D n) n) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_mul,add_zero,cubeCost] using
    (((div_vanish (10^10)).mul_const (8*M)).add (((sqrt_vanish T).const_mul 50).mul_const M)).add
      ((hd.const_mul 8).add ((div_vanish (3+3*(A:ℝ))).mul_const (8*M+2^A * |b|)))

lemma vanish (A : ℕ) (T c e : ℝ) (j : ℕ) :
    Tendsto (fun n => (errors A T c e n j).1) atTop (𝓝 0) ∧
    Tendsto (fun n => (errors A T c e n j).2) atTop (𝓝 0) := by
  induction j with
  | zero => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | succ j ih =>
    refine ⟨?_,ih.1⟩
    let M := amount A T
    have hc := cube_vanish M T A (Series.before c e j) _ ih.2
    have hr := rest_vanish M (price M T j) T
    simpa only [errors,nextError,M,mul_zero,zero_mul,add_zero] using
      (((hr.add (((div_vanish T).const_mul 246).mul_const M)).add
        (ih.1.const_mul c)).add (hc.const_mul 6))

theorem uniform (A j : ℕ) (T c e : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u : Phase n, ∀ t : Table n, ∀ τ, Profile u t τ c e →
      Budget n T → (A:ℝ)+n*τ ≤ T → ∀ H : Site n, H.card+4*j ≤ A →
      ‖Y u t j H ∅ - free u H * (Series.coef c e j:ℂ)‖ ≤ ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((vanish A T c e j).1.eventually (gt_mem_nhds he))
  exact ⟨N, fun n hn _ _ _ h hb ht H hl => (h.approx hb ht hl).trans (hN n hn).le⟩

end Rank

end

end SteinerMaxima
