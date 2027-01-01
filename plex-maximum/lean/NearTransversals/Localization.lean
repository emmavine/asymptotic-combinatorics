module

public import NearTransversals.MarkExtraction
public import NearTransversals.Assembly

@[expose] public section

/-!
# Localization for every size below the order

The threshold depends on the scalar parameters alone. The result
below eliminates the localization hypothesis in the sector assembly.
-/

namespace NearTransversals

open Prox Filter

noncomputable section

theorem capCost_bound {n : ℕ} (hn : 1 ≤ n) :
    (n+1:ℝ) * capCost n * n ≤ 96 * (n:ℝ)^6 := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (n+1:ℝ) ≤ 2*n := by linarith
  have ht : 4+2*(n:ℝ) ≤ 6*n := by linarith
  unfold capCost
  calc
    _ ≤ 2*n * (6*n*(2*(n:ℝ))^3) * n := by gcongr
    _ = _ := by ring

theorem eventually_localization (p : Parameters) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Array3 n, Polystochastic w → ∀ k < n,
      ∀ A : Finset (Point n), Cover w p.ε A →
        ‖pairing (partialForm w k) (residual p.α A)‖ ≤ p.C / n := by
  have he : p.ε ≤ 1 := by linarith [p.epsilon_small, p.alpha_small]
  obtain ⟨ρ,η,g⟩ := choose_gaps p.epsilon_pos he
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 6
    (show 0 ≤ 1-p.ε/4 by linarith) (by linarith [p.epsilon_pos])
  have hh := ht.const_mul (96 * extraCost ρ η)
  rw [mul_zero] at hh
  have hr : ∀ᶠ n : ℕ in atTop, ready ρ η n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1, hr, hh.eventually (gt_mem_nhds p.pos)] with n hn hr hs
  intro w hw k hk A ha
  have hc := g.cost
  have hb : 0 ≤ 1-p.ε/4 := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  refine (ha.partial_pairing hn hw p.alpha_pos.le p.alpha_small p.epsilon_small g hr hk).trans ?_
  rw [le_div_iff₀ hn']
  calc
    _ = ((n+1:ℝ)*capCost n*n) * (extraCost ρ η * (1-p.ε/4)^n) := by ring
    _ ≤ (96*(n:ℝ)^6) * (extraCost ρ η * (1-p.ε/4)^n) :=
      mul_le_mul_of_nonneg_right (capCost_bound hn) (by positivity)
    _ = 96 * extraCost ρ η * ((n:ℝ)^6 * (1-p.ε/4)^n) := by ring
    _ ≤ p.C := le_of_lt hs

def Parameters.later (p : Parameters) (N : ℕ) : Parameters :=
  { p with start := max p.start N, first := p.first.trans (le_max_left _ _) }

theorem localization (p : Parameters) : ∃ N, Localization AllSizes (p.later N) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_localization p)
  exact ⟨N,fun _ hn w hw k hk _ => hN _ ((le_max_right _ _).trans hn) w hw k hk⟩

theorem weighted_after_localization {sizes : ℕ → ℕ → Prop} (p : Parameters)
    (hsep : Separation p) (heval : TestEvaluation sizes p)
    (hconst : ConstantSector sizes p) (hmix : MixedSector sizes p) :
    WeightedEstimate sizes := by
  obtain ⟨N,hN⟩ := localization p
  have hs : ∀ n ≥ (p.later N).start, p.start ≤ n :=
    fun _ hn => (le_max_left _ _).trans hn
  exact weighted_of_sectors (p.later N)
    (fun n hn => hsep n (hs n hn))
    (fun n hn => extraction_of_evaluation heval n (hs n hn))
    (fun n hn w hw k hk _ => hN n hn w hw k hk trivial)
    (fun n hn => hconst n (hs n hn))
    (fun n hn => hmix n (hs n hn))

theorem near_after_localization (p : Parameters) (hsep : Separation p)
    (heval : TestEvaluation NearSize p) (hconst : ConstantSector NearSize p)
    (hmix : MixedSector NearSize p) : NearEstimate ∧ NearExistence := by
  have h := near_of_weighted (weighted_after_localization p hsep heval hconst hmix)
  exact ⟨h, existence_of_near h⟩

end

end NearTransversals
