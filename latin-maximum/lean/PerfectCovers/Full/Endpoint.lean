module

public import PerfectCovers.Full.Reduction
public import NearTransversals.Extraction
public import NearTransversals.Localization

@[expose] public section

/-! Full-degree coefficient extraction and localization at the zero marker. Adapted from Extraction and Localization. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Geometry NearTransversals.Moments NearTransversals.Prox Filter

namespace Full

variable {n k : ℕ} {u : Point n} {ε : ℝ} {w : Array3 n} {p : Parameters}

theorem extract_endpoint (w : Array3 n) (hn' : 0 < n) (hk : k ≤ n) :
    pairing (partialForm w k) test =
      (k.factorial * (permanent w k:ℂ) / ((n:ℂ)^2)^k) * weight n k ^ 3 := by
  have hn := hn'
  rw [partial_ordered hn, pairing_sum _ orderedForm _ (fun v _ => ordered_poly hn v) test_poly,
    ← ordered_permanent, sum_div, sum_mul,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [ordered_pairing hk,mul_ite,mul_zero]

theorem endpoint_test (w : Array3 n) (hn' : 0 < n) (hk : k ≤ n) :
    (normalized w k:ℂ) = pairing (partialForm w k) test := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hd : (n.descFactorial k:ℂ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [extract_endpoint w hn' hk,normalized,latinFactor,NearTransversals.falling,Moments.weight]
  push_cast
  rw [← pow_mul, Nat.mul_comm 2 k,pow_mul]
  field_simp

theorem localized_test (p : Parameters) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Array3 n, Polystochastic w →
      ∀ A : Finset (Point n), Cover w p.ε A →
        ‖pairing (partialForm w n) (residual p.α A)‖ ≤ p.C / n := by
  have he : p.ε ≤ 1 := by linarith [p.epsilon_small, p.alpha_small]
  obtain ⟨ρ,η,g⟩ := choose_gaps p.epsilon_pos he
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 6
    (show 0 ≤ 1-p.ε/4 by linarith) (by linarith [p.epsilon_pos])
  have hh := ht.const_mul (96 * extraCost ρ η)
  rw [mul_zero] at hh
  have hr : ∀ᶠ n : ℕ in atTop, ready ρ η n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1, hr, hh.eventually (gt_mem_nhds p.pos)] with n hn hr hs
  intro w hw A ha
  have hc := g.cost
  have hb : 0 ≤ 1-p.ε/4 := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hh := ha.marked_pairing hn hw p.alpha_pos.le p.alpha_small p.epsilon_small g hr 0
  have heq : partialForm w n = fun z => marked w 0 z ^ n := by
    funext z
    simp [partialForm,marked]
  rw [heq]
  have hpos := capCost_pos n
  refine (hh.trans (le_mul_of_one_le_left (by positivity)
    (show (1:ℝ) ≤ n+1 by simp))).trans ?_
  rw [le_div_iff₀ hn']
  calc
    _ = ((n+1:ℝ)*capCost n*n) * (extraCost ρ η * (1-p.ε/4)^n) := by ring
    _ ≤ (96*(n:ℝ)^6) * (extraCost ρ η * (1-p.ε/4)^n) :=
      mul_le_mul_of_nonneg_right (capCost_bound hn) (by positivity)
    _ = 96 * extraCost ρ η * ((n:ℝ)^6 * (1-p.ε/4)^n) := by ring
    _ ≤ p.C := le_of_lt hs
theorem full_remainder {L : Square n} (hn : 0 < n) {A : Finset (Point n)}
    (ha : Cover (graph L) p.ε A) :
    ((count L n : ℝ) / latinFactor n n : ℝ) -
      (∑ u ∈ allAxes A, part (graph L) n p.α u : ℂ) =
    pairing (partialForm (graph L) n) (residual p.α A) := by
  have he := endpoint_test (graph L) hn (le_refl n)
  rw [normalized,graph_permanent,pairing_sectors (graph L) n p.α A] at he
  rw [he,allAxes,sum_insert (ha.center_out hn)]
  ring

end Full

end

end PerfectCovers
