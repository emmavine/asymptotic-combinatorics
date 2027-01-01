module

public import ProperPlex.Flows.Encoding
public import ProperPlex.Flows.Degrees

@[expose] public section

namespace ProperPlex
open Finset Flows

/-- A pair of independently chosen dense plexes gives a zero-sum 3-flow.
The lower bound attains the trivial upper bound in the leading exponent. -/
theorem zero_sum_flows : ZeroSumFlows := by
  intro ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨N,_,ht⟩ := dense_plexes (1/4) (by norm_num) (by norm_num) (ε/4) he
  obtain ⟨r, hr⟩ := entropy_lower (ε/4) he
  refine ⟨max 37 (max N (2*r+1)), le_max_left _ _, ?_⟩
  intro n hn B hB
  let ρ := (n-1)/2
  have hρ : 18 ≤ ρ := by unfold ρ; omega
  have hp := hB.regular
  have hd := (steiner_obstruction n B hB ρ univ hp.full).2
  obtain ⟨a,s,hs,ha,hs',hda,hds⟩ := choose_degrees hd hρ
  have hq (k : ℕ) (hk : nearHalf ρ k) (hd' : steinerOK n k) :
      (∃ P, Plex (steiner B) k P) ∧
        Real.exp ((Real.log 2 - ε/2) * B.card) ≤ (plexCount (steiner B) k : ℝ) := by
    obtain ⟨hp',hl,_⟩ := (ht n (by omega)).2 B hB k (hk.dense hρ) hd'
    rw [Fintype.card_coe] at hl
    have hu := hr ρ (by unfold ρ; omega) k hk
    refine ⟨hp', le_trans (Real.exp_le_exp.mpr ?_) hl⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨⟨P,hP⟩,hl⟩ := hq a ha hda
  obtain ⟨⟨Q,hQ⟩,hu⟩ := hq s hs' hds
  refine ⟨⟨encode B (P,Q), zero_stars hp hs (P,Q) hP hQ⟩, ?_, count_le_all B⟩
  have hprod := count_ge_product hp hs
  have hlog : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hlog, show (Real.log 2 + Real.log 2 - ε) * B.card =
    (Real.log 2 - ε/2) * B.card + (Real.log 2 - ε/2) * B.card by ring, Real.exp_add]
  exact (mul_le_mul hl hu (Real.exp_pos _).le (by positivity)).trans (by exact_mod_cast hprod)

end ProperPlex
