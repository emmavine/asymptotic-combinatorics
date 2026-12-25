module

public import IndepGray.Counterexample.FirstMoment

/-!
# Main theorem

`mainStatement : MainStatement` and its consequence `criterionFails : CriterionFails`.
-/

@[expose] public section

namespace IndepGray

open Finset

variable {n : ℕ}

theorem height_adj [DecidableEq (Vtx n)] {ω : Om n} {S T : IndepSet (H ω)}
    (h : (indepGraph (H ω)).Adj S T) : |height S.1 - height T.1| ≤ 1 := by
  rcases adj_cases h with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
  · rw [e, height, height, sum_insert hv, sub_add_cancel_right, abs_neg]; exact abs_ht v
  · rw [e, height, height, sum_insert hv, add_sub_cancel_right]; exact abs_ht v

open Classical in
/-- Balanced independent sets and balanced configurations. -/
theorem card_balanced (ω : Om n) [Fintype (IndepSet (H ω))] :
    (univ.filter fun S : IndepSet (H ω) => height S.1 = 0).card =
      (univ.filter fun c : Conf n => Good ω c ∧ height (toSet c) = 0).card := by
  have := sum_indep ω (fun S => if height S = 0 then 1 else 0)
  rw [← sum_filter, ← card_eq_sum_ones] at this
  rw [this, ← sum_filter, ← card_eq_sum_ones, filter_filter]

open Classical in
/-- For a choice with few balanced independent sets, parity holds but there is no path. -/
theorem no_path [DecidableEq (Vtx n)] (ω : Om n) [DecidableRel (H ω).Adj]
    (hω : (univ.filter fun c : Conf n => Good ω c ∧ height (toSet c) = 0).card <
      4 ^ (6 * (n + 1))) :
    (indepPoly (H ω)).eval (-1) = 0 ∧ ¬ HasHamiltonianCycle (indepGraph (H ω)) ∧
      ¬ HasHamiltonianPath (indepGraph (H ω)) := by
  have key : ∀ φ : ℤ → ℤ, ∀ α β, (∀ x, 0 < x → φ x = α) → (∀ x, x < 0 → φ x = β) →
      ∑ S : IndepSet (H ω), φ (height S.1) * sgn S = 4 ^ (6 * (n + 1)) * (α - β) := by
    intro φ α β hα hβ
    rw [← signed_sum ω φ α β hα hβ]
    have := sum_indep ω (fun S => φ (height S) * (-1 : ℤ) ^ S.card)
    simp only [sgn_toSet] at this
    rw [← this]
    rfl
  have h0 : (indepPoly (H ω)).eval (-1) = 0 := by
    have := key (fun _ => 1) 1 1 (fun _ _ => rfl) (fun _ _ => rfl)
    rw [eval_eq_sum_sgn]
    simpa using this
  suffices hp : ¬ HasHamiltonianPath (indepGraph (H ω)) from ⟨h0, fun hc => hp hc.path, hp⟩
  refine no_path_of_boundary h0 (fun S => height S.1) (fun S T h => height_adj h) ?_
  have h1 := key (fun x => if 0 < x then 1 else 0) 1 0 (fun x hx => ite_eq_left hx)
    (fun x hx => ite_eq_right (by omega))
  have h2 : ∑ S ∈ univ.filter (fun S : IndepSet (H ω) => 0 < height S.1), sgn S =
      4 ^ (6 * (n + 1)) := by
    rw [sum_filter]
    simpa [ite_mul] using h1
  rw [h2, abs_of_pos (by positivity)]
  rw [← card_balanced ω] at hω
  have h3 : ((univ.filter fun S : IndepSet (H ω) => height S.1 = 0).card : ℤ) <
      4 ^ (6 * (n + 1)) := by exact_mod_cast hω
  convert h3

/-- **Main theorem.** For every large `m` there is a connected graph on `59 m + 5` vertices, of
maximum degree at most 38 and with `I(H; -1) = 0`, whose graph of independent sets has neither a
Hamiltonian cycle nor a Hamiltonian path. -/
theorem mainStatement : MainStatement := by
  classical
  obtain ⟨n₀, h⟩ := exists_omega
  refine ⟨n₀ + 1, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨ω, hω⟩ := h n (by omega)
  have key := fun (i₁ : DecidableEq (Vtx n)) (i₂ : DecidableRel (H ω).Adj) => @no_path n i₁ ω i₂ hω
  refine ⟨Vtx n, inferInstance, H ω, card_Vtx n, connected ω,
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => degree_le ω v, ?_⟩
  exact key _ _

open Classical in
theorem criterionFails_of_main (h : MainStatement) : CriterionFails := by
  classical
  obtain ⟨m₀, h⟩ := h
  intro N
  obtain ⟨V, hV, H, hc, -, hd, h0, hC, hP⟩ := h (max m₀ N) (le_max_left _ _)
  refine ⟨V, hV, H, ?_, hd, fun hh => hC (hh.2 h0), fun hh => hP (hh.2 (by rw [h0]; simp))⟩
  rw [hc]
  have := le_max_right m₀ N
  omega

/-- Both parity criteria fail for arbitrarily large graphs of maximum degree at most 38. -/
theorem criterionFails : CriterionFails := criterionFails_of_main mainStatement

end IndepGray
