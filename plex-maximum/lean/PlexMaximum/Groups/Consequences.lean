module

public import PlexMaximum.Groups.Conclusion

@[expose] public section

/-! Exact vanishing in all orders and the eventual criterion for existence. -/

namespace PlexMaximum.Groups

open LatinPlexes (table full fullScale)
open Finset
open scoped Classical

noncomputable section

/-- Pairing images of inverses shows that every even index is admissible. -/
theorem even_condition {r : ℕ} (he : Even r) (G : Type) [Group G] [Fintype G] :
    GroupCondition r G := by
  change (∏ g : G, Group.Abelianization.of g)^r = 1
  have hp : (∏ x : G, Group.Abelianization.of x) =
      (∏ x : G, Group.Abelianization.of x)⁻¹ := by
    simpa only [Equiv.inv_apply,map_inv,prod_inv_distrib] using
      (Equiv.prod_comp (Equiv.inv G) (fun x => Group.Abelianization.of x)).symm
  obtain ⟨k,hk⟩ := he
  rw [hk,pow_add]
  conv_lhs => lhs; rw [hp,inv_pow]
  exact inv_mul_cancel _

theorem vanishing {r n : ℕ} {G : Type} [Group G] [Fintype G] (e : G ≃ Fin n)
    (hc : ¬GroupCondition r G) : full (table e) r = 0 :=
  Nat.eq_zero_of_not_pos fun hp => hc (group_necessity e hp)

/-- The threshold can be chosen independently of the group and the labelling. -/
theorem eventual_positive_iff {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (G : Type) [Group G] [Fintype G] (e : G ≃ Fin n),
      0 < full (table e) r ↔ GroupCondition r G := by
  obtain ⟨N,hN,ht⟩ := group_estimate hr (1/2) (by norm_num)
  refine ⟨N,hN,?_⟩
  intro n hn G _ _ e
  refine ⟨group_necessity e,fun hc => ?_⟩
  have hv : 0 < fullScale n r := by
    rw [← LatinPlexes.Upper.scale_full (hN.trans hn) hr]
    exact LatinPlexes.Upper.scale_pos (hN.trans hn) hr le_rfl
  have hq : 0 < (Nat.card (Abelianization G) : ℝ) := by
    change 0 < (Nat.card (Group.Abelianization G) : ℝ)
    exact_mod_cast (Nat.card_pos (α := Group.Abelianization G))
  have ha : 0 < (full (table e) r : ℝ) := by
    linarith only [(abs_le.mp (ht n hn G e hc)).1,mul_pos hq hv]
  exact_mod_cast ha

end

end PlexMaximum.Groups
