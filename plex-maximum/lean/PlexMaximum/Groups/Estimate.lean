module

public import PlexMaximum.Groups.Characters
public import LatinPlexes.Main

@[expose] public section

/-! Relative estimates on supported arrays, including a trivial abelianization. -/

namespace PlexMaximum.Groups

open NearTransversals PerfectCovers Finset Filter
open LatinPlexes (table Test full fullScale)
open scoped Classical ComplexConjugate

noncomputable section

/-- The error is measured in units of the actual number of characters. -/
theorem group_input {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ (G : Type) [Group G] [Fintype G] (e : G ≃ Fin n),
      GroupCondition r G →
      Test (table e) r (r*n) (Nat.card (Group.Abelianization G)) δ := by
  obtain ⟨s,p,hp⟩ := compatible_parameters
  obtain ⟨M,hM⟩ := eventually_atTop.1 (LatinPlexes.Endpoint.estimate hp.fits hd)
  refine ⟨M,?_⟩
  intro n hn G _ _ e hc T ht hs
  have hn' : M ≤ r*n := hn.trans (Nat.le_mul_of_pos_left n hr)
  obtain ⟨A,_,hA,ha⟩ := hM _ hn' T ht
  have hq := LatinPlexes.StationaryResults.count_classes (p := p) hr ht hs hA
  have hpos : 0 < Nat.card (Group.Abelianization G) := Nat.card_pos
  rw [total (p := p) hr hc ht hs hA,hq] at ha
  exact LatinPlexes.StationaryResults.normalize hpos ha

/-- The pivot transfer and removal of projection multiplicities are uniform in the group. -/
theorem group_estimate {r : ℕ} (hr : 1 ≤ r) : PlexMaximum.GroupEstimate r := by
  intro ε he
  obtain ⟨δ,hd,N,hN⟩ := LatinPlexes.Assembly.reduce LatinPlexes.Mean.transfer
    LatinPlexes.unweight hr 0 he
  obtain ⟨M,hM⟩ := group_input hr hd
  refine ⟨max 1 (max M N),le_max_left _ _,?_⟩
  intro n hn G _ _ e hc
  have hn' := (le_max_right 1 (max M N)).trans hn
  have hn1 := (le_max_left 1 (max M N)).trans hn
  have hq : (1:ℝ) ≤ Nat.card (Group.Abelianization G) := by
    exact_mod_cast (Nat.card_pos (α := Group.Abelianization G))
  have ha := hN n ((le_max_right M N).trans hn') hn1 (table e) (LatinPlexes.Upper.latin_table e)
    _ hq (hM n ((le_max_left M N).trans hn') G e hc)
  simp only [LatinPlexes.Assembly.Normalized,Nat.sub_zero,
    LatinPlexes.Upper.scale_full hn1 hr,full] at ha ⊢
  exact ha

end

end PlexMaximum.Groups
