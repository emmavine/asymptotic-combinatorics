module

public import MatchingPositivity.Virial

/-! # The three theorems -/

@[expose] public section

open Filter Topology

namespace MatchingPositivity

/-- Strict positivity for almost all regular bipartite graphs with given parts. -/
theorem givenParts : GivenPartsTheorem := by
  intro d hd
  refine freq_of_config hd (fun _ G => AllStrictlyPositive G d) fun R K hR hK => ?_
  filter_upwards [positive_of_config hd hR hK, virial_of_config hd hR hK] with n h1 h2 π hs hf
  have hhalf : Fintype.card (Fin n ⊕ Fin n) / 2 = n := by simp; omega
  obtain ⟨hpos, h3⟩ := h2 π hs hf
  refine ⟨by rwa [hhalf], fun k i hk hik => ⟨(h1 π hs hf).2 k i hk hik, ?_⟩⟩
  exact h3 k i hk (by rwa [hhalf] at hik)

/-- Graph positivity for almost all connected regular bipartite graphs. -/
theorem graphPositivity : GraphPositivityConjecture := fun d hd =>
  connected_transfer hd (fun _ G => GraphPositive G d) (fun _ G => GraphPositive G d)
    (fun _ G φ => GraphPositive_iso (SimpleGraph.Iso.comap φ G) d)
    (freq_of_config hd _ fun _ _ hR hK => (positive_of_config hd hR hK).mono
      fun _ h π hs hf => (h π hs hf).1)

/-- Virial positivity and its strengthened form for almost all connected regular bipartite graphs. -/
theorem bipartiteVirialPositivity : BipartiteVirialPositivity := by
  intro d hd
  refine connected_transfer hd (fun _ G => VirialPositive G ∧ StrongVirialPositive G)
    (fun _ G => VirialPositive G ∧ StrongVirialPositive G) (fun n G φ => ?_)
    (freq_of_config hd _ fun R K hR hK => ?_)
  · have e := SimpleGraph.Iso.comap φ G
    have hc : Fintype.card (Fin n ⊕ Fin n) = Fintype.card (Fin (2 * n)) := Fintype.card_congr φ
    have hs : strongU (G.comap φ) = strongU G := by
      funext i; rw [strongU, strongU, virialU_iso e, hc]
    simp only [VirialPositive, StrongVirialPositive, virialU_iso e, matchingNumber_iso e, hs, hc]
  · filter_upwards [virial_of_config hd hR hK] with n h π hs hf
    have hhalf : Fintype.card (Fin n ⊕ Fin n) / 2 = n := by simp; omega
    obtain ⟨h1, h2⟩ := h π hs hf
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [hhalf]
    · exact h1
    · exact fun k i hk hik => (h2 k i hk hik).1.le
    · exact h1
    · exact fun k i hk hik => (h2 k i hk hik).2.le

end MatchingPositivity
