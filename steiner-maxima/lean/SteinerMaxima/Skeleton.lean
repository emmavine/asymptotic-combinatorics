module

public import SteinerMaxima.Input

@[expose] public section

/-! Reduction to saturation, reconstruction and a strict local comparison. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings

def Models : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
    (∃ G : System n, Model d p r o G) ∧
    (∀ G : System n, Model d p r o G → IsDesign d G) ∧
    ∀ G H : System n, Model d p r o G → Model d p r o H → classes d G = classes d H

def Estimates : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
    ∀ G : System n, Model d p r o G →
      |(classes d G : ℝ) - scale d n| ≤ ε * scale d n

def Saturation : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
    ∀ G : System n, Model d p r o G →
    ∀ E : System n, IsDesign d E → classes d G ≤ classes d E →
    ∃ S : Finset (Fin n → ℂ), Phases d E δ S

def Gap : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
    ∀ E G : System n, IsDesign d E → Model d p r o G →
      ((E \ G).card : ℝ) ≤ η * (n:ℝ)^(d-2) → classes d G ≤ classes d E → E = G

def UniformMaxima : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
    AtOrder d p r n o ε

theorem sufficient (models : Models) (est : Estimates) (sat : Saturation)
    (reconstruct : Reconstruction) (gap : Gap) : UniformMaxima := by
  intro ε hε
  obtain ⟨N₁, hm⟩ := models
  obtain ⟨N₂, hb⟩ := est ε hε
  obtain ⟨η, hη, N₃, hg⟩ := gap
  obtain ⟨δ, hδ, N₄, hr⟩ := reconstruct η hη
  obtain ⟨N₅, hs⟩ := sat δ hδ
  refine ⟨N₁+N₂+N₃+N₄+N₅, ?_⟩
  intro n hn d p r o hf
  obtain ⟨hex, design, eq⟩ := hm n (by omega) d p r o hf
  have rigidity (G : System n) (hG : Model d p r o G)
      (E : System n) (hE : IsDesign d E) (h : classes d G ≤ classes d E) :
      Model d p r o E := by
    obtain ⟨S, hS⟩ := hs n (by omega) d p r o hf G hG E hE h
    obtain ⟨H, hH, hc⟩ := hr n (by omega) d p r o hf E hE S hS
    rw [eq G H hG hH] at h
    rw [hg n (by omega) d p r o hf E H hE hH hc h]
    exact hH
  refine ⟨hex, ?_, hb n (by omega) d p r o hf⟩
  intro E
  constructor
  · intro hE
    obtain ⟨G, hG⟩ := hex
    exact rigidity G hG E hE.1 (hE.2 G (design G hG))
  · intro hE
    refine ⟨design E hE, ?_⟩
    intro F hF
    rcases le_total (classes d F) (classes d E) with h|h
    · exact h
    · exact (eq F E (rigidity E hE F hF h) hE).le

theorem separate_families (h : UniformMaxima) :
    AffineTriples ∧ ProjectiveTriples ∧ AffineQuadruples := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, H⟩ := h ε hε
    exact ⟨N, fun n hn a ha => H n hn _ _ _ _ (.inl ⟨rfl,rfl,ha,rfl⟩)⟩
  · intro ε hε
    obtain ⟨N, H⟩ := h ε hε
    refine ⟨N, fun n hn a ha => H n hn _ _ _ _ (.inr (.inl ⟨rfl,rfl,?_,even_two_mul a,rfl⟩))⟩
    rw [pow_mul]
    change n+1 = 4^a
    have ha' : 0 < (4:ℕ)^a := by positivity
    omega
  · intro ε hε
    obtain ⟨N, H⟩ := h ε hε
    exact ⟨N, fun n hn a ha => H n hn _ _ _ _ (.inr (.inr ⟨rfl,rfl,ha,rfl⟩))⟩

end

end SteinerMaxima
