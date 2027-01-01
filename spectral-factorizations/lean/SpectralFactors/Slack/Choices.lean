module

public import SpectralFactors.Slack.Draw

@[expose] public section

/-! Choosing the required number of vertices in a tile. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Slack

variable {V : Type} [Fintype V] {A S T : Finset V} {B k : ℕ} {p : V → ℝ} {η : ℝ} {x y : V}

namespace Margin

lemma forced_iff {ω : V → Option Bool} {b : Bool} :
    x ∈ forced S b ω ↔ x ∈ S ∧ ω x = some b := by
  simp only [forced,mem_filter]

def bad (S : Finset V) (k : ℕ) (ω : V → Option Bool) : Prop :=
  k < (forced S true ω).card ∨ S.card - k < (forced S false ω).card

lemma bad_prob (h : Margin p η) (hS : 8 ≤ η^3*S.card)
    (hclose : |(k:ℝ) - ∑ x ∈ S, p x| ≤ 1) (hk : k ≤ S.card) :
    h.law.prob (bad S k) ≤ 2*η := by
  obtain ⟨hl,hu⟩ := abs_le.mp hclose
  rw [two_mul]
  refine (ProbTools.prob_or_le h.law _ _).trans (add_le_add (h.forced_over true hS ?_)
    (h.forced_over false hS ?_))
  · rw [side_sum,if_pos rfl]
    linarith
  · rw [side_sum,if_neg (by decide),Nat.cast_sub hk]
    linarith

def answer (U : Finset V) (x : V) : Bool := decide (x ∈ U)

@[simp] lemma yes_iff (U : Finset V) (x : V) : answer U x = true ↔ x ∈ U := by
  simp [answer]

@[simp] lemma no_iff (U : Finset V) (x : V) : answer U x = false ↔ x ∉ U := by
  simp [answer]

lemma fill (hk : k ≤ S.card) (ω : V → Option Bool) :
    ∃ U ⊆ S, U.card = k ∧ (¬bad S k ω → ∀ x ∈ S, ∀ b, ω x = some b → answer U x = b) := by
  by_cases hb : bad S k ω
  · obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hk
    exact ⟨U,hu,hc,fun h => (h hb).elim⟩
  have hh : forced S true ω ⊆ S \ forced S false ω := by
    intro x hx
    obtain ⟨hx,he⟩ := forced_iff.mp hx
    exact mem_sdiff.mpr ⟨hx, fun ht => by
      have := (forced_iff.mp ht).2
      simp [he] at this⟩
  have hr := card_sdiff_add_card_eq_card (show forced S false ω ⊆ S from fun _ hx => (forced_iff.mp hx).1)
  unfold bad at hb
  obtain ⟨U,hl,hu,hc⟩ := exists_subsuperset_card_eq hh (by omega : (forced S true ω).card ≤ k)
    (by omega)
  refine ⟨U,hu.trans sdiff_subset,hc,?_⟩
  intro _ x hx b he
  cases b
  · exact (no_iff _ _).2 fun ha => (mem_sdiff.mp (hu ha)).2 (forced_iff.mpr ⟨hx,he⟩)
  · exact (yes_iff _ _).2 (hl (forced_iff.mpr ⟨hx,he⟩))

def pick (hk : k ≤ S.card) (ω : V → Option Bool) : Finset V := (fill hk ω).choose

lemma pick_card (hk : k ≤ S.card) (ω : V → Option Bool) :
    (pick hk ω).card = k := (fill hk ω).choose_spec.2.1

lemma pick_sub (hk : k ≤ S.card) (ω : V → Option Bool) :
    pick hk ω ⊆ S := (fill hk ω).choose_spec.1

lemma pick_forced (hk : k ≤ S.card) (ω : V → Option Bool)
    (hg : ¬bad S k ω) (hx : x ∈ S) (b : Bool) (he : ω x = some b) :
    answer (pick hk ω) x = b := (fill hk ω).choose_spec.2.2 hg x hx b he

end Margin

end Slack

end

end SpectralFactors
