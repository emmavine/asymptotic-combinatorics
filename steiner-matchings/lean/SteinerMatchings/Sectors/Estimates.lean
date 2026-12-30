module

public import SteinerMatchings.Sectors.Pair
public import SteinerMatchings.Sectors.Localization
public import SteinerMatchings.Directions.Charge
public import SteinerMatchings.Design.Conclusion
public import SteinerMatchings.Assembly.Scoring

@[expose] public section

/-! Reduction of the count to one estimate per direction. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n d : ℕ} {D : Finset (Fin n)} {α : ℝ} {w : Laws.Table d n}

open Directions (Peak charge axes Accuracy)
open SteinerMatchings.Localization (bracket)

/-- Each direction is read once, at the same orthogonal degree cutoff. -/
def sector (w : Laws.Table d n) (D : Finset (Fin n)) (k h : ℕ) (α : ℝ)
    (v : Vec (Fin n)) : ℂ :=
  bracket (n-D.card) (Laws.power w k h) (project D ⌊α*n⌋₊ v)

/-- Uniform local estimates. Unlike the choice of net, the active fraction
can be fixed before the accuracy of the final count. -/
def LocalEstimates (d : ℕ) : Prop :=
  ∀ R : ℕ, ∃ α t : ℝ, 0 < α ∧ α ≤ 1/100 ∧ 0 < t ∧
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, d ≤ N ∧
  ∀ n ≥ N, ∀ E : System n, IsDesign d E →
    let w := Laws.completion d E
    ∀ D : Finset (Fin n), D.card ≤ R →
    ∀ k h : ℕ, d*k+h+D.card = n → 2 ≤ h →
    ‖sector w D k h α (Laws.center n) - 1‖ ≤ e ∧
    ∀ v, Peak w t v → Laws.linear v = 0 →
    (3 ≤ h → (n : ℝ)*‖sector w D k h α v‖ ≤ e) ∧
    (D = ∅ → h = 2 → ‖(n:ℂ)*sector w D k h α v + charge w k v‖ ≤ e)

theorem split_count {E : System n} (hd : 4 ≤ d) (hn : d ≤ n) (hE : IsDesign d E)
    {k h : ℕ} (hk : d*k+h+D.card = n)
    {S : Finset (Vec (Fin n))} (hout : Laws.center n ∉ S) :
    let w := Laws.completion d E
    (((count E D k : ℝ) / mainTerm d n D.card k : ℝ) : ℂ) =
      bracket (n-D.card) (Laws.power w k h) (residual D ⌊α*n⌋₊ (axes S)) +
      (sector w D k h α (Laws.center n) + ∑ v ∈ S, sector w D k h α v) := by
  intro w
  rw [← Design.extraction hd hn hE D k h hk,
    decompose D ⌊α*n⌋₊ (axes S) (Laws.power_poly _ _ _),axes,sum_insert hout]
  rfl

theorem choose_accuracy {α ξ u t : ℝ} (hα : 0 < α) (hξ : 0 < ξ) (hu : 0 < u) (ht : 0 < t) :
    ∃ ε b η, Accuracy ε b η ∧ ε ≤ t ∧ b ≤ α/256 ∧ b ≤ u ∧ η ≤ ξ := by
  let η := min 1 ξ
  have hp : 0 < η := by unfold η; positivity
  let b := min (min (α/256) u) (η/8)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨ε,he,hg⟩ := Accuracy.exists_small hp (min_le_left _ _) hb (min_le_right _ _) ht
  exact ⟨ε,b,η,hg,he,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _⟩

theorem broad (hd : 4 ≤ d) (h : LocalEstimates d) : BroadSectors d := by
  intro R e he
  obtain ⟨α,t,hα,hα',ht,H⟩ := h R
  obtain ⟨N,hN,h₁⟩ := H e he
  obtain ⟨ε,b,η,g,het,hb,_,_⟩ := choose_accuracy hα zero_lt_one zero_lt_one ht
  have hd' : 3 ≤ d := by omega
  obtain ⟨M,h₂⟩ := localized hd' g hα hα' hb R he
  refine ⟨max N M,hN.trans (le_max_left _ _),?_⟩
  intro n hn E hE D hD k hk
  let m := n - D.card - d*k
  have heq : d*k+m+D.card = n := by unfold m; omega
  have hm : 3 ≤ m := by unfold m; omega
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hz : 0 < n := by omega
  let w := Laws.completion d E
  have hw := Design.balanced hd (hN.trans hn₁) hE
  have hs := Design.symmetric hd (hN.trans hn₁) hE
  obtain ⟨S,hS⟩ := Directions.cover hw hs hz hd' g
  obtain ⟨hc,hh⟩ := h₁ n hn₁ E hE D hD k m heq (by omega)
  refine ⟨Vec (Fin n),S,sector w D k m α,sector w D k m α (Laws.center n),?_,hc,?_,?_⟩
  · exact_mod_cast hS.toNet.size_nat hw hz hd' g
  · intro v hv
    have hp := hS.good v hv
    have h0 := hp.zero_mean hw hz hd' (by linarith [g.small]) (hS.away v hv)
    exact (hh v (hp.loosen het) h0).1 hm
  · rw [split_count (α := α) hd (hN.trans hn₁) hE heq (hS.toNet.center_out hz)]
    rw [add_sub_cancel_right]
    exact h₂ n hn₂ w hw hs S hS D hD k m heq

end Sectors

end

end SteinerMatchings
