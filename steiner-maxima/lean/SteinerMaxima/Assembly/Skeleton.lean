module

public import SteinerMaxima.SectorLaw
public import SteinerMaxima.Profiles.Input

@[expose] public section

/-! Exact hypotheses for extending a net and reading all admissible counts. -/

namespace SteinerMaxima.Assembly

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Directions SteinerMatchings.Sectors
open SteinerMatchings.Localization (bracket)
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {S : Finset (Vec (Fin n))} {H : Finset (Fin n)} {w : Laws.Table d n}
  {α ε b ξ B : ℝ} {E : System n}

def Extension : Prop :=
  ∀ {d n : ℕ} {w : Laws.Table d n} {ε b ξ : ℝ},
    Laws.Balanced w → Laws.Symmetric w → 0 < n → 3 ≤ d → Accuracy ε b ξ →
    ∀ seed, Net w ε seed → ∃ S, seed ⊆ S ∧ Cover w ε b S

def Readout : Prop :=
  ∀ {d n : ℕ} {E : System n} {α : ℝ} {S : Finset (Vec (Fin n))}
    {H : Finset (Fin n)} {k : ℕ},
    3 ≤ d → d ≤ n → IsDesign d E → d*k+H.card = n → Laws.center n ∉ S →
    let w := Laws.completion d E
    (count E H k : ℂ) / (mainTerm d n H.card k : ℂ) =
      bracket (n-H.card) (Laws.power w k 0) (residual H ⌊α*n⌋₊ (axes S)) +
      (sector w H k 0 α (Laws.center n) + ∑ v ∈ S, sector w H k 0 α v)

def Tail (d : ℕ) (α ε b : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ w : Laws.Table d n, Laws.Balanced w → Laws.Symmetric w →
    ∀ S, Cover w ε b S → ∀ H : Finset (Fin n), H.card ≤ 8 →
    ∀ k : ℕ, d*k+H.card = n →
    ‖bracket (n-H.card) (Laws.power w k 0) (residual H ⌊α*n⌋₊ (axes S))‖ ≤ 1

def Aggregate : Prop :=
  ∀ {ι : Type} (S : Finset ι) {x r c t : ℂ} {f g : ι → ℂ}
    {n : ℕ} {B ξ : ℝ}, 0 < ξ → 1+B ≤ ξ*n/2 → S.card ≤ 2*n →
    x = r + (c + ∑ v ∈ S, f v) → ‖r‖ ≤ 1 → ‖c‖ ≤ B →
    (∀ v ∈ S, ‖f v - t*g v‖ ≤ ξ/4) →
    ‖x - t * ∑ v ∈ S, g v‖ ≤ ξ*n

theorem tail (hd : 3 ≤ d) (g : Accuracy ε b ξ) (hα : 0 < α) (hα' : α ≤ 1/100)
    (hb : b ≤ α/256) : ∃ N, Tail d α ε b N := by
  obtain ⟨N,hN⟩ := localized hd g hα hα' hb 8 zero_lt_one
  exact ⟨N,fun m hm W hW hS A hA D hD j hj =>
    hN m hm W hW hS A hA D hD j 0 (by simpa using hj)⟩

theorem common_tail (g : Accuracy ε b ξ) (hα : 0 < α) (hα' : α ≤ 1/100)
    (hb : b ≤ α/256) : ∃ N, ∀ d : ℕ, 3 ≤ d → d ≤ 4 → Tail d α ε b N := by
  obtain ⟨M,hM⟩ := tail (d := 3) le_rfl g hα hα' hb
  obtain ⟨N,hN⟩ := tail (d := 4) (by decide) g hα hα' hb
  refine ⟨max M N,?_⟩
  intro j hj hj' m hm
  interval_cases j
  · exact hM m (max_le_iff.mp hm).1
  · exact hN m (max_le_iff.mp hm).2

end

end SteinerMaxima.Assembly
