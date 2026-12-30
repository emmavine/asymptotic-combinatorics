module

public import SteinerMatchings.Sectors.Phases

@[expose] public section

/-! Saturation of the signed boundary terms implies the two-free criterion. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n d : ℕ} {u v x y z : Vec (Fin n)} {D : Finset (Fin n)} {α : ℝ}
open Directions (Peak charge axes Accuracy)
open SteinerMatchings.Localization (bracket)

theorem boundary (hd : 4 ≤ d) (h : LocalEstimates d)
    (sat : Directions.Saturation d) : BoundarySectors d := by
  intro η hη
  let a := min 1 (η/4)
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1 := min_le_left _ _
  have ha₂ : 4*a ≤ η := by linarith [show a ≤ η/4 from min_le_right _ _]
  obtain ⟨γ,hγ,hγ',Hγ⟩ := sat a ha
  refine ⟨γ,hγ,hγ',?_⟩
  intro e he
  obtain ⟨N₀,hN₀,h₀⟩ := Hγ e he
  obtain ⟨α,t,hα,hα',ht,H⟩ := h 0
  have hp : 0 < e/4 := by positivity
  obtain ⟨N,hN,h₁⟩ := H (e/4) hp
  obtain ⟨ε,b,ξ,g,het,hb,hb',hξ⟩ := choose_accuracy hα he ha ht
  have hd' : 3 ≤ d := by omega
  obtain ⟨M,h₂⟩ := localized hd' g hα hα' hb 0 hp
  refine ⟨max N₀ (max N M),by omega,?_⟩
  intro n hn E hE k hk
  have hn₀ : N₀ ≤ n := by omega
  have hn₁ : N ≤ n := by omega
  have hn₂ : M ≤ n := by omega
  have hz : 0 < n := by omega
  let w := Laws.completion d E
  have hw := Design.balanced hd (hN.trans hn₁) hE
  have hs := Design.symmetric hd (hN.trans hn₁) hE
  obtain ⟨S,hS⟩ := Directions.cover hw hs hz hd' g
  have heq : d*k+2+(∅ : Finset (Fin n)).card = n := by simpa using hk.symm
  obtain ⟨hc,hh⟩ := h₁ n hn₁ E hE ∅ (by simp) k 2 heq le_rfl
  have hmean (v) (hv : v ∈ S) : Laws.linear v = 0 :=
    (hS.good _ hv).zero_mean hw hz hd' (by linarith [g.small]) (hS.away v hv)
  have ht' (v) (hv : v ∈ S) :=
    h₀ n hn₀ E hE k hk v ((hS.good _ hv).loosen g.small) (hmean _ hv)
  let t' := fun v => (charge w k v).re
  refine ⟨Vec (Fin n),S,t',?_,?_,?_,?_⟩
  · exact (hS.toNet.size hw hz hd' g).trans (mul_le_mul_of_nonneg_right
      (by linarith) (Nat.cast_nonneg _))
  · intro v hv
    exact (Complex.abs_re_le_norm _).trans (ht' _ hv).1
  · have hx := split_count (D := ∅) (α := α) hd (hN.trans hn₁) hE heq (hS.toNet.center_out hz)
    rw [card_empty] at hx
    have hr := h₂ n hn₂ w hw hs S hS ∅ (by simp) k 2 heq
    rw [card_empty] at hr
    have hf (v) (hv : v ∈ S) := (hh v ((hS.good _ hv).loosen het) (hmean _ hv)).2 rfl rfl
    have hu := error_sum S hp (hS.toNet.size_nat hw hz hd' g) hx hr hc hf
    exact hu.trans_eq (by ring)
  · let A := S.filter fun v => 1-γ ≤ t' v
    let V : Fin A.card → Vec (Fin n) := fun i => (A.equivFin.symm i).val
    have hv (i) : V i ∈ S := (mem_filter.mp (A.equivFin.symm i).property).1
    have hu (i) := (ht' (V i) (hv i)).2 (mem_filter.mp (A.equivFin.symm i).property).2
    have he' : a ≤ η := by linarith
    refine ⟨Laws.genuine d E,Design.genuine hd (hN.trans hn₁) hE,
      fun i => Directions.phase (V i),fun i => (hu i).1,?_,?_,?_,?_⟩
    · exact fun i => phase_mean (hmean _ (hv i)) (hu i).2.1 he'
    · intro i j hij
      have hne : V i ≠ V j := fun h => hij (A.equivFin.symm.injective (Subtype.ext h))
      exact phase_pair ha₁ ha₂ ((hS.toNet.separated hw hz hd' g (hv i) (hv j) hne).trans hb')
        (hu i).2.1 (hu j).2.1
    · intro i
      exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left he' 1)
        (Nat.cast_nonneg _)) (hu i).2.2.1
    · exact fun i => (hu i).2.2.2.trans he'

end Sectors

end

end SteinerMatchings
