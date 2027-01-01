module

public import ProperPlex.Probabilities.Sizes

@[expose] public section

namespace ProperPlex.Probabilities
open Finset

noncomputable section

open Selection
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r k : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ} {D G : Finset E} {s : Stage V E r}
  {p W : E → ℝ} {φ η : V → ℝ} {δ ε : E → ℝ}

def Models (A : E → Finset V) (s : Stage V E r)
    (I J : Finset (Fin r)) (φ ξ : V → ℝ) (k : ℕ) : Prop :=
  Turns ((k : ℝ) * ∑ v, φ v) ((k : ℝ) *
    ∑ v, (((∑ i ∈ I, s.θ i) - ∑ j ∈ J, s.θ j) + ξ) v) ∧
  ∀ e ∈ active A s.X, |residual A φ e| ≤ 1/(r : ℝ)^6 ∧
    residual A φ e = (((∑ i ∈ I, s.rows A i) - ∑ j ∈ J, s.rows A j) + cellSum A ξ) e

theorem sum_lifts (A : E → Finset V) (s : Stage V E r) (I : Finset (Fin r)) :
    Lifts A (∑ i ∈ I, s.θ i) (∑ i ∈ I, s.rows A i) := by
  intro e
  rw [Finset.sum_apply]
  apply (Turns.sum fun i (_ : i ∈ I) => s.lifts A i e).trans
  apply Turns.of_eq
  simp only [cellSum, Finset.sum_apply]
  rw [sum_comm]

theorem in_gauge {γ ξ : V → ℝ} (hγ : Γ.mem γ)
    (ht : ∀ v, Turns (φ v) (η v + ξ v + γ v)) :
    ∀ e, Turns (cellSum A φ e) (cellSum A η e + cellSum A ξ e) := by
  intro e
  apply (Turns.sum fun v (_ : v ∈ A e) => ht v).trans
  rw [sum_add_distrib, sum_add_distrib]
  simpa only [add_zero,cellSum] using
    (Turns.refl (cellSum A η e + cellSum A ξ e)).add (Γ.cell hγ e)

theorem total_gauge {γ ξ : V → ℝ} (hγ : Γ.mem γ) (hk : ok k)
    (ht : ∀ v, Turns (φ v) (η v + ξ v + γ v)) :
    Turns ((k : ℝ) * ∑ v, φ v) ((k : ℝ) * ∑ v, (η + ξ) v) := by
  apply ((Turns.sum fun v (_ : v ∈ univ) => ht v).mul_nat k).trans
  rw [sum_add_distrib,mul_add]
  simpa only [add_zero,Pi.add_apply] using
    (Turns.refl ((k : ℝ) * ∑ v, (η + ξ) v)).add (Γ.total hγ k hk)

theorem modeling (hs : Scale n r) (hc : C ≤ (r : ℝ)^2) (hg : Geometry A n ρ q w)
    (h : s.Final C n q A Γ ((n : ℝ)^20)) (hk : ok k)
    (hφ : restrictedEnergy A (active A s.X) φ ≤ (r : ℝ)^4) :
    ∃ I J : Finset (Fin r), ∃ ξ, Models A s I J φ ξ k := by
  have hr : 48 ≤ r := by have := hs.large; omega
  obtain ⟨I,hI,J,hJ,γ,hγ,he⟩ := h.generated φ hφ
  let ψ := (∑ i ∈ I, s.θ i) - ∑ j ∈ J, s.θ j
  let d := (∑ i ∈ I, s.rows A i) - ∑ j ∈ J, s.rows A j
  let ξ := fun v => center ((φ - ψ) v - γ v)
  have ht (v) : Turns (φ v) (ψ v + ξ v + γ v) := by
    refine ⟨round ((φ - ψ) v - γ v),?_⟩
    simp only [ξ,center,Pi.sub_apply]
    ring
  have he' : energy A (φ - ψ) ≤ (r : ℝ)^56 := small_difference hs h.toValid hI hJ
    (full_energy hg.three hg.linear hr (h.toValid.letter_bound hr) hφ)
  have hξ : ∀ v, |ξ v| ≤ 1 / (r : ℝ)^10 := small_lift hs hc he' he
  refine ⟨I,J,ξ,total_gauge hγ hk ht,fun e ha => ?_⟩
  have hb : |d e + cellSum A ξ e| ≤ 1/(r : ℝ)^6 := by
    apply (abs_add_le _ _).trans
    apply le_trans _ (budget hs).1
    apply add_le_add _ (cell_bound hg.three hξ e)
    rw [show d e = (∑ i ∈ I, s.rows A i) e - (∑ j ∈ J, s.rows A j) e by rfl]
    exact (abs_sub _ _).trans (add_le_add (partial_bound h.toValid hI ha)
      (partial_bound h.toValid hJ ha))
  have hd : Turns (d e) (cellSum A ψ e) := by
    apply ((sum_lifts A s I e).sub (sum_lifts A s J e)).trans
    exact Turns.of_eq (by simp only [cellSum,ψ,Pi.sub_apply,sum_sub_distrib])
  have hr' : |residual A φ e| ≤ 1/2 := turnDist_le_half _
  have hx : residual A φ e = d e + cellSum A ξ e := by
    apply (((residual_lifts A φ e).trans (in_gauge hγ ht e)).trans
      (hd.symm.add (Turns.refl _))).eq_of_close
    apply (abs_sub _ _).trans_lt
    linarith only [hr',hb,(budget hs).2]
  exact ⟨hx ▸ hb,hx⟩

end

end ProperPlex.Probabilities
