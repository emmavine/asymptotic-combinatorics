module

public import ProperPlex.Probabilities.Single
public import ProperPlex.Phases.Small
public import ProperPlex.Arithmetic.Steiner

@[expose] public section

namespace ProperPlex.Probabilities
open Finset

noncomputable section

open Selection
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r k : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ} {D G : Finset E} {s : Stage V E r}
  {p W : E → ℝ} {φ η : V → ℝ} {δ ε : E → ℝ}

/-- The uniform choice before the lower and upper probability cutoffs. -/
def Available (A : E → Finset V) (n r ρ : ℕ) (ok : ℕ → Prop) : Prop :=
  ∃ X G, Common A n r X G ∧
    ∀ k, ok k → k ≤ ρ → ∃ p, Single A n r ρ k (active A X) G p

theorem phase_parameters (hs : Scale n r) :
    phaseOrder ≤ n ∧ phaseC ≤ (r : ℝ)^2 ∧ (r : ℝ)^55 ≤ phasec*n := by
  have ht := hs.large
  have h₃ : 1000^3 ≤ r^3 := Nat.pow_le_pow_left ht _
  have h₄ : 1000^4 ≤ r^4 := Nat.pow_le_pow_left ht _
  refine ⟨h₃.trans (hs.pow_le (by decide)),?_,?_⟩
  · rw [phaseC]
    exact_mod_cast Nat.pow_le_pow_left ht 2
  · rw [phasec,one_div,le_inv_mul_iff₀ (by norm_num)]
    have he : 10^12 * r^55 ≤ n := by
      apply (Nat.mul_le_mul_right _ h₄).trans
      rw [← pow_add]
      exact hs.pow_le (by decide)
    exact_mod_cast he

theorem latin_available (hs : Scale n r) {L : Square n} (hL : IsLatin L) :
    Available (latin L) n r n (latinOK n) := by
  obtain ⟨hn,hc,he⟩ := phase_parameters hs
  exact choose hs hc (latin_geometry hL)
    (latin_arithmetic hL (Nat.pow_pos hs.r_pos) hs.arithmetic_latin)
    (hL.smallPacking hn) he (Or.inr ⟨0,rfl⟩)

theorem steiner_available (hs : Scale n r) {B : System n} (hB : IsSteiner B) :
    Available (steiner B) n r ((n-1)/2) (steinerOK n) := by
  obtain ⟨hn,hc,he⟩ := phase_parameters hs
  have h9 : 9 ≤ n := (by decide : 9 ≤ phaseOrder).trans hn
  exact choose hs hc (steiner_geometry hB h9)
    (full_steiner_arithmetic hB (Nat.pow_pos hs.r_pos) hs.arithmetic_steiner)
    (hB.smallPacking hn) he (by simp [steinerOK])

end

end ProperPlex.Probabilities
