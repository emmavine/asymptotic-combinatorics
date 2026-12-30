module

public import SteinerMatchings.Consequences
public import SteinerMatchings.PhaseGap

@[expose] public section

/-! Finite estimates and the uniform three-free conclusion. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The nonconstant contributions have total magnitude at most a small
constant as soon as three points remain free. -/
def BroadSectors (d : ℕ) : Prop :=
  ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, d ≤ N ∧
  ∀ n ≥ N, ∀ E : System n, IsDesign d E →
    ∀ D : Finset (Fin n), D.card ≤ R → ∀ k : ℕ, d*k + D.card + 3 ≤ n →
    ∃ (ι : Type) (S : Finset ι) (f : ι → ℂ) (c : ℂ),
      (S.card : ℝ) ≤ 2*n ∧ ‖c-1‖ ≤ ε ∧ (∀ i ∈ S, (n : ℝ)*‖f i‖ ≤ ε) ∧
      ‖(((count E D k : ℝ) / mainTerm d n D.card k : ℝ) : ℂ) -
        (c + ∑ i ∈ S, f i)‖ ≤ ε

/-- Only phases close to saturation will be needed. -/
def HasPhases (d n J : ℕ) (η : ℝ) : Prop :=
  ∃ q : Word d n → ℝ, DistinctLaw q ∧
    ∃ φ : Fin J → Fin n → ℂ,
    (∀ i x, ‖φ i x‖ = 1) ∧
    (∀ i, ‖∑ x, φ i x‖ ≤ η * n) ∧
    (∀ i j, i ≠ j → ‖∑ x, conj (φ i x) * φ j x‖ ≤ η * n) ∧
    (∀ i, (1-η) * n ≤ ‖∑ x, (φ i x)^2‖) ∧
    (∀ i, (n : ℝ) * (∑ x, q x * ‖(∏ l, φ i (x l)) - 1‖^2) ≤ η)

/-- With two points left free the normalized real deficit is a sum
of scores, one per nonconstant direction, divided by the order. -/
def BoundarySectors (d : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, d ≤ N ∧
  ∀ n ≥ N, ∀ E : System n, IsDesign d E → ∀ k : ℕ, n = d*k + 2 →
    ∃ (ι : Type) (S : Finset ι) (t : ι → ℝ),
      (S.card : ℝ) ≤ (1+ε)*n ∧ (∀ i ∈ S, |t i| ≤ 1+ε) ∧
      |(n : ℝ) * (1 - (count E ∅ k : ℝ) / mainTerm d n 0 k) - ∑ i ∈ S, t i| ≤ ε*n ∧
      HasPhases d n (S.filter fun i => 1-γ ≤ t i).card η

theorem three_free_of_sectors (d : ℕ) (hd : 4 ≤ d) (h : BroadSectors d) : ThreeFree d := by
  intro R ε hε
  obtain ⟨N,hN,H⟩ := h R (ε/4) (by positivity)
  refine ⟨N,hN,?_⟩
  intro n hn E hE D hD k hk
  obtain ⟨ι,S,f,c,hS,hc,hf,hx⟩ := H n hn E hE D hD k hk
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : ‖∑ i ∈ S, f i‖ ≤ ε/2 := by
    refine (norm_sum_le _ _).trans ((mul_le_mul_iff_right₀ hn').mp ?_)
    rw [mul_sum]
    refine (sum_le_sum hf).trans ?_
    rw [sum_const,nsmul_eq_mul]
    nlinarith
  have hm := mainTerm_pos (r := D.card) (k := k) (hN.trans hn) (by omega)
  let x := (count E D k : ℝ) / mainTerm d n D.card k
  have hub : |x - 1| ≤ ε := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one]
    calc
      _ = ‖((x : ℂ) - (c + ∑ i ∈ S, f i)) + ((c - 1) + ∑ i ∈ S, f i)‖ := by
        congr 1
        abel
      _ ≤ ‖(x : ℂ) - (c + ∑ i ∈ S, f i)‖ + (‖c - 1‖ + ‖∑ i ∈ S, f i‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ ε := (add_le_add hx (add_le_add hc he)).trans (by linarith)
  unfold x at hub
  rw [div_sub_one hm.ne',abs_div,abs_of_pos hm] at hub
  exact (div_le_iff₀ hm).mp hub

end

end SteinerMatchings
