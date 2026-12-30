module

public import PositivePermanents.Blocks.Counts

@[expose] public section

/-! Uniform positivity of the original defect law under the arithmetic condition. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n Q L : ℕ} {D α τ : ℝ}

theorem projected_balance {G : Type} [AddCommGroup G] [Fintype G]
    {w : Weights d n} {a : Labels d n G} {E : Finset (Coord d n)}
    (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w) (hg : Fintype.card G ≤ Q)
    (ht : Cut Q L α τ) (hQ : Q ≤ L) (hm : 2*((d+1:ℝ)*cost w a) + Q ≤ (L:ℝ))
    (hτ : 1/(n:ℝ) ≤ τ) (hD : 0 ≤ D) (hDn : D ≤ n)
    (hc : ∀ χ ≠ (0 : AddChar G ℂ), ∀ j, ‖coeff a χ j‖ ≤ D)
    (he : errorNumerator L D / n < 1 / (2*Q:ℝ))
    (hp : ∀ q m : ℕ, 0 < q → q ≤ Fintype.card G → n = q*m → Even d ∨ Odd q ∨ Even m)
    (hl : ∀ x ∉ choices (totalLaw w a E) α, totalLaw w a E x < τ^(L+1)/(Q:ℝ)) :
    balance a ∈ choices (totalLaw w a E) α := by
  let S := choices (totalLaw w a E) α
  let K := periods S
  let π := QuotientAddGroup.mk' K
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
  have hs : Function.Surjective π := QuotientAddGroup.mk'_surjective K
  have hπ : ∀ x y, π x = π y ↔ -x+y ∈ periods S := fun _ _ => QuotientAddGroup.eq
  have hq := Fintype.card_le_of_surjective π hs
  have hh := image_gap (total_sample hd hn hw a E) hg ht hl hs hπ
  rw [← project_total] at hh
  have hm' : 2*((d+1:ℝ)*cost w (project π a)) + Q ≤ (L:ℝ) := by
    refine le_trans ?_ hm
    gcongr
    exact project_cost π hw a
  rw [← saturated hπ,← project_balance]
  exact balance_of_gap hd hn hw (hq.trans hg) ht hQ hm' hτ hD hDn
    (project_coeff π hs hc) he (fun m => hp _ m Fintype.card_pos hq) hh

theorem large_orders (Q L : ℕ) (D : ℝ) (hQ : 1 ≤ Q) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, 2 ≤ n ∧ D ≤ (n:ℝ) ∧ 1/(n:ℝ) ≤ η ∧
      errorNumerator L D / n < 1 / (2*Q:ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt
    (max (2:ℝ) (max D (max (1/η) (2*Q*errorNumerator L D))))
  have hN' : 2 < N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN)
  refine ⟨N,by omega,?_⟩
  intro n hn
  have hh := hN.trans_le (Nat.cast_le.mpr hn)
  obtain ⟨_,hh⟩ := max_lt_iff.mp hh
  obtain ⟨hD,hh⟩ := max_lt_iff.mp hh
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hh
  have hn' : 0 < n := by omega
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  refine ⟨by omega,hD.le,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ hη).mp h₁).le
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact h₂

theorem law_positive {d : ℕ} (hd : 3 ≤ d) (Q : ℕ) (C : ℝ) (hc : 1 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n, Polystochastic w →
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (a : Labels d n G) (E : Finset (Coord d n)),
        Fintype.card G ≤ Q → cost w a ≤ C →
        (∀ χ ≠ (0 : AddChar G ℂ), ∀ i, ‖coeff a χ i‖ ≤ 4*C) →
        (∀ q m : ℕ, 0 < q → q ≤ Fintype.card G → n = q*m → Even d ∨ Odd q ∨ Even m) →
        η ≤ law w a E := by
  let R := Q+2
  have hR : 1 ≤ R := by unfold R; omega
  obtain ⟨L,hL⟩ := exists_nat_gt (2*((d+1:ℝ)*C)+R)
  have hc' : 0 ≤ C := by linarith
  have hL' : R ≤ L := by
    have hu : 0 ≤ 2*((d+1:ℝ)*C) := by positivity
    exact_mod_cast (show (R:ℝ) ≤ L by linarith)
  obtain ⟨η,hη,h⟩ := thresholds hR L
  obtain ⟨N,hN,hlarge⟩ := large_orders R L (4*C) hR hη
  refine ⟨η,hη,N,hN,?_⟩
  intro n hn w hw G _ _ a E hg ha hcoeff hp
  have hg' : Fintype.card G ≤ R := by unfold R; omega
  obtain ⟨hn',hD,ht,he⟩ := hlarge n hn
  obtain ⟨α,τ,hα,hτ,hcut,hl⟩ := h G (totalLaw w a E) hg'
  have hm : 2*((d+1:ℝ)*cost w a)+R ≤ (L:ℝ) := by
    refine le_trans ?_ hL.le
    gcongr
  have hh := projected_balance hd hn' hw hg' hcut hL' hm (ht.trans hτ)
    (by positivity : 0 ≤ 4*C) hD hcoeff he hp hl
  rw [total_eq hd hn' hw]
  exact hα.trans (mem_choices.mp hh)

theorem lawPositive {d : ℕ} (hd : 3 ≤ d) : LawPositive d := law_positive hd

end

end PositivePermanents.Blocks
