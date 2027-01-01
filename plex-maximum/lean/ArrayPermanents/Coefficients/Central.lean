module

public import ArrayPermanents.Coefficients.PairError
public import ArrayPermanents.Coefficients.TailSum

@[expose] public section

/-! Second-order central expansion with a fixed cutoff for all lengths. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


variable {α : ℝ}

theorem central_bound (hd : 4 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w) (ha : 0 < α)
    (hc : α ≤ cutoff d) (hl : 2 ≤ ⌊α*n⌋₊) (hk : k ≤ n) :
    ‖sector w k ⌊α*n⌋₊ (Bundles.origin d n) - 1 - (correction w k:ℂ)‖ ≤
      (3*2^d + 2 * charge d ^ 4) / (n:ℝ)^(d-2) := by
  let T := ∑ j ∈ range (k+1), tail w k ⌊α*n⌋₊ j
  rw [sector_split (by omega) (by omega) hw hk hl]
  have he (z y : ℂ) : 1 + z + T - 1 - y = z - y + T := by ring
  rw [he,add_div]
  exact (norm_add_le _ _).trans
    (add_le_add (pair_error hd hn hw hk) (tail_sum hd (by omega) hw ha hc hk))

theorem central_at (hd : 4 ≤ d) (ha : 0 < α) (hc : α ≤ cutoff d) : Central d α := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/α)
  refine ⟨3*2^d + 2*charge d^4,by positivity,N+2,by omega,?_⟩
  intro n hn w hw k hk
  have hh : (2:ℝ) ≤ α*n := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (hN.le.trans (Nat.cast_le.mpr (by omega)))
  have hl : 2 ≤ ⌊α*n⌋₊ := Nat.le_floor (by norm_num; exact hh)
  exact central_bound hd (by omega) hw ha hc hl hk

theorem central (hd : 4 ≤ d) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → Central d α :=
  ⟨cutoff d,cutoff_pos d,fun _ ha hc => central_at hd ha hc⟩

end

end ArrayPermanents.Coefficients
