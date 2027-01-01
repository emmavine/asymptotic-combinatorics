module

public import ProperPlex.SteinerArithmetic.Residues
public import ProperPlex.SteinerArithmetic.Uniform

/-! # The common signed degree determines the total phase modulo one -/

@[expose] public section

namespace ProperPlex

variable {n K : ℕ} {B : System n}

namespace SteinerArithmetic

theorem Data.conclusion (d : Data B K) :
    ∃ z : ℤ, (∑ v, d.φ v) = (d.J : ℝ) / (q n : ℝ) + z := by
  obtain ⟨r⟩ := d.rounding_exists
  exact sum_of_rounding d r r.residue_sum r.error_sum

end SteinerArithmetic

/-- In a Steiner triple system whose order is a sufficiently large
multiple of three, the sum of the point phases in turns is congruent
to the common signed degree divided by the replication number minus one. -/
theorem steiner_arithmetic (hB : IsSteiner B) (h3 : 3 ∣ n) (hK : 1 ≤ K)
    (hn : 10 ^ 12 * K ≤ n) (φ : Fin n → ℝ) (J : ℤ) (j : ↥B → ℤ)
    (hmod : ∀ e, ∃ z : ℤ,
      cellSum (steiner B) φ e = (j e : ℝ) / (((n - 1) / 2 - 1 : ℕ) : ℝ) + z)
    (hstar : ∀ v, starSum (steiner B) j v = J)
    (hs : (∑ e, (j e).natAbs) ≤ n * K) :
    ∃ z : ℤ, (∑ v, φ v) = (J : ℝ) / (((n - 1) / 2 - 1 : ℕ) : ℝ) + z :=
  SteinerArithmetic.Data.conclusion (B := B) (K := K)
    ⟨hB, h3, hK, hn, φ, J, j, hmod, hstar, hs⟩

end ProperPlex
