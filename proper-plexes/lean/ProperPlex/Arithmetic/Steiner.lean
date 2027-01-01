module

public import ProperPlex.Arithmetic.Latin
public import ProperPlex.SteinerArithmetic.Main
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace ProperPlex
open Finset

noncomputable section

variable {n K : ℕ} {B : System n}

/-- Integer residual form for a Steiner system with order divisible by three. -/
def ResidueTest (B : System n) (K : ℕ) : Prop :=
  ∀ (φ : Fin n → ℝ) (J : ℤ) (j : ↥B → ℤ),
    (∀ e, Turns (cellSum (steiner B) φ e) ((j e : ℝ) / (((n-1)/2-1 : ℕ) : ℝ))) →
    (∀ v, starSum (steiner B) j v = J) →
    (∑ e, (j e).natAbs) ≤ n * K →
    Turns (∑ v, φ v) ((J : ℝ) / (((n-1)/2-1 : ℕ) : ℝ))

theorem steiner_arithmetic_of_test (hB : IsSteiner B) (hn : 9 ≤ n)
    (test : 3 ∣ n → ResidueTest B (8*K)) :
    ArithmeticLaw (steiner B) n ((n-1)/2-1) 3 K (steinerOK n) := by
  intro θ δ hl b hb G hg P hp k hk
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hg)
  let q := (n-1)/2-1
  have hw := hB.weightLaw (by omega)
  have hc := hl.psi_turns hw f
  rw [hp f hf] at hc
  rcases Nat.prime_three.dvd_mul.mp hk with hdiv | hdiv
  · exact Turns.divides (w := 3) (by decide) hc hdiv
  have ht := triples.steiner_card hB
  have hr := hB.regular
  have hq : (n-1)/2-1 ≤ n := by omega
  have hρ : (n-1)/2 ≤ n := by omega
  have hc' := close_of_frequent hw ht hr hq hρ hb hg hp
  obtain ⟨j,J,hj⟩ := exists_remainder hw ht hr hq hρ hb hl hc hc' ⟨0,by omega⟩
  have he := test hdiv _ J j (hj.adjusted ht (by omega) hl) hj.same hj.small
  have hu := steiner_offset_total hB δ P J hn (by simpa using hj.order)
  apply Turns.factor (w := 3)
  obtain ⟨z,hz⟩ := he
  simp only [Pi.sub_apply, sum_sub_distrib,hu] at hz
  refine ⟨z,?_⟩
  norm_num
  linarith

theorem full_steiner_arithmetic (hB : IsSteiner B) (hK : 1 ≤ K) (hn : 10^12 * (8*K) ≤ n) :
    ArithmeticLaw (steiner B) n ((n-1)/2-1) 3 K (steinerOK n) := by
  apply steiner_arithmetic_of_test hB (by omega)
  intro h3
  exact steiner_arithmetic hB h3 (by omega) hn

end

end ProperPlex
