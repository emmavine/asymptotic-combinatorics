module

public import Duplex.Gains.Bridge
public import PerfectCovers.Full.Endpoint

@[expose] public section

/-!
# The sum over diagonals as a pairing
-/

namespace Duplex.Localize
open Finset Duplex.Gains NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ}

/-- The ordered diagonals of full length are triples of permutations. -/
theorem full_sum {A : Type*} [CommSemiring A] (f : Triple m → A) :
    ∑ v : Fin m → Entry m with unordered v ∈ NearTransversals.diagonals m m, ∏ t, f ![(v t).1, (v t).2.1, (v t).2.2] =
      m.factorial * ∑ s : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), ∏ a, f ![a, s.1 a, s.2 a] := by
  have h1 : ∑ v : Fin m → Entry m with unordered v ∈ NearTransversals.diagonals m m, ∏ t, f ![(v t).1, (v t).2.1, (v t).2.2] =
      ∑ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) × Equiv.Perm (Fin m), ∏ t, f ![p.1 t, p.2.1 t, p.2.2 t] := by
    symm
    refine sum_bij (fun p _ t => (p.1 t, p.2.1 t, p.2.2 t)) ?_ ?_ ?_ ?_
    · rintro p -
      rw [mem_filter]
      refine ⟨mem_univ _, (diag_iff _).mpr fun i => ?_⟩
      fin_cases i
      · exact p.1.injective
      · exact p.2.1.injective
      · exact p.2.2.injective
    · rintro p - q - e
      have e' := fun t => congrFun e t
      simp only [Prod.mk.injEq] at e'
      exact Prod.ext (Equiv.ext fun t => (e' t).1) (Prod.ext (Equiv.ext fun t => (e' t).2.1) (Equiv.ext fun t => (e' t).2.2))
    · intro v hv
      have h := (diag_iff _).mp (mem_filter.mp hv).2
      have b : ∀ i, Function.Bijective (side v i) := fun i => Finite.injective_iff_bijective.mp (h i)
      exact ⟨(Equiv.ofBijective _ (b 0), Equiv.ofBijective _ (b 1), Equiv.ofBijective _ (b 2)), mem_univ _, rfl⟩
    · intro p _; rfl
  have h2 : ∀ p0 : Equiv.Perm (Fin m), ∑ q : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), ∏ t, f ![p0 t, q.1 t, q.2 t] =
      ∑ s : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), ∏ a, f ![a, s.1 a, s.2 a] := by
    intro p0
    rw [← Equiv.sum_comp ((Equiv.mulRight p0).prodCongr (Equiv.mulRight p0))]
    refine sum_congr rfl fun s _ => ?_
    exact Equiv.prod_comp p0 fun a => f ![a, s.1 a, s.2 a]
  rw [h1, Fintype.sum_prod_type]
  simp only [h2]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem permanent_table (μ : Triple m → ℝ) : permanent (table μ) m = ((m : ℝ) ^ 2) ^ m * Duplex.diagonals μ := by
  have h := ordered_permanent (table μ) m
  have h1 := full_sum fun e => ((table μ (e 0) (e 1) (e 2) : ℝ) : ℂ)
  have f0 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (m.factorial : ℂ) * (permanent (table μ) m : ℂ) =
      m.factorial * ∑ s : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), ∏ a, ((table μ a (s.1 a) (s.2 a) : ℝ) : ℂ) :=
    h.symm.trans h1
  have h3 := mul_left_cancel₀ f0 h2
  apply Complex.ofReal_injective
  rw [h3, Duplex.diagonals, mul_sum]
  push_cast
  refine sum_congr rfl fun s _ => ?_
  simp only [table]
  push_cast
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- **Extraction of the coefficient.** -/
theorem pairing_diagonals (hm : 0 < m) (μ : Triple m → ℝ) :
    pairing (partialForm (table μ) m) test = (m : ℂ) ^ (3 * m) * Duplex.diagonals μ / (m.factorial : ℂ) ^ 2 := by
  have f0 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have m0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [PerfectCovers.Full.extract_endpoint (table μ) hm le_rfl, permanent_table, Moments.weight, Nat.descFactorial_self]
  push_cast
  field_simp
  ring

end

end Duplex.Localize
