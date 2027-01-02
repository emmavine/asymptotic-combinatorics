module

public import Duplex.Words.Matrix
public import Duplex.Words.Principal

@[expose] public section

/-!
# The contribution of a sector

The sector of a stationary point is a sum over `j` triples and `h` pairs; the pairs are summed by `level`.
-/

namespace Duplex.Words
open Finset Duplex.Pairs NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section
variable {n K M : ℕ} {u α : Point n} {w : Array3 n} {lam : ℝ}

/-- The conjugate phases of all letters. -/
def allPhases (α : Point n) : ℂ := ∏ v, conj (phase (α v))

/-- The phases of a word. -/
def wordPhase (α : Point n) (k : Coord n →₀ ℕ) : ℂ := ∏ v, phase (α v) ^ k v

lemma wordPhase_add (α : Point n) (k l : Coord n →₀ ℕ) : wordPhase α (k + l) = wordPhase α k * wordPhase α l := by
  rw [wordPhase, wordPhase, wordPhase, ← prod_mul_distrib]
  exact prod_congr rfl fun v _ => by rw [Finsupp.add_apply, pow_add]

lemma wordPhase_single (α : Point n) (v : Coord n) : wordPhase α (Finsupp.single v 1) = phase (α v) := by
  rw [wordPhase, prod_eq_single v]
  · simp
  · intro v' _ h; rw [Finsupp.single_eq_of_ne h, pow_zero]
  · simp

/-- **The sum over the pairs.** -/
theorem read_pairs (hn : 0 < n) (h : ℕ) : ∀ (k : Coord n →₀ ℕ) (c : ℂ), k.degree + 2 * h ≤ K → 2 * h ≤ M →
    read n K α (MvPolynomial.monomial k c * pairPoly w α lam ^ h) =
      c * ((-1) ^ k.degree * allPhases α * wordPhase α k) * (h.factorial / n ^ h) *
        moment n K (level (lift (pairMatrix w α lam)) h (word M Prod.fst (amps α) k)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  induction h with
  | zero =>
    intro k c hk _
    have d : ∑ v, k v = k.degree := (Finsupp.degree_eq_sum k).symm
    have s : ∏ v, (-1 : ℂ) ^ k v * (conj (phase (α v)) * phase (α v) ^ k v) =
        (-1) ^ k.degree * allPhases α * wordPhase α k := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, d, allPhases, wordPhase]; ring
    rw [pow_zero, mul_one, read_monomial, if_pos (by omega), reading_eq (K := K) α k (by omega), s, level_word_zero]
    simp; ring
  | succ h ih =>
    intro k c hk hM
    set B := pairMatrix w α lam with hB
    have two : read n K α (MvPolynomial.monomial k c * (2 * pairPoly w α lam) * pairPoly w α lam ^ h) =
        2 * read n K α (MvPolynomial.monomial k c * pairPoly w α lam ^ (h + 1)) := by
      have e : MvPolynomial.monomial k c * (2 * pairPoly w α lam) * pairPoly w α lam ^ h =
          (2 : ℂ) • (MvPolynomial.monomial k c * pairPoly w α lam ^ (h + 1)) := by
        rw [MvPolynomial.smul_eq_C_mul, map_ofNat, pow_succ]; ring
      rw [e, map_smul, smul_eq_mul]
    have term (v v' : Coord n) : read n K α (MvPolynomial.monomial k c *
        MvPolynomial.monomial (Finsupp.single v 1 + Finsupp.single v' 1) (rem w α lam v v' / n ^ 2) * pairPoly w α lam ^ h) =
        c * ((-1) ^ k.degree * allPhases α * wordPhase α k) * (h.factorial / n ^ (h + 1)) *
          moment n K (MvPolynomial.C (B v v') *
            level (lift B) h (word M Prod.fst (amps α) (k + Finsupp.single v 1 + Finsupp.single v' 1 : Coord n →₀ ℕ))) := by
      rw [MvPolynomial.monomial_mul, ← add_assoc, ih _ _ (by
        simp only [map_add, Finsupp.degree_single]; omega) (by omega), ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
        wordPhase_add, wordPhase_add, wordPhase_single, wordPhase_single, map_add, map_add, Finsupp.degree_single,
        Finsupp.degree_single, hB, pairMatrix, Matrix.of_apply]
      field_simp
      ring
    have total : 2 * read n K α (MvPolynomial.monomial k c * pairPoly w α lam ^ (h + 1)) =
        c * ((-1) ^ k.degree * allPhases α * wordPhase α k) * (h.factorial / n ^ (h + 1)) *
          moment n K (2 * ((h : Ring3) + 1) * level (lift B) (h + 1) (word M Prod.fst (amps α) k)) := by
      rw [← two, pairPoly_eq hn, level_word_succ pairMatrix_symm k (by omega)]
      simp only [mul_sum, sum_mul, map_sum, term]
      rfl
    have m : moment n K (2 * ((h : Ring3) + 1) * level (lift B) (h + 1) (word M Prod.fst (amps α) k)) =
        2 * ((h : ℂ) + 1) * moment n K (level (lift B) (h + 1) (word M Prod.fst (amps α) k)) := by
      have e : (2 * ((h : Ring3) + 1)) = MvPolynomial.C (2 * ((h : ℂ) + 1)) := by
        rw [map_mul, map_add, map_natCast, map_one, map_ofNat]
      rw [e, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    rw [m] at total
    rw [Nat.factorial_succ]
    push_cast
    linear_combination total / 2

/-! ### The triples -/

/-- The multiplicities of the letters in `j` triples. -/
def tally {j : ℕ} (f : Fin j → Box n) : Coord n →₀ ℕ := ∑ t, spots univ (f t)

lemma tally_degree {j : ℕ} (f : Fin j → Box n) : (tally f).degree = 3 * j := by
  rw [tally, map_sum]; simp [spots_degree, mul_comm]

lemma tally_block {j : ℕ} (f : Fin j → Box n) (i : Fin 3) : ∑ v with Prod.fst v = i, tally f v = j := by
  have e (t : Fin j) : ∑ x, spots univ (f t) (i, x) = 1 := by simp [spots_apply]
  have r : ∑ v : Coord n with Prod.fst v = i, tally f v = ∑ x, tally f (i, x) := by
    rw [sum_filter, Fintype.sum_prod_type, sum_eq_single i]
    · simp
    · intro j _ hj; exact sum_eq_zero fun z _ => if_neg hj
    · simp
  rw [r]
  simp only [tally, Finsupp.finsetSum_apply]
  rw [sum_comm]
  simp [e]

lemma wordPhase_tally (α : Point n) {j : ℕ} (f : Fin j → Box n) : wordPhase α (tally f) = ∏ t, ∏ i, phase (α (i, f t i)) := by
  have z : wordPhase α 0 = 1 := by simp [wordPhase]
  have s {ι : Type} (S : Finset ι) (g : ι → Coord n →₀ ℕ) : wordPhase α (∑ t ∈ S, g t) = ∏ t ∈ S, wordPhase α (g t) := by
    induction S using Finset.induction_on with
    | empty => simpa using z
    | insert a S ha ih => rw [sum_insert ha, prod_insert ha, wordPhase_add, ih]
  rw [tally, s]
  refine prod_congr rfl fun t _ => ?_
  rw [spots, s]
  exact prod_congr rfl fun i _ => wordPhase_single _ _

lemma triple_pow (w : Array3 n) (α : Point n) (lam : ℝ) (j : ℕ) : rowPoly w α lam .triple ^ j =
    ∑ f : Fin j → Box n, MvPolynomial.monomial (tally f) (∏ t, (probability w (f t) : ℂ)) := by
  rw [rowPoly, Fintype.sum_pow]
  exact sum_congr rfl fun f _ => prod_monomial _ _ _

/-- Terms of degree larger than the cut are not read. -/
lemma read_high (α : Point n) {d : ℕ} (f : MvPolynomial (Coord n) ℂ) (h : f.IsHomogeneous d) (hd : K < d) :
    read n K α f = 0 := by
  rw [f.as_sum, map_sum]
  refine sum_eq_zero fun s hs => ?_
  have e : s.degree = d := by
    by_contra c
    exact (MvPolynomial.mem_support_iff.1 hs) (h.coeff_eq_zero c)
  rw [read_monomial, if_neg (by omega), mul_zero]

lemma rowPoly_homogeneous (κ : Kind) : (rowPoly w α lam κ).IsHomogeneous #κ.places :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ => MvPolynomial.isHomogeneous_monomial _ (spots_degree _ _)

/-- The value of the words with the triples `f` and `h` pairs. -/
def rows (w : Array3 n) (α : Point n) (lam : ℝ) (K h : ℕ) {j : ℕ} (f : Fin j → Box n) : ℂ :=
  moment n K (level (lift (pairMatrix w α lam)) h (word K Prod.fst (amps α) (tally f)))

/-- **The expansion of a sector.** The sum is over `j` triples and `h` pairs with `3 j + 2 h ≤ K`. -/
theorem sector_expansion (hf : NearTransversals.Stationary w u lam) (hn : 0 < n) (hK : K ≤ n) :
    pairing (partialForm w n) (sectorTotal K u) = allPhases (scaled u) *
      ∑ q ∈ range (n + 1), ∑ j ∈ range (q + 1), if 3 * j + 2 * (q - j) ≤ K then
        (n.choose q * q.choose j * (q - j).factorial : ℂ) * (lam : ℂ) ^ (n - q) * (-1) ^ j / n ^ (q - j) *
          ∑ f : Fin j → Box n, (∏ t, (probability w (f t) : ℂ) * ∏ i, phase (scaled u (i, f t i))) *
            rows w (scaled u) lam K (q - j) f else 0 := by
  rw [part_total hf hn hK, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have s : ∑ t : Choice3, rowPoly w (scaled u) lam (chosen t) = rowPoly w (scaled u) lam .triple + pairPoly w (scaled u) lam := by
    rw [Fintype.sum_option]; rfl
  rw [s, add_pow, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have c : rowPoly w (scaled u) lam .triple ^ j * pairPoly w (scaled u) lam ^ (q - j) * (q.choose j : MvPolynomial (Coord n) ℂ) =
      (q.choose j : ℂ) • (rowPoly w (scaled u) lam .triple ^ j * pairPoly w (scaled u) lam ^ (q - j)) := by
    rw [MvPolynomial.smul_eq_C_mul, map_natCast]; ring
  rw [c, map_smul, smul_eq_mul]
  split_ifs with hj
  · rw [triple_pow, sum_mul, map_sum]
    have t (f : Fin j → Box n) : read n K (scaled u) (MvPolynomial.monomial (tally f) (∏ t, (probability w (f t) : ℂ)) *
        pairPoly w (scaled u) lam ^ (q - j)) = allPhases (scaled u) * ((-1) ^ j * ((q - j).factorial / n ^ (q - j))) *
        ((∏ t, (probability w (f t) : ℂ) * ∏ i, phase (scaled u (i, f t i))) * rows w (scaled u) lam K (q - j) f) := by
      rw [read_pairs (M := K) hn (q - j) _ _ (by rw [tally_degree]; exact hj) (by omega), tally_degree, wordPhase_tally,
        prod_mul_distrib, pow_mul, show (-1 : ℂ) ^ 3 = -1 by norm_num]
      rw [rows]; ring
    simp only [t]
    rw [← mul_sum]; ring
  · have p : (pairPoly w (scaled u) lam).IsHomogeneous 2 := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using rowPoly_homogeneous (w := w) (α := scaled u) (lam := lam) (.pair i)
    have r : (rowPoly w (scaled u) lam .triple).IsHomogeneous 3 := by
      simpa using rowPoly_homogeneous (w := w) (α := scaled u) (lam := lam) .triple
    rw [read_high _ _ ((r.pow j).mul (p.pow (q - j))) (by omega), mul_zero, mul_zero, mul_zero]

/-- The hypotheses on the matrix, from the stationary equations and the bounds of the amplitudes. -/
theorem axis_of_frame {θ E ρ : ℝ} (hf : Frame w α lam) (h0 : 0 ≤ θ) (hs : Small θ (pairMatrix w α lam))
    (he : Pairs.energy (pairMatrix w α lam) ≤ E) (hr : ∀ v, mass (pairMatrix w α lam v) ≤ ρ)
    (hp : ∀ v v', ‖pairMatrix w α lam v v'‖ ≤ ρ) (ha : ∀ v, ‖α v‖ ≤ 2) :
    Axis Prod.fst (amps α) (pairMatrix w α lam) θ E ρ :=
  ⟨pairMatrix_symm, pairMatrix_trace, pairMatrix_kernel hf, h0, hs, he, hr, hp, fun _ => norm_nonneg _, ha, amps_square hf⟩

end

end Duplex.Words
