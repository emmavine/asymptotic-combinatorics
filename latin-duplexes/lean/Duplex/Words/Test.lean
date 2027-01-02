module

public import Duplex.Words.Shift
public import NearTransversals.ProjectedWord
public import NearTransversals.WordBlocks
public import NearTransversals.Sectors

@[expose] public section

/-!
# The value of the test on a word of given multiplicities
-/

namespace Duplex.Words
open Finset Duplex.Pairs NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section
variable {n K : ℕ}

/-! ### Three averages as one functional -/

lemma average_shift (q : Polynomial ℂ) {D : ℕ} (h : q.natDegree ≤ D) :
    Moments.average n (q.comp (Polynomial.X - 1)) = ∑ l ∈ range (D + 1), q.coeff l * Moments.centered n l := by
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h), map_sum]
  exact sum_congr rfl fun l _ => Moments.average_scalar n _ _

theorem average_three (p : Fin 3 → Polynomial ℂ) (D : Fin 3 → ℕ) (h : ∀ i, (p i).natDegree ≤ D i) (hK : ∑ i, D i ≤ K) :
    ∏ i, Moments.average n (p i) = moment n K (∏ i, Polynomial.aeval (1 + MvPolynomial.X i : Ring3) (p i)) := by
  let q (i : Fin 3) : Polynomial ℂ := (p i).comp (Polynomial.X + 1)
  have hq (i) : (q i).natDegree ≤ D i := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    have : (Polynomial.X + 1 : Polynomial ℂ).natDegree = 1 := by
      simp
    rw [this, mul_one]; exact h i
  have pq (i) : p i = (q i).comp (Polynomial.X - 1) := by
    simp [q, Polynomial.comp_assoc]
  have ev (i) : Polynomial.aeval (1 + MvPolynomial.X i : Ring3) (p i) =
      ∑ l ∈ range (D i + 1), MvPolynomial.C ((q i).coeff l) * MvPolynomial.X i ^ l := by
    have e : Polynomial.aeval (1 + MvPolynomial.X i : Ring3) (p i) = Polynomial.aeval (MvPolynomial.X i : Ring3) (q i) := by
      rw [Polynomial.aeval_comp]; congr 1; simp [add_comm]
    rw [e, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (hq i))]
    exact sum_congr rfl fun l _ => by rw [MvPolynomial.smul_eq_C_mul]
  simp only [ev]
  rw [prod_univ_sum, map_sum]
  have av (i) : Moments.average n (p i) = ∑ l ∈ range (D i + 1), (q i).coeff l * Moments.centered n l := by
    conv_lhs => rw [pq i]
    exact average_shift _ (hq i)
  simp only [av]
  rw [prod_univ_sum]
  refine sum_congr rfl fun s hs => ?_
  have m : ∏ i, MvPolynomial.C ((q i).coeff (s i)) * (MvPolynomial.X i : Ring3) ^ s i =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm s) (∏ i, (q i).coeff (s i)) := by
    rw [prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
  have d : (Finsupp.equivFunOnFinite.symm s).degree ≤ K := by
    rw [Finsupp.degree_eq_sum]
    exact (sum_le_sum fun i _ => Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hs i))).trans hK
  rw [m, moment_monomial, value3, if_pos d, prod_mul_distrib]
  rfl

/-! ### Phases -/

/-- The phase of a complex number, equal to one at zero. -/
def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / ‖z‖

lemma phase_mul (z : ℂ) : phase z * ‖z‖ = z := by
  rw [phase]; split_ifs with h
  · simp [h]
  · exact div_mul_cancel₀ _ (by simpa using h)

lemma norm_phase (z : ℂ) : ‖phase z‖ = 1 := by
  rw [phase]; split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

lemma phase_conj (z : ℂ) : conj (phase z) * phase z = 1 := by
  rw [Complex.conj_mul', norm_phase]; simp

/-- The factor of a letter, with its phase and its sign. -/
lemma factor_power (z : ℂ) (d : ℕ) : NearTransversals.Words.factor z d =
    Polynomial.C ((-1) ^ d * (conj (phase z) * phase z ^ d)) * power (Polynomial.C (‖z‖ : ℂ)) Polynomial.X d := by
  have c : conj z = conj (phase z) * ‖z‖ := by
    conv_lhs => rw [← phase_mul z]
    rw [map_mul, Complex.conj_ofReal]
  have u := phase_conj z
  rw [NearTransversals.Words.factor_eq]
  rcases d with _ | d
  · simp [NearTransversals.Words.slope, power, c]
  · have s : NearTransversals.Words.slope z (d + 1) = (-1) ^ d * (phase z * ‖z‖) ^ d * (d + 1) := by
      rw [NearTransversals.Words.slope, Nat.add_sub_cancel, phase_mul, ← mul_pow]; push_cast; ring
    have t : (-z) ^ (d + 1) * conj z = (-1) ^ (d + 1) * (phase z * ‖z‖) ^ d * (‖z‖ : ℂ) ^ 2 := by
      rw [c]
      calc (-z) ^ (d + 1) * (conj (phase z) * ‖z‖) =
          (-1) ^ (d + 1) * z ^ d * (z * (conj (phase z) * ‖z‖)) := by rw [neg_pow, pow_succ z]; ring
        _ = (-1) ^ (d + 1) * z ^ d * (phase z * ‖z‖ * (conj (phase z) * ‖z‖)) := by rw [phase_mul]
        _ = (-1) ^ (d + 1) * z ^ d * ((conj (phase z) * phase z) * (‖z‖ : ℂ) ^ 2) := by ring
        _ = _ := by rw [u, one_mul, phase_mul]
    have r : (-1 : ℂ) ^ (d + 1) * (conj (phase z) * phase z ^ (d + 1)) = (-1) ^ (d + 1) * phase z ^ d := by
      rw [pow_succ (phase z)]; linear_combination ((-1) ^ (d + 1) * phase z ^ d) * u
    rw [s, t, r, power]
    simp only [map_mul, map_pow, map_add, map_neg, map_one, map_natCast]
    ring

/-! ### The word -/

/-- The value of the test on the word of multiplicities `d`. -/
def reading (n : ℕ) (α : Point n) (d : Coord n → ℕ) : ℂ :=
  ∏ i : Fin 3, NearTransversals.Words.projected n (Reveal.slice α i) fun x => d (i, x)

/-- The modulus of the amplitudes. -/
def amps (α : Point n) (v : Coord n) : ℝ := ‖α v‖

lemma natDegree_power (a : ℂ) (d : ℕ) : (power (Polynomial.C a) Polynomial.X d).natDegree ≤ d := by
  rcases d with _ | d
  · simp [power]
  · rw [power, ← map_pow, ← map_pow]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans ?_)
    rw [Polynomial.natDegree_C]
    refine max_le (Nat.zero_le _) ?_
    rw [show ((d : Polynomial ℂ) + 1) = Polynomial.C ((d : ℂ) + 1) by simp]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X]; omega

theorem reading_eq (α : Point n) (d : Coord n → ℕ) (h : ∑ v, d v ≤ K) :
    reading n α d = (∏ v, (-1) ^ d v * (conj (phase (α v)) * phase (α v) ^ d v)) *
      moment n K (∏ v, power (MvPolynomial.C (amps α v : ℂ)) (1 + MvPolynomial.X v.1) (d v)) := by
  let p (i : Fin 3) : Polynomial ℂ := ∏ x, power (Polynomial.C (‖α (i, x)‖ : ℂ)) Polynomial.X (d (i, x))
  have pr (i) : NearTransversals.Words.projected n (Reveal.slice α i) (fun x => d (i, x)) =
      (∏ x, (-1) ^ d (i, x) * (conj (phase (α (i, x))) * phase (α (i, x)) ^ d (i, x))) * Moments.average n (p i) := by
    rw [NearTransversals.Words.projected]
    have e : ∏ x, NearTransversals.Words.factor (Reveal.slice α i x) (d (i, x)) =
        Polynomial.C (∏ x, (-1) ^ d (i, x) * (conj (phase (α (i, x))) * phase (α (i, x)) ^ d (i, x))) * p i := by
      rw [map_prod, ← prod_mul_distrib]
      exact prod_congr rfl fun x _ => factor_power _ _
    rw [e, Moments.average_scalar]
  have dg (i) : (p i).natDegree ≤ ∑ x, d (i, x) :=
    (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun x _ => natDegree_power _ _)
  have pw {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) (k : ℕ) : f (power x y k) = power (f x) (f y) k := by
    rcases k with _ | k <;> simp [power]
  rw [reading]
  simp only [pr]
  rw [prod_mul_distrib, average_three (K := K) p _ dg (by rwa [← Fintype.sum_prod_type (f := d)]), Fintype.prod_prod_type]
  congr 2
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun x _ => ?_
  have := pw (Polynomial.aeval (1 + MvPolynomial.X i : Ring3)).toRingHom (Polynomial.C (‖α (i, x)‖ : ℂ)) Polynomial.X (d (i, x))
  simpa [amps, MvPolynomial.algebraMap_eq] using this

end

end Duplex.Words
