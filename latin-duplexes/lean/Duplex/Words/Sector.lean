module

public import Duplex.Words.Test
public import PerfectCovers.Full.Expansion

@[expose] public section

/-!
# The sector cut at a total perpendicular degree

The part of the test with at most `K` perpendicular factors, in the three blocks together. A linear functional `read` on polynomials
gives the value of the test on the words; the sum over the words with `q` rows is the value on a power.
-/

namespace Duplex.Words
open Finset Duplex.Pairs NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section
variable {n K : ℕ} {u : Point n} {w : Array3 n} {lam : ℝ}

/-- The pieces of the test with at most `K` perpendicular factors. -/
def sectorTotal (K : ℕ) (u z : Point n) : ℂ := ∑ S : Choices n with ∑ i, #(S i) ≤ K, piece u S z

lemma sectorTotal_poly (K : ℕ) (u : Point n) : NearTransversals.Contour.Poly (sectorTotal K u) := by
  unfold sectorTotal
  apply NearTransversals.Contour.Poly.sum
  exact fun S _ => piece_poly u S

/-- The sector selects the polynomials of total degree at most `K`. -/
theorem pairing_total {G : Point n → ℂ} (hu : UnitBlocks u) (hg : NearTransversals.Contour.Poly G) {d : Fin 3 → ℕ}
    (hd : HasDegree u d G) : pairing G (sectorTotal K u) = if ∑ i, d i ≤ K then pairing G test else 0 := by
  have hi (p : Prop) [Decidable p] (f : Choices n → ℂ) :
      (if p then ∑ x, f x else 0) = ∑ x, if p then f x else 0 := by by_cases h : p <;> simp [h]
  have e : sectorTotal K u = fun z => ∑ S : Choices n with ∑ i, #(S i) ≤ K, piece u S z := rfl
  rw [e, test_pieces u, pairing_sum_right _ _ hg (fun i _ => piece_poly _ _),
    pairing_sum_right _ _ hg (fun i _ => piece_poly _ _), sum_filter, hi]
  refine sum_congr rfl fun S _ => ?_
  by_cases hh : d = fun i => #(S i)
  · rw [hh]
  · rw [phase_orthogonal hu hg (piece_poly _ _) hd (piece_degree hu S) hh]
    simp

/-! ### Words as monomials -/

/-- The value of the test on polynomials in the letters, cut at the degree `K`. -/
def read (n K : ℕ) (α : Point n) : MvPolynomial (Coord n) ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials (Coord n) ℂ).constr ℂ fun d => if d.degree ≤ K then reading n α d else 0

lemma read_monomial (α : Point n) (d : Coord n →₀ ℕ) (c : ℂ) :
    read n K α (MvPolynomial.monomial d c) = c * if d.degree ≤ K then reading n α d else 0 := by
  have h : read n K α (MvPolynomial.monomial d 1) = if d.degree ≤ K then reading n α d else 0 := by
    have := (MvPolynomial.basisMonomials (Coord n) ℂ).constr_basis ℂ
      (fun d : Coord n →₀ ℕ => if d.degree ≤ K then reading n α d else 0) d
    simpa [read] using this
  rw [show MvPolynomial.monomial d c = c • MvPolynomial.monomial d (1 : ℂ) by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
    map_smul, h, smul_eq_mul]

/-- The letters of a row. -/
def spots (S : Finset (Fin 3)) (v : Box n) : Coord n →₀ ℕ := ∑ i ∈ S, Finsupp.single (i, v i) 1

lemma spots_degree (S : Finset (Fin 3)) (v : Box n) : (spots S v).degree = #S := by
  simp [spots, map_sum, Finsupp.degree_single]

lemma spots_apply (S : Finset (Fin 3)) (v : Box n) (i : Fin 3) (x : Fin n) :
    spots S v (i, x) = if i ∈ S ∧ v i = x then 1 else 0 := by
  rw [spots, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : i ∈ S ∧ v i = x
  · rw [if_pos h, sum_eq_single_of_mem i h.1 fun j _ hj => if_neg fun c => hj c.1, if_pos ⟨rfl, h.2⟩]
  · rw [if_neg h]
    refine sum_eq_zero fun j hj => if_neg ?_
    rintro ⟨rfl, c⟩
    exact h ⟨hj, c⟩

/-- The polynomial of a kind of row. -/
def rowPoly (w : Array3 n) (α : Point n) (lam : ℝ) (κ : Kind) : MvPolynomial (Coord n) ℂ :=
  ∑ v : Box n, MvPolynomial.monomial (spots κ.places v) (κ.weight w α lam v)

lemma prod_monomial {σ I : Type} (S : Finset I) (d : I → σ →₀ ℕ) (c : I → ℂ) :
    ∏ t ∈ S, MvPolynomial.monomial (d t) (c t) = MvPolynomial.monomial (∑ t ∈ S, d t) (∏ t ∈ S, c t) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, MvPolynomial.monomial_mul]

lemma rowWord_reading {I : Type} [Fintype I] [DecidableEq I] (α : Point n) (κ : I → Kind) (v : I → Box n) :
    rowWord α κ v = reading n α (∑ t, spots (κ t).places (v t) : Coord n →₀ ℕ) := by
  rw [rowWord, reading]
  refine prod_congr rfl fun i _ => ?_
  congr 1
  funext x
  rw [Finsupp.finsetSum_apply]
  simp only [spots_apply]
  rw [NearTransversals.Words.hist, occurrences, filter_filter, card_filter]

/-- The mean of the words with given kinds of rows. -/
theorem read_rows {I : Type} [Fintype I] [DecidableEq I] (w : Array3 n) (α : Point n) (lam : ℝ) (κ : I → Kind) :
    read n K α (∏ t, rowPoly w α lam (κ t)) = if ∑ t, #(κ t).places ≤ K then rowMean w α lam κ else 0 := by
  simp only [rowPoly]
  rw [Fintype.prod_sum, map_sum]
  have d (v : I → Box n) : (∑ t, spots (κ t).places (v t)).degree = ∑ t, #(κ t).places := by
    rw [map_sum]; exact sum_congr rfl fun t _ => spots_degree _ _
  simp only [prod_monomial, read_monomial, d]
  split_ifs with h
  · rw [rowMean]
    exact sum_congr rfl fun v _ => by rw [rowWord_reading]
  · simp

lemma rowDegree_sum {I : Type} [Fintype I] (κ : I → Kind) : ∑ i, rowDegree κ i = ∑ t, #(κ t).places := by
  simp only [rowDegree, rowPlaces, occurrences, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by simp

/-- **The sector as a sum of powers.** -/
theorem part_total (hf : NearTransversals.Stationary w u lam) (hn : 0 < n) (hK : K ≤ n) :
    pairing (partialForm w n) (sectorTotal K u) = ∑ q ∈ range (n + 1), ((n.choose q : ℂ) * (lam : ℂ) ^ (n - q)) *
      read n K (scaled u) ((∑ t : Choice3, rowPoly w (scaled u) lam (chosen t)) ^ q) := by
  rw [PerfectCovers.Full.full_expansion hf hn rfl,
    pairing_sum _ (profileForm w u lam n) _ (fun j _ => profileForm_poly _ _ _ _ j) (sectorTotal_poly _ _)]
  refine sum_congr rfl fun q _ => ?_
  congr 1
  unfold profileForm
  have he := pairing_sum (univ : Finset (Fin q → Choice3)) (fun r => rowForm w u lam (profile (n - n) r)) (fun _ => 1)
    (fun r _ => rowForm_poly _ _ _ _) (sectorTotal_poly K u)
  simp only [one_mul] at he
  rw [he, Fintype.sum_pow, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [pairing_total hf.1 (rowForm_poly _ _ _ _) (rowForm_degree hf.1 _ _ _), rowDegree_sum]
  have emp : IsEmpty (Fin 3 × Fin (n - n)) := by rw [Nat.sub_self]; infer_instance
  have pr : ∏ t : MixedIndex q (n - n), rowPoly w (scaled u) lam (profile (n - n) r t) =
      ∏ t, rowPoly w (scaled u) lam (chosen (r t)) := by
    rw [Fintype.prod_sum_type, Fintype.prod_empty (fun t : Fin 3 × Fin (n - n) => _), mul_one]; rfl
  rw [← pr, read_rows]
  split_ifs with c
  · refine rowForm_read hn w u lam (profile (n - n) r) (show Pass n (profile (n - n) r) from fun i => ?_)
    have l : rowDegree (profile (n - n) r) i ≤ ∑ i, rowDegree (profile (n - n) r) i :=
      single_le_sum (f := fun i => rowDegree (profile (n - n) r) i) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [rowDegree_sum] at l
    exact l.trans (c.trans hK)
  · rfl

end

end Duplex.Words
