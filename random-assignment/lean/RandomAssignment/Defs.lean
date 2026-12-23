module

public import RandomAssignment.Statement

/-!
# Objects used in the proof

Vertices are `Fin n ⊕ Fin n`, prices are functions on the vertices, and the cost of the
edge `e` is `d * w e` (the normalisation of the article: `x_e = 1/d`).
-/

@[expose] public section

open MeasureTheory Finset

namespace RandomAssignment

variable {n : ℕ}

abbrev V (n : ℕ) := Fin n ⊕ Fin n

/-- Price difference along an edge. -/
def grad (h : V n → ℝ) (e : Fin n × Fin n) : ℝ := h (.inl e.1) - h (.inr e.2)

/-- The dual objective. -/
def Jd (h : V n → ℝ) : ℝ := ∑ i, h (.inl i) - ∑ j, h (.inr j)

/-- Average over the edges, with weight `1/d`. -/
noncomputable def esum (d : ℕ) (E : Finset (Fin n × Fin n)) (g : Fin n × Fin n → ℝ) : ℝ :=
  (∑ e ∈ E, g e) / d

/-- Truncation to `[-T, T]`. -/
noncomputable def clip (T t : ℝ) : ℝ := max (-T) (min T t)

/-- Fractional matchings supported on `E`. -/
structure IsFracMatching (E : Finset (Fin n × Fin n)) (m : Fin n × Fin n → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ m e
  support : ∀ e, e ∉ E → m e = 0
  row : ∀ i, ∑ j, m (i, j) ≤ 1
  col : ∀ j, ∑ i, m (i, j) ≤ 1

/-- Cost of a fractional matching, with a penalty `lam` for every missing edge. -/
noncomputable def penValue (lam : ℝ) (d : ℕ) (w m : Fin n × Fin n → ℝ) : ℝ :=
  ∑ e, (d : ℝ) * w e * m e + lam * ((n : ℝ) - ∑ e, m e)

/-- Matchings (not necessarily perfect) contained in `E`. -/
def matchings (E : Finset (Fin n × Fin n)) : Finset (Finset (Fin n × Fin n)) :=
  {M ∈ E.powerset | ∀ a ∈ M, ∀ b ∈ M, (a.1 = b.1 → a = b) ∧ (a.2 = b.2 → a = b)}

lemma empty_mem_matchings (E : Finset (Fin n × Fin n)) : ∅ ∈ matchings E := by
  simp [matchings]

/-- `C_λ`, the least cost of a matching with penalties. -/
noncomputable def penCost (lam : ℝ) (d : ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℝ) : ℝ :=
  (matchings E).inf' ⟨∅, empty_mem_matchings E⟩ fun M =>
    ∑ e ∈ M, (d : ℝ) * w e + lam * ((n : ℝ) - M.card)

/-! ## Degree counting -/

lemma sum_edges_left {d : ℕ} {E : Finset (Fin n × Fin n)} (hE : IsRegular d E) (F : Fin n → ℝ) :
    ∑ e ∈ E, F e.1 = d * ∑ i, F i := by
  have : ∑ e ∈ E, F e.1 = ∑ i, ∑ j, if (i, j) ∈ E then F i else 0 := by
    rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter]
  rw [this, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, hE.1 i]

lemma sum_edges_right {d : ℕ} {E : Finset (Fin n × Fin n)} (hE : IsRegular d E) (F : Fin n → ℝ) :
    ∑ e ∈ E, F e.2 = d * ∑ j, F j := by
  have : ∑ e ∈ E, F e.2 = ∑ j, ∑ i, if (i, j) ∈ E then F j else 0 := by
    rw [sum_comm, ← Fintype.sum_prod_type' fun i j => if (i, j) ∈ E then F j else 0,
      Finset.sum_ite_mem, Finset.univ_inter]
  rw [this, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, hE.2 j]

/-- Regularity gives the identity `J(h) = ∑ x_e (∇h)_e`. -/
lemma esum_grad {d : ℕ} {E : Finset (Fin n × Fin n)} (hd : 0 < d) (hE : IsRegular d E)
    (h : V n → ℝ) : esum d E (grad h) = Jd h := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  unfold esum grad Jd
  rw [sum_sub_distrib, sum_edges_left hE fun i => h (.inl i),
    sum_edges_right hE fun j => h (.inr j)]
  field_simp

end RandomAssignment
