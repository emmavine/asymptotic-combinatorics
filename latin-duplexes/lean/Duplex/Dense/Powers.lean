module

public import Duplex.Dense.Exact
public import Duplex.Scales.Basic

@[expose] public section

/-!
# The same statements with powers of `n`, and masks

With `δ = n ^ (-c)` the condition on the number `J` of steps is `1 ≤ J * (c - η)`, so `J` is a constant which depends on `c`.
-/

namespace Duplex.Dense
open Finset ProperPlex Scales

noncomputable section

variable {n : ℕ} {L : Square n} {act S hot A : Finset (Letter n)} {D C R : Finset (Cell n)} {ρ : Cell n → ℝ} {g δ η Q c : ℝ}
  {θ ψ : Phase n} {z : Cell n → ℝ} {p q : Letter n}

/-- The sum over ordered pairs of different types, as in the matrix form of the spectral gap. -/
theorem cross_pairs (X : Letter n → ℝ) (e : Cell n) :
    cross L X e = ∑ i, ∑ j ∈ univ.erase i, X (i, label L i e) * X (j, label L j e) := by
  have h (i : Fin 3) : ∑ j ∈ univ.erase i, X (i, label L i e) * X (j, label L j e) =
      X (i, label L i e) * (∑ j, X (j, label L j e)) - X (i, label L i e) ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ i), mul_add, mul_sum]
    ring
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, ← sum_mul, cross_eq]
  simp only [Fin.sum_univ_three]
  ring

/-- The cells which contain two letters of given different types, as a change of variables. -/
theorem sum_cells (hL : Duplex.IsLatin L) {i j : Fin 3} (h : i ≠ j) (F : Fin n → Fin n → ℝ) :
    ∑ e, F (label L i e) (label L j e) = ∑ x, ∑ y, F x y := by
  rw [((proper hL).labels i j h).sum_comp fun t : Fin n × Fin n => F t.1 t.2, Fintype.sum_prod_type]

theorem card_touch (hL : Duplex.IsLatin L) (A : Finset (Letter n)) : #{e | ¬ Disjoint (latin L e) A} ≤ #A * n := by
  refine (card_le_card (t := A.biUnion fun v => {e | v ∈ latin L e}) fun e he => ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun v _ => (card_star hL v).le)
  obtain ⟨v, h1, h2⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
  exact mem_biUnion.mpr ⟨v, h2, mem_filter.mpr ⟨mem_univ _, h1⟩⟩

/-- A mask removes the cells `R` and the stars of the letters `A`. -/
theorem Hot.mask (h : Hot L hot D δ) (R : Finset (Cell n)) (A : Finset (Letter n)) :
    Hot L hot {e ∈ D | e ∉ R ∧ Disjoint (latin L e) A} (δ + (#R + #A * n) / n ^ 2) where
  square := h.square
  pos := h.pos
  many := h.many
  lost := by
    have hn := h.npos
    have h1 : ({e | ¬ Disjoint (latin L e) hot ∧ e ∉ {e ∈ D | e ∉ R ∧ Disjoint (latin L e) A}} : Finset (Cell n)) ⊆
        (({e | ¬ Disjoint (latin L e) hot ∧ e ∉ D} : Finset (Cell n)) ∪ R) ∪
          ({e | ¬ Disjoint (latin L e) A} : Finset (Cell n)) := fun e he => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at he ⊢
      tauto
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add (card_union_le _ _) (card_touch h.square A)))
    have h3 : (#{e | ¬ Disjoint (latin L e) hot ∧ e ∉ {e ∈ D | e ∉ R ∧ Disjoint (latin L e) A}} : ℝ) ≤
        #{e | ¬ Disjoint (latin L e) hot ∧ e ∉ D} + #R + #A * n := by exact_mod_cast h2
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith [h.lost]

theorem power_split (h : Large η Q n) (c : ℝ) : n ^ᵣ (2 - c) = n ^ᵣ (-c) * n ^ 2 := by
  rw [h.npow 2, h.mul]
  congr 1
  push_cast
  ring

/-- The condition on the number of steps. -/
theorem steps_ok (h : Large η Q n) {J : ℕ} (hQ : 10 ^ 13 * (J : ℝ) ≤ Q) (hJ : 1 ≤ J * (c - η)) :
    (10 ^ 13 * J * n ^ᵣ (-c)) ^ J * n ≤ 1 := by
  have h1 : 10 ^ 13 * J * n ^ᵣ (-c) ≤ n ^ᵣ (-c + η) := h.absorb hQ le_rfl
  have h2 := h.pos (-c)
  calc _ ≤ (n ^ᵣ (-c + η)) ^ J * n := by gcongr
    _ = n ^ᵣ (J * (-c + η)) * n ^ᵣ 1 := by rw [h.pow, ← h.self]
    _ = n ^ᵣ (J * (-c + η) + 1) := h.mul _ _
    _ ≤ 1 := h.pow_le_one (by linarith)

end

end Duplex.Dense
