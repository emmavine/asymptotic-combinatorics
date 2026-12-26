module

public import Variance.Row.Dist
public import Intercalates.Process

@[expose] public section

/-!
# The truncation, first part: five sets of columns, and the inf-convolution

The columns are divided into five parts. `sq A h D σ` is the set of the intercalates of the new row `σ` with the rows of
`A` whose two columns lie in two parts of union `D`. The truncated number is the inf-convolution of its cardinality with
`w` times the Hamming distance.
-/

namespace Variance.Trunc

open Finset Equiv Intercalates Variance.Row

variable {n : ℕ}

/-- The columns congruent to `r` modulo 5. -/
def part (n r : ℕ) : Finset (Fin n) := univ.filter fun x => x.val % 5 = r

theorem card_part (n r : ℕ) : (part n r).card ≤ n / 5 + 1 := by
  rw [← card_range (n / 5 + 1)]
  refine card_le_card_of_injOn (fun x => x.val / 5) (fun x _ => ?_) (fun x hx y hy e => Fin.ext ?_)
  · have := x.2
    exact mem_coe.2 (mem_range.2 (by dsimp only; omega))
  · have h1 := (mem_filter.1 (mem_coe.1 hx)).2
    have h2 := (mem_filter.1 (mem_coe.1 hy)).2
    dsimp only at e
    omega

/-- The two parts which contain the two columns. -/
def cell (p : Fin n × Fin n) : Finset (Fin n) := part n (p.1.val % 5) ∪ part n (p.2.val % 5)

/-- The unions of two parts. -/
def fam (n : ℕ) : Finset (Finset (Fin n)) := (range 5 ×ˢ range 5).image fun r => part n r.1 ∪ part n r.2

theorem card_fam (n : ℕ) : (fam n).card ≤ 25 := card_image_le.trans (by simp)

theorem fam_small (hn : 20 ≤ n) {D : Finset (Fin n)} (hD : D ∈ fam n) : 2 * D.card ≤ n := by
  obtain ⟨r, -, rfl⟩ := mem_image.1 hD
  have := card_union_le (part n r.1) (part n r.2)
  have h1 := card_part n r.1
  have h2 := card_part n r.2
  omega

theorem cell_mem (p : Fin n × Fin n) : cell p ∈ fam n :=
  mem_image.2 ⟨(p.1.val % 5, p.2.val % 5),
    mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ (by norm_num)), mem_range.2 (Nat.mod_lt _ (by norm_num))⟩, rfl⟩

theorem fst_mem_cell (p : Fin n × Fin n) : p.1 ∈ cell p := mem_union_left _ (mem_filter.2 ⟨mem_univ _, rfl⟩)

theorem snd_mem_cell (p : Fin n × Fin n) : p.2 ∈ cell p := mem_union_right _ (mem_filter.2 ⟨mem_univ _, rfl⟩)

/-- The intercalates `(row, two columns)` of the new row `σ` with the rows of `A`, with columns in the parts `D`. -/
def sq (A : Finset ℕ) (h : List (Perm (Fin n))) (D : Finset (Fin n)) (σ : Perm (Fin n)) : Finset (ℕ × (Fin n × Fin n)) :=
  (At A h.length ×ˢ univ).filter fun x =>
    (x.2.1 < x.2.2 ∧ row h x.1 x.2.1 = σ x.2.2 ∧ row h x.1 x.2.2 = σ x.2.1) ∧ cell x.2 = D

theorem mem_sq {A : Finset ℕ} {h : List (Perm (Fin n))} {D : Finset (Fin n)} {σ : Perm (Fin n)}
    {x : ℕ × (Fin n × Fin n)} : x ∈ sq A h D σ ↔ x.1 ∈ At A h.length ∧
      (x.2.1 < x.2.2 ∧ row h x.1 x.2.1 = σ x.2.2 ∧ row h x.1 x.2.2 = σ x.2.1) ∧ cell x.2 = D := by
  simp [sq]

theorem YA_eq (A : Finset ℕ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) :
    YA A h σ = ∑ D ∈ fam n, ((sq A h D σ).card : ℝ) := by
  have e : ∑ i ∈ At A h.length, rowX (row h i) σ = ∑ D ∈ fam n, (sq A h D σ).card := by
    have s := card_eq_sum_card_fiberwise (f := fun x : ℕ × (Fin n × Fin n) => cell x.2) (t := fam n)
      (s := (At A h.length ×ˢ univ).filter fun x : ℕ × (Fin n × Fin n) =>
        x.2.1 < x.2.2 ∧ row h x.1 x.2.1 = σ x.2.2 ∧ row h x.1 x.2.2 = σ x.2.1) (fun x _ => cell_mem x.2)
    simp only [filter_filter] at s
    unfold sq
    rw [← s, card_filter, sum_product]
    refine sum_congr rfl fun i _ => ?_
    unfold rowX
    rw [card_filter]
  unfold YA
  exact_mod_cast e

/-- The intercalates which use the column `c`. -/
def wc (A : Finset ℕ) (h : List (Perm (Fin n))) (D : Finset (Fin n)) (σ : Perm (Fin n)) (c : Fin n) :
    Finset (ℕ × (Fin n × Fin n)) :=
  (sq A h D σ).filter fun x => c = x.2.1 ∨ c = x.2.2

/-- They are petals of the entry of the new row in the column `c`. -/
theorem wc_le (A : Finset ℕ) (h : List (Perm (Fin n))) (D : Finset (Fin n)) (σ : Perm (Fin n)) (c : Fin n) :
    (wc A h D σ c).card ≤ petals D (h ++ [σ]) h.length c := by
  unfold petals
  refine card_le_card_of_injOn (fun x => (x.1, if c = x.2.1 then x.2.2 else x.2.1)) (fun x hx => ?_)
    (fun x hx y hy e => ?_)
  · obtain ⟨m, hc⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨hi, ⟨lt, e1, e2⟩, hD⟩ := mem_sq.1 m
    have il := (mem_At.1 hi).1
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 ?_, ?_⟩, ?_, ?_, ?_, ?_⟩) <;> dsimp only
    · rw [List.length_append]; exact Nat.lt_add_right _ il
    · rw [← hD]; split_ifs
      exacts [snd_mem_cell _, fst_mem_cell _]
    · exact il.ne
    · split_ifs with q
      · rw [q]; exact lt.ne'
      · exact Ne.symm q
    · rw [row_last, row_append _ il]
      split_ifs with q
      · rw [q]; exact e1.symm
      · rw [hc.resolve_left q]; exact e2.symm
    · rw [row_last, row_append _ il]
      split_ifs with q
      · rw [q]; exact e2.symm
      · rw [hc.resolve_left q]; exact e1.symm
  · obtain ⟨mx, cx⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨my, cy⟩ := mem_filter.1 (mem_coe.1 hy)
    have lx := (mem_sq.1 mx).2.1.1
    have ly := (mem_sq.1 my).2.1.1
    obtain ⟨i, a, b⟩ := x
    obtain ⟨j, a', b'⟩ := y
    simp only [Prod.mk.injEq] at e cx cy lx ly ⊢
    refine ⟨e.1, ?_⟩
    have e2 := e.2
    by_cases q : c = a <;> by_cases q' : c = a'
    · rw [if_pos q, if_pos q'] at e2; exact ⟨q.symm.trans q', e2⟩
    · rw [if_pos q, if_neg q'] at e2
      have := cy.resolve_left q'
      rw [e2, ← q, this] at lx
      exact absurd (lx.trans ly) (lt_irrefl _)
    · rw [if_neg q, if_pos q'] at e2
      have := cx.resolve_left q
      rw [← e2, ← q', this] at ly
      exact absurd (ly.trans lx) (lt_irrefl _)
    · rw [if_neg q, if_neg q'] at e2
      exact ⟨e2, (cx.resolve_left q).symm.trans (cy.resolve_left q')⟩

theorem sq_le (A : Finset ℕ) (h : List (Perm (Fin n))) (D : Finset (Fin n)) (σ τ : Perm (Fin n)) :
    (sq A h D σ).card ≤ (sq A h D τ).card + ∑ c ∈ D.filter (fun c => σ c ≠ τ c), (wc A h D σ c).card := by
  have sub : sq A h D σ ⊆ sq A h D τ ∪ (D.filter fun c => σ c ≠ τ c).biUnion (wc A h D σ) := by
    intro x hx
    obtain ⟨hi, ⟨lt, e1, e2⟩, hD⟩ := mem_sq.1 hx
    rw [mem_union, mem_biUnion]
    by_cases h1 : σ x.2.1 = τ x.2.1
    · by_cases h2 : σ x.2.2 = τ x.2.2
      · exact Or.inl (mem_sq.2 ⟨hi, ⟨lt, e1.trans h2, e2.trans h1⟩, hD⟩)
      · exact Or.inr ⟨x.2.2, mem_filter.2 ⟨hD ▸ snd_mem_cell _, h2⟩, mem_filter.2 ⟨hx, Or.inr rfl⟩⟩
    · exact Or.inr ⟨x.2.1, mem_filter.2 ⟨hD ▸ fst_mem_cell _, h1⟩, mem_filter.2 ⟨hx, Or.inl rfl⟩⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem excRow_nonneg (w : ℝ) (D : Finset (Fin n)) (h : List (Perm (Fin n))) (k : ℕ) : 0 ≤ excRow w D h k :=
  sum_nonneg fun c _ => by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]

/-- The truncated number of intercalates of the new row, with columns in the parts `D`. -/
noncomputable def trunc (w : ℝ) (A : Finset ℕ) (h : List (Perm (Fin n))) (D : Finset (Fin n)) :
    Perm (Fin n) → ℝ :=
  infc univ ⟨1, mem_univ _⟩ D w fun τ => ((sq A h D τ).card : ℝ)

theorem trunc_le (w : ℝ) (A : Finset ℕ) (h : List (Perm (Fin n))) (D : Finset (Fin n)) (σ : Perm (Fin n)) :
    trunc w A h D σ ≤ (sq A h D σ).card := infc_le _ (mem_univ σ)

theorem le_trunc {w : ℝ} (w0 : 0 ≤ w) (A : Finset ℕ) (h : List (Perm (Fin n))) (D : Finset (Fin n))
    (σ : Perm (Fin n)) : ((sq A h D σ).card : ℝ) - excRow w D (h ++ [σ]) h.length ≤ trunc w A h D σ := by
  unfold trunc infc
  refine le_inf' _ _ fun τ _ => ?_
  have s : ((sq A h D σ).card : ℝ) ≤ (sq A h D τ).card +
      ∑ c ∈ D.filter (fun c => σ c ≠ τ c), ((wc A h D σ c).card : ℝ) := by exact_mod_cast sq_le A h D σ τ
  have b : ∑ c ∈ D.filter (fun c => σ c ≠ τ c), ((wc A h D σ c).card : ℝ) ≤
      w * dE D σ τ + excRow w D (h ++ [σ]) h.length := by
    have p : ∀ c ∈ D.filter (fun c => σ c ≠ τ c), ((wc A h D σ c).card : ℝ) ≤ w +
        if w < petals D (h ++ [σ]) h.length c then (petals D (h ++ [σ]) h.length c : ℝ) else 0 := by
      intro c _
      have : ((wc A h D σ c).card : ℝ) ≤ petals D (h ++ [σ]) h.length c := by exact_mod_cast wc_le A h D σ c
      split_ifs with q
      · linarith
      · linarith [not_lt.1 q]
    refine (sum_le_sum p).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => ?_)
    split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
  linarith

end Variance.Trunc
