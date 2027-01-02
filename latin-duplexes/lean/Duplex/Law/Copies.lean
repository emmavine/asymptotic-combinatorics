module

public import Duplex.Signs.Main
public import Duplex.Transfer.Room

@[expose] public section

/-!
# The law on the copies of the letters

Each letter `v` has `cap L T v` copies, zero, one or two. There are `2 n - #T` copies of each type. A weight on the cells of the square is
shared equally between the triples of copies over each cell. A diagonal of this law with distinct cells completes the patch `T` to a duplex.
-/

namespace Duplex.Law
open Finset ProperPlex Duplex.Dense Duplex.Transfer Duplex.Selection

noncomputable section

variable {n m : ℕ} {L : Square n} {T : Finset (Cell n)} {q : Cell n → ℝ}

/-- Copies of the letters, with the remaining degrees as multiplicities. -/
structure Lettering (L : Square n) (T : Finset (Cell n)) (m : ℕ) where
  letter : Fin 3 → Fin m → Fin n
  card : ∀ i b, #{x | letter i x = b} = cap L T (i, b)

theorem exists_lettering (hT : ∀ v, deg L T v ≤ 2) : Nonempty (Lettering L T (2 * n - #T)) := by
  have h1 (i : Fin 3) : Fintype.card (Σ b : Fin n, Fin (cap L T (i, b))) = 2 * n - #T := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h2 := sum_cap hT i
    have h3 : ((∑ b, cap L T (i, b) : ℕ) : ℝ) + #T = 2 * n := by push_cast; linarith
    have h4 : (∑ b, cap L T (i, b)) + #T = 2 * n := by exact_mod_cast h3
    omega
  let φ (i : Fin 3) : Fin (2 * n - #T) ≃ Σ b : Fin n, Fin (cap L T (i, b)) := (Fintype.equivFinOfCardEq (h1 i)).symm
  refine ⟨⟨fun i x => (φ i x).1, fun i b => ?_⟩⟩
  rw [card_equiv (φ i) (t := ({p | p.1 = b} : Finset (Σ b : Fin n, Fin (cap L T (i, b))))) (by simp)]
  have h2 : ({p | p.1 = b} : Finset (Σ b : Fin n, Fin (cap L T (i, b)))) = ({b} : Finset (Fin n)).sigma fun _ => univ := by
    ext p
    simp
  rw [h2, card_sigma, sum_singleton, card_univ, Fintype.card_fin]

/-- A weight on the cells, as a function of three labels. -/
def toLabels (L : Square n) (q : Cell n → ℝ) (x : Fin 3 → Fin n) : ℝ := if x 2 = L (x 0) (x 1) then q (x 0, x 1) else 0

theorem toLabels_cell (e : Cell n) : toLabels L q (fun i => label L i e) = q e := by simp [toLabels, label]

theorem label_of_eq {x : Fin 3 → Fin n} (h : x 2 = L (x 0) (x 1)) (i : Fin 3) : label L i (x 0, x 1) = x i := by
  fin_cases i
  · rfl
  · rfl
  · exact h.symm

namespace Lettering

variable (ℓ : Lettering L T m)

theorem few (i : Fin 3) (b : Fin n) : #{x | ℓ.letter i x = b} ≤ 2 := (ℓ.card i b).trans_le (cap_le _)

/-- **The law.** -/
def law (q : Cell n → ℝ) : Signs.Copies m (Fin n) := Signs.ofCells ℓ.letter (fun i b => by convert ℓ.few i b) (toLabels L q)

theorem law_letter : (ℓ.law q).letter = ℓ.letter := rfl

theorem law_weight (e : Triple m) : (ℓ.law q).weight e =
    toLabels L q (fun i => ℓ.letter i (e i)) / (m * ∏ i, (cap L T (i, ℓ.letter i (e i)) : ℝ)) := by
  change toLabels L q _ / (_ * ∏ i, _) = _
  congr 2
  refine prod_congr rfl fun i _ => ?_
  rw [← ℓ.card i]
  norm_cast
  convert rfl

/-- **From a diagonal to a duplex.** -/
theorem exists_duplex (hT : ∀ v, deg L T v ≤ 2) (hq : ∀ e, q e ≠ 0 → e ∉ T) (h : (ℓ.law q).HasSimple) :
    ∃ D, IsDuplex L D := by
  classical
  obtain ⟨S, h1, h2⟩ := h.cells
  have h3 : ∀ x ∈ S, x 2 = L (x 0) (x 1) ∧ (x 0, x 1) ∉ T := fun x hx => by
    obtain ⟨e, rfl, he⟩ := h1 x hx
    have h4 : toLabels L q ((ℓ.law q).cell e) ≠ 0 := fun h0 => by
      rw [law_weight] at he
      change 0 < toLabels L q ((ℓ.law q).cell e) / _ at he
      rw [h0, zero_div] at he
      exact lt_irrefl _ he
    unfold toLabels at h4
    split_ifs at h4 with h5
    · exact ⟨h5, hq _ h4⟩
    · exact absurd rfl h4
  let φ (x : Fin 3 → Fin n) : Cell n := (x 0, x 1)
  have hφ : Set.InjOn φ S := fun x hx y hy hxy => by
    have h4 : x 0 = y 0 := congrArg Prod.fst hxy
    have h5 : x 1 = y 1 := congrArg Prod.snd hxy
    funext i
    fin_cases i
    · exact h4
    · exact h5
    · change x 2 = y 2
      rw [(h3 x hx).1, (h3 y hy).1, h4, h5]
  refine ⟨T ∪ S.image φ, isDuplex_iff.mpr fun v => ?_⟩
  rw [filter_union, card_union_of_disjoint]
  · have h4 : #{e ∈ S.image φ | v ∈ latin L e} = cap L T v := by
      have h5 : #{x ∈ S | x v.1 = v.2} = cap L T v := by
        refine Eq.trans ?_ ((h2 v.1 v.2).trans (Eq.trans ?_ (ℓ.card v.1 v.2)))
        · congr!
        · rw [law_letter]
          congr!
      rw [filter_image, card_image_of_injOn (hφ.mono fun x hx => (mem_filter.mp (mem_coe.mp hx)).1), ← h5]
      refine congrArg Finset.card (filter_congr fun x hx => ?_)
      rw [mem_label, label_of_eq (h3 x hx).1]
    rw [h4]
    change deg L T v + (2 - deg L T v) = 2
    have := hT v
    omega
  · refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_filter.mp he').1
    exact (h3 x hx).2 (mem_filter.mp he).1

end Lettering

end

end Duplex.Law
