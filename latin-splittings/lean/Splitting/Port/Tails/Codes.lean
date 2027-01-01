module

/- Adapted from ProperPlex/Tails/Codes.lean of the library ProperPlex. -/

public import Splitting.Port.Tails.Scale

/-! # Finite encodings of sparse grid points and a weighted covering bound -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V : Type} [DecidableEq V] {m M j : ℕ} [NeZero M] {b : Fin m}
    {L : Finset V} {z : Domain b V M}

/-- A list of j letters with one residue for each free colour. -/
abbrev Records (b : Fin m) (V : Type) (M j : ℕ) := Fin j → V × (Free b → ZMod M)

/-- Repeated letters are allowed in the decoding, but are never needed in the encoding. -/
def decode (c : Records b V M j) : Domain b V M :=
  fun a => ∑ i, if a.2 = (c i).1 then (c i).2 a.1 else 0

theorem records_card (b : Fin m) (V : Type) [Fintype V] [DecidableEq V]
    (M : ℕ) [NeZero M] (j : ℕ) :
    Fintype.card (Records b V M j) = (Fintype.card V * M ^ (m - 1)) ^ j := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, free_card, ZMod.card,
    Fintype.card_fin]

theorem exists_records (hj : L.card = j) (hz : ∀ i v, v ∉ L → z (i, v) = 0) :
    ∃ c : Records b V M j, decode c = z := by
  let f : Fin j ≃ ↥L := (Finset.equivFinOfCardEq hj).symm
  refine ⟨fun i => ((f i).val, fun t => z (t, (f i).val)), ?_⟩
  funext a
  let g (v : V) := if a.2 = v then z (a.1, v) else 0
  calc
    _ = ∑ i : Fin j, g (f i).val := rfl
    _ = ∑ t : ↥L, g t.val := f.sum_comp (fun t => g t.val)
    _ = ∑ v ∈ L, g v := L.sum_attach g
    _ = _ := by
      unfold g
      rw [sum_ite_eq]
      split
      · rfl
      · exact (hz _ _ ‹a.2 ∉ L›).symm

/-- Count a nonnegative function through a cover with a unique output for each code. -/
theorem weighted_cover {U : Type} [DecidableEq U]
    (S G B : Finset U) (J : Finset ℕ) (I : ℕ → Type) [∀ j, Fintype (I j)]
    (F : ∀ j, U → I j → U → U) (f : U → ℝ) (w : ℕ → U → ℝ)
    (hw : ∀ j ∈ J, ∀ y ∈ B, 0 ≤ w j y)
    (h : ∀ a ∈ S, ∃ j ∈ J, ∃ g ∈ G, ∃ c : I j, ∃ y ∈ B,
      a = F j g c y ∧ f a ≤ w j y) :
    (∑ a ∈ S, f a) ≤ ∑ j ∈ J, ∑ _g ∈ G, ∑ _c : I j, ∑ y ∈ B, w j y := by
  let p (a : U) (j : ℕ) (g : U) (c : I j) (y : U) :=
    if a = F j g c y then w j y else 0
  have hn (a j) (hj : j ∈ J) (g : U) (c : I j) (y : U) (hy : y ∈ B) :
      0 ≤ p a j g c y := ite_nonneg (hw j hj y hy) le_rfl
  calc
    _ ≤ ∑ a ∈ S, ∑ j ∈ J, ∑ g ∈ G, ∑ c : I j, ∑ y ∈ B, p a j g c y := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨j, hj, g, hg, c, y, hy, he, hf⟩ := h a ha
      refine le_trans ?_ (single_le_sum (fun j hj => sum_nonneg fun g _ =>
        sum_nonneg fun c _ => sum_nonneg (hn a j hj g c)) hj)
      refine le_trans ?_ (single_le_sum (fun g _ => sum_nonneg fun c _ =>
        sum_nonneg (hn a j hj g c)) hg)
      refine le_trans ?_ (single_le_sum (fun c _ => sum_nonneg (hn a j hj g c)) (mem_univ c))
      refine le_trans ?_ (single_le_sum (hn a j hj g c) hy)
      simpa only [p, if_pos he] using hf
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [sum_comm]
      refine sum_le_sum fun g _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun c _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun y hy => ?_
      unfold p
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · exact hw j hj y hy

end ProperPlex.Fourier

end
