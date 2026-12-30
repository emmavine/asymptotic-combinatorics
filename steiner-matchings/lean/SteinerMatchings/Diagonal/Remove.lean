module

public import SteinerMatchings.Diagonal.Span

@[expose] public section

/-! Deleting a single normalized letter from a square-free reading. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

variable {G H : Vec (Fin n) → ℂ}
open Design

theorem readOn_zero (S : Finset (Fin n)) : readOn S (fun _ => 0) = 0 := by
  simp [readOn, Localization.bracket, original]

theorem readOn_add (S : Finset (Fin n)) (hg : Span k G) (hh : Span k H) :
    readOn S (fun z => G z + H z) = readOn S G + readOn S H :=
  Sectors.bracket_add hg.poly hh.poly (test_poly _)

theorem readOn_scale (S : Finset (Fin n)) (a : ℂ) (G : Vec (Fin n) → ℂ) :
    readOn S (fun z => a * G z) = a * readOn S G :=
  Sectors.bracket_scale _ _ _

theorem readOn_word {ι : Type} [Fintype ι] (hn : 0 < n) (S : Finset (Fin n))
    (f : ι → Fin n) (hk : Fintype.card ι = S.card) :
    readOn S (wordProduct f) = if univ.image f = S then (1:ℂ) / S.card.factorial else 0 := by
  have hs : S.card ≤ n := by simpa using card_le_univ S
  have he : n - Sᶜ.card = S.card := by rw [card_compl, Fintype.card_fin]; omega
  simpa only [readOn, he, compl_compl] using word_read hn Sᶜ f (hk.trans he.symm)

def prepend {ι : Type} (x : Fin n) (f : ι → Fin n) : Unit ⊕ ι → Fin n :=
  Sum.elim (fun _ => x) f

theorem prepend_word {ι : Type} [Fintype ι] (x : Fin n) (f : ι → Fin n) :
    (fun z => coord x z * wordProduct f z) = wordProduct (prepend x f) := by
  funext z
  simp only [wordProduct, Fintype.prod_sum_type, coord, prepend, Sum.elim_inl, Sum.elim_inr,
    Fintype.prod_unique]

theorem prepend_image {ι : Type} [Fintype ι] (x : Fin n) (f : ι → Fin n)
    (hk : Fintype.card ι + 1 = S.card) :
    univ.image (prepend x f) = S ↔ x ∈ S ∧ univ.image f = S.erase x := by
  have he : univ.image (prepend x f) = insert x (univ.image f) := by
    ext y
    simp [prepend, Sum.exists, eq_comm]
  rw [he]
  constructor
  · intro hs
    have hx : x ∈ S := hs ▸ mem_insert_self _ _
    refine ⟨hx, ?_⟩
    symm
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      rw [← hs] at hy
      exact (mem_insert.mp hy).resolve_left hne
    · apply card_image_le.trans
      rw [card_univ, card_erase_of_mem hx]
      omega
  · rintro ⟨hx, hf⟩
    rw [hf, insert_erase hx]

theorem factorial_adjust (k : ℕ) :
    ((k+1:ℕ) : ℂ) * (1 / ((k+1).factorial : ℂ)) = 1 / (k.factorial : ℂ) := by
  have hp : ((k+1 : ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

theorem readOn_prepend {ι : Type} [Fintype ι] (hn : 0 < n) (x : Fin n)
    (f : ι → Fin n) (hk : Fintype.card ι + 1 = S.card) :
    (S.card:ℂ) * readOn S (fun z => coord x z * wordProduct f z) =
      if x ∈ S then readOn (S.erase x) (wordProduct f) else 0 := by
  rw [prepend_word, readOn_word hn S _ (by rw [Fintype.card_sum, Fintype.card_unit]; omega)]
  simp only [prepend_image x f hk]
  by_cases hx : x ∈ S
  · have hm : Fintype.card ι = (S.erase x).card := by rw [card_erase_of_mem hx]; omega
    rw [if_pos hx, readOn_word hn _ _ hm]
    simp only [hx, true_and, ← hk, ← hm]
    split
    · exact factorial_adjust _
    · exact mul_zero _
  · simp [hx]

theorem remove (hn : 0 < n) (x : Fin n) (hg : Span k G) (hk : k+1 = S.card) :
    (S.card:ℂ) * readOn S (fun z => coord x z * G z) =
      if x ∈ S then readOn (S.erase x) G else 0 := by
  induction hg with
  | word f h => exact readOn_prepend hn x f (by omega)
  | zero => simp [readOn_zero]
  | add hg hh a b =>
    simp only [mul_add]
    rw [readOn_add S ((coord_span x).mul hg) ((coord_span x).mul hh), mul_add, a, b,
      readOn_add _ hg hh]
    split <;> simp
  | scale a h ih =>
    simp only [mul_left_comm (coord x _) a]
    rw [readOn_scale, readOn_scale, mul_left_comm _ a, ih]
    split <;> simp

theorem repeated_zero (hn : 0 < n) (x : Fin n) (hg : Span k G) (hk : k+2 = S.card) :
    readOn S (fun z => coord x z ^ 2 * G z) = 0 := by
  have hp : (S.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply (mul_eq_zero.mp ?_).resolve_left hp
  simp only [sq, mul_assoc]
  rw [remove hn x ((coord_span x).mul hg) (by omega)]
  split_ifs with hx
  · have he : k+1 = (S.erase x).card := by rw [card_erase_of_mem hx]; omega
    have hh := remove hn x hg he
    rw [if_neg (notMem_erase _ _)] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · rfl

end

end SteinerMatchings.Diagonal
