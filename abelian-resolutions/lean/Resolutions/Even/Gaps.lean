module

public import Resolutions.Steps
public import Groups.Closing.First

/-!
# The gaps of the classes for the lines of `PG(2d, 2)` (section 8.4)

The points are the non-zero elements of `H × Q`, `Q = 𝔽₂²`.
-/

@[expose] public section

namespace Resolutions.EvenP

open Finset
open scoped Classical

abbrev Q := ZMod 2 × ZMod 2

/-- Multiplication by an element of `𝔽₄ \ 𝔽₂`. -/
def psi (s : Q) : Q := (s.2, s.1 + s.2)

theorem psi_inj : Function.Injective psi := by unfold Function.Injective psi; decide

theorem psi_add_inj : Function.Injective fun s : Q => s + psi s := by unfold Function.Injective psi; decide

theorem psi_sum : ∀ s : Q, s + psi s + (s + psi s) = 0 := by unfold psi; decide

section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- A line of `H`. -/
def IsLine (l : Finset H) : Prop := l.card = 3 ∧ (0 : H) ∉ l ∧ ∑ x ∈ l, x = 0

/-- A large set of disjoint lines. -/
theorem many_lines (two : ∀ h : H, h + h = 0) : ∃ M : Finset (Finset H), (∀ l ∈ M, IsLine l) ∧
    (∀ l ∈ M, ∀ l' ∈ M, l ≠ l' → Disjoint l l') ∧ Fintype.card H ≤ 6 * M.card + 2 := by
  set Good : Finset (Finset H) → Prop := fun M => (∀ l ∈ M, IsLine l) ∧ ∀ l ∈ M, ∀ l' ∈ M, l ≠ l' → Disjoint l l'
    with hG
  have ne : (univ.filter Good).Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [hG]⟩⟩
  obtain ⟨M, hM, mx⟩ := exists_max_image _ card ne
  obtain ⟨lines, disj⟩ := (mem_filter.1 hM).2
  refine ⟨M, lines, disj, ?_⟩
  set cov := M.biUnion id with hcov
  have ccov : cov.card = 3 * M.card := by
    have d : (M : Set (Finset H)).PairwiseDisjoint id := fun l hl l' hl' ne => disj l hl l' hl' ne
    rw [hcov, card_biUnion d, sum_congr rfl (fun l hl => show (id l).card = 3 from (lines l hl).1), sum_const,
      smul_eq_mul, mul_comm]
  have z0 : (0 : H) ∉ cov := fun h => by
    obtain ⟨l, hl, m⟩ := mem_biUnion.1 h
    exact (lines l hl).2.1 m
  set A := univ \ insert 0 cov with hA
  have cA : A.card + (3 * M.card + 1) = Fintype.card H := by
    rw [hA, ← ccov, ← card_insert_of_notMem z0, card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have memA : ∀ x, x ∈ A ↔ x ≠ 0 ∧ x ∉ cov := fun x => by simp [hA]
  -- no line in the uncovered part
  have free : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ∉ A := by
    intro x hx y hy ne' hz
    have neg : ∀ u : H, -u = u := fun u => neg_eq_of_add_eq_zero_left (two u)
    obtain ⟨x0, xc⟩ := (memA x).1 hx
    obtain ⟨y0, yc⟩ := (memA y).1 hy
    obtain ⟨s0, sc⟩ := (memA _).1 hz
    have sx : x + y ≠ x := fun h => y0 (add_left_cancel (h.trans (add_zero x).symm))
    have sy : x + y ≠ y := fun h => x0 (add_right_cancel (h.trans (zero_add y).symm))
    set l : Finset H := {x, y, x + y} with hl
    have n1 : x ∉ ({y, x + y} : Finset H) := by simp [ne', Ne.symm sx]
    have n2 : y ∉ ({x + y} : Finset H) := by simp [Ne.symm sy]
    have line : IsLine l := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hl, card_insert_of_notMem n1, card_insert_of_notMem n2, card_singleton]
      · simp [hl, Ne.symm x0, Ne.symm y0, Ne.symm s0]
      · rw [hl, sum_insert n1, sum_insert n2, sum_singleton, ← add_assoc, two]
    have away : ∀ l' ∈ M, Disjoint l l' := by
      intro l' hl'
      refine disjoint_left.2 fun u hu hu' => ?_
      have uc : u ∈ cov := mem_biUnion.2 ⟨l', hl', hu'⟩
      simp only [hl, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [xc uc, yc uc, sc uc]
    have new : l ∉ M := fun h => by
      have := away l h
      rw [disjoint_self_iff_empty, hl] at this
      exact insert_ne_empty _ _ this
    have good : Good (insert l M) := by
      refine ⟨fun a ha => ?_, fun a ha b hb ab => ?_⟩
      · rcases mem_insert.1 ha with rfl | ha
        exacts [line, lines a ha]
      · rcases mem_insert.1 ha with h | h <;> rcases mem_insert.1 hb with h' | h'
        · exact absurd (h.trans h'.symm) ab
        · rw [h]; exact away b h'
        · rw [h']; exact (away a h).symm
        · exact disj a h b h' ab
    have := mx _ (mem_filter.2 ⟨mem_univ _, good⟩)
    rw [card_insert_of_notMem new] at this
    omega
  rcases A.eq_empty_or_nonempty with e | ⟨x, hx⟩
  · rw [e, card_empty] at cA
    omega
  have half : 2 * A.card ≤ Fintype.card H := by
    set B := (A.erase x).image (fun y => x + y) with hB
    have cB : B.card = A.card - 1 := by
      rw [hB, card_image_of_injective _ (add_right_injective x), card_erase_of_mem hx]
    have d : Disjoint B (insert 0 (insert x (A.erase x))) := by
      refine disjoint_left.2 fun u hu h => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
      obtain ⟨yx, yA⟩ := mem_erase.1 hy
      rcases mem_insert.1 h with h | h
      · exact yx (add_left_cancel (h.trans (two x).symm))
      rw [insert_erase hx] at h
      exact free x hx y yA yx.symm h
    have c : (insert 0 (insert x (A.erase x))).card = A.card + 1 := by
      rw [insert_erase hx, card_insert_of_notMem fun h => ((memA 0).1 h).1 rfl]
    have s := card_le_univ (B ∪ insert 0 (insert x (A.erase x)))
    rw [card_union_of_disjoint d, cB, c] at s
    have : 0 < A.card := card_pos.2 ⟨x, hx⟩
    omega
  omega

/-! ## The pieces -/

/-- The quadruple over `h`. -/
def quad (h : H) : Finset (H × Q) := univ.image fun s => (h, s)

theorem mem_quad (h : H) (v : H × Q) : v ∈ quad h ↔ v.1 = h := by
  unfold quad
  rw [mem_image]
  constructor
  · rintro ⟨s, -, rfl⟩; rfl
  · exact fun e => ⟨v.2, mem_univ _, Prod.ext e.symm rfl⟩

/-- The line `Q \ {0}`. -/
noncomputable def base : Finset (H × Q) := (univ.erase (0 : Q)).image fun s => ((0 : H), s)

theorem mem_base (v : H × Q) : v ∈ (base : Finset (H × Q)) ↔ v.1 = 0 ∧ v.2 ≠ 0 := by
  unfold base
  rw [mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨rfl, (mem_erase.1 hs).1⟩
  · exact fun ⟨a, b⟩ => ⟨v.2, mem_erase.2 ⟨b, mem_univ _⟩, Prod.ext a.symm rfl⟩

/-- The point number `j` of the line number `s` over a line of `H`. -/
noncomputable def pnt (l : Finset H) (h3 : l.card = 3) (s : Q) (j : Fin 3) : H × Q :=
  ((l.equivFinOfCardEq h3).symm j, ![s, psi s, s + psi s] j)

noncomputable def lin (l : Finset H) (h3 : l.card = 3) (s : Q) : Finset (H × Q) := univ.image (pnt l h3 s)

theorem pnt_inj (l : Finset H) (h3 : l.card = 3) (s : Q) : Function.Injective (pnt l h3 s) := fun a b h =>
  (l.equivFinOfCardEq h3).symm.injective (Subtype.ext (congrArg Prod.fst h))

theorem card_lin (l : Finset H) (h3 : l.card = 3) (s : Q) : (lin l h3 s).card = 3 := by
  rw [lin, card_image_of_injective _ (pnt_inj l h3 s), card_univ, Fintype.card_fin]

theorem lin_fst (l : Finset H) (h3 : l.card = 3) (s : Q) (v : H × Q) (hv : v ∈ lin l h3 s) : v.1 ∈ l := by
  obtain ⟨j, -, rfl⟩ := mem_image.1 hv
  exact ((l.equivFinOfCardEq h3).symm j).2

theorem sum_lin (two : ∀ h : H, h + h = 0) (l : Finset H) (line : IsLine l) (s : Q) :
    ∑ v ∈ lin l line.1 s, v = 0 := by
  rw [lin, sum_image fun a _ b _ h => pnt_inj l line.1 s h]
  have a : ∑ j : Fin 3, (pnt l line.1 s j).1 = 0 := by
    have s2 : ∑ x : l, x.1 = 0 := (sum_coe_sort l fun x => x).trans line.2.2
    exact (Equiv.sum_comp (l.equivFinOfCardEq line.1).symm fun x : l => x.1).trans s2
  have b : ∑ j : Fin 3, (pnt l line.1 s j).2 = 0 := by
    rw [Fin.sum_univ_three]
    exact psi_sum s
  exact Prod.ext (by rw [Prod.fst_sum]; exact a) (by rw [Prod.snd_sum]; exact b)

/-- Over a line of `H` every point lies on exactly one of the four lines. -/
theorem one_line (l : Finset H) (h3 : l.card = 3) (v : H × Q) (hv : v.1 ∈ l) :
    (univ.filter fun s => v ∈ lin l h3 s).card = 1 := by
  set j := l.equivFinOfCardEq h3 ⟨v.1, hv⟩ with hj
  have key : ∀ s, v ∈ lin l h3 s ↔ ![s, psi s, s + psi s] j = v.2 := by
    intro s
    unfold lin
    rw [mem_image]
    constructor
    · rintro ⟨k, -, rfl⟩
      have : j = k := by
        rw [hj, ← Equiv.eq_symm_apply]; rfl
      rw [this]; rfl
    · intro h
      refine ⟨j, mem_univ _, Prod.ext ?_ h⟩
      simp [pnt, hj]
  have inj : ∀ k : Fin 3, Function.Injective fun s : Q => ![s, psi s, s + psi s] k := by
    intro k
    fin_cases k
    exacts [fun a b h => h, psi_inj, psi_add_inj]
  have bij := Finite.injective_iff_bijective.1 (inj j)
  obtain ⟨s, hs⟩ := bij.2 v.2
  refine card_eq_one.2 ⟨s, ?_⟩
  ext t
  rw [mem_filter, mem_singleton, key]
  exact ⟨fun h => bij.1 (h.2.trans hs.symm), fun h => ⟨mem_univ _, h ▸ hs⟩⟩

end

end Resolutions.EvenP
