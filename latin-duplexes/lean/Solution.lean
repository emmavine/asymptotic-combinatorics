module

public import Duplex.Final.Main

/-!
# Every large Latin square has a duplex

The definitions and the two theorems are those of `Challenge.lean`. The proofs use the library `Duplex`.
-/

@[expose] public section

namespace LatinDuplexes

open Finset

variable {n : ℕ}

/-- An array with rows, columns and symbols in `Fin n`. The symbol in row `i` and column `j` is `L i j`. -/
abbrev Square (n : ℕ) := Fin n → Fin n → Fin n

/-- No symbol is repeated in a row, and none is repeated in a column. -/
def IsLatin (L : Square n) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ ∀ j, Function.Injective fun i => L i j

/-- The set `D` has exactly two cells in each row, in each column and on each symbol. -/
def IsDuplex (L : Square n) (D : Finset (Fin n × Fin n)) : Prop :=
  (∀ i, #{c ∈ D | c.1 = i} = 2) ∧ (∀ j, #{c ∈ D | c.2 = j} = 2) ∧
    ∀ s, #{c ∈ D | L c.1 c.2 = s} = 2

/-! ## Small examples -/

/-- The addition table of the integers modulo six is a Latin square. -/
example : IsLatin (fun i j => i + j : Square 6) := by
  unfold IsLatin Function.Injective
  decide

/-- A duplex in this table. The table has no transversal. -/
example : IsDuplex (fun i j => i + j : Square 6)
    {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2), (3, 3), (4, 4), (4, 5), (5, 4), (5, 5)} := by
  unfold IsDuplex
  decide

/-- Two cells in each row and in each column are not enough. Here only even symbols occur. -/
example : ¬ IsDuplex (fun i j => i + j : Square 4)
    {(0, 0), (0, 2), (1, 1), (1, 3), (2, 0), (2, 2), (3, 1), (3, 3)} := by
  unfold IsDuplex
  decide

/-- The square of order one has no duplex. -/
example : ¬ ∃ D, IsDuplex (fun _ _ => 0 : Square 1) D := by
  unfold IsDuplex
  decide

/-! ## The theorem -/

/-- **Main theorem.** There is a number `n₀` such that every Latin square of order at least `n₀` has a duplex. -/
theorem large_latin_square :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : Square n, IsLatin L → ∃ D, IsDuplex L D :=
  Duplex.Final.main

/-- The same statement when the rows, the columns and the symbols form any three finite sets of the same
size, at least `n₀`. It uses none of the definitions above. -/
theorem large_latin_table :
    ∃ n₀ : ℕ, ∀ (R C S : Type) [Fintype R] [Fintype C] [Fintype S],
      n₀ ≤ Fintype.card R → Fintype.card C = Fintype.card R → Fintype.card S = Fintype.card R →
      ∀ L : R → C → S, (∀ r, Function.Bijective (L r)) → (∀ c, Function.Bijective fun r => L r c) →
        ∃ D : Set (R × C), (∀ r, {c | (r, c) ∈ D}.ncard = 2) ∧ (∀ c, {r | (r, c) ∈ D}.ncard = 2) ∧
          ∀ s, {x | x ∈ D ∧ L x.1 x.2 = s}.ncard = 2 := by
  obtain ⟨N, h⟩ := large_latin_square
  refine ⟨N, fun R C S _ _ _ hN hC hS L h1 h2 => ?_⟩
  classical
  let eR := Fintype.equivFin R
  let eC := (Fintype.equivFin C).trans (finCongr hC)
  let eS := (Fintype.equivFin S).trans (finCongr hS)
  obtain ⟨D, a, b, c⟩ := h _ hN (fun i j => eS (L (eR.symm i) (eC.symm j)))
    ⟨fun i j j' e => eC.symm.injective ((h1 _).1 (eS.injective e)),
      fun j i i' e => eR.symm.injective ((h2 _).1 (eS.injective e))⟩
  let φ : R × C ≃ _ := eR.prodCongr eC
  refine ⟨φ ⁻¹' D, fun r => ?_, fun r => ?_, fun s => ?_⟩
  · rw [← a (eR r), ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun c _ => φ (r, c)) ?_ ?_ ?_
    · intro c hc
      exact mem_coe.mpr (mem_filter.mpr ⟨hc, rfl⟩)
    · intro c c' _ _ e
      exact (Prod.ext_iff.1 (φ.injective e)).2
    · rintro ⟨i, j⟩ hd
      obtain ⟨hd, hi⟩ := mem_filter.mp (mem_coe.mp hd)
      refine ⟨eC.symm j, ?_, ?_⟩ <;> simp_all [φ]
  · rw [← b (eC r), ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun c _ => φ (c, r)) ?_ ?_ ?_
    · intro c hc
      exact mem_coe.mpr (mem_filter.mpr ⟨hc, rfl⟩)
    · intro c c' _ _ e
      exact (Prod.ext_iff.1 (φ.injective e)).1
    · rintro ⟨i, j⟩ hd
      obtain ⟨hd, hi⟩ := mem_filter.mp (mem_coe.mp hd)
      refine ⟨eR.symm i, ?_, ?_⟩ <;> simp_all [φ]
  · rw [← c (eS s), ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun x _ => φ x) ?_ ?_ ?_
    · rintro ⟨r, c⟩ ⟨hc, rfl⟩
      exact mem_coe.mpr (mem_filter.mpr ⟨hc, by simp [φ]⟩)
    · intro c c' _ _ e
      exact φ.injective e
    · rintro ⟨i, j⟩ hd
      obtain ⟨hd, hi⟩ := mem_filter.mp (mem_coe.mp hd)
      refine ⟨φ.symm (i, j), ⟨by simpa using hd, ?_⟩, by simp⟩
      apply eS.injective
      simpa [φ] using hi

end LatinDuplexes
