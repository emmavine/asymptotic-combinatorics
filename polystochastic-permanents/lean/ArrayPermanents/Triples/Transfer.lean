module

public import ArrayPermanents.Statement
public import NearTransversals.Triples

@[expose] public section

/-! Identification of functions on three slots with triples. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 put putEquiv Entry Box raw)

variable {n : ℕ}

def uncurry3 (w : Weights 3 n) : Array3 n := fun i j k => w (put 0 i j k)

@[simp] theorem raw_uncurry3 (w : Weights 3 n) : raw (uncurry3 w) = w := by
  funext x
  exact congrArg w (NearTransversals.put_all 0 x)

@[simp] theorem uncurry3_raw (w : Array3 n) : uncurry3 (raw w) = w := rfl

theorem raw_valid {w : Array3 n} :
    Polystochastic (raw w) ↔ NearTransversals.Polystochastic w := by
  constructor
  · intro h
    refine ⟨fun i j k => h.nonneg (put 0 i j k), ?_, ?_, ?_⟩
    · intro i j
      exact h.line 2 (put 0 i j i)
    · intro i k
      exact h.line 1 (put 0 i i k)
    · intro j k
      exact h.line 0 (put 0 j j k)
  · intro h
    refine ⟨h.raw_nonneg, ?_⟩
    intro i x
    fin_cases i
    · exact h.row (x 1) (x 2)
    · exact h.column (x 0) (x 2)
    · exact h.symbol (x 0) (x 1)

theorem raw_density (w : Array3 n) : density (raw w) = NearTransversals.kappa w := by
  unfold density
  rw [NearTransversals.box_sum 0]
  rfl

def expand (S : Finset (Entry n)) := S.map (putEquiv n 0).toEmbedding

theorem expand_diag (S : Finset (Entry n)) :
    Diagonal (expand S) ↔ NearTransversals.Diagonal S := by
  unfold Diagonal NearTransversals.Diagonal expand
  simp only [card_map]
  simp only [map_eq_image,image_image]
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem expand_mem (S : Finset (Entry n)) (k : ℕ) :
    expand S ∈ diagonals 3 n k ↔ S ∈ NearTransversals.diagonals n k := by
  simp only [diagonals,NearTransversals.diagonals,mem_filter,mem_powersetCard,
    expand_diag,subset_univ,true_and]
  rw [show (expand S).card = S.card from card_map _]

theorem raw_permanent (w : Array3 n) (k : ℕ) :
    permanent (raw w) k = NearTransversals.permanent w k := by
  symm
  unfold permanent NearTransversals.permanent
  refine sum_bij' (fun S _ => expand S)
    (fun T _ => T.map (putEquiv n 0).symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · exact fun S h => (expand_mem S k).mpr h
  · intro T h
    apply (expand_mem _ k).mp
    simpa [expand,map_map] using h
  · intro S _
    simp [expand,map_map]
  · intro T _
    simp [expand,map_map]
  · intro S _
    unfold expand
    rw [prod_map]
    rfl

end

end ArrayPermanents
