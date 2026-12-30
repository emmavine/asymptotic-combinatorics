module

public import PermutationDecompositions.Local.Light

@[expose] public section

/-! Orient the edges by successive removal. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Local

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {H K : ℝ}

/-- A partial orientation on an induced subgraph. -/
structure Orientation (G : SimpleGraph V) (U : Finset V) (K : ℝ) (R : V → V → Prop) : Prop where
  valid : ∀ x y, R x y → x ∈ U ∧ y ∈ U ∧ G.Adj x y
  covers : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → R x y ∨ R y x
  out : ∀ x, ((univ.filter (R x)).card : ℝ) ≤ K

theorem extend {U : Finset V} {x : V} (hx : x ∈ U)
    (hb : ((inside G x U).card : ℝ) ≤ K)
    {R : V → V → Prop} (h : Orientation G (U.erase x) K R) :
    ∃ R, Orientation G U K R := by
  let L : V → V → Prop := fun p q => (p = x ∧ q ∈ U ∧ G.Adj p q) ∨ R p q
  refine ⟨L,?_,?_,?_⟩
  · intro p q hh
    rcases hh with ⟨rfl,hq,ha⟩ | he
    · exact ⟨hx,hq,ha⟩
    obtain ⟨hp,hq,ha⟩ := h.valid p q he
    exact ⟨mem_of_mem_erase hp,mem_of_mem_erase hq,ha⟩
  · intro p hp q hq ha
    by_cases ep : p = x
    · exact Or.inl (Or.inl ⟨ep,hq,ha⟩)
    by_cases eq : q = x
    · exact Or.inr (Or.inl ⟨eq,hp,ha.symm⟩)
    exact (h.covers p (mem_erase.mpr ⟨ep,hp⟩) q (mem_erase.mpr ⟨eq,hq⟩) ha).imp
      Or.inr Or.inr
  intro p
  by_cases ep : p = x
  · subst p
    have aux (F : V → Prop) (hf : ∀ q, F q → q ∈ inside G x U) :
        ((univ.filter F).card : ℝ) ≤ K := by
      have hs : univ.filter F ⊆ inside G x U := fun q hq => hf q (mem_filter.mp hq).2
      exact ((Nat.cast_le (α := ℝ)).mpr (card_le_card hs)).trans hb
    apply aux
    intro q hq
    rcases hq with h1 | h2
    · exact mem_filter.mpr h1.2
    exact False.elim ((mem_erase.mp (h.valid x q h2).1).1 rfl)
  have he : L p = R p := by ext q; simp [L,ep]
  rw [he]
  exact h.out p

theorem orient (hH : 0 ≤ H) (ht : M.Thin H) {k : ℝ} (hk : 1 ≤ k)
    (U : Finset V) (hu : (U.card : ℝ) ≤ 2*k) :
    ∃ R, Orientation G U (H * Real.log (2*k) / Real.log 2) R := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rcases U.eq_empty_or_nonempty with h | h
    · have hL := Real.log_nonneg (show 1 ≤ 2*k by linarith)
      subst U
      exact ⟨fun _ _ => False,by simp, by simp, by intro y; simpa using (show 0 ≤ H * Real.log (2*k) / Real.log 2 by positivity)⟩
    obtain ⟨x,hx,hb⟩ := light M hH ht U h
    have hU : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr h
    have hsub := erase_ssubset hx
    have hle : ((U.erase x).card : ℝ) ≤ U.card := by exact_mod_cast card_le_card hsub.1
    obtain ⟨R,hr⟩ := ih _ hsub (hle.trans hu)
    exact extend hx (hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log hU hu) hH) h2.le)) hr

end Local

end

end PermutationDecompositions
