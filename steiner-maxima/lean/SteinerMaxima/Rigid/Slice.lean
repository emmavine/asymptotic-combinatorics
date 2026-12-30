module

public import SteinerMaxima.Rigid.Skeleton
public import SteinerMatchings.Design.Genuine

@[expose] public section

/-! A triple system obtained directly or through a point with few exceptional blocks. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]
  {s : H → Column n} {a : Fin n → G} {C : G}

variable {U Z : Finset (Fin n)}

structure Slice (d : ℕ) (E : System n) (a : Fin n → G) (C : G)
    (U Z : Finset (Fin n)) : Prop where
  width : U.card+3 = d
  large : 9*n ≤ 10*Z.card
  outside : ∀ x ∈ Z, x ∉ U
  clean : ∀ x ∈ Z, ∀ B ∈ E, U ⊆ B → x ∈ B → ∑ i ∈ B, a i = C

theorem bad_nat (h : Scale d n δ) (hl : Labels d E δ a C) :
    1000000*(errors E a C).card ≤ n^(d-2) := by
  suffices 1000000*((errors E a C).card:ℝ) ≤ (n:ℝ)^(d-2) by exact_mod_cast this
  linarith only [hl.bad,mul_le_mul_of_nonneg_right h.small
    (by positivity : 0 ≤ (n:ℝ)^(d-2))]

theorem incident_sum (F : System n) (hf : ∀ B ∈ F, B.card ≤ 4) :
    ∑ i, (F.filter (fun B => i ∈ B)).card ≤ 4*F.card := by
  have hh (i : Fin n) : (F.filter (fun B => i ∈ B)).card =
      ∑ B ∈ F, if i ∈ B then 1 else 0 := by
    rw [← sum_filter]
    simp
  simp only [hh]
  rw [sum_comm]
  calc
    _ ≤ ∑ _B ∈ F, 4 := by
      refine sum_le_sum fun B hB => ?_
      rw [← sum_filter,show univ.filter (fun i => i ∈ B) = B from by ext; simp]
      simpa using hf B hB
    _ = _ := by simp [Nat.mul_comm]

theorem light_pivot (hn : 10 ≤ n) (F : System n) (hf : ∀ B ∈ F, B.card ≤ 4)
    (hb : 1000000*F.card ≤ n^2) (v w : Fin n) :
    ∃ t, t ≠ v ∧ t ≠ w ∧ 100*(F.filter (fun B => t ∈ B)).card ≤ n := by
  let T := ({v,w} : Finset (Fin n))ᶜ
  have ht : n ≤ T.card+2 := by
    have hh := card_insert_le v ({w} : Finset (Fin n))
    rw [card_singleton] at hh
    unfold T
    rw [card_compl,Fintype.card_fin]
    omega
  have hs : ∑ i ∈ T, 100*(F.filter (fun B => i ∈ B)).card ≤ ∑ _i ∈ T, n := by
    rw [← mul_sum,sum_const,smul_eq_mul]
    have hl := (sum_le_sum_of_subset_of_nonneg (f := fun i =>
      (F.filter (fun B => i ∈ B)).card) (subset_univ T) (fun _ _ _ => Nat.zero_le _)).trans
      (incident_sum F hf)
    nlinarith [Nat.mul_le_mul_right n ht]
  obtain ⟨t,ht',he⟩ := exists_le_of_sum_le (card_pos.mp (by omega : 0 < T.card)) hs
  have hh : t ≠ v ∧ t ≠ w := by simpa [T] using ht'
  exact ⟨t,hh.1,hh.2,he⟩

theorem slice_exists (h : Scale d n δ) (he : IsDesign d E)
    (hl : Labels d E δ a C) (v w : Fin n) :
    ∃ U Z, Slice d E a C U Z ∧ v ∉ U ∧ w ∉ U := by
  let F := errors E a C
  have hf (B) (hb : B ∈ F) : B.card ≤ 4 := (he.1 _ (mem_filter.mp hb).1).le.trans
    (by rcases h.dim with rfl|rfl <;> decide)
  have hn := h.size
  have hb : 1000000*F.card ≤ n^(d-2) := bad_nat h hl
  obtain ⟨U,hu,hv,hw,ht⟩ : ∃ U : Finset (Fin n), U.card+3 = d ∧ v ∉ U ∧ w ∉ U ∧
      100*(F.filter (fun B => U ⊆ B)).card ≤ n := by
    rcases h.dim with rfl|rfl
    · refine ⟨∅,by simp,notMem_empty _,notMem_empty _,?_⟩
      simp only [show 3-2=1 by decide,pow_one] at hb
      simp
      omega
    · obtain ⟨t,hv,hw,ht⟩ := light_pivot (by omega) F hf hb v w
      exact ⟨{t},by simp,by simpa using hv.symm,by simpa using hw.symm,by simpa using ht⟩
  let R := F.filter fun B => U ⊆ B
  let Z := (U ∪ R.biUnion id)ᶜ
  refine ⟨U,Z,⟨hu,?_,?_,?_⟩,hv,hw⟩
  · have hh := card_biUnion_le_card_mul R id 4 (fun B hB => hf _ (mem_filter.mp hB).1)
    have hc := card_union_le U (R.biUnion id)
    have hdim : d ≤ 4 := by rcases h.dim with rfl|rfl <;> decide
    change 100*R.card ≤ n at ht
    unfold Z
    rw [card_compl,Fintype.card_fin]
    omega
  · intro x hx hx'
    exact (mem_compl.mp hx) (mem_union.mpr (.inl hx'))
  · intro x hx B hB hU hxB
    by_contra hb'
    have hR : B ∈ R := mem_filter.mpr ⟨mem_filter.mpr ⟨hB,hb'⟩,hU⟩
    exact (mem_compl.mp hx) (mem_union.mpr (.inr (mem_biUnion.mpr ⟨B,hR,hxB⟩)))

end

end SteinerMaxima.Rigid
