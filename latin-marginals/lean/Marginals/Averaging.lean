module

public import Marginals.Statement

@[expose] public section

/-! # Uniform random labels: the image of a tuple of distinct points is a uniform tuple -/

namespace Marginals
open Finset

variable {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
  [DecidableEq K] [DecidableEq I] [DecidableEq J]

/-- Any two injective tuples are exchanged by a permutation. -/
theorem exists_perm_comp (p q : K ↪ I) : ∃ π : I ≃ I, ∀ k, π (p k) = q k := by
  classical
  let e : {x // x ∈ Set.range p} ≃ {x // x ∈ Set.range q} :=
    (Equiv.ofInjective p p.injective).symm.trans (Equiv.ofInjective q q.injective)
  refine ⟨e.extendSubtype, fun k => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self k)]
  simp [e, Equiv.ofInjective_symm_apply]

/-- Double counting for tuples of distinct points. -/
theorem sum_equiv_tuple (p : K ↪ I) (f : (K → J) → ℝ) :
    (Fintype.card (K ↪ I) : ℝ) * ∑ α : I ≃ J, f (fun k => α (p k)) =
      (Fintype.card (I ≃ J) : ℝ) * ∑ q : K ↪ J, f q := by
  have h1 : ∀ p' : K ↪ I, ∑ α : I ≃ J, f (fun k => α (p' k)) = ∑ α : I ≃ J, f (fun k => α (p k)) := by
    intro p'
    obtain ⟨π, hπ⟩ := exists_perm_comp p p'
    refine Fintype.sum_equiv (Equiv.equivCongr π.symm (Equiv.refl J)) _ _ fun α => ?_
    congr 1
    ext k
    simp [Equiv.equivCongr, hπ]
  have h2 : ∀ α : I ≃ J, ∑ p' : K ↪ I, f (fun k => α (p' k)) = ∑ q : K ↪ J, f q := by
    intro α
    refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl K) α) _ _ fun p' => ?_
    congr 1
  calc (Fintype.card (K ↪ I) : ℝ) * ∑ α : I ≃ J, f (fun k => α (p k))
      = ∑ p' : K ↪ I, ∑ α : I ≃ J, f (fun k => α (p' k)) := by simp [h1]
    _ = ∑ α : I ≃ J, ∑ p' : K ↪ I, f (fun k => α (p' k)) := sum_comm
    _ = _ := by simp [h2]

/-- One point. -/
theorem sum_equiv_one (x : I) (f : J → ℝ) :
    (Fintype.card I : ℝ) * ∑ α : I ≃ J, f (α x) = (Fintype.card (I ≃ J) : ℝ) * ∑ i, f i := by
  have hc : ∀ p : I, ∑ α : I ≃ J, f (α p) = ∑ α : I ≃ J, f (α x) := by
    intro p
    refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.swap x p) (Equiv.refl J)) _ _ fun α => ?_
    simp [Equiv.equivCongr]
  calc (Fintype.card I : ℝ) * ∑ α : I ≃ J, f (α x)
      = ∑ p : I, ∑ α : I ≃ J, f (α p) := by simp [hc]
    _ = ∑ α : I ≃ J, ∑ p : I, f (α p) := sum_comm
    _ = ∑ α : I ≃ J, ∑ i, f i := sum_congr rfl fun α _ => Equiv.sum_comp α f
    _ = _ := by simp

/-- Two distinct points; `f` vanishes on the diagonal. -/
theorem sum_equiv_two {x y : I} (hxy : x ≠ y) (f : J → J → ℝ) (hf : ∀ i, f i i = 0) :
    (Fintype.card I * (Fintype.card I - 1) : ℝ) * ∑ α : I ≃ J, f (α x) (α y) =
      (Fintype.card (I ≃ J) : ℝ) * ∑ i, ∑ j, f i j := by
  have hc : ∀ p q : I, ∑ α : I ≃ J, f (α p) (α q) =
      if p = q then 0 else ∑ α : I ≃ J, f (α x) (α y) := by
    intro p q
    split_ifs with h
    · subst h; simp [hf]
    · obtain ⟨π, hπ⟩ := exists_perm_comp (K := Fin 2) (I := I)
        ⟨![x, y], by intro a b; fin_cases a <;> fin_cases b <;> simp [hxy, hxy.symm]⟩
        ⟨![p, q], by intro a b; fin_cases a <;> fin_cases b <;> simp [h, Ne.symm h]⟩
      have h0 : π x = p := hπ 0
      have h1 : π y = q := hπ 1
      refine Fintype.sum_equiv (Equiv.equivCongr π.symm (Equiv.refl J)) _ _ fun α => ?_
      simp [Equiv.equivCongr, h0, h1]
  calc (Fintype.card I * (Fintype.card I - 1) : ℝ) * ∑ α : I ≃ J, f (α x) (α y)
      = ∑ p : I, ∑ q : I, ∑ α : I ≃ J, f (α p) (α q) := by
        rw [sum_congr rfl fun p _ => sum_congr rfl fun q _ => hc p q]
        generalize ∑ α : I ≃ J, f (α x) (α y) = s
        have : ∀ p : I, ∑ q : I, (if p = q then (0:ℝ) else s) = (Fintype.card I - 1) * s := by
          intro p
          have h : ∀ q : I, (if p = q then (0:ℝ) else s) = s - if p = q then s else 0 := by
            intro q; split_ifs <;> simp
          simp_rw [h, sum_sub_distrib]
          simp; ring
        simp_rw [this]
        simp; ring
    _ = ∑ α : I ≃ J, ∑ p : I, ∑ q : I, f (α p) (α q) := by
        exact (sum_congr rfl fun p _ => sum_comm).trans sum_comm
    _ = ∑ α : I ≃ J, ∑ i, ∑ j, f i j := by
        refine sum_congr rfl fun α _ => ?_
        rw [← Equiv.sum_comp α fun i => ∑ j, f i j]
        exact sum_congr rfl fun p _ => Equiv.sum_comp α fun j => f (α p) j
    _ = _ := by simp

end Marginals
