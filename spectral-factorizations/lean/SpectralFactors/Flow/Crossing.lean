module

public import SpectralFactors.Flow.Skeleton

@[expose] public section

/-! Accounting for an edge with one endpoint on each side. -/

namespace SpectralFactors.Flow

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {J : Edges V} {U A e : Finset V} {g : V → ℤ}

lemma crossing_pair (hs : Simple J) (hA : cut J A = J) (he : e ∈ J) :
    ∃ x y, x ∈ A ∧ y ∉ A ∧ x ≠ y ∧ e = link x y := by
  have hc : e ∈ cut J A := hA.symm ▸ he
  obtain ⟨x,hx⟩ := card_eq_one.mp (mem_cut.mp hc).2
  have h : x ∈ e ∩ A := hx.symm ▸ mem_singleton_self x
  obtain ⟨hx₁,hx₂⟩ := mem_inter.mp h
  obtain ⟨y,hxy,hp⟩ := hs.ends he hx₁
  refine ⟨x,y,hx₂,?_,hxy,hp⟩
  intro hy
  have h' : y ∈ e ∩ A := mem_inter.mpr ⟨by rw [hp]; simp,hy⟩
  rw [hx,mem_singleton] at h'
  exact hxy h'.symm

lemma same_side_eq (hs : Simple J) (hA : cut J A = J) (he : e ∈ J)
    {x y : V} (hx : x ∈ e) (hy : y ∈ e) (h : x ∈ A ↔ y ∈ A) : x = y := by
  obtain ⟨a,b,ha,hb,_,rfl⟩ := crossing_pair hs hA he
  rcases mem_link.mp hx with rfl | rfl <;> rcases mem_link.mp hy with rfl | rfl <;> grind

lemma right_total (hs : Simple J) (hu : Carried J U) (hA : cut J A = J) :
    (∑ x ∈ U \ A, deg J x) = J.card := by
  rw [sum_deg]
  have h (e) (he : e ∈ J) : (e ∩ (U \ A)).card = 1 := by
    obtain ⟨x,y,hx,hy,_,rfl⟩ := crossing_pair hs hA he
    have hyU := (link_subset.mp (hu _ he)).2
    have eq : link x y ∩ (U \ A) = {y} := by
      ext t
      simp only [mem_inter, mem_sdiff, mem_link, mem_singleton]
      grind
    rw [eq,card_singleton]
  rw [sum_congr rfl h]
  simp

lemma demand_total (hs : Simple J) (hu : Carried J U) (hA : cut J A = J)
    (hg : (∑ x ∈ U ∩ A, g x) = (∑ x ∈ U \ A, g x)) :
    (∑ x ∈ U, demand J A g x) = J.card := by
  unfold demand
  rw [sum_ite,filter_mem_eq_inter,filter_notMem_eq_sdiff,sum_sub_distrib,
    ← Nat.cast_sum,right_total hs hu hA,hg]
  abel
end

end SpectralFactors.Flow
