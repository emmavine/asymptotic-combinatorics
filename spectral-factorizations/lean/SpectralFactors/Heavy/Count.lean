module

public import SpectralFactors.Heavy.Graph

@[expose] public section

/-! Splitting an edge sum into a light graph, stars and an exceptional graph. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Heavy

variable {V : Type} [Fintype V] {G H : Edges V} {A S : Finset V} {x y : V} {e : Finset V}
variable {D M U l h ε : ℝ}

lemma cut_sum {Z : Type} [AddCommMonoid Z] (G : Edges V) (A : Finset V)
    (w : Finset V → Z) :
    (∑ e ∈ cut G A, w e) = ∑ x ∈ A, ∑ e ∈ starAt (cut G A) x, w e := by
  rw [inc_sum (cut G A) A (fun _ e => w e)]
  refine sum_congr rfl ?_
  intro e he
  rw [sum_const,(mem_cut.mp he).2,one_smul]

lemma split {Z : Type} [AddCommMonoid Z] (hg : Simple G) (A : Finset V)
    (w : Finset V → Z) :
    (∑ e ∈ G, w e) = ((∑ e ∈ induced G A, w e) + ∑ e ∈ light G A, w e) +
      ∑ x ∈ A, ∑ e ∈ starAt (cut G A) x, w e := by
  rw [← cut_sum,light,← sum_union (Gap.internal_disjoint hg A),← Gap.internal_partition hg A]
  exact (sum_sdiff (cut_sub G A)).symm

lemma split_size (hg : Simple G) (A : Finset V) :
    (G.card : ℝ) = (induced G A).card + ((light G A).card : ℝ) +
      ∑ x ∈ A, (deg (cut G A) x : ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,deg] using split hg A (fun _ => (1:ℝ))

lemma crosses (hg : Simple G) (hx : x ∈ A) (hy : y ∈ nbr (cut G A) x) :
    link x y ∈ G ∧ y ∉ A := by
  rw [nbr_cut_in hg hx] at hy
  exact ⟨mem_nbr.mp (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩

lemma high_total (hg : Simple G) (A : Finset V) :
    (∑ x ∈ A, (deg G x : ℝ)) ≤ 2*(G.card : ℝ) := by
  exact_mod_cast hg.sum_le A

lemma high_mass (hg : Simple G) (w : Finset V → ℝ)
    (hw : ∀ e ∈ G, 0 ≤ w e ∧ w e ≤ U) (hU : 0 ≤ U) (A : Finset V) :
    0 ≤ ∑ e ∈ induced G A, w e ∧
    (∑ e ∈ induced G A, w e) ≤ U * (A.card : ℝ)^2 := by
  refine ⟨sum_nonneg (fun e he => (hw e (induced_sub _ _ he)).1),?_⟩
  have hh := sum_le_sum (s:=induced G A) (fun e he => (hw e (induced_sub _ _ he)).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast induced_size hg A) hU)

end Heavy

end

end SpectralFactors
