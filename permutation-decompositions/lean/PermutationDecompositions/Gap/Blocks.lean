module

public import PermutationDecompositions.Data

@[expose] public section

/-! Block sums before normalization, with both orientations in the ambient energy. -/

namespace PermutationDecompositions.Gap

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : ℝ}

def block (G : SimpleGraph V) (I J : Finset V) (f g : V → ℝ) : ℝ :=
  ∑ x ∈ I, ∑ y ∈ J, if G.Adj x y then (f x - g y)^2 else 0

theorem block_nonneg (G : SimpleGraph V) (I J : Finset V) (f g : V → ℝ) :
    0 ≤ block G I J f g := by
  unfold block
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

theorem block_symm (G : SimpleGraph V) (I J : Finset V) (f g : V → ℝ) :
    block G I J f g = block G J I g f := by
  unfold block
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [G.adj_comm, sub_sq_comm]

private theorem restrict_rows (u f g : V → ℝ) (I J : Finset V)
    (hi : ∀ x ∈ I, u x = f x) (hj : ∀ y ∈ J, u y = g y)
    (ha : ∀ x ∈ I, ∀ y, G.Adj x y → y ∈ J) :
    block G I univ u u = block G I J f g := by
  unfold block
  refine sum_congr rfl fun x hx => ?_
  calc
    _ = ∑ y ∈ J, if G.Adj x y then (u x - u y)^2 else 0 := by
      symm
      refine sum_subset (subset_univ _) fun y _ hy => ?_
      exact if_neg (fun h => hy (ha x hx y h))
    _ = _ := sum_congr rfl fun y hy => by rw [hi x hx, hj y hy]

/-- Gluing across the two sides counts every undirected edge twice. -/
theorem bipartite (hc : Control G L) {I : Finset V}
    (hi : ∀ x y, G.Adj x y → (x ∈ I ↔ y ∉ I)) (f g : V → ℝ) :
    ∃ m, (∑ x ∈ I, (f x - m)^2) + (∑ y ∈ Iᶜ, (g y - m)^2) ≤
      2 * L * block G I Iᶜ f g := by
  let u := fun x => if x ∈ I then f x else g x
  have hf (x : V) (hx : x ∈ I) : u x = f x := if_pos hx
  have hg (x : V) (hx : x ∈ Iᶜ) : u x = g x := if_neg (mem_compl.mp hx)
  have he : energy G 1 u = 2 * block G I Iᶜ f g := by
    have h₁ : block G I univ u u = block G I Iᶜ f g :=
      restrict_rows u f g I Iᶜ hf hg fun x hx y ha => mem_compl.mpr ((hi x y ha).mp hx)
    have h₂ : block G Iᶜ univ u u = block G Iᶜ I g f :=
      restrict_rows u g f Iᶜ I hg hf fun x hx y ha => (hi y x ha.symm).mpr (mem_compl.mp hx)
    rw [block_symm G Iᶜ I] at h₂
    have hs : energy G 1 u = block G I univ u u + block G Iᶜ univ u u := by
      simp only [energy, edges, one_mul, block, sum_add_sum_compl]
    rw [hs, h₁, h₂, two_mul]
  obtain ⟨m, hm⟩ := hc.ordinary u
  rw [he, ← sum_add_sum_compl I] at hm
  refine ⟨m, ?_⟩
  have h₁ : (∑ x ∈ I, (u x - m)^2) = ∑ x ∈ I, (f x - m)^2 :=
    sum_congr rfl fun x hx => by rw [hf x hx]
  have h₂ : (∑ x ∈ Iᶜ, (u x - m)^2) = ∑ x ∈ Iᶜ, (g x - m)^2 :=
    sum_congr rfl fun x hx => by rw [hg x hx]
  rw [h₁, h₂] at hm
  linarith

/-- Symmetric and antisymmetric parts of a function on two copies of the vertex set. -/
theorem full (hc : Control G L) (hn : ¬ TwoSides G) (f g : V → ℝ) :
    ∃ m, (∑ x, (f x - m)^2) + (∑ y, (g y - m)^2) ≤
      2 * L * block G univ univ f g := by
  let h := fun x => (f x + g x) / 2
  let k := fun x => (f x - g x) / 2
  have he : 2 * (energy G 1 h + energy G (-1) k) =
      block G univ univ f g + block G univ univ g f := by
    simp only [energy, edges, block, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    dsimp [h, k]
    split <;> ring
  rw [block_symm G univ univ g f] at he
  have he' : block G univ univ f g = energy G 1 h + energy G (-1) k := by linarith
  obtain ⟨m, hm⟩ := hc.ordinary h
  have hk := hc.signless hn k
  refine ⟨m, ?_⟩
  have hv : (∑ x, (f x - m)^2) + (∑ x, (g x - m)^2) =
      2 * ((∑ x, (h x - m)^2) + ∑ x, k x ^ 2) := by
    simp only [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun x _ => by dsimp [h, k]; ring
  rw [hv, he']
  linarith

end

end PermutationDecompositions.Gap
