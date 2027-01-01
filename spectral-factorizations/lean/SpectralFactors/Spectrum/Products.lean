module

public import SpectralFactors.Spectrum.Data
public import SpectralFactors.Graph.Edges

@[expose] public section

/-! Orthogonal expansion and the coefficients of the adjacency action. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Matrix

namespace Spectrum

variable {V : Type} [Fintype V] {G : Edges V} {d : ℕ} {u : ℝ}

lemma symmetric (G : Edges V) : (adjacency G).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply,adjacency,Matrix.of_apply,star_trivial]
  simp only [nbr_symm]

lemma row_action (G : Edges V) (f : V → ℝ) (x : V) :
    (adjacency G *ᵥ f) x = ∑ y ∈ nbr G x, f y := by
  simp only [Matrix.mulVec,dotProduct,adjacency,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    ← sum_filter]
  have h : univ.filter (fun y => y ∈ nbr G x) = nbr G x := by ext; simp
  rw [h]

lemma constant (hg : Simple G) (hr : Regular G d) :
    adjacency G *ᵥ (fun _ => (1:ℝ)) = fun _ => (d:ℝ) := by
  funext x
  rw [row_action,sum_const,card_nbr hg,hr,nsmul_eq_mul,mul_one]

lemma energy (G : Edges V) (f : V → ℝ) :
    f ⬝ᵥ (adjacency G *ᵥ f) = ∑ x, ∑ y ∈ nbr G x, f x * f y := by
  simp only [dotProduct,row_action,mul_sum]

lemma exchange (G : Edges V) (f g : V → ℝ) :
    f ⬝ᵥ (adjacency G *ᵥ g) = g ⬝ᵥ (adjacency G *ᵥ f) := by
  simp only [Matrix.mulVec,dotProduct,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have hs : adjacency G y x = adjacency G x y := by
    simp only [adjacency,Matrix.of_apply]
    simp only [nbr_symm]
  rw [hs]
  ring

lemma parseval (h : (adjacency G).IsHermitian) (f g : V → ℝ) :
    ∑ i, (f ⬝ᵥ ⇑(h.eigenvectorBasis i)) * (g ⬝ᵥ ⇑(h.eigenvectorBasis i)) = f ⬝ᵥ g := by
  have hp := h.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 f) (WithLp.toLp 2 g)
  simp only [EuclideanSpace.inner_eq_star_dotProduct,WithLp.ofLp_toLp,star_trivial] at hp
  rw [dotProduct_comm f g]
  convert hp using 1
  apply sum_congr rfl
  intro i _
  rw [dotProduct_comm f]

lemma coefficient (h : (adjacency G).IsHermitian) (f : V → ℝ) (i : V) :
    (adjacency G *ᵥ f) ⬝ᵥ ⇑(h.eigenvectorBasis i) =
      h.eigenvalues i * (f ⬝ᵥ ⇑(h.eigenvectorBasis i)) := by
  rw [dotProduct_comm,exchange,h.mulVec_eigenvectorBasis,dotProduct_smul,smul_eq_mul]

end Spectrum

end

end SpectralFactors
