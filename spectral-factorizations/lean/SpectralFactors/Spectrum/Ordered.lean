module

public import SpectralFactors.Spectrum.Products

@[expose] public section

/-! The possible top eigenvector has zero coefficient on the centered space. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Matrix

namespace Spectrum

variable {V : Type} [Fintype V] {G : Edges V} {d : ℕ} {u : ℝ}

variable (h : (adjacency G).IsHermitian) {t : ℝ} {hn : 1 < Fintype.card V}

lemma at_most_one (hb : h.eigenvalues₀ ⟨1,hn⟩ ≤ t) (i j : V)
    (hi : t < h.eigenvalues i) (hj : t < h.eigenvalues j) : i = j := by
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have main (v : V) (hv : t < h.eigenvalues v) : (e v).val = 0 := by
    by_contra hne
    have hh : (⟨1,hn⟩ : Fin (Fintype.card V)) ≤ e v :=
      Nat.one_le_iff_ne_zero.mpr hne
    exact hv.not_ge ((h.eigenvalues₀_antitone hh).trans hb)
  exact e.injective (Fin.ext ((main i hi).trans (main j hj).symm))

lemma zero_sum (hg : Simple G) (hr : Regular G d) (i : V)
    (ht : h.eigenvalues i < d) :
    (fun _ => (1:ℝ)) ⬝ᵥ ⇑(h.eigenvectorBasis i) = 0 := by
  have hh := coefficient h (fun _ => (1:ℝ)) i
  rw [constant hg hr] at hh
  have he : (fun _ : V => (d:ℝ)) = (d:ℝ) • (fun _ => (1:ℝ)) := by ext; simp
  rw [he,smul_dotProduct,smul_eq_mul] at hh
  exact (mul_eq_zero.mp (show ((d:ℝ)-h.eigenvalues i) *
    ((fun _ => (1:ℝ)) ⬝ᵥ ⇑(h.eigenvectorBasis i)) = 0 by rw [sub_mul,hh,sub_self])).resolve_left
      (sub_ne_zero.mpr ht.ne')

lemma top_zero [Nonempty V] (hg : Simple G) (hr : Regular G d)
    (hb : h.eigenvalues₀ ⟨1,hn⟩ ≤ t) (ht : t < d) (i : V)
    (hi : t < h.eigenvalues i) (f : V → ℝ) (hf : ∑ x, f x = 0) :
    f ⬝ᵥ ⇑(h.eigenvectorBasis i) = 0 := by
  let one : V → ℝ := fun _ => 1
  have hp (g : V → ℝ) :
      (one ⬝ᵥ ⇑(h.eigenvectorBasis i)) * (g ⬝ᵥ ⇑(h.eigenvectorBasis i)) = one ⬝ᵥ g := by
    have hh := parseval h one g
    rw [sum_eq_single i] at hh
    · exact hh
    · intro j _ hji
      have hj : h.eigenvalues j ≤ t := le_of_not_gt fun h' =>
        hji (at_most_one h hb j i h' hi)
      exact mul_eq_zero_of_left (zero_sum h hg hr j (hj.trans_lt ht)) _
    · simp
  have ho : 0 < one ⬝ᵥ one := by
    simp [one,dotProduct,Fintype.card_pos]
  have hne : one ⬝ᵥ ⇑(h.eigenvectorBasis i) ≠ 0 := by
    intro he
    have he' := hp one
    rw [he,zero_mul] at he'
    exact ho.ne he'
  have he := hp f
  have h0 : one ⬝ᵥ f = 0 := by simpa [dotProduct,one] using hf
  rw [h0] at he
  exact (mul_eq_zero.mp he).resolve_left hne

end Spectrum

end

end SpectralFactors
