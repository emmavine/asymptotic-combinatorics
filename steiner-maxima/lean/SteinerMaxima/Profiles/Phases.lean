module

public import SteinerMaxima.Profiles.Contribution
public import SteinerMaxima.Profiles.Normalization
public import SteinerMatchings.Saturation.Basic

@[expose] public section

/-! Transferring a separated set of near-maximal directions to unit phases. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions SteinerMatchings.Saturation
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {E : System n} {v u : Vec (Fin n)} {w : Table d n} {ε ξ δ γ τ : ℝ}

variable {S U : Finset (Vec (Fin n))}

theorem point_difference (hu : Useful d E δ u) (hv : Useful d E δ v) (i : Fin n) :
    ‖conj (Directions.phase u i)*Directions.phase v i -
      conj (Directions.scaled u i)*Directions.scaled v i‖ ≤ 1/4 := by
  have ha : ‖Directions.scaled u i‖ ≤ 2 := by
    have hh := norm_sub_norm_le (Directions.scaled u i) (Directions.phase u i)
    rw [norm_sub_rev,phase_unit] at hh
    linarith [hu.1 i]
  rw [show conj (Directions.phase u i)*Directions.phase v i -
      conj (Directions.scaled u i)*Directions.scaled v i =
      conj (Directions.phase u i - Directions.scaled u i)*Directions.phase v i +
        conj (Directions.scaled u i)*(Directions.phase v i-Directions.scaled v i) by
        rw [map_sub]; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,phase_unit]
  linarith [hu.1 i,mul_le_mul ha (hv.1 i) (norm_nonneg _) (by norm_num)]

theorem phase_apart (hS : Net (completion d E) ε S) (hu : u ∈ S) (hv : v ∈ S)
    (hu' : Useful d E δ u) (hv' : Useful d E δ v) (hne : u ≠ v) :
    ‖∑ i, Directions.phase u i * conj (Directions.phase v i)‖ ≤ 3*(n:ℝ)/4 := by
  have hh : ‖∑ i, (conj (Directions.phase v i) * Directions.phase u i -
      conj (Directions.scaled v i) * Directions.scaled u i)‖ ≤ (n:ℝ)*(1/4) := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (s := univ) (fun i _ => point_difference hv' hu' i)).trans_eq
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_sub_distrib,scaled_herm] at hh
  have he := norm_sub_norm_le (∑ i, conj (Directions.phase v i)*Directions.phase u i)
    ((n:ℂ)*herm v u)
  rw [norm_mul,Complex.norm_natCast] at he
  simp_rw [mul_comm (Directions.phase u _)]
  linarith [mul_le_mul_of_nonneg_left (hS.apart v hv u hu hne.symm) (Nat.cast_nonneg n)]

theorem phase_inj (hn : 0 < n) (hS : Net (completion d E) ε S) (hsub : U ⊆ S)
    (hU : ∀ v ∈ U, Useful d E δ v) : Set.InjOn (Directions.phase (n := n)) (U : Set (Vec (Fin n))) := by
  intro u hu v hv he
  by_contra hne
  have hh := phase_apart hS (hsub hu) (hsub hv) (hU u hu) (hU v hv) hne
  have hz (i : Fin n) : Directions.phase v i * conj (Directions.phase v i) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_unit,one_pow,Complex.ofReal_one]
  rw [he] at hh
  simp only [hz,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Complex.norm_natCast] at hh
  linarith [show (0:ℝ) < n by exact_mod_cast hn]

theorem transfer (hn : 0 < n) (hS : Net (completion d E) ε S) (hsub : U ⊆ S)
    (hU : ∀ v ∈ U, Useful d E δ v) (hc : (1-δ)*(n:ℝ) ≤ U.card) :
    Phases d E δ (U.image Directions.phase) := by
  constructor
  · rw [card_image_of_injOn (phase_inj hn hS hsub hU)]
    exact hc
  · intro f hf
    obtain ⟨v,_,rfl⟩ := mem_image.mp hf
    exact phase_unit v
  · intro f hf g hg hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hg
    exact phase_apart hS (hsub hu) (hsub hv) (hU _ hu) (hU _ hv)
      (fun he => hne (congrArg Directions.phase he))
  · intro f hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact (hU _ hv).2

end

end SteinerMaxima.Profiles
