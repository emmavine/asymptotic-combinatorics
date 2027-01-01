module

public import SpectralFactors.Reserve.Trim
public import SpectralFactors.Flow.Final

@[expose] public section

/-! An integral flow removes exactly the required excess degree. -/

namespace SpectralFactors.Reserve

open Finset Real
open scoped Classical

noncomputable section

open Double Bisect

variable {V : Type} {G H : Edges V} {U A : Finset V}
    {Q a ε z : ℝ} {s : ℕ}

def excess (H : Edges V) (s : ℕ) (x : V) : ℤ := (deg H x : ℤ) - s

lemma balanced_excess (hA : A.card = (U \ A).card)
    (ht : (∑ x ∈ A, deg H x) = (∑ x ∈ U \ A, deg H x)) (s : ℕ) :
    (∑ x ∈ A, excess H s x) = (∑ x ∈ U \ A, excess H s x) := by
  unfold excess
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,hA,
    ← Nat.cast_sum,← Nat.cast_sum,ht]

lemma excess_range (b : Adjustment Q a ε z s) (h : Half G U A a ε)
    (hc : Close G U Q ε) (hh : H ⊆ G) (hl : ∀ x, (deg G x : ℝ) - deg H x ≤ ε)
    {x : V} (hx : x ∈ U) :
    |(excess H s x : ℝ) - z*deg (cut G A) x| ≤ z*(a/128) := by
  have hm : (deg H x : ℝ) ≤ deg G x := by exact_mod_cast deg_mono hh x
  have h₁ := abs_le.mp (hc x hx)
  have h₂ := abs_le.mp (h.degrees x hx)
  have h₃ := abs_le.mp b.center
  have h₄ : |(deg (cut G A) x : ℝ) - Q/2| ≤ 2*ε :=
    abs_le.mpr (by constructor <;> linarith)
  have h₅ := abs_le.mp h₄
  have he : 0 ≤ ε := (abs_nonneg _).trans (hc x hx)
  have hlow := mul_le_mul_of_nonneg_left h₅.1 b.rate.le
  have hhigh := mul_le_mul_of_nonneg_left h₅.2 b.rate.le
  have hz := mul_le_mul_of_nonneg_right b.half he
  rw [excess,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  apply le_trans _ b.slack
  exact abs_le.mpr (by constructor <;> linarith [hl x])

lemma cut_idem (G : Edges V) (A : Finset V) : cut (cut G A) A = cut G A :=
  filter_true_of_mem (fun _ h => (mem_cut.mp h).2)

theorem adjust : AdjustStep := by
  intro V _ G U A Q a ε z s b hs hu hc he h
  obtain ⟨H,hh,hcut,ht,hl⟩ := trim hs hu h
  have h₀ : 0 ≤ a/128 := by
    have hz := b.rate
    have hε := (abs_nonneg _).trans b.center
    exact nonneg_of_mul_nonneg_right (by linarith only [b.slack,hε] :
      0 ≤ z*(a/128)) hz
  have hsum : (∑ x ∈ U ∩ A, excess H s x) = ∑ x ∈ U \ A, excess H s x := by
    rw [inter_eq_right.mpr h.inside]
    exact balanced_excess h.balanced ht s
  obtain ⟨K,hK,hg⟩ := Flow.prescribed (z:=z) (β:=z) (hs.sub (cut_sub G A))
    (hu.sub (cut_sub G A)) (cut_idem G A) h.expansion h₀ b.rate.le le_rfl
    (by linarith only [b.half]) hsum (fun _ hx => excess_range b h hc hh hl hx)
  have hk : K ⊆ H := hK.trans (by rw [← hcut]; exact cut_sub _ _)
  have hR : H \ K ⊆ G := sdiff_subset.trans hh
  have hr (x) (hx : x ∈ U) : deg (H \ K) x = s := by
    have hl := hg x hx
    rw [excess] at hl
    have := deg_sdiff hk x
    omega
  refine ⟨_,hR,hr,copies_loss hs hu he hR ?_⟩
  intro x hx
  rw [hr x hx]
  linarith only [(abs_le.mp (hc x hx)).2,b.loss]
end

end SpectralFactors.Reserve
