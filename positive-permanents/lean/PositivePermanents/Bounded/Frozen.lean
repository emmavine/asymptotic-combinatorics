module

public import PositivePermanents.Bounded.Labels

@[expose] public section

/-! A positive bound once the level set stops growing. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema

namespace Bounded

variable {d n Q : ℕ} {w : Weights d n} {A S : Finset (Point d n)} {F K M t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G}
  {p : AddChar G ℂ → Point d n}

def realSum (w : Weights d n) (A : Finset (Point d n)) (K : ℝ) : ℝ :=
  (∑ u ∈ keep w A K, weight w u).re

theorem frozen (hd : 3 ≤ d) (hp : Blocks.LawPositive d)
    (Q : ℕ) (hF : 1 ≤ F) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w → Safe d n Q →
      ∀ A, Family w F A → (keep w A K).card ≤ Q →
        keep w A (extent d F K) = keep w A K → c ≤ realSum w A K := by
  obtain ⟨c,hc,N,hN,h⟩ := positive_reading hd hp Q (sizes d hF hK).2
  obtain ⟨L,hL⟩ := exists_nat_gt (2000000 * budget d F K)
  refine ⟨c,hc,N+L,by omega,?_⟩
  intro n hn w hw hs A hA hQ he
  have hn' := hL.trans_le (Nat.cast_le.mpr (show L ≤ n by omega))
  obtain ⟨G,_,_,a,p,hr,he'⟩ := catalogue hd (by omega) hw hA hK hn' he
  rw [← he',card_image_of_injective _ hr.inj,card_univ,AddChar.card_eq] at hQ
  rw [realSum,← he',sum_image hr.inj.injOn]
  exact h n (by omega) w hw hs A _ _ hA G a p hr hQ

end Bounded

end

end PositivePermanents
