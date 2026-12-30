module

public import PositivePermanents.Bounded.Tail

@[expose] public section

/-! A finite induction in place of extraction of subsequences. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema

namespace Bounded

variable {d n Q : ℕ} {w : Weights d n} {A S : Finset (Point d n)} {F K M t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G}
  {p : AddChar G ℂ → Point d n}

theorem stabilize (hd : 3 ≤ d) (hp : Blocks.LawPositive d)
    (Q : ℕ) (hF : 1 ≤ F) (ht : 0 < t) (k : ℕ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w → Safe d n Q →
      ∀ A, Family w F A → (keep w A (n*t)).card ≤ Q →
        Q ≤ (keep w A K).card + k → c ≤ realSum w A (n*t) := by
  induction k generalizing K with
  | zero =>
    obtain ⟨L,_,c,hc,N,hN,h⟩ := step hd hp Q hF hK
    obtain ⟨B,hB⟩ := exists_nat_gt (L/t)
    refine ⟨c,hc,N+B,by omega,?_⟩
    intro n hn w hw hs A hA hQ hk
    have hu := (div_le_iff₀ ht).mp (hB.le.trans (Nat.cast_le.mpr (show B ≤ n by omega)))
    refine (h n (by omega) w hw hs A hA _ hu hQ).resolve_right ?_
    have := (card_le_card (keep_mono w A hu)).trans hQ
    omega
  | succ k ih =>
    obtain ⟨L,hL,c,hc,N,hN,h⟩ := step hd hp Q hF hK
    obtain ⟨B,hB⟩ := exists_nat_gt (L/t)
    obtain ⟨c',hc',N',_,h'⟩ := ih (hK.trans_le hL)
    refine ⟨min c c',lt_min hc hc',N+B+N',by omega,?_⟩
    intro n hn w hw hs A hA hQ hk
    have hu := (div_le_iff₀ ht).mp (hB.le.trans (Nat.cast_le.mpr (show B ≤ n by omega)))
    rcases h n (by omega) w hw hs A hA _ hu hQ with ha | ha
    · exact (min_le_left _ _).trans ha
    exact (min_le_right _ _).trans (h' n (by omega) w hw hs A hA hQ (by omega))

theorem positive_sum (hd : 3 ≤ d) (hp : Blocks.LawPositive d)
    (Q : ℕ) (hF : 1 ≤ F) (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w → Safe d n Q →
      ∀ A, Family w F A → (keep w A (n*t)).card ≤ Q → c ≤ realSum w A (n*t) := by
  obtain ⟨c,hc,N,hN,h⟩ := stabilize hd hp Q hF ht Q zero_lt_one
  exact ⟨c,hc,N,hN,fun n hn w hw hs A hA hq => h n hn w hw hs A hA hq (by omega)⟩

end Bounded

end

end PositivePermanents
