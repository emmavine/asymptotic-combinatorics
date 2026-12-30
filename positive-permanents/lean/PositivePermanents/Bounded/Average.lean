module

public import PositivePermanents.Skeleton
public import ArrayPermanents.Extrema.Sizes

@[expose] public section

/-! From positive defect probability to positive real part. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema

namespace Bounded

variable {d n Q : ℕ} {w : Weights d n} {A S : Finset (Point d n)} {F K M t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G}
  {p : AddChar G ℂ → Point d n}

theorem real_average {η : ℝ} (hη : 0 < η) {E : Finset (Coord d n)}
    (hp : η ≤ law w a E)
    (hl : ∀ χ, ‖weight w (p χ) - Local.term w a E χ‖ ≤ η/2) :
    η/2 ≤ (∑ χ, weight w (p χ)).re := by
  have he : ‖(∑ χ, weight w (p χ)) - ∑ χ, Local.term w a E χ‖ ≤
      (Fintype.card G:ℝ)*(η/2) := by
    rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun χ _ => hl χ).trans_eq
      (by simp [AddChar.card_eq]))
  have hf := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  rw [Complex.sub_re] at hf
  have hq : 1 ≤ (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos (α:=G)
  rw [law,le_div_iff₀ (by positivity)] at hp
  linarith [mul_le_mul_of_nonneg_right hq hη.le]

theorem positive_reading (hd : 3 ≤ d) (hp : Blocks.LawPositive d)
    (Q : ℕ) (hM : 1 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w → Safe d n Q →
      ∀ (A S : Finset (Point d n)) (F : ℝ), Family w F A →
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (a : Labels d n G)
        (p : AddChar G ℂ → Point d n), Reading w A S M a p → Fintype.card G ≤ Q →
        c ≤ (∑ χ, weight w (p χ)).re := by
  obtain ⟨η,hη,N₁,h₁,hprob⟩ := hp Q M hM
  obtain ⟨ρ,hρ,hlocal⟩ := local_estimate hd M hM (η/2) (by positivity)
  obtain ⟨B,hB⟩ := exists_nat_gt (d*M/ρ)
  obtain ⟨N₂,h₂,ht⟩ := hlocal B
  obtain ⟨N₃,h₃⟩ := exists_nat_gt (4*M)
  refine ⟨η/2, by positivity,N₁+N₂+N₃,by omega,?_⟩
  intro n hn w hw hs A S F hA G _ _ a p hr hq
  have hn' : 0 < n := by omega
  have hm := h₃.trans_le (Nat.cast_le.mpr (show N₃ ≤ n by omega))
  obtain ⟨E,hE,ho⟩ := choose_stars hd hn' hw hr.bad hρ hB.le
  refine real_average hη (hprob n (by omega) w hw G a E hq hr.bad ?_
    (fun q m hq' h' => hs q m hq' (h'.trans hq))) ?_
  · intro χ hχ i
    exact (coeff_bound hd hn' hw (coeff_small (by omega) hm hA hr hχ) i).trans
      (mul_le_mul_of_nonneg_left hr.bad (by norm_num))
  · intro χ
    exact ht n (by omega) w hw G a E hr.bad hE ho _ χ
      (hA.frame _ (hr.mem χ)) (hr.near χ)

end Bounded

end

end PositivePermanents
