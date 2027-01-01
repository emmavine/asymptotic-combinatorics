module

public import BlockLaws.Outer.Powers
public import BlockLaws.Outer.Condition
public import BlockLaws.High.Main

@[expose] public section

/-!
# Large block frequencies under uniform exact colourings

The resampling estimate is used only for the independent product laws.
The offset stays arbitrary when the two exact margins are imposed.
-/

namespace BlockLaws.Outer

open Finset Real Model

noncomputable section

theorem attained {α : Type} [Fintype α] {T : α → ℝ} {d : ℝ}
    (hπ : ∀ e, |T e| ≤ π) (ht : ∃ e, d < |T e|) :
    ∃ u, d < u ∧ u ≤ π ∧ (∀ e, |T e| ≤ u) ∧ ∃ e, |T e| = u := by
  obtain ⟨e,he⟩ := ht
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun e => |T e|) ⟨e,mem_univ _⟩
  exact ⟨|T a|, he.trans_le (ha e (mem_univ e)), hπ a, fun z => ha z (mem_univ z), a, rfl⟩

theorem of_high (h : High.HighFrequency) : Decay := by
  intro L δ C hL hδ hC
  obtain ⟨a,K,ha,hK,hest⟩ := h L δ hL hδ
  have hc := rate_pos ha hC
  obtain ⟨N,hN,ht⟩ := threshold hc hK
  refine ⟨rate a C,hc,N,hN,?_⟩
  intro n hn D i j A s t T b hA hG hs ht' hπ hT
  have hn' : 0 < n := hN.trans hn
  have hx := scale_ge hn'
  have hx' := scale_pos hn'
  obtain ⟨hk,hr⟩ := ht n hn
  obtain ⟨u,hu,hup,hub,hum⟩ := attained hπ hT
  have hu' : 0 < u := lt_trans (by positivity) hu
  have hfit : K * rows (scale n) ≤ n := (rows_fit hx hK hk).trans_eq (scale_full n)
  have he := hest A (prob n s) (prob n t) (scale n^4) u (rows (scale n)) T b hA hG
    (hs.law hn') (ht'.law hn') hs.2.2 ht'.2.2 (one_le_pow₀ hx) hu' hup hub hum (rows_one hx) hfit
  rw [← scale_sqrt] at hu
  have hp := sum_bound ha hC hx hu.le
  rw [scale_full] at hp
  have hi := he.trans (mul_le_mul_of_nonneg_left hp hK.le)
  refine (conditioned hn' hs ht' _ (fun _ _ => (exp_pos _).le)).trans ?_
  exact (mul_le_mul_of_nonneg_left hi (mul_nonneg (price_pos _ _).le (price_pos _ _).le)).trans
    (absorb hn' hs ht' hc hK hr)

/-- Decay uniform in the number of mark coordinates, colour counts,
the frequency within the indicated region and the phase offset. -/
theorem decay (L δ C : ℝ) (hL : 1 ≤ L) (hδ : 0 < δ) (hC : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ {D i j : ℕ} (A : Array3 n D) (s : Sizes i) (t : Sizes j)
        (T : Pair D i j → ℝ) (b : ℝ),
        Bounded A L → Generates A L δ → Valid n s → Valid n t →
        (∀ e, |T e| ≤ π) →
        (∃ e, 1 / (4 * C * sqrt n * scale n ^ 7) < |T e|) →
        avg (uniform n s) (fun X => avg (uniform n t) (fun Y =>
          exp (-High.loss A T b X Y / (4 * (scale n ^ 4)^2)))) ≤
            exp (-(c * scale n ^ 14)) :=
  of_high High.highFrequency L δ C hL hδ hC

end
end BlockLaws.Outer
