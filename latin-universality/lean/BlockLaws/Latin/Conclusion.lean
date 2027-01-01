module

public import BlockLaws.Core

@[expose] public section

namespace BlockLaws

open Finset

variable {n D i j k : ℕ}

noncomputable section

/-- The uniform estimate for the complete table on arbitrary admissible partitions. -/
def LatinBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {i j k : ℕ}
    (s : Sizes i) (t : Sizes j) (u : Sizes k), Valid n s → Valid n t → Valid n u →
    ∀ L L' : Square n, Latin L → Latin L' →
      SameLawBound (incidence L) (incidence L') s t u (C / (n:ℝ) ^ (21/160:ℝ))

/-- The equal-size theorem, with q = i+1, including q = 1. -/
def EqualBlocks : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ i m : ℕ, n = (i+1)*m →
    (i+1)^40 ≤ n → ∀ L L' : Square n, Latin L → Latin L' →
      SameLawBound (incidence L) (incidence L')
        (fun _ : Colour i => m) (fun _ : Colour i => m) (fun _ : Colour i => m)
        (C / (n:ℝ) ^ (21/160:ℝ))

theorem scale_rate (n : ℕ) : scale n ^ 21 = (n:ℝ) ^ (21/160:ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem latin_bound : LatinBound := by
  obtain ⟨C,hC,N,hN,hU⟩ := universality 1 zero_lt_one 1 1 le_rfl zero_lt_one
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn i j k s t u hs ht hu L K hL hK
  rw [← scale_rate]
  have hn' := hN.trans hn
  exact hU n hn s t u hs ht hu (incidence L) (incidence K) _ hL.bounded hL.lines
    (incidence_generates L) hK.bounded hK.lines (incidence_generates K)
    ((incidence_gram L hn').trans (incidence_gram K hn').symm)

/-- With a single class on one axis the line sums determine the whole table. -/
theorem degenerate {A B : Array3 n D} {l : Mark D} (hA : Lines A l) (hB : Lines B l)
    (s : Sizes i) (t : Sizes j) (u : Sizes k) (h : i = 0 ∨ j = 0 ∨ k = 0) :
    law A s t u = law B s t u := by
  funext E
  have hh (w : Comparison.Outcome n i j k) : Comparison.observe A w = Comparison.observe B w := by
    funext a
    rcases a with ⟨⟨d,r,c⟩,b⟩
    rcases h with hi|hj|hk
    · exact (show False by have := r.isLt; omega).elim
    · exact (show False by have := c.isLt; omega).elim
    · exact (show False by have := b.isLt; omega).elim
  rw [Comparison.law_eq hA,Comparison.law_eq hB, funext hh]

theorem valid_equal {m : ℕ} (hn : 0 < n) (hi : 1 ≤ i) (he : n = (i+1)*m)
    (hp : (i+1)^40 ≤ n) : Valid n (fun _ : Colour i => m) := by
  refine ⟨hi, by simp [Colour,Fintype.card_option,he],?_⟩
  intro a
  have hc : (i:ℝ)+1 ≤ scale n ^ 4 := by
    rw [scale_colours]
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ ((i:ℝ)+1)^40)
      (by exact_mod_cast hp : ((i:ℝ)+1)^40 ≤ (n:ℝ)) (by norm_num : (0:ℝ) ≤ 1/40)
    rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ (i:ℝ)+1)] at h
    norm_num at h
    exact h
  rw [prob,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n:ℝ)),one_mul]
  have he' : (n:ℝ) = ((i:ℝ)+1)*m := by exact_mod_cast he
  exact he'.trans_le (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m))

theorem equal_blocks : EqualBlocks := by
  obtain ⟨C,hC,N,hN,hU⟩ := latin_bound
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn i m he hp L K hL hK
  by_cases hi : i = 0
  · intro E
    rw [degenerate hL.lines hK.lines _ _ _ (Or.inl hi),sub_self,abs_zero]
    positivity
  · have hs := valid_equal (hN.trans hn) (by omega) he hp
    exact hU n hn _ _ _ hs hs hs L K hL hK

end
end BlockLaws
