module

public import BlockLaws.Enumeration.Statement

/-! # Reduction to the single-profile count and the uniform counting rule -/

@[expose] public section

namespace BlockLaws.Enumeration

open Finset
noncomputable section

/-- Under independent uniform sampling, multiplying by the sample space size
recovers the exact number of successful triples. -/
def UniformCount : Prop :=
  ∀ {n D i j k : ℕ} (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop),
    0 < (assignments n s).card → 0 < (assignments n t).card → 0 < (assignments n u).card →
      ((triples A s t u E).card : ℝ) = law A s t u E *
        (((assignments n s).card : ℝ) * (assignments n t).card * (assignments n u).card)

theorem product_pos {i : ℕ} (s : Sizes i) :
    0 < ∏ a, ((s a).factorial : ℝ) :=
  Finset.prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _

theorem factor_pos {i : ℕ} (n : ℕ) (s : Sizes i) : 0 < factor n s :=
  div_pos (by exact_mod_cast Nat.factorial_pos n) (product_pos s)

theorem card_pos_of_count (h : ProfileCount) {i n : ℕ} {s : Sizes i}
    (hs : (∑ a, s a) = n) : 0 < (assignments n s).card := by
  have hp : (0 : ℝ) < (assignments n s).card := by rw [h hs]; exact factor_pos _ _
  exact_mod_cast hp

theorem count_of_inputs (h : ProfileCount) (hc : UniformCount) : TripleCount := by
  intro n D i j k A s t u E hs ht hu
  rw [hc A s t u E (card_pos_of_count h hs) (card_pos_of_count h ht) (card_pos_of_count h hu),
    h hs, h ht, h hu]

theorem balanced_of_count (h : TripleCount) : BalancedCount := by
  intro n D A i m hn x
  let s := fun _ : Colour i => m
  have hs : (∑ a, s a) = n := by simp [s, Colour, Fintype.card_option, hn]
  have he : factor n s = (n.factorial : ℝ) / (m.factorial : ℝ) ^ (i + 1) := by
    simp [factor, s, Colour, Fintype.card_option]
  dsimp only
  rw [h A s s s _ hs hs hs, he, pow_succ _ 2, sq]

end
end BlockLaws.Enumeration
