module

public import BlockLaws.Enumeration.Profile
public import BlockLaws.Enumeration.Uniform

/-! # From full-table event probabilities to enumeration -/

@[expose] public section

namespace BlockLaws.Enumeration

open Finset
noncomputable section

variable {n D i j k : ℕ}

/-- The exact number of ordered colouring triples realizing an event. -/
theorem triples_card (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop)
    (hs : (∑ a, s a) = n) (ht : (∑ b, t b) = n) (hu : (∑ c, u c) = n) :
    ((triples A s t u E).card : ℝ) = law A s t u E * (factor n s * factor n t * factor n u) :=
  count_of_inputs assignments_card uniform_count A s t u E hs ht hu

/-- All three profiles have equal class sizes, and the event fixes every entry. -/
theorem balanced_card (A : Array3 n D) {i m : ℕ} (hn : n = (i + 1) * m) (x : ℤ) :
    let s := fun _ : Colour i => m
    ((triples A s s s (fun T => ∀ b, T b = x)).card : ℝ) =
      law A s s s (fun T => ∀ b, T b = x) *
        ((n.factorial : ℝ) / (m.factorial : ℝ) ^ (i + 1)) ^ 3 :=
  balanced_of_count triples_card A hn x

end
end BlockLaws.Enumeration
