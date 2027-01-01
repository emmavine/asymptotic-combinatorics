module

public import BlockLaws.Sampling
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finset.Prod

/-! # Exact counts of ordered triples of labelled colourings -/

@[expose] public section

namespace BlockLaws.Enumeration

open Finset
noncomputable section

variable {n D i j k : ℕ}

/-- Multinomial factor, allowing empty colour classes. -/
def factor (n : ℕ) (s : Sizes i) : ℝ :=
  (n.factorial : ℝ) / ∏ a, ((s a).factorial : ℝ)

/-- The three profiles are prescribed separately. The event sees the full table. -/
def triples (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop) : Finset (Paint n i × Paint n j × Paint n k) := by
  classical
  exact (assignments n s ×ˢ (assignments n t ×ˢ assignments n u)).filter
    (fun p => E (table A p.1 p.2.1 p.2.2))

def ProfileCount : Prop :=
  ∀ {i n : ℕ} {s : Sizes i}, (∑ a, s a) = n →
    ((assignments n s).card : ℝ) = factor n s

def TripleCount : Prop :=
  ∀ {n D i j k : ℕ} (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop),
    (∑ a, s a) = n → (∑ b, t b) = n → (∑ c, u c) = n →
      ((triples A s t u E).card : ℝ) = law A s t u E * (factor n s * factor n t * factor n u)

def BalancedCount : Prop :=
  ∀ {n D : ℕ} (A : Array3 n D) {i m : ℕ}, n = (i + 1) * m → ∀ x : ℤ,
    let s := fun _ : Colour i => m
    ((triples A s s s (fun T => ∀ b, T b = x)).card : ℝ) =
      law A s s s (fun T => ∀ b, T b = x) *
        ((n.factorial : ℝ) / (m.factorial : ℝ) ^ (i + 1)) ^ 3

end
end BlockLaws.Enumeration
