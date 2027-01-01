module

public import SpectralFactors.Slack.Local

@[expose] public section

/-! The prescribed margins and the interface of a family of bisections. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack

namespace Rows

variable {V I : Type} [Fintype V] [Fintype I] {A S T : Finset V} {B k : ℕ}
variable {p : V → ℝ} {η : ℝ} {x y : V} {P : FinProd}

/-- Pass between the bit of retaining a side and the actual side. -/
def flip (A : Finset V) (x : V) (b : Bool) : Bool := if x ∈ A then b else !b

def effective (A : Finset V) (b : V → Bool) : Finset V :=
  univ.filter fun x => flip A x (b x) = true

def target (A : Finset V) (p : V → ℝ) (x : V) : ℝ :=
  if x ∈ A then p x else 1 - p x

@[simp] lemma twice (A : Finset V) (x : V) (b : Bool) : flip A x (flip A x b) = b := by
  by_cases h : x ∈ A <;> simp [flip,h]

lemma flip_eq {a b : Bool} : flip A x a = b ↔ a = flip A x b :=
  ⟨fun h => h ▸ (twice A x a).symm,fun h => h ▸ twice A x b⟩

lemma mem_effective {b : V → Bool} : x ∈ effective A b ↔ flip A x (b x) = true := by
  simp [effective]

lemma target_prob (A : Finset V) (p : V → ℝ) (x : V) (b : Bool) :
    side (target A p x) (flip A x b) = side (p x) b := by
  by_cases hx : x ∈ A <;> cases b <;> simp [target,flip,hx]

lemma target_margin (A : Finset V) (h : Margin p η) : Margin (target A p) η := by
  refine ⟨h.pos,h.small,?_⟩
  intro x
  by_cases hx : x ∈ A
  · simpa [target,hx] using h.bound x
  · simpa [target,hx] using h.both x false

lemma sum_target (A : Finset V) (p : V → ℝ) :
    (∑ x, target A p x) = (∑ x ∈ A, p x) + ((univ \ A).card - ∑ x ∈ univ \ A, p x) := by
  rw [← sum_sdiff (subset_univ A)]
  rw [add_comm (∑ x ∈ univ \ A, target A p x)]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun x hx => if_pos hx
  · have h : (∑ x ∈ univ \ A, target A p x) = ∑ x ∈ univ \ A, (1 - p x) :=
      sum_congr rfl fun x hx => if_neg (mem_sdiff.mp hx).2
    rw [h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]

structure Survey (P : FinProd) (I : Type) (A : Finset V) (B k : ℕ) (p : V → ℝ) (η : ℝ) where
  key : I → V → P.ι
  bit : I → V → P.Outcome → Bool
  dep : ∀ i x, P.DependsOn (bit i x) ↑({key i x} : Finset P.ι)
  line : ∀ i j x y, key i x = key j y → i = j
  width : ∀ i c, (univ.filter (fun x => key i x = c)).card ≤ 2*B
  separate : ∀ i x y, x ∈ A → y ∉ A → key i x ≠ key i y
  single : ∀ i x b, |P.prob (fun ω => bit i x ω = b) - side (p x) b| ≤ 3*η
  pair : ∀ i x y b c, x ≠ y →
    |P.prob (fun ω => bit i x ω = b ∧ bit i y ω = c) - side (p x) b * side (p y) c| ≤ 6*η
  total : ∀ i ω, (effective A (fun x => bit i x ω)).card = k

namespace Survey

variable (R : Survey P I A B k p η)

def sample (i : I) (b : Bool) : Sample P V where
  key := R.key i
  hit x ω := R.bit i x ω = b
  dep x := by
    intro ω ω' he
    dsimp only
    rw [R.dep i x ω ω' he]

lemma size (i : I) (b : Bool) (S : Finset V) (c : P.ι) :
    ((R.sample i b).bag S c).card ≤ 2*B :=
  (card_le_card ((R.sample i b).bag_mono (subset_univ S) c)).trans (R.width i c)

lemma marginal (i : I) (b : Bool) (x : V) :
    |(R.sample i b).density x - side (p x) b| ≤ 3*η := R.single i x b

end Survey

end Rows

end

end SpectralFactors
