module

public import RandomAssignment.Defs
public import RandomAssignment.McDiarmid

/-!
# The steps of the proof, stated as properties

Each is a `Prop`, proved in another file. All constants are chosen before the graph: `n`, `d`, `E` come last.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

namespace RandomAssignment

/-- LP duality for the assignment problem (from Birkhoff–von Neumann). -/
def DualityStatement : Prop :=
  ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ), 0 < d → IsRegular d E →
    ∃ h : V n → ℝ, (∀ e ∈ E, grad h e ≤ d * w e) ∧ Jd h = d * minCost E w

/-- Lemma 3.5: random centres. -/
def CentresStatement : Prop :=
  ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), 0 < d → IsRegular d E →
    ∃ (N : ℕ) (p : Fin N → ℝ) (cen : Fin N → V n → V n), (∀ t, 0 ≤ p t) ∧ ∑ t, p t = 1 ∧
      ∑ t, p t * ((univ.image (cen t)).card : ℝ) ≤ 10 * n / √d ∧
      ∀ f : V n → ℝ, ∑ t, p t * ∑ v, |f v - f (cen t v)| ≤ 4 * esum d E (fun e => |grad f e|)

/-- Proposition 3.1: the optimal prices are exponentially controlled. -/
def PriceStatement : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 0 < u → ∃ H c : ℝ, ∃ d₀ : ℕ, 0 < H ∧ 0 < c ∧
    ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n → IsRegular d E →
      (costLaw n).real {w | ∃ h : V n → ℝ, (∀ e ∈ E, grad h e ≤ d * w e) ∧ 0 ≤ Jd h ∧
          (B * n < esum d E (fun e => |grad h e|) ∨
            u * n < esum d E (fun e => max (grad h e - H) 0))}
        ≤ rexp (-c * n)

/-- Lemma 3.4: moments of the normalised cost. -/
def MomentStatement : Prop :=
  ∀ q : ℕ, ∃ M : ℝ, ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), 0 < d → d ≤ n → IsRegular d E →
    ∫ w, ((d : ℝ) * minCost E w / n) ^ q ∂costLaw n ≤ M

/-- A rule producing a fractional matching on the edges of cost at most `lam`, changing by
at most `Δ` in total when the costs at one left vertex change. -/
structure IsRule {n : ℕ} (lam Δ : ℝ) (d : ℕ) (E : Finset (Fin n × Fin n))
    (m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ) : Prop where
  measurable : Measurable m
  matching : ∀ w, IsFracMatching E (m w)
  isOpen : ∀ w e, m w e ≠ 0 → (d : ℝ) * w e ≤ lam
  stable : ∀ (i : Fin n) (w w' : Fin n × Fin n → ℝ), (∀ e, e.1 ≠ i → w e = w' e) →
    ∑ e, |m w e - m w' e| ≤ Δ

/-- The properties of the local rule with constants `Δ`, `α`, `β` on every `d`-regular
graph of large degree. -/
def RuleProperty (lam η Δ α β : ℝ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ d₀ : ℕ, ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n →
    IsRegular d E → ∃ m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ, IsRule lam Δ d E m ∧
      (∀ w, penCost lam d E w ≤ penValue lam d w (m w)) ∧
      ∫ w, penValue lam d w (m w) ∂costLaw n ≤ ∫ w, penCost lam d E w ∂costLaw n + η * n ∧
      ∑ e ∈ E, |∫ w, m w e ∂costLaw n - α / d| ≤ ξ * n ∧
      |∫ w, ∑ e, (d : ℝ) * w e * m w e ∂costLaw n - β * n| ≤ ξ * n

/-- Lemma 4.6: a law of large numbers for all prices at the centres at once. -/
def CentreTestStatement : Prop :=
  ∀ Δ lam T u : ℝ, 0 ≤ Δ → 0 < lam → 0 < T → 0 < u → ∃ κ ξ c : ℝ, ∃ d₀ : ℕ,
    0 < κ ∧ 0 < ξ ∧ 0 < c ∧
    ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n → IsRegular d E →
    ∀ m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ, IsRule lam Δ d E m →
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∑ e ∈ E, |∫ w, m w e ∂costLaw n - α / d| ≤ ξ * n →
    ∀ cen : V n → V n, ((univ.image cen).card : ℝ) ≤ κ * n →
      (costLaw n).real {w | ∃ f : V n → ℝ,
          u * n < |∑ e ∈ E, (m w e - α / d) * clip T (grad (f ∘ cen) e)|} ≤ rexp (-c * n)

end RandomAssignment
