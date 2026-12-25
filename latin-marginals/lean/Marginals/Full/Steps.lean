module

public import Marginals.Full.Defs

@[expose] public section

/-!
# The steps of the proof, as propositions

Nothing is proved here.  Each `def ... : Prop` is proved in one of the modules imported by `Main.lean`; `Assembly.lean`
deduces `MainTheorem` from them. Numbers of sections and lemmas are those of the article.
-/

namespace Marginals.Full
open Finset

/-- Section 3.1, for one linear form at a time. Separation, used twice: it is enough to reach every linear form up to one third of its size, for every tristochastic
array between `w / 2` and `3 w / 2`. -/
def Duality : Prop :=
  ∀ (n : ℕ) (w : Fin n → Fin n → Fin n → ℝ), (∀ i j k, 0 < w i j k) → Tristochastic w →
    (∀ Y, Tristochastic Y → (∀ i j k, w i j k / 2 ≤ Y i j k ∧ Y i j k ≤ 3 / 2 * w i j k) →
      ∀ l : Fin n → Fin n → Fin n → ℝ, ∃ L : LatinSquare n,
        ∑ i, ∑ j, ∑ k, l i j k * Y i j k - 1 / 3 * ∑ i, ∑ j, ∑ k, |l i j k| * Y i j k ≤
          ∑ i, ∑ j, l i j (L.1 i j)) → Realizable w

/-- Section 3.6. The order of the symbols: the last `n - m` symbols cost little. -/
def Order : Prop :=
  ∀ (n m : ℕ), m < n → ∀ (a : ℝ), 0 < a → ∀ Y : Fin n → Fin n → Fin n → ℝ, (∀ x u c, a / n ≤ Y x u c) →
    (∀ x u, ∑ c, Y x u c = 1) → ∀ l : Fin n → Fin n → Fin n → ℝ, ∃ ρ : Equiv.Perm (Fin n),
      lastMass (timed ρ l) (timed ρ Y) m + lastCost (timed ρ l) (timed ρ Y) m ≤
        (((n : ℝ) - m) / n * (1 + 1 / a) + 1 / n) * ∑ x, ∑ u, ∑ c, |l x u c| * Y x u c

/-- Lemma 3.3. Correction of the row and column sums along paths of length three, in a bipartite graph `D` where any two rows
(equal or not) have at least `α n` common neighbours and every column has at least `δ n` neighbours. -/
def Correction : Prop :=
  ∀ (n : ℕ) (D : Fin n → Fin n → Prop) [∀ x u, Decidable (D x u)] (α δ t : ℝ), 0 < α → 0 < δ →
    (∀ x x', α * n ≤ ((univ.filter fun u => D x u ∧ D x' u).card : ℝ)) →
    (∀ u, δ * n ≤ ((univ.filter fun x => D x u).card : ℝ)) →
    ∀ b b' : Fin n → ℝ, ∑ x, b x = ∑ u, b' u → (∀ x, |b x| ≤ t) → (∀ u, |b' u| ≤ t) →
      ∃ f : Fin n → Fin n → ℝ, (∀ x u, ¬ D x u → f x u = 0) ∧ (∀ x, ∑ u, f x u = b x) ∧
        (∀ u, ∑ x, f x u = b' u) ∧ ∀ x u, |f x u| ≤ 9 * t / (δ * α * n)

/-- Section 3.4. In a good state there is a law on the permutations with almost the right marginals (`Correction` and the theorem of
Birkhoff). -/
def Draw : Prop :=
  ∀ (n : ℕ) (P : Pars), P.Valid n → ∀ Y : Fin n → Fin n → ℕ → ℝ, Weight P.a P.ω Y →
    ∀ (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ), k < P.m → Good P Y σ k →
      ∃ (f : Fin n → Fin n → ℝ) (p : Equiv.Perm (Fin n) → ℝ), IsDraw Y σ k (P.corr n k) f p

/-- Lemma 3.4. Row statistics are supermartingales. -/
def RowStep : Prop :=
  ∀ (n : ℕ) (P : Pars), P.Valid n → ∀ Y : Fin n → Fin n → ℕ → ℝ, Weight P.a P.ω Y →
    ∀ (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ), k < P.m → Good P Y σ k → ∀ f p, IsDraw Y σ k (P.corr n k) f p →
      ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ x, ∀ c < n,
        ∑ τ, p τ * rowPot P Y e (Function.update σ k τ) (k + 1) x c ≤ rowPot P Y e σ k x c

/-- Lemma 3.4. Column statistics are supermartingales. -/
def ColStep : Prop :=
  ∀ (n : ℕ) (P : Pars), P.Valid n → ∀ Y : Fin n → Fin n → ℕ → ℝ, Weight P.a P.ω Y →
    ∀ (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ), k < P.m → Good P Y σ k → ∀ f p, IsDraw Y σ k (P.corr n k) f p →
      ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ u, ∀ c < n,
        ∑ τ, p τ * colPot P Y e (Function.update σ k τ) (k + 1) u c ≤ colPot P Y e σ k u c

/-- Lemma 3.5. Codegree statistics are supermartingales. -/
def CodegreeStep : Prop :=
  ∀ (n : ℕ) (P : Pars), P.Valid n → ∀ Y : Fin n → Fin n → ℕ → ℝ, Weight P.a P.ω Y →
    ∀ (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ), k < P.m → Good P Y σ k → ∀ f p, IsDraw Y σ k (P.corr n k) f p →
      ∀ x x', x ≠ x' →
        ∑ τ, p τ * coPot P Y (Function.update σ k τ) (k + 1) x x' ≤ coPot P Y σ k x x'

/-- Section 3.5. The potential is tiny at the start. -/
def PotentialStart : Prop :=
  ∀ (n : ℕ) (P : Pars), P.Valid n → ∀ Y : Fin n → Fin n → ℕ → ℝ, Weight P.a P.ω Y →
    ∀ σ : ℕ → Equiv.Perm (Fin n), pot P Y σ 0 ≤ 5 * n ^ 2 * Real.exp (-(P.L * P.θ / 2))

/-- Section 3.5. A state of potential at most `1` is good. -/
def PotentialGood : Prop :=
  ∀ (n : ℕ) (P : Pars), P.Valid n → ∀ Y : Fin n → Fin n → ℕ → ℝ, Weight P.a P.ω Y →
    ∀ (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ), k ≤ P.m → Compatible σ k → pot P Y σ k ≤ 1 → Good P Y σ k

/-- In place of Lemma 3.6. The expected value of the linear form decreases very little in one step. -/
def ValueStep : Prop :=
  ∀ (n : ℕ) (P : Pars), P.Valid n → ∀ Y : Fin n → Fin n → ℕ → ℝ, Weight P.a P.ω Y →
    ∀ l : Fin n → Fin n → ℕ → ℝ, lastCost l Y P.m ≤ mass l Y →
    ∀ (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ), k < P.m → Good P Y σ k → ∀ f p, IsDraw Y σ k (P.corr n k) f p →
      value l Y P.m σ k - P.φ / n * (∑ x, ∑ u, |l x u k| + 4 / P.s * mass l Y) ≤
        ∑ τ, p τ * value l Y P.m (Function.update σ k τ) (k + 1)

/-- In place of Lemma 3.6. The value stays in an interval of length `O(n)` times the size of the form. -/
def ValueRange : Prop :=
  ∀ (n : ℕ) (P : Pars), P.Valid n → ∀ Y : Fin n → Fin n → ℕ → ℝ, Weight P.a P.ω Y →
    ∀ l : Fin n → Fin n → ℕ → ℝ, lastCost l Y P.m ≤ mass l Y →
    ∀ (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ), k ≤ P.m →
      value l Y P.m σ k - value l Y P.m σ 0 ≤ 2 * n / P.a * mass l Y

/-- Sections 3.5 and 3.6. Completion: the free cells form a regular bipartite graph, which is a union of perfect matchings; a good
assignment of these matchings to the last symbols gives at least the mean value. -/
def Completion : Prop :=
  ∀ (n m : ℕ), m < n → ∀ σ : ℕ → Equiv.Perm (Fin n), Compatible σ m → ∀ l : Fin n → Fin n → ℕ → ℝ,
    ∃ σ' : ℕ → Equiv.Perm (Fin n), (∀ j < m, σ' j = σ j) ∧ Compatible σ' n ∧
      ∑ j ∈ Ico m n, ∑ x, ∑ u, (if Free σ m x u then l x u j else 0) / ((n : ℝ) - m) ≤
        ∑ j ∈ Ico m n, ∑ x, l x (σ' j x) j

/-- Section 3.2. The constants exist. -/
def Constants : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 / 2 → ∃ κ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ P : Pars, P.a = a ∧ P.ω = κ / Real.log n ∧ P.Valid n

end Marginals.Full
