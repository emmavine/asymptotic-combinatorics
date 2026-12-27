module

public import Spectre.Consequences

/-!
# The steps of the proof

The rows are built one after the other (`qKern n`); `h` is the list of
the first `n / 1000` rows and `row h r` is its row `r`. Each step is a named proposition; `Main.lean` deduces the theorem
from them.
-/

@[expose] public section


namespace Spectre

open Filter Finset Equiv Intercalates
open scoped Topology Classical

variable {n : ℕ}

/-! ## One row -/

/-- The sum of `F` along a permutation. -/
def along (F : Fin n → Fin n → ℝ) (σ : Perm (Fin n)) : ℝ := ∑ c, F c (σ c)

/-- **Lemma 3.** Bernstein's inequality for a function `F` along a uniform perfect matching of a host graph. -/
def Bernstein : Prop :=
  ∃ lam₀ > 0, ∃ C ≥ 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ),
    IsHost G n t → 1000 * t ≤ n → ∀ F : Fin n → Fin n → ℝ, (∀ c s, |F c s| ≤ 1) → ∀ lam : ℝ, |lam| ≤ lam₀ →
      ex G (fun σ => Real.exp (lam * (along F σ - ex G (along F)))) ≤
        Real.exp (C * lam ^ 2 * (∑ c, ∑ s, F c s ^ 2) / n)

/-! ## The light triples -/

/-- `∑_{r < n/1000} (∑_c F_r(c, L(r,c)) - (∑ F_r) / n)`. -/
noncomputable def dev (F : ℕ → Fin n → Fin n → ℝ) (h : List (Perm (Fin n))) : ℝ :=
  ∑ r ∈ range (n / 1000), (along (F r) (row h r) - (∑ c, ∑ s, F r c s) / n)

/-- **Lemma 4** for one family of bounded functions: an exponential tail with any rate `A`. -/
def LightTail : Prop :=
  ∀ A : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ F : ℕ → Fin n → Fin n → ℝ, (∀ r c s, |F r c s| ≤ 16 / n) →
    ∑ r ∈ range (n / 1000), ∑ c, ∑ s, F r c s ^ 2 ≤ 1 →
      (qKern n).E (n / 1000) (fun h => if C < |dev F h| then (1 : ℝ) else 0) [] ≤ 2 * Real.exp (-(A * n))

/-! ## The net -/

/-- **The net.** Finitely many vectors, at most `48 ^ n`, in the unit ball, which control every linear form. -/
def Net : Prop :=
  ∀ n : ℕ, 0 < n → ∃ S : Finset (Fin n → ℝ), S.card ≤ 48 ^ n ∧ (∀ v ∈ S, ∑ i, v i ^ 2 ≤ 1) ∧
    ∀ (g : Fin n → ℝ) (M : ℝ), (∀ v ∈ S, |∑ i, g i * v i| ≤ M) → ∀ x : Fin n → ℝ, |∑ i, g i * x i| ≤ 2 * M * norm2 x

/-! ## The heavy triples -/

/-- The heavy triples `(r, c, s)` of the first rows: the sum of `|x_r y_c z_s|` over those with `|x_r y_c z_s| > 16/n`. -/
noncomputable def heavySum (h : List (Perm (Fin n))) (x y z : Fin n → ℝ) : ℝ :=
  ∑ r : Fin n, if r.val < n / 1000 then
    ∑ c, (if 16 / (n : ℝ) < |x r * y c * z (row h r c)| then |x r * y c * z (row h r c)| else 0) else 0

/-- **Lemma 5**, for all real vectors of the unit ball at once. -/
def HeavyBound : Prop :=
  ∃ C : ℝ, Tendsto (fun n : ℕ => (qKern n).E (n / 1000) (fun h => if ∃ x y z : Fin n → ℝ, ∑ i, x i ^ 2 ≤ 1 ∧
    ∑ i, y i ^ 2 ≤ 1 ∧ ∑ i, z i ^ 2 ≤ 1 ∧ C < heavySum h x y z then (1 : ℝ) else 0) []) atTop (𝓝 0)

/-! ## From the first rows to all rows -/

/-- The form restricted to the first `n / 1000` rows. -/
noncomputable def firstTri (h : List (Perm (Fin n))) (x y z : Fin n → ℝ) : ℝ :=
  ∑ r : Fin n, if r.val < n / 1000 then x r * (∑ c, y c * z (row h r c) - (∑ c, y c) * (∑ s, z s) / n) else 0

/-- The bound of the theorem for the first rows, built one after the other. -/
def FirstRows : Prop :=
  ∃ C : ℝ, Tendsto (fun n : ℕ => (qKern n).E (n / 1000) (fun h => if ∃ x y z : Fin n → ℝ,
    C * (norm2 x * norm2 y * norm2 z) < |firstTri h x y z| then (1 : ℝ) else 0) []) atTop (𝓝 0)

/-- **Paragraph 3, rows.** Classes modulo 1001, exchangeability, and the comparison in total variation. -/
def Transfer : Prop := FirstRows → TheoremTrilinear

/-- **The light triples.** -/
def LightStep : Prop := Bernstein → LightTail

end Spectre
