module

public import Decomp.Thin.Defs
public import Decomp.Finish.Peel
public import Decomp.Host
public import Decomp.Cycles

@[expose] public section

/-!
# Closing paths and removing Hamilton cycles: statements

These are forms of Lemmas 5.8 and 5.11 and of Corollaries 5.9 and 5.10 of the article. The statements are `Prop`s; the theorems
are in `Decomp/Extract/Bridge.lean`, `Closing.lean`, `Peel.lean`, `Levels.lean` and `Host.lean`.
-/

namespace Decomp.Extract

open Finset Realization Realization.Slicing Decomp.Sector Decomp.Thin

noncomputable section

variable {α β ι : Type}

/-- The block `s` of a matrix whose rows and columns are divided by `p` and `q`. -/
def blk (p : α → ι) (q : β → ι) (W : α → β → ℝ) (s : ι) (x : {x // p x = s}) (y : {y // q y = s}) : ℝ := W x y

/-- The entries of a perfect matching. -/
def arcs (M : α ≃ β) (x : α) (y : β) : Prop := M x = y

/-- **The bridge to the realization theorem.** The blocks of `W` are sectors; `ψ` sends the columns of the block `s` to the rows of the block
`τ s`, where `τ` is a single cycle, and closes no entry into a loop. Then `W` contains a perfect matching which `ψ` closes into a single
cycle, and which is thin in every block. The constant depends only on the exponents. -/
def ThinCycle : Prop :=
  ∀ a B D F c : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → 0 ≤ c → ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β ι : Type) [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι] (p : α → ι) (q : β → ι)
      (W : α → β → ℝ) (ψ : β ≃ α) (τ : Equiv.Perm ι), (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ c → (∀ x y, W x y ≠ 0 → p x = q y) →
      (∀ s, IsSector a B D F nn n (blk p q W s)) → Decomp.IsCircuit τ → (∀ y, p (ψ y) = τ (q y)) → (∀ x y, W x y ≠ 0 → ψ y ≠ x) →
      ∃ M : α ≃ β, (∀ x, W x (M x) ≠ 0) ∧ Decomp.IsCircuit (M.trans ψ) ∧
        ∀ s f, En (blk p q (ones (arcs M)) s) f ≤ C * En (blk p q W s) f

/-- **One free matching for a type of paths** (a condition of the next statement). `T m y` says that the path beginning at the column `y` of `Z` is
of this type at the outcome `m`. When all the matchings but the one of `q` are fixed, the pairs (last vertex, first vertex) of these paths are
images of entries `(u, m u)` in `E₀`, by maps which are injective on the indices used by `E₀`. -/
def OneFree {Q : Type} [DecidableEq Q] {ρ χ : Q → Type} (Y : ∀ q, ρ q → χ q → ℝ) (ψ : (∀ q, ρ q ≃ χ q) → β ≃ α)
    (T : (∀ q, ρ q ≃ χ q) → β → Prop) (q : Q) : Prop :=
  ∀ m, (∀ q u, Y q u (m q u) ≠ 0) → ∃ (E₀ : ρ q → χ q → Prop) (al : χ q → α) (be : ρ q → β),
    (∀ u v u' v', E₀ u v → E₀ u' v' → al v = al v' → v = v') ∧ (∀ u v u' v', E₀ u v → E₀ u' v' → be u = be u' → u = u') ∧
    ∀ m' : ρ q ≃ χ q, (∀ u, Y q u (m' u) ≠ 0) → ∀ y, T (Function.update m q m') y →
      ∃ u, E₀ u (m' u) ∧ al (m' u) = ψ (Function.update m q m') y ∧ be u = y

/-- **Closing a family of paths** (Lemma 5.11 of the article). The rows of `Z` are the last vertices of the paths, the columns are the first ones; `ψ m y` is the
last vertex of the path beginning at `y`, for the outcome `m` of the matchings. Every path which `Z` could close has one of the types `t`. -/
def Closing : Prop :=
  ∀ a B D F c : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → 0 ≤ c → ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (Q Ty : Type) [Fintype Q] [DecidableEq Q] [Fintype Ty] (ρ χ : Q → Type) [∀ q, Fintype (ρ q)] [∀ q, Fintype (χ q)]
      [∀ q, DecidableEq (ρ q)] [∀ q, DecidableEq (χ q)] (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (Y : ∀ q, ρ q → χ q → ℝ) (Z : α → β → ℝ) (η : ℝ) (ψ : (∀ q, ρ q ≃ χ q) → β ≃ α) (T : Ty → (∀ q, ρ q ≃ χ q) → β → Prop) (free : Ty → Q),
      (Fintype.card Q : ℝ) ≤ (n : ℝ) ^ c → (Fintype.card Ty : ℝ) ≤ (n : ℝ) ^ c → (∀ q, IsSector a B D F nn n (Y q)) →
      IsSector a B D F nn n Z → 0 < η → (∀ q u v, Y q u v ≤ η) → (∀ x y, Z x y ≤ η) → 60 * Fintype.card Ty * η ≤ 1 →
      (∀ m, (∀ q u, Y q u (m q u) ≠ 0) → ∀ y, Z (ψ m y) y ≠ 0 → ∃ t, T t m y) → (∀ t, OneFree Y ψ (T t) (free t)) →
      ∃ (m : ∀ q, ρ q ≃ χ q) (N : α ≃ β), (∀ q u, Y q u (m q u) ≠ 0) ∧ (∀ q f, En (ones (arcs (m q))) f ≤ 20 * En (Y q) f) ∧
        (∀ x, Z x (N x) ≠ 0) ∧ Decomp.IsCircuit (N.trans (ψ m)) ∧ ∀ f, En (ones (arcs N)) f ≤ C * En Z f

/-- **Closing many cycles** (Corollary 5.9 of the article). `A` is regular of degree `u₀` in each block, where it is a sector after division
by `u₀`. As long as the remaining degree is at least `u₀ n ^ (-δ)`, one can remove a perfect matching for each closure `ψ k`. The rest is a
sector in each block, with fixed exponents and the same threshold function. -/
def Peeling : Prop :=
  ∀ a B D F c : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → 0 ≤ c → ∃ δ : ℝ, 0 < δ ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β ι : Type) [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι] (p : α → ι) (q : β → ι)
      (A : α → β → Prop) (u₀ u k : ℕ) (ψ : Fin k → β ≃ α) (τ : Fin k → Equiv.Perm ι), (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ c →
      (∀ x y, A x y → p x = q y) → (∀ s, IsSector a B D F nn n (blk p q (scaled A u₀) s)) → u₀ = u + k → (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ u → 0 < u →
      (∀ i, Decomp.IsCircuit (τ i)) → (∀ i y, p (ψ i y) = τ i (q y)) → (∀ i x y, A x y → ψ i y ≠ x) →
      ∃ M : Fin k → α ≃ β, (∀ i x, A x (M i x)) ∧ (∀ x, Function.Injective fun i => M i x) ∧ (∀ i, Decomp.IsCircuit ((M i).trans (ψ i))) ∧
        ∀ s, IsSector (a / 2) (B + 1) D F nn n (blk p q (scaled (fun x y => A x y ∧ ∀ i, M i x ≠ y) u) s)

variable {V C : Type} {K T : ℕ}

/-- The digits after `j`. -/
def suf (L : LevelData V K T) (j : Fin T) (x : V) (i : {i : Fin T // j < i}) : ZMod 3 := L.word x i

/-- **Extraction at the decisive transitions**: `Decomp.LevelData.Extraction` for the free arcs of the initial family, from the hypothesis that for
each suffix the free arcs, divided by their degree, form a sector. The exponent `δ` does not depend on the number `T` of transitions. -/
def ExtractionTheorem : Prop :=
  ∀ a B D F : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℕ) (nn : ℕ → ℕ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] (K : ℕ) (L : LevelData V K T) (g : C → ℕ) (σ : C → Equiv.Perm V),
      Family L g σ → ∀ j : Fin T,
      (∀ s, IsSector a B D F nn n (blk (fun x : L.Out j => suf L j x) (fun y : L.In j => suf L j y)
        (scaled (fun x y => L.FreeArc g σ j x y) (Nat.card {c // (j : ℕ) ≤ g c})) s)) →
      (Nat.card {c // (j : ℕ) ≤ g c} : ℝ) * (n : ℝ) ^ (-δ) ≤ Nat.card {c // (j : ℕ) < g c} → 0 < Nat.card {c // (j : ℕ) < g c} →
      L.Extraction g j (L.FreeArc g σ j)

/-- One part (`I = J = V`) or two parts. -/
def Shape [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) : Prop :=
  (I = univ ∧ J = univ) ∨ (J = Iᶜ ∧ ∀ x y, G.Adj x y → (x ∈ I ↔ y ∈ J))

/-- The block `I × J` of a graph, divided by `u`. -/
def hostBlk (G : SimpleGraph V) (u : ℕ) (I J : Finset V) (x : I) (y : J) : ℝ := scaled (fun x y => G.Adj x y) u (x : V) (y : V)

/-- **Removing Hamilton cycles from a graph** (Corollary 5.10 of the article), with the parity of the degree. The `u₀`-regular graph `G` is the union of a
perfect matching `P` if `u₀` is odd, of `k` Hamilton circuits, and of a `2 q`-regular graph `R`; these parts are disjoint. -/
def HostPeeling : Prop :=
  ∀ a B D F : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → ∃ δ : ℝ, 0 < δ ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (I J : Finset V) (u₀ q k : ℕ), Shape G I J → IsRegular G u₀ →
      IsSector a B D F nn n (hostBlk G u₀ I J) → u₀ = 2 * q + 2 * k + u₀ % 2 → 0 < q → (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ 2 * q →
      ∃ (σ : Fin k → Equiv.Perm V) (P R : SimpleGraph V), (∀ i, Decomp.IsCircuit (σ i)) ∧ (Odd u₀ → IsPerfectMatching P) ∧
        (Even u₀ → P = ⊥) ∧ IsRegular R (2 * q) ∧
        (∀ x y, G.Adj x y ↔ (∃ i, σ i x = y ∨ σ i y = x) ∨ P.Adj x y ∨ R.Adj x y) ∧
        (∀ i j x y, (σ i x = y ∨ σ i y = x) → (σ j x = y ∨ σ j y = x) → i = j) ∧
        (∀ i x y, (σ i x = y ∨ σ i y = x) → ¬ P.Adj x y ∧ ¬ R.Adj x y) ∧ (∀ x y, P.Adj x y → ¬ R.Adj x y) ∧
        IsSector (a / 2) (B + 1) D F nn n (hostBlk R (2 * q) I J)

end

end Decomp.Extract
