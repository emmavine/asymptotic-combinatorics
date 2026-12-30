module

public import Decomp.Sector.Basic
public import Decomp.Sector.Flow

@[expose] public section

/-!
# Simultaneous sparsification and rounding: statements

These are forms of Theorem 7.1, Lemma 7.2, Corollary 7.3, Lemma 5.6 and Lemma 7.4 of the article. The statements are `Prop`s; the
theorems are in `Decomp/Thin/Main.lean` and `Decomp/Round`.
-/

namespace Decomp.Thin

open Finset Realization Realization.Slicing Decomp.Sector

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

open Classical in
/-- The `0-1` matrix of a set of entries. -/
def ones (A : α → β → Prop) (x : α) (y : β) : ℝ := if A x y then 1 else 0

/-- The set `A` of entries, divided by `g`. -/
def scaled (A : α → β → Prop) (g : ℝ) (x : α) (y : β) : ℝ := ones A x y / g

/-- **What the sparsification gives in one sector** `Y`, for the set `A` of the chosen entries and `R = A / g`. -/
structure Sparse (K a' B' D F' : ℝ) (nn : ℕ → ℕ) (n : ℕ) (g : ℝ) (Y : α → β → ℝ) (A : α → β → Prop) : Prop where
  /-- the chosen entries are in the support -/
  sub : ∀ x y, A x y → Y x y ≠ 0
  row : ∀ x, |∑ y, scaled A g x y - 1| ≤ g ^ (-(1 / 4) : ℝ)
  col : ∀ y, |∑ x, scaled A g x y - 1| ≤ g ^ (-(1 / 4) : ℝ)
  /-- the additive estimate in the operator norm -/
  norm : LocalNormLE (fun x y => scaled A g x y - Y x y) univ univ (16 * g ^ (-(1 / 8) : ℝ))
  /-- the relative comparison of the energies -/
  energy : ∀ f, |En (scaled A g) f - En Y f| ≤ 40 * g ^ (-(1 / 8) : ℝ) * En Y f
  /-- the defect of the degrees on every set of places -/
  cuts : ∀ U : Finset (α ⊕ β), |∑ x, ind U x * dv (fun x y => scaled A g x y - Y x y) x| ≤ K * g ^ (-(1 / 4) : ℝ) * En Y (ind U)
  /-- the sector on the chosen entries, with the same threshold function -/
  sector : ∃ Y' : α → β → ℝ, (∀ x y, |Y' x y - scaled A g x y| ≤ K * g ^ (-(1 / 4) : ℝ) * scaled A g x y) ∧
    IsSector a' B' D F' nn n Y' ∧ ∀ f, En Y f ≤ 2 * En Y' f

/-- **Simultaneous sparsification** (Theorem 7.1 of the article). At most `n ^ c` sectors `Y k`, a real number `g k` for each; the entries of all the
sectors are divided into classes, a class contains at most `n ^ c` positive entries of each sector, and its total weight `∑ g Y` is at
most one. One can choose at most one entry in each class such that `Sparse` holds in every sector. -/
def Sparsification : Prop :=
  ∀ a B D F : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → ∃ K : ℝ, 0 < K ∧ ∀ γ c : ℝ, 0 < γ → 0 ≤ c → ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (α β : κ → Type) [∀ k, Fintype (α k)] [∀ k, Fintype (β k)] [∀ k, DecidableEq (α k)]
      [∀ k, DecidableEq (β k)] (Y : ∀ k, α k → β k → ℝ) (g : κ → ℝ) (Q : Type) [Fintype Q] [DecidableEq Q] (cls : ∀ k, α k → β k → Q),
      (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ c → (∀ k, IsSector a B D F nn n (Y k)) → (∀ k, (n : ℝ) ^ γ ≤ g k) → (∀ k, g k ≤ (n : ℝ) ^ F) →
      (∀ k q, (#(univ.filter fun e : α k × β k => Y k e.1 e.2 ≠ 0 ∧ cls k e.1 e.2 = q) : ℝ) ≤ (n : ℝ) ^ c) →
      (∀ q, ∑ k, ∑ x, ∑ y, (if cls k x y = q then g k * Y k x y else 0) ≤ 1) →
      ∃ A : ∀ k, α k → β k → Prop,
        (∀ k x y k' x' y', A k x y → A k' x' y' → cls k x y = cls k' x' y' →
          (⟨k, (x, y)⟩ : Σ k, α k × β k) = ⟨k', (x', y')⟩) ∧
        ∀ k, Sparse K (min (a / 2) (γ / 16)) (B + 1) D (F + 1) nn n (g k) (Y k) (A k)

/-- **Regular subgraph with prescribed edges** (Lemma 7.2 of the article). The entries of `F` are at most `1/3`, its row and column sums are integers. -/
def IntegralSubgraph : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (M : α → β → ℝ) (r : α → ℕ) (c : β → ℕ) (E : α → β → Prop) (η : ℝ),
    (∀ x y, 0 ≤ M x y) → (∀ x y, M x y ≤ 1 / 3) → (∀ x, ∑ y, M x y = r x) → (∀ y, ∑ x, M x y = c y) → 0 ≤ η → η ≤ 1 / 4 →
    (∀ f, En (ones E) f ≤ η * En M f) →
    ∃ G : α → β → Prop, (∀ x y, E x y → G x y) ∧ (∀ x y, G x y → M x y ≠ 0 ∨ E x y) ∧ (∀ x, ∑ y, ones G x y = r x) ∧
      ∀ y, ∑ x, ones G x y = c y

/-- **Regular sector** (Corollary 7.3 of the article). -/
def RegularSector : Prop :=
  ∀ a B D F γ ζ : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → 0 < γ → 0 < ζ → ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α] (Y : α → β → ℝ) (h : ℕ), IsSector a B D F nn n Y →
      (n : ℝ) ^ γ ≤ h → (∀ x y, h * Y x y ≤ (n : ℝ) ^ (-ζ)) →
      ∃ G : α → β → Prop, (∀ x y, G x y → Y x y ≠ 0) ∧ (∀ x, ∑ y, ones G x y = h) ∧ (∀ y, ∑ x, ones G x y = h) ∧
        IsSector (min (a / 2) (min (γ / 32) (ζ / 8))) (B + 1) D F nn n (scaled G h) ∧ ∀ f, En Y f ≤ 2 * En (scaled G h) f

/-- **Removal of few places** (Lemma 5.6 of the article): at most `n ^ θ` rows and as many columns; a sector on the remaining rectangle. -/
def Removal : Prop :=
  ∀ a B D F θ : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → 0 ≤ θ → θ < a → ∃ K : ℝ, 0 < K ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (Y : α → β → ℝ) (S : Finset α) (T : Finset β),
      IsSector a B D F nn n Y → #S = #T → (#S : ℝ) ≤ (n : ℝ) ^ θ →
      ∃ Y' : {x // x ∉ S} → {y // y ∉ T} → ℝ, (∀ x y, |Y' x y - Y x y| ≤ K * (n : ℝ) ^ (θ - a) * Y x y) ∧
        IsSector (a / 2) (B + 1) D (F + 1) nn n Y' ∧
        ∀ f : α ⊕ β → ℝ, (∀ x ∈ S, f (.inl x) = 0) → (∀ y ∈ T, f (.inr y) = 0) → ∑ x, f x = 0 →
          En Y f ≤ 2 * En Y' (Sum.elim (fun x => f (.inl x)) fun y => f (.inr y))

/-- **Boundary of a short level** (Lemma 7.4 of the article): `t` columns are removed, `S` is a set of `h t` rows. -/
def ShortLevel : Prop :=
  ∀ a B D F : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (Y : α → β → ℝ) (h t : ℕ) (E : α → β → Prop),
      IsSector a B D F nn n Y → 2 ≤ h → (t : ℝ) ≤ (n : ℝ) ^ (a / 4) → (∀ x y, h * Y x y ≤ 1 / 6) → (∀ x y, E x y → Y x y ≠ 0) →
      (∀ f, En (ones E) f ≤ h / 20 * En Y f) →
      (∀ (T : Finset β) (S : Finset α), #T = t → #S = h * t → ∃ G : α → β → Prop, (∀ x y, G x y → Y x y ≠ 0 ∧ y ∉ T) ∧
        (∀ x y, E x y → y ∉ T → G x y) ∧ (∀ y ∉ T, ∑ x, ones G x y = h) ∧ (∀ x ∉ S, ∑ y, ones G x y = h) ∧
        ∀ x ∈ S, ∑ y, ones G x y = h - 1) ∧
      (∀ (T : Finset α) (S : Finset β), #T = t → #S = h * t → ∃ G : α → β → Prop, (∀ x y, G x y → Y x y ≠ 0 ∧ x ∉ T) ∧
        (∀ x y, E x y → x ∉ T → G x y) ∧ (∀ x ∉ T, ∑ y, ones G x y = h) ∧ (∀ y ∉ S, ∑ x, ones G x y = h) ∧
        ∀ y ∈ S, ∑ x, ones G x y = h - 1) ∧
      ∀ (S : Finset α) (T : Finset β), #S = t → #T = t → ∃ G : α → β → Prop, (∀ x y, G x y → Y x y ≠ 0 ∧ x ∉ S ∧ y ∉ T) ∧
        (∀ x y, E x y → x ∉ S → y ∉ T → G x y) ∧ (∀ x ∉ S, ∑ y, ones G x y = h) ∧ ∀ y ∉ T, ∑ x, ones G x y = h

end

end Decomp.Thin
