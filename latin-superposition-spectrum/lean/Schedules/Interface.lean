module

public import Schedules.Statement
public import Schedules.Host

/-!
# Interface between the lots E (finite martingales), F (assembly of theorem 1), G and H (the process estimates)

Every `def ... : Prop` below is a statement to be proved by one lot and used as a hypothesis by another.
Do not change them without telling the other lots.

* lot E proves `MartingaleCLT`, `AzumaBound`, `LinearRecursion` (no other file needed than this one);
* lots G, H use them and prove `Proposition12`;
* lot F proves `Proposition12 → TheoremNormal`.

All laws are finite sums: a process is a kernel on histories (lists), and the expectation is computed step by step.
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter
open scoped Topology

/-! ## Finite processes -/

/-- A process with values in `α`: `p h a` is the probability that `a` follows the history `h`. -/
structure Kern (α : Type) [Fintype α] where
  p : List α → α → ℝ
  nonneg : ∀ h a, 0 ≤ p h a
  sum_one : ∀ h, ∑ a, p h a = 1

namespace Kern

variable {α : Type} [Fintype α] (K : Kern α)

/-- `E n f h`: the expectation of `f` after `n` more steps from the history `h`. -/
def E {F : Type*} [AddCommMonoid F] [Module ℝ F] : ℕ → (List α → F) → List α → F
  | 0, f, h => f h
  | n + 1, f, h => ∑ a, K.p h a • E n f (h ++ [a])

open scoped Classical in
/-- The probability of an event about the first `n` values. -/
noncomputable def pr (n : ℕ) (P : List α → Prop) : ℝ := K.E n (fun h => if P h then (1 : ℝ) else 0) []

/-- Conditional mean of a function of the next value. -/
def mean (f : α → ℝ) (h : List α) : ℝ := ∑ a, K.p h a * f a

end Kern

/-- `Σ_{t < |h|} ξ(history before t, value at t)`. -/
def pathSum {α : Type} (ξ : List α → α → ℝ) (h : List α) : ℝ := ∑ t : Fin h.length, ξ (h.take t) (h.get t)

/-! ## Lot E: three facts on finite processes -/

/-- Martingale central limit theorem, triangular array, in characteristic functions: centred increments, the sum of the
conditional variances tends to `v` in `L^1` and the sum of the conditional fourth moments to zero. -/
def MartingaleCLT : Prop :=
  ∀ (α : ℕ → Type) [∀ n, Fintype (α n)] (K : ∀ n, Kern (α n)) (T : ℕ → ℕ) (ξ : ∀ n, List (α n) → α n → ℝ)
    (v : ℝ), 0 ≤ v →
    (∀ n h, h.length < T n → (K n).mean (ξ n h) h = 0) →
    Tendsto (fun n => (K n).E (T n)
      (fun h => |(∑ t ∈ range (T n), (K n).mean (fun a => ξ n (h.take t) a ^ 2) (h.take t)) - v|) []) atTop (𝓝 0) →
    Tendsto (fun n => (K n).E (T n)
      (fun h => ∑ t ∈ range (T n), (K n).mean (fun a => ξ n (h.take t) a ^ 4) (h.take t)) []) atTop (𝓝 0) →
    ∀ u : ℝ, Tendsto (fun n => (K n).E (T n) (fun h => Complex.exp (Complex.I * (u * pathSum (ξ n) h : ℝ))) [])
      atTop (𝓝 (Complex.exp (-((u ^ 2 * v / 2 : ℝ) : ℂ))))

/-- Azuma-Hoeffding for centred increments bounded by `c`. -/
def AzumaBound : Prop :=
  ∀ (α : Type) [Fintype α] (K : Kern α) (T : ℕ) (ξ : List α → α → ℝ) (c x : ℝ), 0 < c → 0 ≤ x →
    (∀ h, h.length < T → K.mean (ξ h) h = 0) →
    (∀ h a, h.length < T → K.p h a ≠ 0 → |ξ h a| ≤ c) →
    K.pr T (fun h => x ≤ |pathSum ξ h|) ≤ 2 * Real.exp (-x ^ 2 / (2 * T * c ^ 2))

/-- Lemma 7 of the paper: linear recursions with small errors. `good h` is the regularity event at the history `h`. -/
def LinearRecursion : Prop :=
  ∀ (α : Type) [Fintype α] (K : Kern α) (T : ℕ) (Z : List α → ℝ) (lam d z : ℕ → ℝ) (ε : List α → ℝ)
    (good : List α → Prop) [DecidablePred good] (B Lam eps var : ℝ),
    (∀ t < T, 0 ≤ lam t ∧ lam t ≤ 1 / 2) → ∑ t ∈ range T, lam t ≤ Lam →
    (∀ h, h.length ≤ T → |Z h| ≤ B) → (∀ t ≤ T, |z t| ≤ B) → z 0 = Z [] →
    (∀ t < T, z (t + 1) = (1 - lam t) * z t + d t) →
    (∀ h, h.length < T → good h →
      K.mean (fun a => Z (h ++ [a])) h = (1 - lam h.length) * Z h + d h.length + ε h) →
    (∀ t < T, K.E t (fun h => if good h then |ε h| else 0) [] ≤ eps) →
    (∀ t < T, K.E t (fun h => if good h then
      K.mean (fun a => (Z (h ++ [a]) - K.mean (fun b => Z (h ++ [b])) h) ^ 2) h else 0) [] ≤ var) →
    ∀ t ≤ T, K.E t (fun h => |Z h - z t|) [] ≤
      Real.exp (2 * Lam) * (t * eps + Real.sqrt (t * var)) +
        2 * B * K.pr t (fun h => ∃ s < t, ¬ good (h.take s))

/-! ## The sequential process `Q` -/

/-- The host after the rounds `h`: the pairs not yet matched. -/
def hostGraph {N : ℕ} (h : List (Perm (Fin N))) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ∀ σ ∈ h, σ u ≠ v ∧ σ v ≠ u
  symm := ⟨fun _ _ huv => ⟨huv.1.symm, fun σ hσ => (huv.2 σ hσ).symm⟩⟩
  loopless := ⟨fun _ huu => huu.1 rfl⟩

instance {N : ℕ} (h : List (Perm (Fin N))) : DecidableRel (hostGraph h).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ∀ σ ∈ h, σ u ≠ v ∧ σ v ≠ u))

/-- The perfect matchings available after the rounds `h`. -/
def nextSet {N : ℕ} (h : List (Perm (Fin N))) : Finset (Perm (Fin N)) := pm (hostGraph h) univ

/-- `Q`: the next round is uniform among the available matchings (the identity if there is none). -/
noncomputable def qKern (N : ℕ) : Kern (Perm (Fin N)) where
  p h a := if (nextSet h).Nonempty then (if a ∈ nextSet h then ((nextSet h).card : ℝ)⁻¹ else 0)
    else (if a = 1 then 1 else 0)
  nonneg h a := by split_ifs <;> positivity
  sum_one h := by
    by_cases hne : (nextSet h).Nonempty
    · simp only [if_pos hne]
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (by exact_mod_cast (card_pos.2 hne).ne')]
    · simp only [if_neg hne]
      rw [sum_ite_eq' univ (1 : Perm (Fin N)) (fun _ => (1 : ℝ)), if_pos (mem_univ _)]

/-! ## Proposition 12, the only thing lot F needs from lots G and H -/

/-- First round of the block `a` (rounds are numbered from `0`). -/
def blockStart {l : ℕ} (ℓ : Fin l → ℕ) (a : Fin l) : ℕ := ∑ b ∈ Iio a, ℓ b

/-- `S_ab`: bichromatic 4-cycles with one colour in block `a` and one in block `b` (each pair once). -/
def blockStat {N l : ℕ} (h : List (Perm (Fin N))) (ℓ : Fin l → ℕ) (a b : Fin l) : ℕ :=
  ∑ i ∈ range (ℓ a), ∑ k ∈ range (ℓ b),
    if a < b ∨ i < k then fourCycles (h.getD (blockStart ℓ a + i) 1) (h.getD (blockStart ℓ b + k) 1) else 0

/-- Variance of the limit of `(S_ab - c_ab) / N`. -/
noncomputable def blockVar {l : ℕ} (x : Fin l → ℝ) (a b : Fin l) : ℝ := if a = b then x a ^ 2 / 8 else x a * x b / 4

/-- Main term of the centring `c_ab`. -/
noncomputable def blockMain {l : ℕ} (N : ℕ) (ℓ : Fin l → ℕ) (a b : Fin l) : ℝ :=
  (1 + 2 / N) * (if a = b then (ℓ a : ℝ) * ((ℓ a : ℝ) - 1) / 8 else (ℓ a : ℝ) * ℓ b / 4)

/-- **Proposition 12**: under `Q`, the normalised block counts of blocks placed at the beginning (at most `N / 1000`
rounds in all) tend jointly to independent centred Gaussians, and the centrings are explicit up to
`C ℓ_a ℓ_b T / N^2 + o(N)`. Here `N = 2n` and only the pairs `a ≤ b` matter. -/
def Proposition12 : Prop :=
  ∃ C : ℝ, ∀ (l : ℕ) (x : Fin l → ℝ) (ℓ : ℕ → Fin l → ℕ), (∀ a, 0 < x a) →
    (∀ n, 1000 * ∑ a, ℓ n a ≤ 2 * n) →
    (∀ a, Tendsto (fun n => (ℓ n a : ℝ) / (2 * n : ℕ)) atTop (𝓝 (x a))) →
    ∃ c : ℕ → Fin l → Fin l → ℝ,
      (∀ lam : Fin l → Fin l → ℝ,
        Tendsto (fun n => (qKern (2 * n)).E (∑ a, ℓ n a)
          (fun h => Complex.exp (Complex.I * ((∑ a, ∑ b ∈ Ici a,
            lam a b * (((blockStat h (ℓ n) a b : ℝ) - c n a b) / (2 * n : ℕ))) : ℝ))) [])
          atTop (𝓝 (Complex.exp (-(((∑ a, ∑ b ∈ Ici a, lam a b ^ 2 * blockVar x a b) / 2 : ℝ) : ℂ))))) ∧
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin l, a ≤ b →
        |c n a b - blockMain (2 * n) (ℓ n) a b| ≤
          C * ((ℓ n a : ℝ) * ℓ n b * (∑ a', ℓ n a' : ℕ) / (2 * n : ℕ) ^ 2) + ε * (2 * n : ℕ)

end Schedules
