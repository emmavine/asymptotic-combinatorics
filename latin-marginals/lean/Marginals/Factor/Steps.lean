module

public import Marginals.Factor.Defs

@[expose] public section

/-!
# The steps of the proof, as propositions

Nothing is proved here.  `Assembly.lean` deduces `FactorMainTheorem` from these propositions.  Section numbers refer to
`PROOF_ONE_FACTORIZATIONS.md`.
-/

namespace Marginals.Factor
open Finset Marginals.Full

/-- Section 1. It is enough to reach every linear form up to one third of its size. -/
def Duality : Prop :=
  ∀ (N : ℕ) (w : Edge N → Fin (N - 1) → ℝ), (∀ e c, 0 < w e c) → Admissible w →
    (∀ Y, Admissible Y → (∀ e c, w e c / 2 ≤ Y e c ∧ Y e c ≤ 3 / 2 * w e c) →
      ∀ l : Edge N → Fin (N - 1) → ℝ, ∃ C : OneFactorization N,
        ∑ e, ∑ c, l e c * Y e c - 1 / 3 * ∑ e, ∑ c, |l e c| * Y e c ≤ ∑ e, l e (C.1 e)) → Realizable w

/-- Section 2. Choice of the last `q` of `n` colours, one in each of `q` disjoint blocks of size `b`: no row `i` has more
than `3 / b` of its mass on them, and they carry at most `2 / b` of the total of `G`. -/
def Blocks : Prop :=
  ∀ (n m q b : ℕ), m + q = n → q * b ≤ n → 0 < b → ∀ (ι : Type) [Fintype ι] (Y G : ι → Fin n → ℝ) (ω t : ℝ), 0 < t →
    t * ω ≤ 1 → (Fintype.card ι : ℝ) * Real.exp (-(t / b)) < 1 / 2 → (∀ i c, 0 ≤ Y i c) → (∀ i c, Y i c ≤ ω) →
    (∀ i, ∑ c, Y i c ≤ 1) → (∀ i c, 0 ≤ G i c) →
      ∃ ρ : Equiv.Perm (Fin n), (∀ i, ∑ j with m ≤ j.1, Y i (ρ j) ≤ 3 / b) ∧
        ∑ i, ∑ j with m ≤ j.1, G i (ρ j) ≤ 2 / b * ∑ i, ∑ c, G i c

/-- Section 3. The modified weight is a weight for the first `m` colours. -/
def ShiftedWeight : Prop :=
  ∀ (h : ℕ) (S : Setup) (a₀ ω₀ : ℝ), S.Valid h a₀ ω₀ → ∀ Y : Vtx h → Vtx h → ℕ → ℝ, Base a₀ ω₀ Y →
    (∀ x u, ∑ j ∈ Ico S.m (2 * h - 1), Y x u j ≤ 3 / S.b) → Weight S.P.a S.P.ω S.m S.tgt (shifted Y S.m S.tgt)

/-- Section 5. In a good state there is a law on the free perfect matchings with almost the right marginals. -/
def Draw : Prop :=
  ∀ (h : ℕ) (S : Setup) (a₀ ω₀ : ℝ), S.Valid h a₀ ω₀ → ∀ Y : Vtx h → Vtx h → ℕ → ℝ, Weight S.P.a S.P.ω S.m S.tgt Y →
    ∀ (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ), k < S.m → Good S Y σ k →
      ∃ (f : Vtx h → Vtx h → ℝ) (p : Equiv.Perm (Vtx h) → ℝ), IsDraw S Y σ k (S.P.corr (2 * h) k) f p

/-- Section 4. Linear statistics are supermartingales. -/
def LineStep : Prop :=
  ∀ (h : ℕ) (S : Setup) (a₀ ω₀ : ℝ), S.Valid h a₀ ω₀ → ∀ Y : Vtx h → Vtx h → ℕ → ℝ, Weight S.P.a S.P.ω S.m S.tgt Y →
    ∀ (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ), k < S.m → Good S Y σ k → ∀ f p, IsDraw S Y σ k (S.P.corr (2 * h) k) f p →
      ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ (W : Vtx h → ℝ) (x : Vtx h), (∀ u, 0 ≤ W u) → (∀ u, W u ≤ S.P.ω) →
        lineSum Y S.tgt S.m σ k W x ≤ 3 / 2 →
          ∑ τ, p τ * linePot S Y e (Function.update σ k τ) (k + 1) W x ≤ linePot S Y e σ k W x

/-- Section 4. Codegree statistics are supermartingales. -/
def CodegreeStep : Prop :=
  ∀ (h : ℕ) (S : Setup) (a₀ ω₀ : ℝ), S.Valid h a₀ ω₀ → ∀ Y : Vtx h → Vtx h → ℕ → ℝ, Weight S.P.a S.P.ω S.m S.tgt Y →
    ∀ (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ), k < S.m → Good S Y σ k → ∀ f p, IsDraw S Y σ k (S.P.corr (2 * h) k) f p →
      ∀ b x x', x ≠ x' → ∑ τ, p τ * coPot S Y (Function.update σ k τ) (k + 1) b x x' ≤ coPot S Y σ k b x x'

/-- Section 4. The potential is tiny at the start. -/
def PotentialStart : Prop :=
  ∀ (h : ℕ) (S : Setup) (a₀ ω₀ : ℝ), S.Valid h a₀ ω₀ → ∀ Y : Vtx h → Vtx h → ℕ → ℝ, Weight S.P.a S.P.ω S.m S.tgt Y →
    ∀ σ : ℕ → Equiv.Perm (Vtx h),
      pot S Y σ 0 ≤ 5 * ((2 * h : ℕ) : ℝ) ^ 2 * Real.exp (-(S.P.L * S.P.θ / 2))

/-- Section 4. A state of potential at most `1` is good. -/
def PotentialGood : Prop :=
  ∀ (h : ℕ) (S : Setup) (a₀ ω₀ : ℝ), S.Valid h a₀ ω₀ → ∀ Y : Vtx h → Vtx h → ℕ → ℝ, Weight S.P.a S.P.ω S.m S.tgt Y →
    ∀ (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ), k ≤ S.m → Compatible σ k → pot S Y σ k ≤ 1 → Good S Y σ k

/-- Section 6. The expected value of the linear form decreases very little in one step. -/
def ValueStep : Prop :=
  ∀ (h : ℕ) (S : Setup) (a₀ ω₀ : ℝ), S.Valid h a₀ ω₀ → ∀ Y : Vtx h → Vtx h → ℕ → ℝ, Weight S.P.a S.P.ω S.m S.tgt Y →
    ∀ (l : Vtx h → Vtx h → ℕ → ℝ) (M : ℝ), mass l Y S.m ≤ M → lastCost S l ≤ M →
    ∀ (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ), k < S.m → Good S Y σ k → ∀ f p, IsDraw S Y σ k (S.P.corr (2 * h) k) f p →
      value S l Y σ k - S.P.φ / (2 * h : ℕ) * (∑ x, ∑ u, |l x u k| + 4 / S.P.s * M) ≤
        ∑ τ, p τ * value S l Y (Function.update σ k τ) (k + 1)

/-- Section 6. The value stays in an interval of length `O(N)` times the size of the form. -/
def ValueRange : Prop :=
  ∀ (h : ℕ) (S : Setup) (a₀ ω₀ : ℝ), S.Valid h a₀ ω₀ → ∀ Y : Vtx h → Vtx h → ℕ → ℝ, Weight S.P.a S.P.ω S.m S.tgt Y →
    ∀ (l : Vtx h → Vtx h → ℕ → ℝ) (M : ℝ), (∀ x j, l x x j = 0) → mass l Y S.m ≤ M → lastCost S l ≤ M →
    ∀ (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ), k ≤ S.m →
      value S l Y σ k - value S l Y σ 0 ≤ 2 * (2 * h : ℕ) / S.P.a * M

/-- Section 7. Degrees in the graph left by a good state at time `m`. -/
def EndDegrees : Prop :=
  ∀ (h : ℕ) (S : Setup) (a₀ ω₀ : ℝ), S.Valid h a₀ ω₀ → ∀ Y : Vtx h → Vtx h → ℕ → ℝ, Weight S.P.a S.P.ω S.m S.tgt Y →
    ∀ σ : ℕ → Equiv.Perm (Vtx h), Good S Y σ S.m →
      (∀ x : Vtx h, (univ.filter fun u : Vtx h => u.2 = x.2 ∧ Free σ S.m x u).card ≤ S.Δ) ∧
      ∀ x x' : Vtx h, x.2 = false → x'.2 = false → x ≠ x' →
        S.κ ≤ (univ.filter fun u : Vtx h => u.2 = true ∧ Free σ S.m x u ∧ Free σ S.m x' u).card

/-- Section 7. **Absorption.** The graph of the free edges after `m` colours is `q`-regular, with degree at most `Δ` inside each
side and at least `κ` common neighbours in the side `true` for two vertices of the side `false`.  Then it is a union of `q`
perfect matchings, and a good assignment of the last colours gives at least the mean value.  All the hypotheses are inequalities
between integers. -/
def Absorption : Prop :=
  ∀ (h m q Δ R T κ : ℕ), m + q + 1 = 2 * h → 0 < R → 8 * Δ * R + h * Δ < 2 * T * R → T + Δ + 2 * R < q →
    2 * T + 4 * R + Δ < κ → ∀ σ : ℕ → Equiv.Perm (Vtx h), Compatible σ m →
    (∀ x : Vtx h, (univ.filter fun u : Vtx h => u.2 = x.2 ∧ Free σ m x u).card ≤ Δ) →
    (∀ x x' : Vtx h, x.2 = false → x'.2 = false → x ≠ x' →
      κ ≤ (univ.filter fun u : Vtx h => u.2 = true ∧ Free σ m x u ∧ Free σ m x' u).card) →
    ∀ l : Vtx h → Vtx h → ℕ → ℝ, ∃ σ' : ℕ → Equiv.Perm (Vtx h), (∀ j < m, σ' j = σ j) ∧ Compatible σ' (2 * h - 1) ∧
      ∑ j ∈ Ico m (2 * h - 1), ∑ x, ∑ u, (if Free σ m x u then l x u j else 0) / (q : ℝ) ≤
        ∑ j ∈ Ico m (2 * h - 1), ∑ x, l x (σ' j x) j

/-- Section 1. The constants exist. -/
def Constants : Prop :=
  ∀ a₀ : ℝ, 0 < a₀ → a₀ ≤ 1 / 2 → ∃ κ > (0 : ℝ), ∃ h₀ : ℕ, ∀ h ≥ h₀, ∃ S : Setup, S.Valid h a₀ (κ / Real.log (2 * h : ℕ))

end Marginals.Factor
