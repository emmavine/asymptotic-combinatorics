module

public import DenseHost.Defs
public import OneFactorizations.SmallBlocks.SmallBlock
public import OneFactorizations.GaussEstimate.Tail

@[expose] public section

/-!
# Intermediate statements

The main steps of the proof, as named propositions. They are proved in the modules which follow; none of them is
assumed by the final theorems.
-/

namespace DenseHost

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

/-- "For all hosts, uniformly": the quantifiers of the statement. -/
def Uniformly (P : ℝ → ℝ → ∀ n g : ℕ, SimpleGraph (Fin (2 * n)) → Prop) : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))),
    IsHost c₀ δ G g → P c₀ δ n g G

/-! ## Section 4 -/

/-- Lemma 4.1 (zero-free disc and truncated logarithm), for every norm exponent `ρ` and all degrees `≥ N^κ/2`.
The library has it for `ρ = 1/3` and degrees `≥ N^(1/200)` (`ClusterExpansion.stepZeroFree`, `MeanBound.zeroFreeAt2_of_disc`). -/
def Section4a : Prop :=
  ∀ κ ρ : ℝ, 0 < κ → κ ≤ 1 / 3 → 0 < ρ → ρ ≤ 1 / 3 → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j : ℕ,
    ((2 * n : ℕ) : ℝ) ^ κ / 2 ≤ j → j ≤ dg n → ∀ H ∈ regs (2 * n) j,
      opNorm (centred H j) ≤ 3 * (j : ℝ) ^ (-ρ) → 0 < Z H ∧
        |Real.log (Z H) - (Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) + Ptaylor L n j H)| ≤
          C * (((2 * n : ℕ) : ℝ) ^ 4)⁻¹

/-- Lemma 4.2 (shape of `Λ`): `Λ_H = N Q_N(1/j, h(H))` with a polynomial `Q_N` of bounded degree and coefficients bounded
in `N`, not depending on `j`. The library has a weaker form with coefficients depending on `j` (`Cumulants.templates`). -/
def Section4b : Prop :=
  ∀ L : ℕ, ∃ (S : Finset (Option (Motif L) →₀ ℕ)) (C : ℝ) (a : ℕ → (Option (Motif L) →₀ ℕ) → ℝ),
    (∀ n s, |a n s| ≤ C) ∧ ∀ᶠ n in atTop, ∀ j, 1 ≤ j → j ≤ dg n → ∀ H ∈ regs (2 * n) j,
      Ptaylor L n j H = (2 * n : ℕ) * ∑ s ∈ S, a n s *
        ((1 / (j : ℝ)) ^ s none * ∏ F : Motif L, (Tm F.1.2 j H / (2 * n : ℕ)) ^ s (some F))

/-! ## Sections 5 and 6 -/

/-- Proposition 5.1: the three counts `C_k`, `N_k`, `S_k` in a dense host; `p = g/N` and `I_k = E (per X)^N`. -/
def Section5 : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∀ ε > (0 : ℝ), ∃ n₀ k₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ)
    (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g → ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ 2 * ((2 * n : ℕ) : ℝ) ^ (δ / 10 ^ 6) →
      let p : ℝ := g / (2 * n : ℕ)
      |(tuples G k : ℝ) / (((matchings (2 * n)).card : ℝ) ^ k * p ^ (n * k) *
          Real.exp (k / 4 + k / (2 * p) - k ^ 2 / (4 * p))) - 1| ≤ ε ∧
      |((factors G k).card : ℝ) / (((2 * n * k - 1).doubleFactorial : ℝ) / (k.factorial : ℝ) ^ (2 * n) * p ^ (n * k) *
          Real.exp (1 / 4 + 1 / (4 * p) - (k - 1) ^ 2 / (4 * p))) - 1| ≤ ε ∧
      (k₀ ≤ k → |(∑ F ∈ factors G k, (Col k F : ℝ) ^ 2) / (Ik (2 * n) k * p ^ (n * k) *
          Real.exp (k / (2 * p) - k ^ 2 / (4 * p))) - 1| ≤ ε)

/-- Proposition 6.1 and its consequences: in the host, `E f_b = 1 + o(1)`, `E f_b² = 1 + o(1)`, and the number of
`b`-tuples is `(1 + o(1)) P_b N_b`. -/
def Section6 : Prop :=
  ∀ ε > (0 : ℝ), Uniformly fun _ δ n g G =>
    0 < (factors G (blk δ n)).card ∧
    |Enu G (blk δ n) (ff (2 * n) (blk δ n)) - 1| ≤ ε ∧
    |Enu G (blk δ n) (fun F => ff (2 * n) (blk δ n) F ^ 2) - 1| ≤ ε

/-- Section 6 from Section 5 and the small blocks of the complete graph. -/
def Step6 : Prop := Section5 → SmallBlock → Section6

/-! ## Sections 7 and 8 -/

/-- Proposition 8.1: `E_{ν_j} exp (K j^(1+ω) Δ) ≤ C_K` for `j₀(K) ≤ j ≤ g`. -/
def Section8 : Prop :=
  ∀ L : ℕ, ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∃ ω > (0 : ℝ), ∀ K : ℝ, ∃ C : ℝ, ∃ j₀ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g → ∀ j, j₀ ≤ j → j ≤ g →
      Enu G j (fun H => Real.exp (K * (j : ℝ) ^ (1 + ω) * Dev L G g j H)) ≤ C

/-! ## Section 9 -/

/-- Lemmas 9.1, 9.2 and 9.5, for a common choice of the exponent `ρ` and of the order `L`:
(1) small deviations of the subgraph counts give a small norm;
(2) the union of `j` random colours of a fixed factorization has a small norm;
(3) `|log (Z(H)/r_j)| ≤ ε_j + C Δ(H)` when the norm is small, with `∑ ε_j → 0`. -/
def Section9 : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∃ ρ > (0 : ℝ), ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧
    (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g → ∀ j, blk δ n ≤ j → j ≤ g →
      ∀ H ∈ factors G j, Dev L G g j H ≤ 1 / j → opNorm (centred H j) ≤ (j : ℝ) ^ (-ρ)) ∧
    (∀ K : ℕ, ∃ C' : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g →
      ∀ F : Fin g → Perm (Fin (2 * n)), IsPartial F → colourGraph F = G → ∀ j, blk δ n ≤ j → j ≤ g →
        avgSub j F (fun H => if opNorm (centred H j) ≤ 2 * (j : ℝ) ^ (-ρ) then 0 else 1) ≤
          C' * (((2 * n : ℕ) : ℝ) ^ K)⁻¹) ∧
    (∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g →
      ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ ∑ j ∈ Icc (blk δ n) g, e j ≤ ε ∧
        ∀ j, blk δ n ≤ j → j ≤ g → ∀ H ∈ factors G j, opNorm (centred H j) ≤ 3 * (j : ℝ) ^ (-ρ) →
          0 < Z H ∧ |Real.log (Z H / rref n g G j)| ≤ e j + C * Dev L G g j H)

/-- Section 9 uses the section on the polynomial, and the concentration on the complete graph from degree `N^κ` on
(Proposition 9.3), which is part of this step. -/
def Step9 : Prop := Section4a → Section4b → Section9

/-! ## Section 10 -/

/-- Proposition 10.2: `∑_{b ≤ j ≤ g} (E_{ν_j} |Z/z*_j - 1| + |z*_j/r_j - 1|) → 0`, `z*_j = E_{ν_j} Z`. -/
def Section10 : Prop :=
  ∀ ε > (0 : ℝ), Uniformly fun _ δ n g G =>
    (∀ j ≤ g, 0 < (factors G j).card) ∧
    ∑ j ∈ Icc (blk δ n) g,
      (Enu G j (fun H => |(Z H : ℝ) / Enu G j (fun H => (Z H : ℝ)) - 1|) +
        |Enu G j (fun H => (Z H : ℝ)) / rref n g G j - 1|) ≤ ε

/-! ## Section 11 -/

/-- `R_* = P_g e^((g-1)γ)`. -/
def Rstar (n g : ℕ) (G : SimpleGraph (Fin (2 * n))) : ℝ := Pz (2 * n) g * Real.exp ((g - 1 : ℕ) * gam n g G)

/-- The lower bound of Section 11. -/
def LowerHost : Prop :=
  ∀ ε > (0 : ℝ), Uniformly fun _ _ n g G => 1 - ε ≤ (Col g G : ℝ) / Rstar n g G

/-- The upper bound of Section 11. -/
def UpperHost : Prop :=
  ∀ ε > (0 : ℝ), Uniformly fun _ _ n g G => (Col g G : ℝ) / Rstar n g G ≤ 1 + ε

def Step11Lower : Prop := Section6 → Section9 → Section10 → LowerHost
def Step11Upper : Prop := Section5 → Section6 → Section8 → Section9 → Section10 → LowerHost → UpperHost

/-! ## Sections 12 and 13 -/

/-- Lemma 13.2: the expansion of `log z_j` for `j ≥ c₀ N`. The library has it for `j ≥ N/2` (`DenseExpansion`). -/
def Section13 : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j : ℕ, c₀ * (2 * n : ℕ) ≤ (j : ℝ) → j ≤ dg n →
    let p := pdens n j
    let a := (1 - p) / p
    |Real.log (zbar (2 * n) j) -
        (Real.log (((matchings (2 * n)).card : ℝ) * p ^ n) + a / 4 +
          (5 * a + a ^ 2) / (12 * (2 * n : ℕ)))| ≤ ε / (2 * n : ℕ)

/-- Part (iii) from parts (i) and (ii), the expansion of `z_j` and the product `P_d` of the complete graph. -/
def Step13 : Prop := PartI → PartII → Section13 → ProductAsymptotic → PartIII

/-! ## The bounds give part (i) -/

lemma Pz_pos' {n g : ℕ} (hn : 0 < n) (hg : g ≤ 2 * n - 1) : 0 < Pz (2 * n) g := Pz_pos hn hg

/-- A host with `N` large has degree between `1` and `N - 1`. -/
lemma host_degree {c₀ δ : ℝ} (hc : 0 < c₀) {n g : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin (2 * n))}
    (h : IsHost c₀ δ G g) : 1 ≤ g ∧ g ≤ 2 * n - 1 := by
  constructor
  · have h1 := h.dense
    have : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  · have h1 := h.regular ⟨0, by omega⟩
    rw [← h1]
    have h2 : univ.filter (G.Adj ⟨0, by omega⟩) ⊆ univ.erase (⟨0, by omega⟩ : Fin (2 * n)) := by
      intro w hw
      exact mem_erase.2 ⟨((mem_filter.1 hw).2.ne).symm, mem_univ _⟩
    have h3 := card_le_card h2
    rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3

lemma Rstar_pos {n g : ℕ} (hn : 0 < n) (hg : g ≤ 2 * n - 1) (G : SimpleGraph (Fin (2 * n))) : 0 < Rstar n g G :=
  mul_pos (Pz_pos hn hg) (Real.exp_pos _)

/-- If there is a factorization, `R_* = P_g (Z(G)/z_g)^(g-1)`. -/
lemma Rstar_eq {n g : ℕ} (hn : 0 < n) (hg1 : 1 ≤ g) (hg : g ≤ 2 * n - 1) (G : SimpleGraph (Fin (2 * n)))
    (hZ : 0 < Z G) : Rstar n g G = prodPM (2 * n) g * ((numPM G : ℝ) / meanPM (2 * n) g) ^ (g - 1) := by
  unfold Rstar gam
  rw [prodPM_eq, meanPM_eq, numPM_eq, Real.exp_nat_mul, Real.exp_log]
  exact div_pos (by exact_mod_cast hZ) (zbar_pos hn hg1 hg)

/-- A graph with a factorization in `g ≥ 1` matchings has a perfect matching. -/
lemma Z_pos_of_Col {N g : ℕ} (hg : 1 ≤ g) {G : SimpleGraph (Fin N)} (h : 0 < Col g G) : 0 < Z G := by
  obtain ⟨F, hF⟩ := card_pos.1 h
  obtain ⟨-, hp, hc⟩ := mem_filter.1 hF
  exact card_pos.2 ⟨F ⟨0, hg⟩, mem_filter.2 ⟨by simp [matchings, hp.1], fun v => (hc _ _).2 ⟨_, rfl⟩⟩⟩

/-- Part (i) of Theorem A is the conjunction of the two bounds. -/
theorem partI_of_bounds (hl : LowerHost) (hu : UpperHost) : PartI := by
  intro c₀ hc δ hδ hδ' ε hε
  obtain ⟨n₁, h₁⟩ := hl (min ε (1 / 2)) (lt_min hε (by norm_num)) c₀ hc δ hδ hδ'
  obtain ⟨n₂, h₂⟩ := hu ε hε c₀ hc δ hδ hδ'
  refine ⟨max (max n₁ n₂) 1, fun n hn g G hG => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn0 : 0 < n := (le_max_right _ _).trans hn
  obtain ⟨hg1, hg⟩ := host_degree hc hn0 hG
  have a1 := h₁ n hn1 g G hG
  have a2 := h₂ n hn2 g G hG
  dsimp only at a1 a2
  have hR := Rstar_pos hn0 hg G
  have hcol : 0 < Col g G := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_div] at a1
    linarith [min_le_right ε (1 / 2 : ℝ)]
  rw [← Rstar_eq hn0 hg1 hg G (Z_pos_of_Col hg1 hcol), numOrdered_eq, abs_le]
  constructor <;> linarith [min_le_left ε (1 / 2 : ℝ)]

end

end DenseHost
