module

public import LatinSeq.Glue
public import OneFactorizations.Steps

@[expose] public section

/-!
# The intermediate statements and the final argument

Transposition of `OneFactorizations/Steps.lean`. The intermediate statements are propositions about the objects of
`Defs.lean`; each of them is to be proved in another file. Here: `b → ∞` and the final argument, `K = o(1)`
(`tendsto_Kn_of_results`), from five of them.

Differences with `K_N`: `d = n` and `p = j / n`; the Gaussian estimate and the two blocks are upper bounds only; the
norm bound has a constant `c` (`2` in `ZeroFree`), so that no statement has to be proved twice; `ZeroFree` holds for
every large order `L`. `Results` in `Main.lean` lists them, and `Theorem.lean` proves all of them.
-/

namespace LatinSeq

open Finset Filter Equiv
open scoped Classical Topology

noncomputable section

/-- `p = j / n`. -/
def pdens (n j : ℕ) : ℝ := j / n

/-! ## Patterns -/

/-- A bipartite pattern: a finite set of edges between `v` columns and `w` symbols. -/
abbrev Pat (v w : ℕ) := Finset (Fin v × Fin w)

/-- `(φ, ψ)` maps every edge of `H` to an edge of `G`. -/
def IsCopy {n v w : ℕ} (H : Pat v w) (φ : Fin v ↪ Fin n) (ψ : Fin w ↪ Fin n) (G : Bip n) : Prop :=
  ∀ e ∈ H, G (φ e.1) (ψ e.2)

/-- The number of injective copies of `H` in `G`. -/
def inj {n v w : ℕ} (H : Pat v w) (G : Bip n) : ℝ :=
  ((univ.filter fun f : (Fin v ↪ Fin n) × (Fin w ↪ Fin n) => IsCopy H f.1 f.2 G).card : ℝ)

/-- The number of pairs of edges with a common end. -/
def cherries {v w : ℕ} (H : Pat v w) : ℕ :=
  ∑ x, ((H.filter fun e => e.1 = x).card).choose 2 + ∑ y, ((H.filter fun e => e.2 = y).card).choose 2

/-- `H` contains a cycle `x_0 y_0 x_1 y_1 …` of length `2 m ≥ 4`. -/
def HasCycle {v w : ℕ} (H : Pat v w) : Prop :=
  ∃ m, 2 ≤ m ∧ ∃ (x : Fin m ↪ Fin v) (y : Fin m ↪ Fin w), ∀ t, (x t, y t) ∈ H ∧ (x (finRotate m t), y t) ∈ H

/-- The pattern as a graph on the `v + w` vertices. -/
def Pat.graph {v w : ℕ} (H : Pat v w) : SimpleGraph (Fin v ⊕ Fin w) :=
  SimpleGraph.fromRel fun a b => ∃ e ∈ H, a = Sum.inl e.1 ∧ b = Sum.inr e.2

/-- The number of connected components (isolated vertices included). -/
def comps {v w : ℕ} (H : Pat v w) : ℕ := Nat.card H.graph.ConnectedComponent

/-! ## Graphs of large degree -/

/-- The number of perfect matchings of an `(n - i)`-regular graph, `i` small: `n! exp (-i ± C i (i+1) / n)`. -/
def Avoid : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n i : ℕ, 8 * (i + 1) ≤ n → ∀ G ∈ regs n (n - i),
    Real.exp (-(i : ℝ) - C * (i * (i + 1)) / n) * n.factorial ≤ Z G ∧
      (Z G : ℝ) ≤ Real.exp (-(i : ℝ) + C * (i * (i + 1)) / n) * n.factorial

/-! ## Regular bipartite graphs: norm, moments, prescribed edges, variance of the counts -/

/-- `‖A_G - p J‖_op ≤ τ`. -/
def OpBound (τ : ℝ) (n j : ℕ) (G : Bip n) : Prop :=
  ∀ x : Fin n → ℝ, ∑ u, (∑ v, ((if G u v then 1 else 0) - pdens n j) * x v) ^ 2 ≤ τ ^ 2 * ∑ u, x u ^ 2

/-- The exponential tail of the norm, at all degrees. -/
def NormTailExp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n j : ℕ, 2 ≤ n → j ≤ n → ∀ τ ≥ C,
    Emu n j (fun G => if OpBound τ n j G then 0 else 1) ≤ Real.exp (C * (n * Real.log n) - τ ^ 2 / C)

/-- Centred moments: `|E_{μ_j} ∏_{e ∈ H} (1_e - p)| ≤ C p^|H| j^(-⌈|H|/2⌉)`. -/
def CentredMoments : Prop :=
  ∀ E : ℕ, ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧ ∀ n j : ℕ, A ≤ n → 1 ≤ j → j + 1 ≤ n →
    ∀ H : Finset (Fin n × Fin n), H.card ≤ E →
      |Emu n j fun G => ∏ e ∈ H, ((if G e.1 e.2 then 1 else 0) - pdens n j)| ≤
        C * pdens n j ^ H.card * ((j : ℝ)⁻¹) ^ ((H.card + 1) / 2)

/-- Prescribed edges: `μ_j(H ⊆ G) / p^e = 1 - α (1/j - 1/n) + O_H(j^{-2})` for `b - 1 ≤ j ≤ n`. -/
def InclusionExpansion : Prop :=
  ∀ (v w : ℕ) (H : Pat v w), ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j + 1 → j ≤ n →
    ∀ (φ : Fin v ↪ Fin n) (ψ : Fin w ↪ Fin n),
      |Emu n j (fun G => if IsCopy H φ ψ G then 1 else 0) / pdens n j ^ H.card -
          (1 - (cherries H : ℝ) * (1 / j - 1 / n))| ≤ C * ((j : ℝ) ^ 2)⁻¹

/-- The variance of the number of copies of a pattern with a cycle (`e ≥ v - χ + 1`), for `b - 1 ≤ j ≤ n`. -/
def CountVariance : Prop :=
  ∀ (v w : ℕ) (H : Pat v w), v + w + 1 ≤ H.card + comps H → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n in atTop, ∀ j, bsize n ≤ j + 1 → j ≤ n →
      Emu n j (fun G => (inj H G - Emu n j (inj H)) ^ 2) ≤
        C * ((n : ℝ) ^ comps H * (j : ℝ) ^ H.card / n) ^ 2 * ((j : ℝ)⁻¹) ^ 3

/-- `Y = A_G / p - 1`. -/
def Ymat {n : ℕ} (G : Bip n) (p : ℝ) (u v : Fin n) : ℝ := (if G u v then p⁻¹ else 0) - 1

/-- The norm bound `‖Y/n‖_op ≤ c j^{-1/3}`. -/
def NormBound (c : ℝ) (n j : ℕ) (G : Bip n) : Prop :=
  ∀ x : Fin n → ℝ, ∑ u, (∑ v, Ymat G (pdens n j) u v / n * x v) ^ 2 ≤
    (c * (j : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2

/-- The norm tail for a uniform regular graph, one degree below `b` included. -/
def NormTailRegular : Prop :=
  ∀ c > (0 : ℝ), ∀ K : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j + 1 → j ≤ n →
    Emu n j (fun G => if NormBound c n j G then 0 else 1) ≤ C * ((n : ℝ) ^ K)⁻¹

/-- The norm tail for a uniform set of `j` rows of any Latin square. -/
def NormTailColours : Prop :=
  ∀ c > (0 : ℝ), ∀ K : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ F ∈ facts n n, ∀ j, bsize n ≤ j → j ≤ n →
    avgSub j F (fun G => if NormBound c n j G then 0 else 1) ≤ C * ((n : ℝ) ^ K)⁻¹

/-! ## The polynomial `W` and its Taylor polynomial -/

/-- `W_G(t) = E_σ ∏_c (1 + t Y_{c, σ c})`; `Z G = n! p^n W_G(1)`. -/
def Wpoly {n : ℕ} (G : Bip n) (p : ℝ) : Polynomial ℝ :=
  Polynomial.C ((n.factorial : ℝ)⁻¹) *
    ∑ σ : Perm (Fin n), ∏ c, (1 + Polynomial.C (Ymat G p c (σ c)) * Polynomial.X)

/-- The Taylor polynomial of degree `L` of `log W_G`, evaluated at `1`. -/
def Ptaylor (L n j : ℕ) (G : Bip n) : ℝ :=
  ∑ i ∈ Icc 1 L, iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial

/-- Under the norm bound `‖Y/n‖_op ≤ 2 j^{-1/3}`: no zero on `|t| ≤ j^η`, and the Taylor polynomials of `log W` of
bounded large degree approximate `log W(1)` to `O(n^{-4})`. (`log` is the real logarithm: `W` is real and positive on
`[0,1]`.) -/
def ZeroFree : Prop :=
  ∃ η > (0 : ℝ), ∃ L₀ : ℕ, ∃ C : ℝ, ∀ L ≥ L₀, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
    ∀ G ∈ regs n j, NormBound 2 n j G →
      (∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0) ∧
      |Real.log ((Wpoly G (pdens n j)).eval 1) - Ptaylor L n j G| ≤ C * ((n : ℝ) ^ 4)⁻¹

/-- On `j`-regular graphs the Taylor polynomial is a constant plus a finite combination of injective counts of patterns
containing a cycle, with coefficients `O(n^(1-χ) j^(-e))` (`χ` components, `e` edges). -/
def Templates : Prop :=
  ∀ L : ℕ, ∃ (K : ℕ) (v w : Fin K → ℕ) (H : ∀ i, Pat (v i) (w i)),
    (∀ i, HasCycle (H i)) ∧ (∀ i, v i + w i + 1 ≤ (H i).card + comps (H i)) ∧
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∃ (κ : ℝ) (c : Fin K → ℝ),
      (∀ i, |c i| * (n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card ≤ C * n) ∧
      ∀ G ∈ regs n j, Ptaylor L n j G = κ + ∑ i, c i * inj (H i) G

/-! ## Variance and mean of the number of perfect matchings -/

/-- The relative variance of `Z`. -/
def relVar (n j : ℕ) : ℝ := Emu n j fun G => ((Z G : ℝ) / zbar n j - 1) ^ 2

/-- The variance of the Taylor polynomial, at all degrees. -/
def TaylorVariance : Prop :=
  ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
    Emu n j (fun G => (Ptaylor L n j G - Emu n j (Ptaylor L n j)) ^ 2) ≤ C * ((j : ℝ)⁻¹) ^ 3

/-- Dense degrees `4 j ≥ n`: relative variance and logarithm of the mean. -/
def DenseMain : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, n ≤ 4 * j → j ≤ n →
    relVar n j ≤ C * ((n : ℝ) ^ 3)⁻¹ ∧
    |Real.log (zbar n j) - (Real.log ((n.factorial : ℝ) * pdens n j ^ n) + Emu n j (Ptaylor L n j))| ≤
      C * ((n : ℝ) ^ 3)⁻¹

/-- The upper bound on the mean at the degrees `4 j < n`. -/
def MeanUpper : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ δ : ℕ → ℕ → ℝ, (∀ n j, 0 ≤ δ n j) ∧
    Tendsto (fun n => ∑ j ∈ (Icc (bsize n) n).filter (fun j => 4 * j < n), δ n j) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → 4 * j < n →
      Real.log (zbar n j) ≤
        Real.log ((n.factorial : ℝ) * pdens n j ^ n) + Emu n j (Ptaylor L n j) + δ n j

/-- Concentration summed over the degrees. -/
def Concentration : Prop :=
  Tendsto (fun n => ∑ j ∈ Icc (bsize n) (n - bsize n), Emu n j fun G => |(Z G : ℝ) / zbar n j - 1|) atTop (𝓝 0)

/-! ## Small blocks -/

/-- Few rows: the number of regular graphs of small degree (upper bound). -/
def SparseUpper : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ 2 * bsize n →
    ((regs n k).card : ℝ) ≤
      (1 + ε) * (((n * k).factorial : ℝ) / (k.factorial : ℝ) ^ (2 * n) * Real.exp (-(((k : ℝ) - 1) ^ 2 / 2)))

/-- The vertices where the permutation of the `k` letters sends `i` to `j`. -/
def cell {n k : ℕ} (π : Fin n → Perm (Fin k)) (i j : Fin k) : Finset (Fin n) := univ.filter fun v => π v i = j

/-- The number of families of bijections `cell π i j → cell ρ i j` (`π` on the columns, `ρ` on the symbols). -/
def gaussW {n k : ℕ} (π ρ : Fin n → Perm (Fin k)) : ℝ :=
  ∏ i, ∏ j, if (cell π i j).card = (cell ρ i j).card then ((cell π i j).card.factorial : ℝ) else 0

/-- `I_k = E |per X|^{2n}`, `X` a `k × k` matrix of independent standard complex Gaussian variables. -/
def Ik (n k : ℕ) : ℝ := ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), gaussW π ρ

/-- The main term of `I_k`. -/
def gaussMain (n k : ℕ) : ℝ :=
  (k.factorial : ℝ) ^ (2 * n) * ((n : ℝ) / (Real.exp 1 * k)) ^ (n * k) *
    (2 * Real.pi * n) ^ ((k : ℝ) - 1 / 2) * (k : ℝ) ^ (-(1 / 2 : ℝ)) *
    (1 - 1 / ((k : ℝ) - 1) ^ 2) ^ (-(((k : ℝ) - 1) ^ 2 / 2))

/-- The sizes of the cells, or of the intersections of two cells, are far from their means. -/
def Atypical (C : ℝ) {n k : ℕ} (π : Fin n → Perm (Fin k)) : Prop :=
  (∃ i j, C * (n : ℝ) ^ (-(1 / 10 : ℝ)) * (n / k) < |((cell π i j).card : ℝ) - n / k|) ∨
  ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧
    C * (n : ℝ) ^ (-(1 / 10 : ℝ)) * (n / (k * (k - 1))) <
      |((cell π i j ∩ cell π i' j').card : ℝ) - n / (k * (k - 1))|

/-- The Gaussian estimate (upper bound), uniformly for `3 ≤ k ≤ 2b`. -/
def GaussUpper : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n → Ik n k ≤ (1 + ε) * gaussMain n k

/-- The atypical families have a negligible weight. -/
def GaussTail : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n →
    ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k),
        (if Atypical C π ∨ Atypical C ρ then gaussW π ρ else 0) ≤
      Real.exp (-((n : ℝ) ^ (1 / 10 : ℝ))) * gaussMain n k

/-- Concentration for few rows: `E_{μ_k} (f_k - 1)^2 → 0` uniformly along `k → ∞`, `k ≤ 2b`. -/
def SmallBlock : Prop :=
  ∀ ε > (0 : ℝ), ∃ k0 : ℕ, ∀ᶠ n in atTop, ∀ k, k0 ≤ k → k ≤ 2 * bsize n →
    Emu n k (fun G => (ff n k G - 1) ^ 2) ≤ ε

/-- Two blocks: `E_Q f_b(H_1) f_b(H_2) ≤ 1 + o(1)`. -/
def TwoBlocksUpper : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    ∑ σ : Fin (bsize n + bsize n) → Perm (Fin n),
      qW σ * ff n (bsize n) (colourGraph (σ ∘ Fin.castAdd (bsize n))) *
        ff n (bsize n) (colourGraph (σ ∘ Fin.natAdd (bsize n))) ≤ 1 + ε

/-! ## Entropy -/

/-- The relative entropy `K` of the first `n - b` rows. -/
def Kn (n : ℕ) : ℝ := Kent n (n - bsize n)

/-- The entropy gain: `E_* log f_b(G_b) ≤ K/2 + o(1)`. -/
def EntropyGain : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    Epre n (n - bsize n) (fun σ => Real.log (ff n (bsize n) (rem σ))) ≤ Kn n / 2 + ε

/-- Comparison of the logarithms, uniformly over the Latin squares `F`. -/
def Comparison : Prop :=
  ∃ (U : Finset Word) (C : ℝ), (∀ w ∈ U, w.Admissible) ∧ 0 ≤ C ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ F ∈ facts n n,
      ∑ j ∈ Ioc (bsize n) n, (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar n j)) ≤
        ε + C / bsize n * ∑ w ∈ U, Xw w F

/-- `E_* X_w ≤ K + O_w(1)`. -/
def XwBound : Prop :=
  ∀ w : Word, w.Admissible → ∃ C : ℝ, ∀ᶠ n in atTop, avgF n n (Xw w) ≤ Kn n + C

/-- The lower bound `Col(K_{n,n}) / P_n ≥ 1 - o(1)`. -/
def LowerBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, 1 - ε ≤ (numLatin n : ℝ) / Pz n n

/-! ## The steps -/

/-- The centred moments: switchings and the exponential norm tail. -/
def StepMoments : Prop := NormTailExp → CentredMoments
/-- Prescribed edges, from the centred moments. -/
def StepInclusion : Prop := CentredMoments → InclusionExpansion
/-- The norm tail of a uniform regular graph, by the trace method. -/
def StepNormRegular : Prop := CentredMoments → NormTailRegular
/-- The variance of the number of copies. -/
def StepCountVariance : Prop := CentredMoments → CountVariance
/-- The variance of the Taylor polynomial. -/
def StepTaylorVariance : Prop := CountVariance → Templates → TaylorVariance
/-- The dense degrees. -/
def StepDense : Prop := NormTailExp → ZeroFree → Templates → TaylorVariance → DenseMain
/-- The upper bound on the mean at the other degrees. -/
def StepMeanUpper : Prop :=
  InclusionExpansion → NormTailRegular → CountVariance → ZeroFree → Templates → TaylorVariance → DenseMain → MeanUpper
/-- Concentration of the number of perfect matchings. -/
def StepConcentration : Prop :=
  NormTailRegular → ZeroFree → TaylorVariance → DenseMain → MeanUpper → Concentration
/-- Concentration for few rows. -/
def StepSmallBlock : Prop := Avoid → GaussUpper → GaussTail → SparseUpper → SmallBlock
/-- Two blocks. -/
def StepTwoBlocks : Prop := Avoid → SmallBlock → TwoBlocksUpper
/-- The entropy gain. -/
def StepGain : Prop := TwoBlocksUpper → EntropyGain
/-- Comparison of the logarithms. -/
def StepComparison : Prop :=
  InclusionExpansion → NormTailRegular → NormTailColours → ZeroFree → Templates → Comparison
/-- The bound on the cyclic word counts. -/
def StepXw : Prop := Avoid → XwBound
/-- The lower bound, along typical paths of the sequential process. -/
def StepLower : Prop := Avoid → SmallBlock → Concentration → LowerBound

/-! ## `b → ∞` -/

theorem tendsto_bsize : Tendsto bsize atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 200)).comp tendsto_natCast_atTop_atTop)

theorem bsize_pos {n : ℕ} (hn : 0 < n) : 0 < bsize n :=
  Nat.floor_pos.2 (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

theorem bsize_le {n : ℕ} (hn : 0 < n) : bsize n ≤ n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine Nat.floor_le_of_le ?_
  conv_rhs => rw [← Real.rpow_one (n : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

/-- `m b ≤ n` for `n` large, `m` fixed. -/
theorem eventually_mul_bsize_le (m : ℕ) : ∀ᶠ n in atTop, m * bsize n ≤ n := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (m : ℝ), eventually_gt_atTop 0] with n hm hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (bsize n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  have hsq : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = n := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have : ((m * bsize n : ℕ) : ℝ) ≤ n := by
    push_cast
    calc (m : ℝ) * bsize n ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul hm hb (Nat.cast_nonneg _) (by positivity)
      _ = n := hsq
  exact_mod_cast this

/-! ## The final argument: `K = o(1)` and `Col ∼ P_n` -/

/-- `K = o(1)` and `Col(K_{n,n}) ∼ P_n` from the four intermediate results. -/
theorem tendsto_Kn_of_results (hlow : LowerBound) (hgain : EntropyGain) (hcomp : Comparison) (hX : XwBound) :
    Tendsto Kn atTop (𝓝 0) ∧ Tendsto (fun n => (numLatin n : ℝ) / Pz n n) atTop (𝓝 1) := by
  obtain ⟨U, C, hU, hC0, hcomp⟩ := hcomp
  have hX' : ∀ w : Word, ∃ c : ℝ, w.Admissible → ∀ᶠ n in atTop, avgF n n (Xw w) ≤ Kn n + c := by
    intro w
    by_cases hw : w.Admissible
    · obtain ⟨c, hc⟩ := hX w hw; exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose c hc using hX'
  set R : ℕ → ℝ := fun n => (numLatin n : ℝ) / Pz n n with hR
  have hRpos : ∀ n, 0 < R n := fun n => div_pos (by exact_mod_cast numLatin_pos n) (Pz_pos le_rfl)
  have hmain : Tendsto Kn atTop (𝓝 0) ∧ Tendsto (fun n => Real.log (R n)) atTop (𝓝 0) := by
    refine OneFactorizations.squeeze_K_L (b := fun n => (bsize n : ℝ)) (C := C) (m := U.card)
      (D := ∑ w ∈ U, c w) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => Kent_nonneg (Nat.sub_le _ _)
    · exact tendsto_natCast_atTop_atTop.comp tendsto_bsize
    · intro ε hε
      have hmin : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
      filter_upwards [hlow _ hmin] with n hn
      have hpos := hRpos n
      have h1 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      have h2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hRn : 1 - min (ε / 2) (1 / 2) ≤ R n := hn
      have hl := Real.one_sub_inv_le_log_of_pos hpos
      have hinv : (R n)⁻¹ ≤ 1 + ε := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith
      linarith
    · intro ε hε
      have hall : ∀ᶠ n in atTop, ∀ w ∈ U, avgF n n (Xw w) ≤ Kn n + c w :=
        (eventually_all_finset U).2 fun w hw => hc w (hU w hw)
      filter_upwards [hgain ε hε, hcomp ε hε, hall, eventually_gt_atTop 0] with n hg hcp hxw hn
      have hbd := bsize_le hn
      set k := n - bsize n with hk
      set m := bsize n with hm
      have hkm : k + m = n := by omega
      have hid := entropy_identity (n := n) (k := k) (b := m) hkm
      -- the sum of the terms of degree `> b`
      have hi : ∀ i : Fin k, Epre n k (fun σ => Real.log (Z (rem (pre σ i)) / zbar n (n - i))) =
          avgF n n (fun F => avgSub (n - i) F (fun G => Real.log (Z G)) - Real.log (zbar n (n - i))) := by
        intro i
        have hz : 0 < zbar n (n - i) := zbar_pos (by have := i.isLt; omega) (by omega)
        have h0 := Epre_rem_eq (n := n) hkm (fun G => Real.log (Z G / zbar n (n - i))) i
        have cast : ∀ (L : ℕ) (_ : L = n) (g : ∀ L, (Fin L → Perm (Fin n)) → ℝ),
            avgF n L (g L) = avgF n n (g n) := by intro L hL g; subst hL; rfl
        rw [h0, cast (k + m) hkm (fun L F => avgSub (k + m - i) F fun G => Real.log (Z G / zbar n (n - i))), hkm]
        unfold avgF
        congr 1
        refine sum_congr rfl fun F hF => ?_
        have hZ : ∀ S ∈ powersetCard (n - i.val) (univ : Finset (Fin n)),
            Real.log (Z (colourGraphOn F S) / zbar n (n - i)) =
              Real.log (Z (colourGraphOn F S)) - Real.log (zbar n (n - i)) := by
          intro S hS
          refine Real.log_div ?_ hz.ne'
          have h0 : 0 < Z (colourGraphOn F S) := by
            refine Z_colourGraphOn_pos F (card_pos.1 ?_)
            rw [(mem_powersetCard.1 hS).2]
            have := i.isLt
            omega
          exact_mod_cast h0.ne'
        have hcard : (powersetCard (n - i.val) (univ : Finset (Fin n))).card ≠ 0 := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          exact (Nat.choose_pos (Nat.sub_le _ _)).ne'
        unfold avgSub
        dsimp only
        rw [sum_congr rfl hZ, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀]
        exact_mod_cast hcard
      have hsum : ∑ i : Fin k, Epre n k (fun σ => Real.log (Z (rem (pre σ i)) / zbar n (n - i))) =
          avgF n n (fun F => ∑ j ∈ Ioc m n,
            (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar n j))) := by
        rw [sum_congr rfl fun i _ => hi i]
        unfold avgF
        rw [← sum_div, sum_comm]
        congr 1
        refine sum_congr rfl fun F _ => ?_
        refine sum_bij (fun i _ => n - i.val) (fun i _ => ?_) (fun a _ b _ h => ?_) (fun j hj => ?_)
          (fun i _ => rfl)
        · have := i.isLt
          exact mem_Ioc.2 ⟨by omega, by omega⟩
        · have := a.isLt
          have := b.isLt
          exact Fin.ext (by omega)
        · rw [mem_Ioc] at hj
          exact ⟨⟨n - j, by omega⟩, mem_univ _, by change n - (n - j) = j; omega⟩
      have hcard : (0 : ℝ) < (facts n n).card := by exact_mod_cast card_facts_pos n
      have hcp' : avgF n n (fun F => ∑ j ∈ Ioc m n,
            (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar n j))) ≤
          ε + C / m * ∑ w ∈ U, avgF n n (Xw w) := by
        unfold avgF
        rw [div_le_iff₀ hcard]
        refine (sum_le_sum hcp).trans_eq ?_
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm, ← sum_div, add_mul, mul_assoc,
          div_mul_cancel₀ _ hcard.ne', mul_comm ε]
      have hXsum : ∑ w ∈ U, avgF n n (Xw w) ≤ U.card * Kn n + ∑ w ∈ U, c w := by
        rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
        exact sum_le_sum fun w hw => hxw w hw
      have hmul := mul_le_mul_of_nonneg_left hXsum (div_nonneg hC0 (Nat.cast_nonneg m) : (0:ℝ) ≤ C / m)
      have hKn : Kent n k = Kn n := rfl
      have hRn : Real.log (numLatin n / Pz n n) = Real.log (R n) := rfl
      rw [hKn, hRn, hsum] at hid
      linarith
  refine ⟨hmain.1, ?_⟩
  have h := (Real.continuous_exp.tendsto 0).comp hmain.2
  rw [Real.exp_zero] at h
  exact h.congr fun n => Real.exp_log (hRpos n)

end

end LatinSeq
