module

public import HamiltonDecompositions.Glue
public import TwoFactorizations.SmallBlockTwin

/-!
# The steps of the proof, as named propositions

Every step of the first written proof is a proposition about the objects of `Defs.lean`. None of them is proved in this file. The
theorem `mainTheorem_of_steps` (file `Skeleton.lean`) deduces the asymptotic formula from them. The steps which do not
depend on the class of the colours are those of the project `twoFactorizations`, used as they are: `SparseCount`,
`GaussIntegral`, `InclusionExpansion`, `NormTailRegular`, `NormTailColours`, `MiddleCount`.

Notation: `N = 2n + 1`, `p = j / n`, the degree is `2j`, `b = ⌊N^(1/200)⌋`, `m = (N-1)!/2 = #(hams N)`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Filter Equiv
open OneFactorizations (regs Emu Ymat Word)
open OneFactorizations.Sequential (inj Cyc)
open OneFactorizations.Common (mOn Om)
open OneFactorizations.Cumulants (cl qm chiG HG)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw pdens NormBound edgePairs profiles Atypical)
open TwoFactorizations.Cell (halfs cellsH GoodM NoDbl Fl)
open scoped Classical Topology

noncomputable section

/-! ## Section 2: small degrees and almost complete graphs -/

/-- The number of Hamilton cycles of `K_N`. -/
def HamCount : Prop := ∀ N, 3 ≤ N → 2 * (hams N).card = (N - 1).factorial

/-- (2.2): `C_k = m^k exp (-k(k-1) + O(k³/N))` tuples of `k` disjoint Hamilton cycles, and
`#(regs N 2k) P_{2k} = C_k exp (O(k³/N))`, uniformly for `1 ≤ k ≤ 2b`. -/
def SmallDegrees : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ 2 * bsize n →
    |Real.log (((facts (2 * n + 1) k).card : ℝ) / ((hams (2 * n + 1)).card : ℝ) ^ k) + k * (k - 1)| ≤
        C * k ^ 3 / (2 * n + 1 : ℕ) ∧
      |Real.log (((regs (2 * n + 1) (2 * k)).card : ℝ) * Pz (2 * n + 1) k / (facts (2 * n + 1) k).card)| ≤
        C * k ^ 3 / (2 * n + 1 : ℕ)

/-! ## The lemma H: two perfect matchings and a random one -/

/-- The perfect matchings of `Fin (2k)`, as involutions without fixed point. -/
def pms (k : ℕ) : Finset (Perm (Fin (2 * k))) := univ.filter fun σ => (∀ v, σ (σ v) = v) ∧ ∀ v, σ v ≠ v

/-- `M ∪ G` is one cycle (of length two if `k = 1`): the graph of `M ∪ G` is connected. -/
def OneCycle {k : ℕ} (M G : Perm (Fin (2 * k))) : Prop :=
  (SimpleGraph.fromRel fun x y => M x = y ∨ G x = y).Connected

/-- `p_k = ∏_{i=2}^k (2i-2)/(2i-1)`, the probability that `M ∪ G` is one cycle. -/
def pH (k : ℕ) : ℝ := ∏ i ∈ Icc 2 k, ((2 * i - 2 : ℝ) / (2 * i - 1))

/-- `R(M₁, M₂) = P(G ∪ M₁ and G ∪ M₂ are cycles) / p_k²`. -/
def RH {k : ℕ} (M₁ M₂ : Perm (Fin (2 * k))) : ℝ :=
  (((pms k).filter fun G => OneCycle M₁ G ∧ OneCycle M₂ G).card : ℝ) / (pms k).card / pH k ^ 2

/-- The number of common edges. -/
def common {k : ℕ} (M₁ M₂ : Perm (Fin (2 * k))) : ℕ := (univ.filter fun x => M₁ x = M₂ x).card / 2

/-- **Lemma H**: `|R - 1| ≤ C / k` for two matchings without common edge, `|R - 1| ≤ C (1 + c) / k` if they have
`c ≤ k / 2` common edges, and `R ≤ 2 √k` in all cases. -/
def LemmaH : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, 2 ≤ k → ∀ M₁ ∈ pms k, ∀ M₂ ∈ pms k,
    (common M₁ M₂ = 0 → |RH M₁ M₂ - 1| ≤ C / k) ∧
    (2 * common M₁ M₂ ≤ k → |RH M₁ M₂ - 1| ≤ C * (1 + common M₁ M₂) / k) ∧
    RH M₁ M₂ ≤ 2 * √k

/-! ## Section 5: the small block -/

variable {N k : ℕ}

/-- The simple graph on the vertices given by the matchings of the cells of `T`. -/
def projG (T : Finset (Fin k ×ₗ Fin k)) (τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => ∃ c ∈ T, ∃ ε, (τ c (u, ε)).1 = v

/-- The row `i` is a Hamilton cycle. -/
def RowHC (i : Fin k) (τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) : Prop :=
  projG (univ.filter fun c => (ofLex c).1 = i) τ ∈ hams N

/-- The column `j` is a Hamilton cycle. -/
def ColHC (j : Fin k) (τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) : Prop :=
  projG (univ.filter fun c => (ofLex c).2 = j) τ ∈ hams N

/-- All the rows, all the columns are Hamilton cycles. -/
def ERow (τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) : Prop := ∀ i, RowHC i τ
def ECol (τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) : Prop := ∀ j, ColHC j τ

/-- The matching `σ` of the half-edges `S` has no cycle: no loop, no double edge, no longer cycle. -/
def CellAcyc (S : Finset (Fin N × Fin 2)) (σ : Perm (Fin N × Fin 2)) : Prop :=
  (∀ x ∈ S, (σ x).1 ≠ x.1) ∧ NoDbl S σ ∧ (SimpleGraph.fromRel fun u v => ∃ ε, (σ (u, ε)).1 = v).IsAcyclic

/-- The probability of `P` in the configuration model of the degree profile `A`. -/
def cellPr (A : Fin N → Fin k → Fin k → Fin 3) (P : (Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) → Prop) : ℝ :=
  ((Fl (Om (cellsH A)) P).card : ℝ) / (Om (cellsH A)).card

/-- The cells of the row `i` have no cycle. -/
def RowAcyc (A : Fin N → Fin k → Fin k → Fin 3) (i : Fin k) (τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) : Prop :=
  ∀ j, CellAcyc (cellsH A (toLex (i, j))) (τ (toLex (i, j)))

/-- No cell has a cycle. -/
def Acyc (A : Fin N → Fin k → Fin k → Fin 3) (τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) : Prop :=
  ∀ c, CellAcyc (cellsH A c) (τ c)

/-- Proposition 5.2 (1), exact form: a uniform matching of the half-edges of `2h` vertices of degree one and `n₂`
vertices of degree two has no cycle with probability `∏_{t < n₂} (2h+2t)/(2h+2t+1)`. -/
def AcyclicCells : Prop :=
  ∀ (N h n₂ : ℕ) (a : Fin N → ℕ), (∀ v, a v ≤ 2) → (univ.filter fun v => a v = 1).card = 2 * h →
    (univ.filter fun v => a v = 2).card = n₂ →
      (((mOn (halfs a)).filter (CellAcyc (halfs a))).card : ℝ) =
        (∏ t ∈ range n₂, ((2 * h + 2 * t : ℝ) / (2 * h + 2 * t + 1))) * (mOn (halfs a)).card

/-- `½ √(π/N_bi) (k/(k-1))^((k-1)/2)`, `N_bi = N (2k-2)/(2k-1)`. -/
def rowP (N k : ℕ) : ℝ :=
  √Real.pi / (2 * √N) * √((2 * k - 1) / (2 * k - 2) : ℝ) * ((k : ℝ) / (k - 1)) ^ (((k : ℝ) - 1) / 2)

/-- Proposition 5.2 (2), (5.3): the probability that a row is a Hamilton cycle when its cells have no cycle. -/
def RowHam : Prop :=
  ∀ C : ℝ, ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n → ∀ A ∈ profiles (2 * n + 1) k, ¬Atypical C A →
    ∀ i, |cellPr A (RowHC i) - rowP (2 * n + 1) k * cellPr A (RowAcyc A i)| ≤
      C' * k * ((2 * n + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) * (rowP (2 * n + 1) k * cellPr A (RowAcyc A i))

/-- (5.4): given that no cell has a cycle, the rows and the columns are asymptotically independent. -/
def Decoupling : Prop :=
  ∀ C : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n → ∀ A ∈ profiles (2 * n + 1) k,
    ¬Atypical C A → |cellPr A (fun τ => ERow τ ∧ ECol τ) * cellPr A (Acyc A) - cellPr A ERow * cellPr A ECol| ≤
      ε * (cellPr A ERow * cellPr A ECol)

/-- Proposition 5.3, (5.5): given that the rows and the columns are Hamilton cycles, there is no common edge between
the cells with probability `(1 + o(1)) exp (-k² + k + 1/4)`. -/
def CrossCollisions : Prop :=
  ∀ C : ℝ, ∀ ε > (0 : ℝ), ∃ k0 : ℕ, ∀ᶠ n in atTop, ∀ k, k0 ≤ k → k ≤ 2 * bsize n → ∀ A ∈ profiles (2 * n + 1) k,
    ¬Atypical C A → |cellPr A (fun τ => τ ∈ GoodM A ∧ ERow τ ∧ ECol τ) -
        Real.exp (-(k : ℝ) ^ 2 + k + 1 / 4) * cellPr A (fun τ => ERow τ ∧ ECol τ)| ≤
      ε * (Real.exp (-(k : ℝ) ^ 2 + k + 1 / 4) * cellPr A (fun τ => ERow τ ∧ ECol τ))

/-- Proposition 5.1: `E_{μ_{2k}} (f_{2k} - 1)² → 0` uniformly along `k → ∞`, `k ≤ 2b`. -/
def SmallBlock : Prop :=
  ∀ ε > (0 : ℝ), ∃ k0 : ℕ, ∀ᶠ n in atTop, ∀ k, k0 ≤ k → k ≤ 2 * bsize n →
    Emu (2 * n + 1) (2 * k) (fun G => (ff (2 * n + 1) k G - 1) ^ 2) ≤ ε

/-! ## Section 3: the zero-free disc and the Taylor polynomial of `log W` -/

/-- `W_G(t) = m⁻¹ ∑_C ∏_{e ∈ C} (1 + t Y_e)`, the sum over the Hamilton cycles of `K_N`. -/
def Wpoly {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) : Polynomial ℝ :=
  Polynomial.C ((hams N).card : ℝ)⁻¹ *
    ∑ F ∈ hams N, ∏ q ∈ edgePairs F, (1 + Polynomial.C (Ymat G p q.1 q.2) * Polynomial.X)

/-- `Λ_G`: the Taylor polynomial of `log W_G` of degree `L`, at `t = 1`. -/
def Ptaylor (L n j : ℕ) (G : SimpleGraph (Fin (2 * n + 1))) : ℝ :=
  ∑ i ∈ Icc 1 L, iteratedDeriv i
    (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial

/-- Lemma 3.2: no zero on `|t| ≤ j^η`, and `Λ_G` approximates `log W(1)` to `O(N^{-4})`, for all the graphs which
satisfy the norm bound with the constant `2`. (`log` is the real logarithm: `W` is real and positive on `[0,1]`.) -/
def ZeroFree : Prop :=
  ∃ η > (0 : ℝ), ∃ L : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
    ∀ G ∈ regs (2 * n + 1) (2 * j), NormBound 2 n j G →
      (∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0) ∧
      |Real.log ((Wpoly G (pdens n j)).eval 1) - Ptaylor L n j G| ≤ C * (((2 * n + 1 : ℕ) : ℝ) ^ 4)⁻¹

/-- Section 4, point 1: the Taylor coefficient of order `i` of `log W_G` at `0` is a fixed combination, over the
kernels `R` of its `i` edges, of injective sums of products of `Y_e`, with scalars which do not depend on `G` or `j`
and are `O(N^(1 - i - χ))`. -/
def TaylorForm : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∃ k : Setoid (Fin i × Fin 2) → ℕ → ℝ,
    (∀ R : Setoid (Fin i × Fin 2), (∀ e, qm R (e, 0) ≠ qm R (e, 1)) → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |k R n| * ((2 * n + 1 : ℕ) : ℝ) ^ (i + chiG (HG R univ)) ≤ C * (2 * n + 1 : ℕ)) ∧
    ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs (2 * n + 1) (2 * j),
      iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial =
        ∑ R : Setoid (Fin i × Fin 2), if (∀ e, qm R (e, 0) ≠ qm R (e, 1)) then
          k R n * ∑ φ : Fin (cl R) ↪ Fin (2 * n + 1),
            ∏ e, Ymat G (pdens n j) (φ (qm R (e, 0))) (φ (qm R (e, 1)))
        else 0

/-- (4.1): on `2j`-regular graphs `Λ_G` is a constant plus a fixed finite combination of injective counts
of graphs containing a cycle, with coefficients `O(N^(1-χ) (2j)^(-e))` (`χ` components, `e` edges, `v + 1 ≤ e + χ`). -/
def Templates : Prop :=
  ∀ L : ℕ, ∃ (K : ℕ) (v : Fin K → ℕ) (F : ∀ i, SimpleGraph (Fin (v i))),
    (∀ i, Nonempty (Cyc (F i))) ∧
    (∀ i, v i + 1 ≤ (F i).edgeFinset.card + Nat.card (F i).ConnectedComponent) ∧
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∃ (κ : ℝ) (c : Fin K → ℝ),
      (∀ i, |c i| * ((2 * n + 1 : ℕ) : ℝ) ^ Nat.card (F i).ConnectedComponent *
          ((2 * j : ℕ) : ℝ) ^ (F i).edgeFinset.card ≤ C * (2 * n + 1 : ℕ)) ∧
      ∀ G ∈ regs (2 * n + 1) (2 * j), Ptaylor L n j G = κ + ∑ i, c i * inj (F i) G

/-! ## Section 4: concentration -/

/-- (4.2) summed over the degrees. The last `b` degrees are covered by the almost complete graphs. -/
def Concentration : Prop :=
  Tendsto (fun n => ∑ j ∈ Icc (bsize n) n,
    Emu (2 * n + 1) (2 * j) fun G => |(Z G : ℝ) / zbar (2 * n + 1) j - 1|) atTop (𝓝 0)

/-! ## Section 6: two blocks, comparison of the logarithms, entropy -/

/-- `E_Q f_b(H₁) f_b(H₂) → 1` for the unions of the first `b` and of the next `b` colours. -/
def TwoBlocks : Prop :=
  Tendsto (fun n => ∑ σ : Fin (bsize n + bsize n) → SimpleGraph (Fin (2 * n + 1)),
    qW σ * ff (2 * n + 1) (bsize n) (union (σ ∘ Fin.castAdd (bsize n))) *
      ff (2 * n + 1) (bsize n) (union (σ ∘ Fin.natAdd (bsize n)))) atTop (𝓝 1)

/-- The relative entropy `H` of the first `n - b` colours. -/
def Kn (n : ℕ) : ℝ := Kent n (n - bsize n)

/-- `E_U log f_b(G_b) ≤ H/2 + o(1)`. -/
def EntropyGain : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    Epre n (n - bsize n) (fun σ => Real.log (ff (2 * n + 1) (bsize n) (rem σ))) ≤ Kn n / 2 + ε

/-- The comparison of the logarithms, uniformly over the Hamilton decompositions `F`. -/
def Comparison : Prop :=
  ∃ (U : Finset Word) (C : ℝ), (∀ w ∈ U, Admissible w) ∧ 0 ≤ C ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ F ∈ facts (2 * n + 1) n,
      ∑ j ∈ Ioc (bsize n) n,
          (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar (2 * n + 1) j)) ≤
        ε + C / bsize n * ∑ w ∈ U, Xw w F

/-- `E_U X_w ≤ H + O_w(1)`. -/
def XwBound : Prop :=
  ∀ w : Word, Admissible w → ∃ C : ℝ, ∀ᶠ n in atTop, avgF (2 * n + 1) n (Xw w) ≤ Kn n + C

/-- `HD(K_{2n+1}) / P_{2n} ≥ 1 - o(1)`. -/
def LowerBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, 1 - ε ≤ (numHamiltonDecompositions n : ℝ) / Pz (2 * n + 1) n

/-! ## Section 7: the evaluation of `P_{2n}` -/

/-- `log z_{2j} = log (m p^N) + (2κ + κ²)/(6N) + o(1/N)` for `n ≤ 2j`, `κ = (1-p)/p`. -/
def DenseExpansion : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, n ≤ 2 * j → j ≤ n →
    let p := pdens n j
    let κ := (1 - p) / p
    |Real.log (zbar (2 * n + 1) j) -
        (Real.log (((hams (2 * n + 1)).card : ℝ) * p ^ (2 * n + 1)) +
          (2 * κ + κ ^ 2) / (6 * (2 * n + 1 : ℕ)))| ≤ ε / (2 * n + 1 : ℕ)

/-- `P_{2n} ∼ e^(-5/12) ((2n)!)^n (n!/n^n)^(2n+1)`. -/
def ProductAsymptotic : Prop :=
  Tendsto (fun n => Pz (2 * n + 1) n / mainTerm n) atTop (𝓝 1)

/-! ## The implications between them -/

def StepDecoupling : Prop := LemmaH → AcyclicCells → RowHam → Decoupling
def StepCross : Prop := LemmaH → AcyclicCells → RowHam → Decoupling → CrossCollisions
def StepSmallBlock : Prop :=
  HamCount → SmallDegrees → TwoFactorizations.SparseCount → TwoFactorizations.GaussIntegral → AcyclicCells → RowHam →
    Decoupling → CrossCollisions → SmallBlock
def StepTwoBlocks : Prop := SmallDegrees → SmallBlock → TwoBlocks
def StepGain : Prop := TwoBlocks → EntropyGain
def StepTemplates : Prop := TaylorForm → Templates
def StepConcentration : Prop :=
  TwoFactorizations.InclusionExpansion → TwoFactorizations.NormTailRegular → ZeroFree → Templates → Concentration
def StepLower : Prop := SmallDegrees → SmallBlock → Concentration → LowerBound
def StepComparison : Prop :=
  TwoFactorizations.InclusionExpansion → TwoFactorizations.NormTailRegular → TwoFactorizations.NormTailColours →
    ZeroFree → Templates → Comparison
def StepXw : Prop := XwBound
def StepDense : Prop :=
  TwoFactorizations.InclusionExpansion → TwoFactorizations.NormTailRegular → ZeroFree → TaylorForm → DenseExpansion
def StepProduct : Prop := HamCount → DenseExpansion → TwoFactorizations.MiddleCount → ProductAsymptotic

end

end HamiltonDecompositions
