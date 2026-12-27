module

public import TwoFactorizations.Glue

/-!
# The steps of the proof, as named propositions, and the final argument

Every step of the proof is a proposition about the objects of `Defs.lean`. This file only states them; each one is
proved in another file (see `Main.lean`). The
theorem `mainTheorem_of_steps` (file `Skeleton.lean`) deduces the asymptotic formula from them.

Notation: `N = 2n + 1`, `p = j / n`, the degree is `2j`, `b = ⌊N^(1/200)⌋`, `m₂ = N₂(N) = #(regs N 2)`.
-/

@[expose] public section

namespace TwoFactorizations

open Finset Filter
open OneFactorizations (regs Emu Ymat Word)
open OneFactorizations.Sequential (inj Cyc)
open scoped Classical Topology

noncomputable section

/-- `p = j / n`. -/
def pdens (n j : ℕ) : ℝ := j / n

/-! ## Small degrees and almost complete graphs -/

/-- `C_k = m₂^k exp (-k(k-1) + O(k³/N))` tuples of `k` disjoint 2-factors, and
`#(regs N 2k) P_{2k} = C_k exp (O(k³/N))`, uniformly for `1 ≤ k ≤ 2b`. -/
def SmallDegrees : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ 2 * bsize n →
    |Real.log (((facts (2 * n + 1) k).card : ℝ) / ((regs (2 * n + 1) 2).card : ℝ) ^ k) + k * (k - 1)| ≤
        C * k ^ 3 / (2 * n + 1 : ℕ) ∧
      |Real.log (((regs (2 * n + 1) (2 * k)).card : ℝ) * Pz (2 * n + 1) k / (facts (2 * n + 1) k).card)| ≤
        C * k ^ 3 / (2 * n + 1 : ℕ)

/-- Upper bound only: the number of `2k`-regular graphs on `2n+1` vertices for `1 ≤ k ≤ 2b`. -/
def SparseCount : Prop :=
  ∀ τ > (0 : ℝ), ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ 2 * bsize n →
    ((regs (2 * n + 1) (2 * k)).card : ℝ) ≤ (1 + τ) *
      (((2 * (2 * n + 1) * k - 1).doubleFactorial : ℝ) / ((2 * k).factorial : ℝ) ^ (2 * n + 1) *
        Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4)))

/-! ## The small block -/

/-- The `k × k` matrices with entries in `{0,1,2}` and all row and column sums equal to `2`. -/
def degMats (k : ℕ) : Finset (Fin k → Fin k → Fin 3) :=
  univ.filter fun A => (∀ i, ∑ j, (A i j).val = 2) ∧ ∀ j, ∑ i, (A i j).val = 2

/-- The number `M_{ij}` of half-edges of the cell `(i, j)` of a degree profile. -/
def cellM {N k : ℕ} (A : Fin N → Fin k → Fin k → Fin 3) (i j : Fin k) : ℕ := ∑ v, (A v i j).val

/-- The weight `w(A) = ∏_{v,c} (a_c(v)!)⁻¹ ∏_c (M_c - 1)!!`. -/
def gaussW {N k : ℕ} (A : Fin N → Fin k → Fin k → Fin 3) : ℝ :=
  (∏ v, ∏ i, ∏ j, (((A v i j).val.factorial : ℝ))⁻¹) *
    ∏ i, ∏ j, if Even (cellM A i j) then ((cellM A i j - 1).doubleFactorial : ℝ) else 0

/-- The degree profiles. -/
def profiles (N k : ℕ) : Finset (Fin N → Fin k → Fin k → Fin 3) := Fintype.piFinset fun _ => degMats k

/-- `I_k = E[Φ₂(X)^N]`, as a sum over the degree profiles. -/
def Ik (N k : ℕ) : ℝ := ∑ A ∈ profiles N k, gaussW A

/-- One of the counts of the cell lemma is not within a factor `1 ± C N^(-1/10)` of its mean. -/
def Atypical (C : ℝ) {N k : ℕ} (A : Fin N → Fin k → Fin k → Fin 3) : Prop :=
  (∃ i j, C * (N : ℝ) ^ (-(1 / 10 : ℝ)) * (2 * N / k) < |(cellM A i j : ℝ) - 2 * N / k|) ∨
  (∃ i j, C * (N : ℝ) ^ (-(1 / 10 : ℝ)) * (N / (k * (2 * k - 1))) <
    |((univ.filter fun v => A v i j = 2).card : ℝ) - N / (k * (2 * k - 1))|) ∨
  (∃ i i' j j', (i = i' ∧ j ≠ j' ∨ i ≠ i' ∧ j = j') ∧
    C * (N : ℝ) ^ (-(1 / 10 : ℝ)) * (4 * N / (k * (2 * k - 1))) <
      |(∑ v, ((A v i j).val * (A v i' j').val : ℕ) : ℝ) - 4 * N / (k * (2 * k - 1))|) ∨
  ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧
    C * (N : ℝ) ^ (-(1 / 10 : ℝ)) * (8 * N / (k * (2 * k - 1))) <
      |(∑ v, ((A v i j).val * (A v i' j').val : ℕ) : ℝ) - 8 * N / (k * (2 * k - 1))|

/-- The Laplace asymptotics of `I_k`, uniformly for `3 ≤ k ≤ 2b`, and the typical profiles. -/
def GaussIntegral : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n →
    |Ik (2 * n + 1) k /
        ((((2 * k).factorial : ℝ) / 2 ^ (2 * k)) ^ (2 * n + 1) *
          (2 * ((2 * n + 1 : ℕ) : ℝ) / (Real.exp 1 * k)) ^ ((2 * n + 1) * k) *
          (2 : ℝ) ^ ((k : ℝ) - 1 / 2) *
          ((2 * (k : ℝ) - 2) / (2 * k - 1)) ^ (-(((k : ℝ) - 1) ^ 2 / 2))) - 1| ≤ ε) ∧
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n →
    ∑ A ∈ (profiles (2 * n + 1) k).filter (Atypical C), gaussW A ≤
      Real.exp (-(((2 * n + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ))) * Ik (2 * n + 1) k

/-- `E_{μ_{2k}} (f_{2k} - 1)² → 0` uniformly along `k → ∞`, `k ≤ 2b`. -/
def SmallBlock : Prop :=
  ∀ ε > (0 : ℝ), ∃ k0 : ℕ, ∀ᶠ n in atTop, ∀ k, k0 ≤ k → k ≤ 2 * bsize n →
    Emu (2 * n + 1) (2 * k) (fun G => (ff (2 * n + 1) k G - 1) ^ 2) ≤ ε

/-! ## Prescribed edges and norms -/

/-- `μ_{2j}(F ⊂ G) / p^e = 1 - ι (1/(2j) - 1/(2n)) + O_F(j^{-2} + N^{-3/2})` for `b ≤ j ≤ n`. -/
def InclusionExpansion : Prop :=
  ∀ (v : ℕ) (H : SimpleGraph (Fin v)), ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
    ∀ φ : Fin v ↪ Fin (2 * n + 1),
      |Emu (2 * n + 1) (2 * j) (fun G => if H.map φ ≤ G then 1 else 0) / pdens n j ^ H.edgeFinset.card -
          (1 - (∑ x, ((H.degree x).choose 2 : ℝ)) * (1 / (2 * j) - 1 / (2 * n)))| ≤
        C * (((j : ℝ) ^ 2)⁻¹ + ((2 * n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))

/-- The norm bound `‖Y/N‖_op ≤ c j^{-1/3}`, where `Y = A_G / p - 1` off the diagonal. -/
def NormBound (c : ℝ) (n j : ℕ) (G : SimpleGraph (Fin (2 * n + 1))) : Prop :=
  ∀ x : Fin (2 * n + 1) → ℝ,
    ∑ u, (∑ v, Ymat G (pdens n j) u v / (2 * n + 1 : ℕ) * x v) ^ 2 ≤
      (c * (j : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2

/-- The norm tail for uniform regular graphs, one degree below `b` included (it is used at the degree `2j - 2`). -/
def NormTailRegular : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j + 1 → j ≤ n →
    Emu (2 * n + 1) (2 * j) (fun G => if NormBound 1 n j G then 0 else 1) ≤
      C * (((2 * n + 1 : ℕ) : ℝ) ^ K)⁻¹

/-- The norm tail for the union of a uniform set of `j` colours, uniformly in the two-factorization. -/
def NormTailColours : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ F ∈ facts (2 * n + 1) n, ∀ j, bsize n ≤ j → j ≤ n →
    avgSub j F (fun G => if NormBound 1 n j G then 0 else 1) ≤ C * (((2 * n + 1 : ℕ) : ℝ) ^ K)⁻¹

/-! ## The zero-free disc and the Taylor polynomial of `log W` -/

/-- The edges of `F`, as ordered pairs. -/
def edgePairs {N : ℕ} (F : SimpleGraph (Fin N)) : Finset (Fin N × Fin N) :=
  univ.filter fun q => q.1 < q.2 ∧ F.Adj q.1 q.2

/-- `W_G(t) = m₂⁻¹ ∑_F ∏_{e ∈ F} (1 + t Y_e)`, the sum over the 2-factors of `K_N`. -/
def Wpoly {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) : Polynomial ℝ :=
  Polynomial.C ((regs N 2).card : ℝ)⁻¹ *
    ∑ F ∈ regs N 2, ∏ q ∈ edgePairs F, (1 + Polynomial.C (Ymat G p q.1 q.2) * Polynomial.X)

/-- `Λ_G`: the Taylor polynomial of `log W_G` of degree `L`, at `t = 1`. -/
def Ptaylor (L n j : ℕ) (G : SimpleGraph (Fin (2 * n + 1))) : ℝ :=
  ∑ i ∈ Icc 1 L, iteratedDeriv i
    (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial

/-- No zero on `|t| ≤ j^η`, and `Λ_G` approximates `log W(1)` to `O(N^{-4})`, for all the graphs which
satisfy the norm bound with the constant `2`. (`log` is the real logarithm: `W` is real and positive on `[0,1]`.) -/
def ZeroFree : Prop :=
  ∃ η > (0 : ℝ), ∃ L : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
    ∀ G ∈ regs (2 * n + 1) (2 * j), NormBound 2 n j G →
      (∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0) ∧
      |Real.log ((Wpoly G (pdens n j)).eval 1) - Ptaylor L n j G| ≤ C * (((2 * n + 1 : ℕ) : ℝ) ^ 4)⁻¹

/-- On `2j`-regular graphs `Λ_G` is a constant plus a fixed finite combination of injective counts
of graphs containing a cycle, with coefficients `O(N^(1-χ) (2j)^(-e))` (`χ` components, `e` edges, `v + 1 ≤ e + χ`). -/
def Templates : Prop :=
  ∀ L : ℕ, ∃ (K : ℕ) (v : Fin K → ℕ) (F : ∀ i, SimpleGraph (Fin (v i))),
    (∀ i, Nonempty (Cyc (F i))) ∧
    (∀ i, v i + 1 ≤ (F i).edgeFinset.card + Nat.card (F i).ConnectedComponent) ∧
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∃ (κ : ℝ) (c : Fin K → ℝ),
      (∀ i, |c i| * ((2 * n + 1 : ℕ) : ℝ) ^ Nat.card (F i).ConnectedComponent *
          ((2 * j : ℕ) : ℝ) ^ (F i).edgeFinset.card ≤ C * (2 * n + 1 : ℕ)) ∧
      ∀ G ∈ regs (2 * n + 1) (2 * j), Ptaylor L n j G = κ + ∑ i, c i * inj (F i) G

/-! ## Concentration -/

/-- Concentration summed over the degrees. The last `b` degrees are covered by the almost complete graphs. -/
def Concentration : Prop :=
  Tendsto (fun n => ∑ j ∈ Icc (bsize n) n,
    Emu (2 * n + 1) (2 * j) fun G => |(Z G : ℝ) / zbar (2 * n + 1) j - 1|) atTop (𝓝 0)

/-! ## Two blocks, comparison of the logarithms, entropy -/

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

/-- The comparison of the logarithms, uniformly over the two-factorizations `F`. -/
def Comparison : Prop :=
  ∃ (U : Finset Word) (C : ℝ), (∀ w ∈ U, Admissible w) ∧ 0 ≤ C ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ F ∈ facts (2 * n + 1) n,
      ∑ j ∈ Ioc (bsize n) n,
          (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar (2 * n + 1) j)) ≤
        ε + C / bsize n * ∑ w ∈ U, Xw w F

/-- `E_U X_w ≤ H + O_w(1)`. -/
def XwBound : Prop :=
  ∀ w : Word, Admissible w → ∃ C : ℝ, ∀ᶠ n in atTop, avgF (2 * n + 1) n (Xw w) ≤ Kn n + C

/-- `Col₂(K_{2n+1}) / P_{2n} ≥ 1 - o(1)`. -/
def LowerBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, 1 - ε ≤ (numTwoFactorizations n : ℝ) / Pz (2 * n + 1) n

/-! ## The evaluation of `P_{2n}` -/

/-- `log z_{2j} = log (m₂ p^N) + (2κ + κ²)/(6N) + o(1/N)` for `n ≤ 2j`, `κ = (1-p)/p`. -/
def DenseExpansion : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, n ≤ 2 * j → j ≤ n →
    let p := pdens n j
    let κ := (1 - p) / p
    |Real.log (zbar (2 * n + 1) j) -
        (Real.log (((regs (2 * n + 1) 2).card : ℝ) * p ^ (2 * n + 1)) +
          (2 * κ + κ ^ 2) / (6 * (2 * n + 1 : ℕ)))| ≤ ε / (2 * n + 1 : ℕ)

/-- The even degree next to the middle: `n` or `n - 1`. -/
def midDeg (n : ℕ) : ℕ := 2 * (n / 2)

/-- The enumeration of the regular graphs of degree `r = midDeg n` on `2n+1` vertices:
`√2 e^(1/4) (q^q (1-q)^(1-q))^(n(2n+1)) (2n choose r)^(2n+1)`, `q = r/(2n)`. -/
def MiddleCount : Prop :=
  Tendsto (fun n => ((regs (2 * n + 1) (midDeg n)).card : ℝ) /
    (√2 * Real.exp (1 / 4) *
      ((midDeg n / (2 * n) : ℝ) ^ (midDeg n / (2 * n) : ℝ) *
        (1 - midDeg n / (2 * n) : ℝ) ^ (1 - midDeg n / (2 * n) : ℝ)) ^ (n * (2 * n + 1)) *
      ((2 * n).choose (midDeg n) : ℝ) ^ (2 * n + 1))) atTop (𝓝 1)

/-- `P_{2n} ∼ e^(-5/12) (2 m₂)^n (n!/n^n)^(2n+1)`. -/
def ProductAsymptotic : Prop :=
  Tendsto (fun n => Pz (2 * n + 1) n / mainTerm n) atTop (𝓝 1)

/-- The number of 2-factors: `N₂(N) = (N-1)! (N/π)^(1/2) e^(-3/4) exp (-5/(8N) + O(N^{-2}))`. -/
def TwoFactorCount : Prop :=
  ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    |Real.log ((numTwoFactors N : ℝ) /
        (((N - 1).factorial : ℝ) * √((N : ℝ) / Real.pi) * Real.exp (-(3 / 4)))) + 5 / (8 * N)| ≤
      C / (N : ℝ) ^ 2

/-! ## The implications between them -/

def StepSmallBlock : Prop := SmallDegrees → SparseCount → GaussIntegral → SmallBlock
def StepTwoBlocks : Prop := SmallDegrees → SmallBlock → TwoBlocks
def StepGain : Prop := TwoBlocks → EntropyGain
def StepConcentration : Prop := InclusionExpansion → NormTailRegular → ZeroFree → Templates → Concentration
def StepLower : Prop := SmallDegrees → SmallBlock → Concentration → LowerBound
def StepComparison : Prop :=
  InclusionExpansion → NormTailRegular → NormTailColours → ZeroFree → Templates → Comparison
def StepXw : Prop := XwBound
def StepDense : Prop := InclusionExpansion → NormTailRegular → ZeroFree → Templates → DenseExpansion
def StepProduct : Prop := DenseExpansion → MiddleCount → ProductAsymptotic

end

end TwoFactorizations
