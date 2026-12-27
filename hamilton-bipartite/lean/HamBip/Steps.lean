module

public import HamBip.Glue
public import LatinSeq.Theorem

/-!
# The steps of the proof, as named propositions

Every step of the paper proof is a proposition about the objects of `Defs.lean`. `Main.lean` deduces the theorem from them,
and `Theorem.lean` gives their proofs. The numbers are those of the article `hamilton-bipartite`. The results on regular graphs, on perfect matchings
and on Latin squares are theorems of `LatinSeq` and are not repeated.

`k = 2 m` is the degree of a small block, `b = 2 bh n`, `p = j / n`.
-/

@[expose] public section

namespace HamBip

open Finset Equiv Filter
open LatinSeq (Bip regs Emu zbar Word Atypical gaussW gaussMain Ymat pdens bsize NormBound Pat inj comps HasCycle)
open LatinSeq.SmallBlock (cells Tup GoodM)
open OneFactorizations.Cumulants (cl qm)
open scoped Classical Topology

noncomputable section

variable {n k m : ℕ}

/-! ## Section 3: elementary counting -/

/-- `K_{n,n}` has `n! (n - 1)!` ordered Hamiltonian pairs. -/
def HamCount : Prop := ∀ n, 1 ≤ n → (hp n).card = n.factorial * (n - 1).factorial

/-- Lemma 3.3 (a): the number of Hamiltonian pairs of an `(n - i)`-regular graph, `i` small. -/
def AvoidH : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℕ, ∀ n i : ℕ, 1 ≤ n → A * (i + 1) ≤ n → ∀ G ∈ regs n (n - i),
    Real.exp (-(2 * i : ℝ) - C * (i * (i + 1)) / n) * (n.factorial * (n - 1).factorial) ≤ HP G ∧
      (HP G : ℝ) ≤ Real.exp (-(2 * i : ℝ) + C * (i * (i + 1)) / n) * (n.factorial * (n - 1).factorial)

/-- Lemma 3.1 (b): a random Hamiltonian pair of `K_{n,n}` contains a set `S` of edges with probability at most `(C/n)^|S|`. -/
def ContainAll : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ n → ∀ S : Finset (Fin n × Fin n),
    (((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card : ℝ) ≤ (C / n) ^ S.card * (hp n).card

/-- Lemma 3.2 (a): the same in a dense regular graph, for sets of bounded size. -/
def ContainDense : Prop :=
  ∀ E : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ D, 3 * n ≤ 4 * D → D ≤ n → ∀ G ∈ regs n D, ∀ S : Finset (Fin n × Fin n), S.card ≤ E →
    (((hpIn G).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card : ℝ) ≤ (C / n) ^ S.card * HP G

/-- The graph of a set of edges. -/
def gS (S : Finset (Fin n × Fin n)) : SimpleGraph (Fin n ⊕ Fin n) :=
  SimpleGraph.fromRel fun a b => ∃ e ∈ S, a = .inl e.1 ∧ b = .inr e.2

/-- A linear forest: the components are paths. -/
def LinF (S : Finset (Fin n × Fin n)) : Prop :=
  (∀ c, (S.filter fun e => e.1 = c).card ≤ 2) ∧ (∀ s, (S.filter fun e => e.2 = s).card ≤ 2) ∧ (gS S).IsAcyclic

/-- The number of edges of `S` in a component. -/
def edgesIn (S : Finset (Fin n × Fin n)) (C : (gS S).ConnectedComponent) : ℕ :=
  (S.filter fun e => (gS S).connectedComponentMk (.inl e.1) = C).card

/-- The numbers of paths of odd length, and of even length `≥ 2`. -/
def oddP (S : Finset (Fin n × Fin n)) : ℕ := (univ.filter fun C => Odd (edgesIn S C)).card
def evenP (S : Finset (Fin n × Fin n)) : ℕ := (univ.filter fun C => Even (edgesIn S C) ∧ 0 < edgesIn S C).card

/-- Lemma 3.1 (a): the number of Hamiltonian pairs which contain a linear forest, `2 a = 2 n - k - o`. -/
def ForestCount : Prop :=
  ∀ n, 2 ≤ n → ∀ S : Finset (Fin n × Fin n), LinF S → ∀ a, 2 * a + S.card + oddP S = 2 * n →
    (1 ≤ a → (((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card : ℝ) =
      2 ^ evenP S * a.factorial * (a - 1).factorial * (2 * n - S.card - 1).factorial / (2 * a - 1).factorial) ∧
    (a = 0 → ((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card = 2 * (oddP S - 1).factorial)

/-! ## Section 4: two long cycles -/

/-- `σ` is a single cycle on the whole set. -/
def Long {X : Type*} (σ : Perm X) : Prop := ∀ x y, σ.SameCycle x y

/-- Lemma 4.1: the number of `σ` such that `σ` and `π σ` are long cycles. The fixed points of `π` give the factor `1`. -/
def IntegralFormula : Prop :=
  ∀ κ, 1 ≤ κ → ∀ π : Perm (Fin κ), ((univ.filter fun σ : Perm (Fin κ) => Long σ ∧ Long (π * σ)).card : ℝ) =
    (κ - 1).factorial * ∫ x in (0 : ℝ)..1, (π.cycleType.map fun l => (1 - x) ^ l - (-x) ^ l).prod

section closing
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The bijections `g : X → Y` which close `ρ₁` and `ρ₂`: `ρ₁ g` and `ρ₂ g` are long cycles of `X`. -/
def Clo (ρ₁ ρ₂ : Y ≃ X) : Finset (X ≃ Y) := univ.filter fun g => Long (g.trans ρ₁) ∧ Long (g.trans ρ₂)

/-- `π = ρ₂ ρ₁⁻¹`. -/
def dif (ρ₁ ρ₂ : Y ≃ X) : Perm X := ρ₁.symm.trans ρ₂

/-- The number of points which `π` moves. -/
def mov (ρ₁ ρ₂ : Y ≃ X) : ℕ := (univ.filter fun x => dif ρ₁ ρ₂ x ≠ x).card

end closing

/-- Lemma 4.2: `R_κ(π) = κ² #Clo / κ!` is `0` if `π` is odd, `κ` if `π = 1`, and `(κ / κ°) (1 + sgn π + O(1/κ°))` in general, where
`κ°` is the number of points which `π` moves. -/
def TwoCycles : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (ρ₁ ρ₂ : Y ≃ X), 1 ≤ Fintype.card X →
    (Perm.sign (dif ρ₁ ρ₂) = -1 → Clo ρ₁ ρ₂ = ∅) ∧
    (ρ₁ = ρ₂ → Fintype.card X * (Clo ρ₁ ρ₂).card = (Fintype.card X).factorial) ∧
    (ρ₁ ≠ ρ₂ → |(Fintype.card X * mov ρ₁ ρ₂ * (Clo ρ₁ ρ₂).card : ℝ) / (Fintype.card X).factorial -
      (1 + ((Perm.sign (dif ρ₁ ρ₂) : ℤ) : ℝ))| ≤ C / mov ρ₁ ρ₂)

/-- Lemma 4.3: the probability of `g x = y` for a uniform `g` which closes `ρ₁` and `ρ₂`. For `ρ₁ = ρ₂` there is one condition only. -/
def EdgeProb : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (ρ₁ ρ₂ : Y ≃ X) (x : X) (y : Y),
    2 ≤ Fintype.card X →
    (x = ρ₁ y ∨ x = ρ₂ y → ∀ g ∈ Clo ρ₁ ρ₂, g x ≠ y) ∧
    (x ≠ ρ₁ y → x ≠ ρ₂ y →
      (dif ρ₁ ρ₂ x = x ∨ ρ₁ y = ρ₂ y → (Fintype.card X - 1) * ((Clo ρ₁ ρ₂).filter fun g => g x = y).card = (Clo ρ₁ ρ₂).card) ∧
      |((Fintype.card X : ℝ) - 1) * ((Clo ρ₁ ρ₂).filter fun g => g x = y).card - (Clo ρ₁ ρ₂).card| * mov ρ₁ ρ₂ ≤
        C * (Clo ρ₁ ρ₂).card)

/-! ## Sections 5 and 6: the small block -/

/-- Typical pairs of families of permutations. -/
def Typical (C : ℝ) (π ρ : Fin n → Perm (Fin k)) : Prop := Compat π ρ ∧ ¬Atypical C π ∧ ¬Atypical C ρ

/-- Proposition 5.3 (upper bound): the signed sum of the weights is negligible. -/
def SignBalance : Prop :=
  ∀ᶠ n in atTop, ∀ m, 2 ≤ m → m ≤ bsize n →
    |∑ π : Fin n → Perm (Fin (2 * m)), ∑ ρ : Fin n → Perm (Fin (2 * m)), (sg π ρ : ℝ) * gaussW π ρ| ≤
      Real.exp (-((n : ℝ) ^ (1 / 10 : ℝ))) * gaussMain n (2 * m)

/-- `(1/n) (1 - 1/(k-1)²)^(k-1)`. -/
def rowPH (n k : ℕ) : ℝ := (1 / n) * (1 - 1 / ((k : ℝ) - 1) ^ 2) ^ (k - 1)

/-- Lemma 5.4: one pair of rows, one pair of columns. -/
def OnePair : Prop :=
  ∀ C : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n in atTop, ∀ m, 2 ≤ m → m ≤ bsize n → ∀ π ρ : Fin n → Perm (Fin (2 * m)), Typical C π ρ → ∀ a : Fin m,
    |cellP π ρ (RowH a) - rowPH n (2 * m)| ≤ C' * m * (n : ℝ) ^ (-(1 / 10 : ℝ)) * rowPH n (2 * m) ∧
    |cellP π ρ (ColH a) - rowPH n (2 * m)| ≤ C' * m * (n : ℝ) ^ (-(1 / 10 : ℝ)) * rowPH n (2 * m)

/-- Proposition 5.2 (upper bound): the rows and the columns together. The factor is `0` for the negative sign and `2` for the
positive one. -/
def Decoupling : Prop :=
  ∀ C : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ m, 2 ≤ m → m ≤ bsize n → ∀ π ρ : Fin n → Perm (Fin (2 * m)), Typical C π ρ →
    cellP π ρ (fun g => (∀ a, RowH a g) ∧ ∀ a, ColH a g) ≤
      (1 + ε) * (1 + (sg π ρ : ℝ)) * ((∏ a, cellP π ρ (RowH a)) * ∏ a, cellP π ρ (ColH a)) *
        ((1 - 1 / ((2 * m : ℝ) - 1) ^ 2) ^ (2 * m ^ 2))⁻¹

/-- Lemma 6.3 (upper bound): no two cells have a common edge. -/
def CrossCells : Prop :=
  ∀ C : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ m, 2 ≤ m → m ≤ bsize n → ∀ π ρ : Fin n → Perm (Fin (2 * m)), Typical C π ρ →
    cellP π ρ (fun g => ((∀ a, RowH a g) ∧ ∀ a, ColH a g) ∧ g ∈ GoodM π ρ) ≤
      (1 + ε) * Real.exp (-((2 * m : ℝ) ^ 2 * (2 * m - 2) ^ 2 / (2 * (2 * m - 1) ^ 2))) *
          cellP π ρ (fun g => (∀ a, RowH a g) ∧ ∀ a, ColH a g) + Real.exp (-((n : ℝ) ^ (1 / 20 : ℝ)))

/-- Proposition 6.1: `E_{μ_{2m}} (f_{2m} - 1)² → 0` uniformly along `m → ∞`, `m ≤ bsize n`. -/
def SmallBlockH : Prop :=
  ∀ ε > (0 : ℝ), ∃ m0 : ℕ, ∀ᶠ n in atTop, ∀ m, m0 ≤ m → m ≤ bsize n → Emu n (2 * m) (fun G => (gf n m G - 1) ^ 2) ≤ ε

/-! ## Section 7: the polynomial without zeros -/

/-- Lemma 7.1: no zero on `|t| ≤ j^η` under the norm bound, and the Taylor polynomials of `log W` of bounded large degree approximate
`log W(1)` to `O(n^{-4})`. -/
def ZeroFreeH : Prop :=
  ∃ η > (0 : ℝ), ∃ L₀ : ℕ, ∃ C : ℝ, ∀ L ≥ L₀, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs n j, NormBound 2 n j G →
    (∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (WH G (pdens n j)) ≠ 0) ∧
    |Real.log ((WH G (pdens n j)).eval 1) - TaylorH L n j G| ≤ C * ((n : ℝ) ^ 4)⁻¹

/-! ## Section 8: coefficients and concentration -/

/-- The coefficients of `log W` as sums over injective maps: `R` and `R'` identify the left ends and the right ends of the `i` edges.
The number of components of the multigraph is the number of classes of `R ⊔ R'`. The scalars do not depend on `G` or `j`. -/
def TaylorFormH : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∃ c : Setoid (Fin i) → Setoid (Fin i) → ℕ → ℝ,
    (∀ R R' : Setoid (Fin i), ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |c R R' n| * (n : ℝ) ^ (i + cl (R ⊔ R')) ≤ C * n) ∧
    ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs n j,
      iteratedDeriv i (fun t : ℝ => Real.log ((WH G (pdens n j)).eval t)) 0 / i.factorial =
        ∑ R : Setoid (Fin i), ∑ R' : Setoid (Fin i), c R R' n *
          ∑ φ : Fin (cl R) ↪ Fin n, ∑ ψ : Fin (cl R') ↪ Fin n, ∏ e, Ymat G (pdens n j) (φ (qm R e)) (ψ (qm R' e))

/-- Lemma 8.1: on `j`-regular graphs the Taylor polynomial is a constant plus a finite combination of counts of patterns with a cycle,
with coefficients `O(n^(1-χ) j^(-e))`. -/
def TemplatesH : Prop :=
  ∀ L : ℕ, ∃ (K : ℕ) (v w : Fin K → ℕ) (H : ∀ i, Pat (v i) (w i)),
    (∀ i, HasCycle (H i)) ∧ (∀ i, v i + w i + 1 ≤ (H i).card + comps (H i)) ∧
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∃ (κ : ℝ) (c : Fin K → ℝ),
      (∀ i, |c i| * (n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card ≤ C * n) ∧
      ∀ G ∈ regs n j, TaylorH L n j G = κ + ∑ i, c i * inj (H i) G

/-- Proposition 8.2, dense degrees: the relative variance of `HP` and the logarithm of its mean. -/
def DenseMainH : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, n ≤ 4 * j → j ≤ n →
    Emu n j (fun G => ((HP G : ℝ) / hbar n j - 1) ^ 2) ≤ C * ((n : ℝ) ^ 3)⁻¹ ∧
    |Real.log (hbar n j) - (Real.log ((n.factorial : ℝ) * (n - 1).factorial * pdens n j ^ (2 * n)) + Emu n j (TaylorH L n j))| ≤
      C * ((n : ℝ) ^ 3)⁻¹

/-- Proposition 8.2, summed over the degrees (both parities). -/
def ConcentrationH : Prop :=
  Tendsto (fun n => ∑ j ∈ Icc (bsize n + 1) n, Emu n j fun G => |(HP G : ℝ) / hbar n j - 1|) atTop (𝓝 0)

/-! ## Section 9: comparison with the product of the means -/

/-- Lemma 9.3: two early blocks. -/
def TwoBlocksH : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∑ w : Pre n (n % 2) (bh n + bh n),
    qU w * gf n (bh n) (uni (w.2 ∘ Fin.castAdd (bh n)) univ) * gf n (bh n) (uni (w.2 ∘ Fin.natAdd (bh n)) univ) ≤ 1 + ε

/-- `E_U log f_b(Γ_b) ≤ Ent / 2 + o(1)`. -/
def EntropyGainH : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    EU (n / 2) (fun w : Pre n (n % 2) (n / 2 - bh n) => Real.log (gf n (bh n) (rm w))) ≤ Hn n / 2 + ε

/-- Lemma 9.4: comparison of the logarithms, uniformly over the complete lists. -/
def ComparisonH : Prop :=
  ∃ (U : Finset Word) (C : ℝ), (∀ w ∈ U, AdmW w) ∧ 0 ≤ C ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ F ∈ full n (n % 2) (n / 2),
      ∑ m ∈ Ioc (bh n) (n / 2), (avgSubH m F.2 (fun G => Real.log (HP G)) - Real.log (hbar n (2 * m))) ≤
        ε + C / bsize n * ∑ w ∈ U, XwH w F.2

/-- Section 9.5 (3): `E_U X_w ≤ Ent + O_w(1)`. -/
def XwBoundH : Prop :=
  ∀ w : Word, AdmW w → ∃ C : ℝ, ∀ᶠ n in atTop, avgH n (n % 2) (n / 2) (fun F => XwH w F.2) ≤ Hn n + C

/-- (9.2): the lower bound. -/
def LowerBoundH : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, 1 - ε ≤ (Dn n : ℝ) / Pn n

/-! ## Section 10: the constant -/

/-- Lemma 10.2 (weaker error): `y_j / (z_j z_{j-1}) = (e/n) (1 + o(1/n))` for `n ≤ 2 j`, `j ≤ n`. -/
def RatioDense : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, n ≤ 2 * j → j ≤ n →
    |hbar n j / (zbar n j * zbar n (j - 1)) * (n / Real.exp 1) - 1| ≤ ε / n

/-! ## The implications between them -/

def StepTwoCycles : Prop := IntegralFormula → TwoCycles
def StepEdge : Prop := TwoCycles → EdgeProb
def StepDecoupling : Prop := TwoCycles → EdgeProb → OnePair → Decoupling
def StepCross : Prop := EdgeProb → CrossCells
def StepSmallBlockH : Prop := HamCount → AvoidH → SignBalance → OnePair → Decoupling → CrossCells → SmallBlockH
def StepZeroFreeH : Prop := HamCount → ForestCount → ZeroFreeH
def StepTaylorH : Prop := HamCount → ForestCount → TaylorFormH
def StepTemplatesH : Prop := TaylorFormH → TemplatesH
def StepDenseH : Prop := HamCount → ZeroFreeH → TemplatesH → DenseMainH
def StepConcentrationH : Prop := HamCount → ContainDense → ZeroFreeH → TemplatesH → DenseMainH → ConcentrationH
def StepRatio : Prop := HamCount → ZeroFreeH → TaylorFormH → DenseMainH → RatioDense
def StepTwoBlocksH : Prop := HamCount → AvoidH → SmallBlockH → TwoBlocksH
def StepGainH : Prop := TwoBlocksH → EntropyGainH
def StepLowerH : Prop := HamCount → AvoidH → SmallBlockH → ConcentrationH → LowerBoundH
def StepComparisonH : Prop := HamCount → ZeroFreeH → TemplatesH → ComparisonH
def StepXwH : Prop := HamCount → AvoidH → ContainAll → XwBoundH

end

end HamBip
