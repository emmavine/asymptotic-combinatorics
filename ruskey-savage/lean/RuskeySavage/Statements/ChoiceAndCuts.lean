module

public import RuskeySavage.Statements.FlowAndPaths
public import RuskeySavage.Statements.Tools

@[expose] public section

/-!
# Statements: rounding, the choice theorem, cuts and representatives

The statements of the ingredients of the flow theorem and of the choice theorem, and the arithmetic of the three
estimates (`three_estimates_text`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-! ## The rounding lemma and the choice theorem -/

/-- **The rounding lemma**: simultaneous rounding of the weights and of the degrees to the grid of mesh
`h`. -/
def ToolRounding : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (E : Finset (Sym2 α)) (left : α → Prop)
    (Y : Sym2 α → ℝ) (h : ℝ), (∀ u v, s(u, v) ∈ E → (left u ↔ ¬ left v)) → IsWeight E Y → 0 < h →
    ∃ Z : Sym2 α → ℝ, IsWeight E Z ∧
      (∀ e, (∃ j : ℤ, Z e = j * h) ∧ |Z e - Y e| < h ∧ ((∃ j : ℤ, Y e = j * h) → Z e = Y e)) ∧
      ∀ v, |wdeg Z v - wdeg Y v| < h ∧ ((∃ j : ℤ, wdeg Y v = j * h) → wdeg Z v = wdeg Y v)

open Classical in
/-- Data of the choice theorem, (i) to (iii). Vertices `α` placed on the cube by `pos`; `ix v` is the main variable
of `v`, `el v` its multiplier; `cc` is `c_{uv}`. -/
structure ChoiceData (a A C : ℝ) {α : Type} [Fintype α] [DecidableEq α] (pos : α → V n)
    (E : Finset (Sym2 α)) (Y : Sym2 α → ℝ) (Pr : FinProd) (ix : α → Pr.ι)
    (el : α → Pr.Outcome → ℝ) (cc : Sym2 α → ℝ) : Prop where
  pos_law : ∀ i x, 0 < Pr.p i x
  edges : ∀ u v, s(u, v) ∈ E → (Q n).Adj (pos u) (pos v)
  degree : ∀ v, (deg E v : ℝ) ≤ (n : ℝ) ^ C
  copies : ∀ x, ((univ.filter fun v => pos v = x).card : ℝ) ≤ (n : ℝ) ^ C
  weight : IsWeight E Y
  deg_low : ∀ v, (n : ℝ) ^ (-A) ≤ wdeg Y v
  quot : QuotLe Y ((n : ℝ) ^ (-a))
  el_dep : ∀ v, Pr.DependsOn (el v) {ix v}
  el_nonneg : ∀ v ω, 0 ≤ el v ω
  el_mean : ∀ v, Pr.expect (el v) = 1
  dem_low : ∀ v ω, wdeg Y v * el v ω = 0 ∨ (n : ℝ) ^ (-A) ≤ wdeg Y v * el v ω
  dem_pos : ∀ x ω, ∑ v ∈ univ.filter (fun v => pos v = x), wdeg Y v * el v ω ≤ C
  dem_var : ∀ i ω, ∑ v ∈ univ.filter (fun v => ix v = i), wdeg Y v * el v ω ≤
    C * (1 + Real.log n) ^ C
  var_card : ∀ i, ((univ.filter fun v => ix v = i).card : ℝ) ≤ (n : ℝ) ^ C
  cc_eq : ∀ u v, Y s(u, v) ≠ 0 → cc s(u, v) = Pr.expect (fun ω => el u ω * el v ω) ∧ 1 ≤ cc s(u, v)
  cc_off : ∀ e, Y e = 0 → cc e = 1
  cc_ne : ∀ u v, cc s(u, v) ≠ 1 → ix u = ix v

/-- `Z_{uv} = Y_{uv} ℓ_u ℓ_v / c_{uv}` in the state `ω`. -/
noncomputable def choiceZ {α : Type} (Y : Sym2 α → ℝ) {Pr : FinProd} (el : α → Pr.Outcome → ℝ)
    (cc : Sym2 α → ℝ) (ω : Pr.Outcome) (e : Sym2 α) : ℝ :=
  Y e * prodEnds (fun v => el v ω) e / cc e

open Classical in
/-- **The choice theorem**, hypotheses (i) to (vi), for one graph. `m` is the number of vertical free edges with
two regions. The version for several graphs with the
same variables is `Proofs.choice_labelled`. -/
def ToolChoice : Prop :=
  ∀ a A B C : ℝ, 0 < a → 0 < A → 0 < B → 1 ≤ C → ∃ (K : ℝ) (n₁ : ℕ), 0 < K ∧ ∀ n ≥ n₁,
    ∀ (o : Option (Fin n)) (m : ℝ) (α : Type) (_ : Fintype α) (_ : DecidableEq α) (pos : α → V n)
      (E : Finset (Sym2 α)) (Y : Sym2 α → ℝ) (Pr : FinProd) (ix : α → Pr.ι)
      (el : α → Pr.Outcome → ℝ) (cc : Sym2 α → ℝ) (τ : Type) (_ : Fintype τ)
      (bad : τ → Pr.Outcome → Prop),
      ChoiceData a A C pos E Y Pr ix el cc → (o ≠ none → (2 : ℝ) ^ (freeExp * n) ≤ m) →
      -- (iv)
      (∀ ω, ∑ v, sgn (pos v) * (wdeg Y v * el v ω) = 0) →
      -- (v)
      TestFamily C n Pr bad →
      (∀ ω, (∀ t, ¬ bad t ω) → (∀ v, wdeg (choiceZ Y el cc ω) v ≤ 2 * (wdeg Y v * el v ω)) →
        (∀ j, HasGap (restrictTo (choiceZ Y el cc ω) (univ.filter fun v => pos v ∈ region o j))
          ((n : ℝ) ^ (-B))) ∧
        -- (vi)
        ∀ s, o = some s → m * (n : ℝ) ^ (-C) ≤ ∑ e ∈ E.filter (fun e => ∃ u v, e = s(u, v) ∧
          pos u s ≠ pos v s), choiceZ Y el cc ω e) →
      (∀ s, o = some s →
        ((E.filter fun e => ∃ u v, e = s(u, v) ∧ pos u s ≠ pos v s).card : ℝ) ≤ m * (n : ℝ) ^ C ∧
        ∃ I : Finset Pr.ι, (I.card : ℝ) ≤ m * (n : ℝ) ^ C ∧ Pr.DependsOn (fun ω =>
          ∑ v ∈ univ.filter (fun v => pos v s = false), sgn (pos v) * (wdeg Y v * el v ω)) I) →
      -- the state is good: no test occurs and `deg Z ≤ 2 D` everywhere
      ∃ (ω : Pr.Outcome) (W : Sym2 α → ℝ), (∀ t, ¬ bad t ω) ∧
        (∀ v, wdeg (choiceZ Y el cc ω) v ≤ 2 * (wdeg Y v * el v ω)) ∧ IsWeight E W ∧
        (∀ v, wdeg W v = wdeg Y v * el v ω) ∧
        ∀ e, |W e - choiceZ Y el cc ω e| ≤ K * (n : ℝ) ^ (-(a / 4)) * choiceZ Y el cc ω e

open Classical in
/-- **The lemma on the neighbors of dispersed centers.** `Al v` is the set of allowed neighbours of the
centre `v`. -/
def ToolStars : Prop :=
  ∀ c C : ℝ, 0 < c → 0 ≤ C → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (S : Finset (V n)) (Al : V n → Finset (V n)),
    (∀ v ∈ S, (∀ u ∈ Al v, (Q n).Adj v u) ∧ c * n ≤ (Al v).card) →
    (∀ x, ((S ∩ ball x (⌈8 * (C + 2)⌉₊ + 2)).card : ℝ) ≤ (n : ℝ) ^ C) →
    ∃ At : V n → Finset (V n), (∀ v ∈ S, At v ⊆ Al v ∧ c * n / 2 ≤ (At v).card) ∧
      ∀ u, ((S.filter fun v => u ∈ At v).card : ℝ) < (n : ℝ) ^ (1 / 8 : ℝ)

/-! ## The law of a block -/

/-! ## The cost of an obstruction -/

/-- `Â = 1_O + σ A`: `A` at the even vertices, `1 - A` at the odd vertices. -/
def hatA (A : Finset (V n)) (v : V n) : ℝ :=
  if IsEvenV v then (if v ∈ A then 1 else 0) else (if v ∈ A then 0 else 1)

/-- `E(A) = E_Y(Â)`. -/
noncomputable def cutE (Y : Sym2 (V n) → ℝ) (A : Finset (V n)) : ℝ := energy Y (hatA A)

/-- Check: `E(A) = Y[A] + Y[Aᶜ]`. -/
theorem cutE_eq {M : Finset (Sym2 (V n))} {Y : Sym2 (V n) → ℝ} (hY : IsWeight (freeE M) Y)
    (A : Finset (V n)) : cutE Y A = massIn Y A + massIn Y Aᶜ := by
  classical
  unfold cutE energy massIn
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ freeE M
  · induction e using Sym2.ind with
    | h u v =>
      have h := CubeParity.even_of_adj (show (Q n).Adj u v from (mem_freeE.1 he).1)
      have h1 : (∀ w ∈ s(u, v), w ∈ A) ↔ u ∈ A ∧ v ∈ A := by simp [Sym2.mem_iff]
      have h2 : (∀ w ∈ s(u, v), w ∈ Aᶜ) ↔ u ∉ A ∧ v ∉ A := by simp [Sym2.mem_iff]
      simp only [sqDiff_mk, h1, h2, hatA]
      by_cases hu : IsEvenV u
      · have hv : ¬ IsEvenV v := fun h' => h.1 h' hu
        by_cases a1 : u ∈ A <;> by_cases a2 : v ∈ A <;> simp [hu, hv, a1, a2]
      · have hv : IsEvenV v := h.2 hu
        by_cases a1 : u ∈ A <;> by_cases a2 : v ∈ A <;> simp [hu, hv, a1, a2]
  · rw [hY.off e he]; simp

open Classical in
/-- Capacities: `q d_u d_v`, and `δ/2000 · d_u d_v` on `J`. -/
noncomputable def capOf (M J : Finset (Sym2 (V n))) (d : V n → ℝ) (e : Sym2 (V n)) : ℝ :=
  if e ∈ freeE M then (if e ∈ J then deltaP n / 2000 else qP n) * prodEnds d e else 0

/-- **The lemma on three estimates with the constants of the article**: for `η = 1/100` the total is at most `0.15 D`.
-/
theorem three_estimates_text {mI mA cI yA yAc ap am D : ℝ} (hD : 0 ≤ D) (hcI : 0 ≤ cI) (hyAc : 0 ≤ yAc)
    (hap : 0 ≤ ap) (hobs : cI < mI) (hloss : mI ≤ mA - (1 - 1 / 100) * ap + am)
    (h1 : mA ≤ yA - yAc + 1 / 100 * D) (h2 : am ≤ 1 / 100 * (D + ap))
    (h3 : yA ≤ ap / 2 + 1 / 100 * (D + ap + cI)) : yA + yAc + ap + am ≤ 15 / 100 * D := by
  linarith

open Classical in
/-- **The lemma on scattered vertices.** Under the local condition, a dispersed part of
`I \ (A ∪ ∂*A)` is small compared with `A \ I`. `H_C = ⌈8 (C + 2)⌉ + 2`. -/
def ToolSparse : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Finset (Sym2 (V n))) (d : V n → ℝ)
    (I A L' : Finset (V n)), IsMatchingOf (Q n) M → (∀ v, 10 * deltaP n ≤ d v ∧ d v ≤ 2) →
    (∀ v ∈ I, ∑ y ∈ I.filter (fun y => s(v, y) ∈ freeE M), d y ≤ (qP n)⁻¹ + 2) →
    L' ⊆ I \ A → (∀ v ∈ L', ∀ y, s(v, y) ∈ freeE M → y ∈ A) →
    (∀ x, ((L' ∩ ball x (⌈8 * (C + 2)⌉₊ + 2)).card : ℝ) ≤ (n : ℝ) ^ C) →
      (L'.card : ℝ) ≤ 4 * (n : ℝ) ^ (-(7 / 8 : ℝ)) * (A \ I).card

/-! ## Representatives and tests -/

/-- `ξ = q⁴`. -/
noncomputable def xiP (n : ℕ) : ℝ := qP n ^ 4

open Classical in
/-- **The representatives lemma**, with the projection `Pj` characterized by its two useful properties.
`FD` and `WD` are the predictable families at scale `D`. They depend on the selection datum only. -/
structure Nets (L D : ℝ) (Y : Sym2 (V n) → ℝ) (Pj : (V n → ℝ) → V n → ℝ)
    (FD : Finset (Finset (V n))) (WD : Finset (V n → ℝ)) : Prop where
  proj₁ : ∀ f, ∑ v, wdeg Y v * (f v - Pj f v) ^ 2 ≤ 2 * energy Y f
  proj₂ : ∀ g, ∑ v, wdeg Y v * (iterP (walkOf Y) 1 (fun u => g u - Pj g u) v) ^ 2 ≤
    xiP n ^ 2 * ∑ v, wdeg Y v * g v ^ 2
  card_F : (FD.card : ℝ) ≤ 4 * Real.exp ((n : ℝ) ^ (-L) * D)
  card_W : (WD.card : ℝ) ≤ 4 * Real.exp ((n : ℝ) ^ (-L) * D)
  F_cost : ∀ ψ ∈ FD, cutE Y ψ ≤ 21 * D
  F_net : ∀ S : Finset (V n), cutE Y S ≤ D → ∃ ψ ∈ FD, ∑ v ∈ symmDiff S ψ, wdeg Y v ≤ 20 * cutE Y S
  W_size : ∀ w ∈ WD, ∑ v, wdeg Y v * w v ^ 2 ≤ (2 * (n : ℝ) ^ 2) ^ 2 * D
  W_net : ∀ g : V n → ℝ, ∑ v, wdeg Y v * g v ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 * D →
    ∃ w ∈ WD, ∀ v, |iterP (walkOf Y) 1 (Pj g) v - w v| ≤ qP n / 8

/-- **The representatives lemma.** -/
def StepNets : Prop :=
  ∀ B₀ L : ℝ, 0 < B₀ → 0 < L → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Finset (Sym2 (V n)))
    (o : Option (Fin n)) (k : V n → ℝ) (x Y : Sym2 (V n) → ℝ) (BB : Finset (Sym2 (V n))),
    DrawData B₀ M o k x Y BB → ∃ Pj : (V n → ℝ) → V n → ℝ, ∀ D : ℝ, 1 ≤ D →
      ∃ (FD : Finset (Finset (V n))) (WD : Finset (V n → ℝ)), Nets L D Y Pj FD WD

/-- Indicator of a subset of the cube. -/
def indV (A : Finset (V n)) (v : V n) : ℝ := if v ∈ A then 1 else 0

open Classical in
/-- The predictable set `A = {v : (P ψ)_v + (w₀)_v ≤ q}`. -/
noncomputable def predA (Y : Sym2 (V n) → ℝ) (ψ : Finset (V n)) (w : V n → ℝ) : Finset (V n) :=
  univ.filter fun v => iterP (walkOf Y) 1 (indV ψ) v + w v ≤ qP n

open Classical in
/-- **The lemma on the cut tests**, conclusions in a state `G`, for a scale `D` and a pair `(ψ, w)`. `X = ℓ - 1`,
`ω = q/8`, `e_D = n^{-10} D`, `J` the chords without late double. -/
structure CutTests (C D : ℝ) (M : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ)
    (BB G : Finset (Sym2 (V n))) (T ψ : Finset (V n)) (w : V n → ℝ) : Prop where
  /-- (i) -/
  balance : |muOf (fun v => dOf M G v - (n : ℝ) ^ (-20 : ℝ) * wdeg Y v) (predA Y ψ w) -
    (massIn Y (predA Y ψ w) - massIn Y (predA Y ψ w)ᶜ)| ≤ 2 * ((n : ℝ) ^ (-10 : ℝ) * D)
  /-- (ii) -/
  lines : ((univ.filter fun v : V n =>
      (∃ u, s(u, v) ∈ freeE M ∧ (hatA (predA Y ψ w) u ≠ hatA (predA Y ψ w) v ∨
        hatA ψ u ≠ hatA ψ v)) ∧
      (qP n / 8 < |iterP (walkOf Y) 1 (fun u => if u ∈ ψ then ellOf M G Y u - 1 else 0) v| ∨
        qP n / 8 < |iterP (walkOf Y) 1 (fun u => ellOf M G Y u - 1) v|)).card : ℝ) ≤
    (n : ℝ) ^ (-10 : ℝ) * D
  /-- (iii) -/
  kept : (1 - C * zetaP n) * massIn Y (predA Y ψ w) - (n : ℝ) ^ (-10 : ℝ) * D ≤
    massIn (fun e => if e ∈ chords M G T ∩ BB then 0 else Y e * prodEnds (ellOf M G Y) e)
      (predA Y ψ w)

open Classical in
/-- **The lemma on the cut tests.** `L` and `C₀` are large in terms of `B₀`. The families are fixed before the
state `ω`. -/
def StepCutTests : Prop :=
  ∀ B₀ c C : ℝ, 0 < B₀ → 0 < c → 0 < C → ∀ L C₀ : ℝ, 4 * (10 + B₀ + 30) < L →
    4 * (10 + B₀ + 30) < C₀ → ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (k : V n → ℝ) (x Y : Sym2 (V n) → ℝ)
      (BB : Finset (Sym2 (V n))) (Pj : (V n → ℝ) → V n → ℝ) (FD : ℕ → Finset (Finset (V n)))
      (WD : ℕ → Finset (V n → ℝ)) (μ : FinDist (DrawState n)), DrawData B₀ M o k x Y BB →
      (∀ i : ℕ, Nets L (2 ^ i) Y Pj (FD i) (WD i)) → LawCore c C M k x Y BB μ →
      μ.prob (fun ω => ¬ ((∀ z, (((univ.filter fun v : V n =>
          qP n / 8 < |iterP (walkOf Y) 1 (fun u => ellOf M ω.1 Y u - 1) v|) ∩
            ball z (⌈8 * ((4 : ℝ) + 2)⌉₊ + 2)).card : ℝ) ≤ (n : ℝ) ^ (4 : ℕ)) ∧
        ∀ i : ℕ, (n : ℝ) ^ C₀ ≤ 2 ^ i → (2 : ℝ) ^ i ≤ 2 * 2 ^ n → ∀ ψ ∈ FD i, ∀ w ∈ WD i,
          CutTests C (2 ^ i) M Y BB ω.1 ω.2 ψ w)) ≤ v n

end Combined
