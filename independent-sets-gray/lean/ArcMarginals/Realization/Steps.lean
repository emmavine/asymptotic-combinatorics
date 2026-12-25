module

public import ArcMarginals.Realization.Exact
public import ArcMarginals.Realization.CubeAdmissible
public import ArcMarginals.Toolbox.Defs.Circuits

@[expose] public section

/-!
# The steps of the proof, and the chain

Each step is stated as a proposition and proved in a later file. `realization_of_steps` shows how the steps give
`RealizationTheorem`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization

open Finset Filter Topology Matrix

/-! ## Common hypotheses -/

/-- Dispersed matrix of exponents `(a, D)` and constant `cd`, at rank `n`, with threshold function `nn`: rows and
columns have at most `n^D` nonzero entries, and the local norm on polynomial sets is at most `cd n^{-a}`. -/
structure Dispersed {α β : Type} [Fintype α] [Fintype β] (a D cd : ℝ) (nn : ℕ → ℕ) (n : ℕ)
    (W : α → β → ℝ) : Prop where
  row_deg : ∀ x, ((univ.filter fun y => W x y ≠ 0).card : ℝ) ≤ (n : ℝ) ^ D
  col_deg : ∀ y, ((univ.filter fun x => W x y ≠ 0).card : ℝ) ≤ (n : ℝ) ^ D
  localNorm : ∀ C : ℕ, nn C ≤ n → ∀ (S : Finset α) (T : Finset β),
    (S.card : ℝ) ≤ (n : ℝ) ^ C → (T.card : ℝ) ≤ (n : ℝ) ^ C → LocalNormLE W S T (cd * (n : ℝ) ^ (-a))

/-- Nonnegative rectangular matrix with all row and column sums equal to one. -/
structure Bistochastic₂ {α β : Type} [Fintype α] [Fintype β] (W : α → β → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ W x y
  row : ∀ x, ∑ y, W x y = 1
  col : ∀ y, ∑ x, W x y = 1

/-- A *sector*: a doubly stochastic block, dispersed, with polynomial spectral gap and `log m ≤ n^D`. -/
structure SectorData {α β : Type} [Fintype α] [Fintype β] (a B D cd : ℝ) (nn : ℕ → ℕ) (n : ℕ)
    (W : α → β → ℝ) : Prop where
  bisto : Bistochastic₂ W
  dispersed : Dispersed a D cd nn n W
  gap : HasBlockGap W univ univ ((n : ℝ) ^ (-B))
  size : Real.log (Fintype.card α) ≤ (n : ℝ) ^ D

/-! ## Step: balanced slicing -/

open Classical in
/-- Rows (`inl`) or columns (`inr`) of copy `j` that are active in the outcome `ω`. -/
noncomputable def activeSet {P : ArcMarginals.FinProd} {α β γ : Type} [Fintype γ] {k : ℕ}
    (act : P.Outcome → Fin k → α ⊕ β → Bool) (ω : P.Outcome) (j : Fin k) (e : γ → α ⊕ β) : Finset γ :=
  univ.filter fun x => act ω j (e x) = true

/-- `P` carries one independent variable per group, `grp` sends a place to its group. -/
def StepSlicing : Prop :=
  ∀ (a B D C cd p : ℝ) (k : ℕ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → 0 < p →
  ∃ cp : ℝ, 0 < cp ∧ ∀ nn : ℕ → ℕ, ∃ Kw : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ nv : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (W : α → β → ℝ)
      (P : ArcMarginals.FinProd) (grp : α ⊕ β → P.ι) (act : P.Outcome → Fin k → α ⊕ β → Bool),
      Bistochastic₂ W → Dispersed a D cd nn n W → HasBlockGap W univ univ ((n : ℝ) ^ (-B) / 2) →
      Real.log (Fintype.card α) ≤ (n : ℝ) ^ D →
      (∀ g, ((univ.filter fun z => grp z = g).card : ℝ) ≤ (Real.log n) ^ C) →
      (∀ x y, W x y ≠ 0 → grp (Sum.inl x) ≠ grp (Sum.inr y)) →
      (∀ ω ω' j z, ω (grp z) = ω' (grp z) → act ω j z = act ω' j z) →
      (∀ j z, P.prob (fun ω => act ω j z = true) = p) →
      (∀ ω j, (activeSet act ω j Sum.inl).card = (activeSet act ω j Sum.inr).card) →
      ∃ q : P.Outcome → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
        -- every outcome carries balanced weights with a gap
        (∀ ω, q ω ≠ 0 → ∀ j : Fin k, ∃ W' : α → β → ℝ,
          (∀ x y, 0 ≤ W' x y) ∧
          (∀ x y, W' x y ≠ 0 → act ω j (Sum.inl x) = true ∧ act ω j (Sum.inr y) = true) ∧
          (∀ x, act ω j (Sum.inl x) = true → ∑ y, W' x y = 1) ∧
          (∀ y, act ω j (Sum.inr y) = true → ∑ x, W' x y = 1) ∧
          (∀ x y, act ω j (Sum.inl x) = true → act ω j (Sum.inr y) = true →
            |W' x y - W x y / p| ≤ Kw * (n : ℝ) ^ (-a / 4) * (W x y / p)) ∧
          HasBlockGap W' (activeSet act ω j Sum.inl) (activeSet act ω j Sum.inr) (cp * (n : ℝ) ^ (-B))) ∧
        -- density
        (∀ ω, q ω ≤ Real.exp (ε n * (k * (Fintype.card α + Fintype.card β))) * P.weight ω) ∧
        -- total variation on polynomially many variables
        (∀ e L : ℝ, nv e L ≤ n → ∀ (F : Finset P.ι) (E : P.Outcome → Prop), (F.card : ℝ) ≤ (n : ℝ) ^ e →
          (∀ ω ω', (∀ i ∈ F, ω i = ω' i) → (E ω ↔ E ω')) →
          |prob q E - P.prob E| ≤ (n : ℝ) ^ (-L))

/-! ## Step: reversible circuits and the law of a matching -/

/-- `L = ⌈n^{B+D+4}⌉`. -/
noncomputable def circL (B D : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (B + D + 4)⌉₊

/-- Loops and circuits of length in `[L, 2L]`. -/
def AdmLength {ρ : Type} [Fintype ρ] [DecidableEq ρ] (c : Toolbox.Circuit ρ) (L : ℕ) : Prop :=
  c.rows.card = 1 ∨ (L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L)

/-- `θ = e^{-1} - e^{-2}`. -/
noncomputable def theta : ℝ := Real.exp (-1) - Real.exp (-2)

open Classical in
/-- The law `μ` restricted to the matchings of the support and normalized. -/
noncomputable def muHat {ρ χ : Type} [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ]
    (W : ρ → χ → ℝ) (μ : (ρ ≃ χ) → ℝ) (h : ρ ≃ χ) : ℝ :=
  (if ∀ u, W u (h u) ≠ 0 then μ h else 0) / ∑ h' ∈ univ.filter (fun h' : ρ ≃ χ => ∀ u, W u (h' u) ≠ 0), μ h'

open Classical in
/-- and for one sector. -/
def StepCouplings : Prop :=
  ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧
  ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∃ C₁ : ℝ, ∀ cd : ℝ, 0 < cd → ∀ nn : ℕ → ℕ,
    ∀ e : ℝ, 1 ≤ e → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ Lm : ℝ → ℝ → ℝ, ∃ nm : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ρ χ : Type) [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ] (W : ρ → χ → ℝ),
      SectorData a B D cd nn n W →
      ∃ (μ : (ρ ≃ χ) → ℝ) (K : (ρ ≃ χ) → Toolbox.Circuit ρ → ℝ) (Us : Toolbox.Circuit ρ → Finset ρ)
        (near : ρ → Finset ρ),
        (∀ h, 0 ≤ μ h) ∧ (∀ h : ρ ≃ χ, (∀ u, W u (h u) ≠ 0) → 0 < μ h) ∧ (∀ h c, 0 ≤ K h c) ∧
        (∀ h c, K h c ≠ 0 → AdmLength c (circL B D n) ∧ ∀ u ∈ c.rows, W u (h (c.σ u)) ≠ 0) ∧
        -- (1) reversibility and local reading
        (∀ h c, (∀ u, W u (h u) ≠ 0) → μ h * K h c = μ (c.act h) * K (c.act h) c.rev) ∧
        (∀ c, Us c.rev = Us c ∧ ((Us c).card : ℝ) ≤ (n : ℝ) ^ C₁) ∧
        (∀ c, AdmLength c (circL B D n) → c.rows ⊆ Us c) ∧
        (∀ h h' c, (∀ u, W u (h u) ≠ 0) → (∀ u, W u (h' u) ≠ 0) → (∀ u ∈ Us c, h u = h' u) →
          K h c = K h' c) ∧
        (∀ x, ((near x).card : ℝ) ≤ (n : ℝ) ^ C₁ ∧ ∀ c, x ∈ Us c → ∃ u ∈ near x, u ∈ c.rows) ∧
        (∀ h : ρ ≃ χ, (∀ u, W u (h u) ≠ 0) → ∃ (_ : Fintype (Toolbox.Circuit ρ)),
          -- (2) masses
          (∀ u, |∑ c ∈ univ.filter (fun c : Toolbox.Circuit ρ => u ∈ c.rows), K h c - theta| ≤ ε n) ∧
          (∀ u v, |∑ c ∈ univ.filter (fun c : Toolbox.Circuit ρ => u ∈ c.rows ∧ c.σ u = v), K h c -
              theta * W u (h v)| ≤ ε n * W u (h v)) ∧
          (∀ u, ∑ c ∈ univ.filter (fun c : Toolbox.Circuit ρ => u ∈ c.rows), K h c ≤ C₂) ∧
          -- (3) access avoiding a polynomial set
          ∀ S : Finset ρ, (S.card : ℝ) ≤ (n : ℝ) ^ e → ∃ Ex : Finset ρ,
            (Ex.card : ℝ) ≤ ε n * S.card ∧
            (∀ u, u ∉ Ex → ∀ r, r ∉ Ex → c * W u (h r) ≤
              ∑ c ∈ univ.filter (fun c : Toolbox.Circuit ρ => u ∈ c.rows ∧ c.σ u = r ∧
                ∀ v ∈ c.rows, v ∈ S → v = u ∨ v = r), K h c) ∧
            ∀ u, u ∉ Ex → ∑ v ∈ S ∪ Ex, W u (h v) ≤ 1 / 2) ∧
        -- marginals and density of the normalized law
        (∀ u v, |prob (muHat W μ) (fun h => h u = v) - W u v| ≤ ε n * W u v) ∧
        (∀ h, muHat W μ h ≤ Real.exp ((1 + ε n) * Fintype.card ρ) * ∏ u, W u (h u)) ∧
        -- matrix concentration
        (∀ c' M₂ : ℝ, nm c' M₂ ≤ n → ∀ d : ℕ, (d : ℝ) ≤ Real.exp ((n : ℝ) ^ c') →
          ∀ A : ρ → χ → Matrix (Fin d) (Fin d) ℝ,
            (∀ u v, (A u v).PosSemidef ∧ ((n : ℝ) ^ (-(Lm c' M₂)) • 1 - A u v).PosSemidef) →
            (1 - ∑ u, ∑ v, W u v • A u v).PosSemidef →
            prob (muHat W μ) (fun h => ¬ ((10 : ℝ) • 1 - ∑ u, A u (h u)).PosSemidef) ≤
              Real.exp (-(n : ℝ) ^ M₂))

/-! ## Landmarks: common objects on a set of pieces -/

section Pieces

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Pieces with imposed exit. -/
def exits (R : Finset (ι × ι)) : Finset ι := R.image Prod.fst

/-- Pieces with imposed entry. -/
def entries (R : Finset (ι × ι)) : Finset ι := R.image Prod.snd

/-- The pieces of level `i`. -/
def levelSet {k : ℕ} (lev : ι → ZMod k) (i : ZMod k) : Finset ι := univ.filter fun x => lev x = i

/-- Landmarks: at most one per exit and per entry, each going up one level. -/
structure PartialWiring {k : ℕ} (lev : ι → ZMod k) (R : Finset (ι × ι)) : Prop where
  matching : ∀ p ∈ R, ∀ q ∈ R, (p.1 = q.1 ↔ p.2 = q.2)
  step : ∀ p ∈ R, lev p.2 = lev p.1 + 1

/-- Weights on the free places: supported on free exits and entries, one level up, doubly stochastic there. -/
structure FreeWeights {k : ℕ} (lev : ι → ZMod k) (R : Finset (ι × ι)) (Ps : ι → ι → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ Ps x y
  supp : ∀ x y, Ps x y ≠ 0 → lev y = lev x + 1 ∧ x ∉ exits R ∧ y ∉ entries R
  row : ∀ x, x ∉ exits R → ∑ y, Ps x y = 1
  col : ∀ y, y ∉ entries R → ∑ x, Ps x y = 1

/-- Gap `≥ c` for each passage between two levels, on the free places. -/
def PassGap {k : ℕ} (lev : ι → ZMod k) (R : Finset (ι × ι)) (Ps : ι → ι → ℝ) (c : ℝ) : Prop :=
  ∀ i, HasBlockGap Ps (levelSet lev i \ exits R) (levelSet lev (i + 1) \ entries R) c

/-- The product law of the free couplings, seen as a law on permutations of the pieces that
contain the landmarks. -/
structure ProductLawOK (R : Finset (ι × ι)) (Ps : ι → ι → ℝ) (εn : ℝ) (μ : Equiv.Perm ι → ℝ) : Prop where
  nonneg : ∀ h, 0 ≤ μ h
  sum_one : ∑ h, μ h = 1
  supp : ∀ h, μ h ≠ 0 → (∀ p ∈ R, h p.1 = p.2) ∧ ∀ x, x ∉ exits R → Ps x (h x) ≠ 0
  marginal : ∀ x, x ∉ exits R → ∀ y, |prob μ (fun h => h x = y) - Ps x y| ≤ εn * Ps x y
  density : ∀ h, μ h ≤ Real.exp ((1 + εn) * (univ \ exits R).card) * ∏ x ∈ univ \ exits R, Ps x (h x)

open Classical in
/-- Matrix concentration for the free couplings. -/
def MatrixConc (R : Finset (ι × ι)) (Ps : ι → ι → ℝ) (μ : Equiv.Perm ι → ℝ) (n : ℕ)
    (Lm : ℝ → ℝ → ℝ) (nm : ℝ → ℝ → ℕ) : Prop :=
  ∀ c' M₂ : ℝ, nm c' M₂ ≤ n → ∀ d : ℕ, (d : ℝ) ≤ Real.exp ((n : ℝ) ^ c') →
    ∀ A : ι → ι → Matrix (Fin d) (Fin d) ℝ,
      (∀ x y, (A x y).PosSemidef ∧ ((n : ℝ) ^ (-(Lm c' M₂)) • 1 - A x y).PosSemidef) →
      (1 - ∑ x, ∑ y, Ps x y • A x y).PosSemidef →
      prob μ (fun h => ¬ ((10 : ℝ) • 1 - ∑ x ∈ univ \ exits R, A x (h x)).PosSemidef) ≤
        Real.exp (-(n : ℝ) ^ M₂)

/-- Every cycle of `h` meets a landmark. -/
def CyclesMeet (R : Finset (ι × ι)) (h : Equiv.Perm ι) : Prop := ∀ x, ∃ y, h.SameCycle x y ∧ y ∈ exits R

/-- Outcome of the repair by local actions (the local lemma for replacements applied to the product law): a joint law of the
initial state `h₀`, the final state `h₁` and the set `T` of touched sites. -/
structure RepairOK (R : Finset (ι × ι)) (Ps : ι → ι → ℝ) (n : ℕ) (M sx εn : ℝ) (μ : Equiv.Perm ι → ℝ)
    (J : Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ J ω
  initial : ∀ h, prob J (fun ω => ω.1 = h) = μ h
  supp : ∀ ω, J ω ≠ 0 → (∀ p ∈ R, ω.2.1 p.1 = p.2) ∧ (∀ x, x ∉ exits R → Ps x (ω.2.1 x) ≠ 0) ∧
    CyclesMeet R ω.2.1 ∧ (∀ x, x ∉ ω.2.2 → ω.2.1 x = ω.1 x) ∧ Disjoint ω.2.2 (exits R)
  /-- The density bound. -/
  density : ∀ h, prob J (fun ω => ω.2.1 = h) ≤ Real.exp (εn * Fintype.card ι) * μ h
  /-- The touched-site bound, for weights below the inverse of the support size -/
  touched : ∀ w : ι → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ (n : ℝ) ^ (-sx)) →
    ∑ ω, J ω * ∏ x ∈ ω.2.2, (1 + w x) ≤ Real.exp ((n : ℝ) ^ (-M) * ∑ x, w x)

/-! ## Step: access to the landmarks -/

/-- Data for the access to the landmarks. -/
structure LandmarkData {k : ℕ} (a B D cd : ℝ) (nn : ℕ → ℕ) (n : ℕ) (lev : ι → ZMod k)
    (R : Finset (ι × ι)) (Ps : ι → ι → ℝ) : Prop where
  levels : ∀ i j, (levelSet lev i).card = (levelSet lev j).card
  size : Real.log (Fintype.card ι) ≤ (n : ℝ) ^ D
  wiring : PartialWiring lev R
  weights : FreeWeights lev R Ps
  dispersed : Dispersed a D cd nn n Ps
  gap : PassGap lev R Ps ((n : ℝ) ^ (-B))

/-- The access conditions, with `χ = n^{-d}`. -/
structure Access (R : Finset (ι × ι)) (Ps : ι → ι → ℝ) (A Z : Finset ι) (n t : ℕ) (d c C : ℝ) : Prop where
  subA : A ⊆ exits R
  subZ : Z ⊆ entries R
  accA : ∀ v, v ∉ exits R → c * (n : ℝ) ^ (-d) ≤ Toolbox.iterP Ps t (fun x => if x ∈ A then 1 else 0) v
  accZ : ∀ v, v ∉ entries R →
    c * (n : ℝ) ^ (-d) ≤ Toolbox.iterP (fun x y => Ps y x) t (fun x => if x ∈ Z then 1 else 0) v
  accsup : ∀ j, t ≤ 2 * j → j ≤ t → ∀ v,
    Toolbox.iterP Ps j (fun x => if x ∈ A then 1 else 0) v ≤ C * (n : ℝ) ^ (-d) ∧
    Toolbox.iterP (fun x y => Ps y x) j (fun x => if x ∈ Z then 1 else 0) v ≤ C * (n : ℝ) ^ (-d)

end Pieces

/-- (): the product law can be repaired so that every cycle meets a landmark. -/
def StepLandmarks : Prop :=
  ∀ (a B D cd d M : ℝ) (t : ℕ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → 0 < d → 0 < M → Even t →
    d + 2 < a * t / 8 → ∃ k₀ : ℕ, ∃ sx : ℝ, 0 < sx ∧ ∀ k ≥ k₀, ∀ c C : ℝ, 0 < c → 0 < C → ∀ nn : ℕ → ℕ,
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ Lm : ℝ → ℝ → ℝ, ∃ nm : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lev : ι → ZMod k) (R : Finset (ι × ι)) (Ps : ι → ι → ℝ)
      (A Z : Finset ι), LandmarkData a B D cd nn n lev R Ps → Access R Ps A Z n t d c C →
      ∃ (μ : Equiv.Perm ι → ℝ) (J : Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ),
        ProductLawOK R Ps (ε n) μ ∧ MatrixConc R Ps μ n Lm nm ∧ RepairOK R Ps n M sx (ε n) μ J

/-! ## Step: one single circuit  -/

section System

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The level system, with one sector per passage. -/
structure SystemData {k : ℕ} (a B D cd : ℝ) (nn : ℕ → ℕ) (n : ℕ) (lev : ι → ZMod k) (P : ι → ι → ℝ)
    (Γ : SimpleGraph ι) : Prop where
  levels : ∀ i j, (levelSet lev i).card = (levelSet lev j).card
  size : Real.log (Fintype.card ι) ≤ (n : ℝ) ^ D
  weights : FreeWeights lev ∅ P
  dispersed : Dispersed a D cd nn n P
  gap : PassGap lev ∅ P ((n : ℝ) ^ (-B))
  degree : ∀ x, (Nat.card {y // Γ.Adj x y} : ℝ) ≤ (n : ℝ) ^ D
  contains : ∀ x y, P x y ≠ 0 → x = y ∨ Γ.Adj x y

open Classical in
/-- `D ∩ B_Γ(x, H₀)`. -/
noncomputable def inBall (Γ : SimpleGraph ι) (H₀ : ℕ) (x : ι) (S : Finset ι) : Finset ι :=
  S.filter fun y => ∃ w : Γ.Walk x y, w.length ≤ H₀

/-- Pieces touched by the network. -/
def touchedBy (R : Finset (ι × ι)) : Finset ι := exits R ∪ entries R

end System

/-- for one class without satellites: a random network, the product law on the free places, the
repair, and a merge into one circuit that changes landmarks only. -/
def StepSystem : Prop :=
  ∀ (a B D cd M : ℝ) (H₀ : ℕ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → 0 < M →
  ∃ k₀ cD : ℕ, ∃ sx : ℝ, 0 < sx ∧ ∀ k ≥ k₀, ∀ nn : ℕ → ℕ,
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ Lm : ℝ → ℝ → ℝ, ∃ nm : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lev : ι → ZMod k) (P : ι → ι → ℝ) (Γ : SimpleGraph ι),
      SystemData a B D cd nn n lev P Γ →
      ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℝ) (R : Ω → Finset (ι × ι)) (Ps : Ω → ι → ι → ℝ)
        (μ : Ω → Equiv.Perm ι → ℝ) (J : Ω → Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ)
        (H : Ω → Equiv.Perm ι → Equiv.Perm ι),
        (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
        (∀ x, prob q (fun ω => x ∈ touchedBy (R ω)) ≤ (n : ℝ) ^ (-M)) ∧
        ∀ ω, q ω ≠ 0 →
          PartialWiring lev (R ω) ∧ (∀ p ∈ R ω, P p.1 p.2 ≠ 0) ∧
          ((touchedBy (R ω)).card : ℝ) ≤ Fintype.card ι * (n : ℝ) ^ (-M) ∧
          (∀ x, (inBall Γ H₀ x (touchedBy (R ω))).card ≤ cD) ∧
          FreeWeights lev (R ω) (Ps ω) ∧
          (∀ x y, x ∉ exits (R ω) → y ∉ entries (R ω) → |Ps ω x y - P x y| ≤ ε n * P x y) ∧
          ProductLawOK (R ω) (Ps ω) (ε n) (μ ω) ∧ MatrixConc (R ω) (Ps ω) (μ ω) n Lm nm ∧
          RepairOK (R ω) (Ps ω) n M sx (ε n) (μ ω) (J ω) ∧
          ∀ h₀ h₁ T, J ω (h₀, h₁, T) ≠ 0 → IsCircuit (H ω h₁) ∧ (∀ x, P x (H ω h₁ x) ≠ 0) ∧
            ∀ x, x ∉ exits (R ω) → H ω h₁ x = h₁ x

/-! ## Assembly -/

/-- Constants, routing and access after removal: from couplings to the access to the landmarks. -/
def StepLandmarksAssembly : Prop := StepCouplings → StepLandmarks

/-- Routing, removals, exchangers and merging: from the access to the landmarks to the single circuit. -/
def StepSystemAssembly : Prop := StepLandmarks → StepSystem

/-- Slicing into levels, the single circuit, then density, marginals and energy. -/
def StepOneClass : Prop := StepSlicing → StepSystem → ApproximateOneClass

/-- Reduction of `r` classes to one. -/
def StepReduction : Prop := StepCouplings → ApproximateOneClass → ApproximateTheorem

/-- **The chain.** Each step is a hypothesis here; all of them are proved in later files. -/
theorem realization_of_steps (hSlice : StepSlicing) (hCoup : StepCouplings) (hLand : StepLandmarksAssembly)
    (hSys : StepSystemAssembly) (hOne : StepOneClass) (hRed : StepReduction) : RealizationTheorem :=
  realization_of_approximate (hRed hCoup (hOne hSlice (hSys (hLand hCoup))))

/-- With the same hypotheses: the walk of the hypercube, at large dimension, is exactly a mixture of
Hamiltonian circuits. -/
theorem cube_of_steps (hSlice : StepSlicing) (hCoup : StepCouplings) (hLand : StepLandmarksAssembly)
    (hSys : StepSystemAssembly) (hOne : StepOneClass) (hRed : StepReduction) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ ν : Equiv.Perm (ArcMarginals.V n) → ℝ, CircuitLaw (Cube.cubeW n) ν ∧ ∀ x y, marg ν x y = Cube.cubeW n x y :=
  Cube.cube_consequence
    (marginals_of_realization (realization_of_steps hSlice hCoup hLand hSys hOne hRed))

end Realization
