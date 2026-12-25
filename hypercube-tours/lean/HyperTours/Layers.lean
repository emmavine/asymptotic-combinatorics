module

public import HyperTours.Named
public import Tours.Concentration

/-!
# The named statements of Sections 4 to 7 of the article

Definitions and statements, and the non-vacuity of the hypotheses. The statements are proved in
the folders `Prob`, `Layer` and `Join`; the implications between them are in `Skeleton.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace HyperTours

open Tours

/-! ## Parameters (article, (3.6)) -/

structure Params where
  τ : ℝ
  ρ : ℝ
  a : ℝ
  J : ℕ

namespace Params

def ν (P : Params) : ℝ := 5 * P.ρ
noncomputable def θ (P : Params) : ℝ := P.ρ ^ 2 / 10 ^ 4

structure Valid (P : Params) (s : ℝ) : Prop where
  τ1 : 1 < P.τ
  τs : 1 / s < P.τ
  ρ0 : 0 < P.ρ
  ρ1 : P.ρ < 1 / 40
  ρs : P.ρ < s / (8 * (s + 1))
  a1 : 1 < P.a
  aθ : P.τ + 6 < P.a * P.θ / s
  J4 : 4 * (P.τ + 6) < P.J

/-- `ℓ = ⌊d^{1-ρ}⌋`. -/
noncomputable def ℓ (P : Params) (d : ℕ) : ℕ := ⌊(d : ℝ) ^ (1 - P.ρ)⌋₊
noncomputable def h0 (P : Params) (d : ℕ) : ℝ := (d : ℝ) ^ (-1 + P.θ)
noncomputable def h1 (P : Params) (d : ℕ) : ℝ := (d : ℝ) ^ (-1 + 2 * P.ρ)

end Params

lemma exists_params {s : ℝ} (hs : 0 < s) : ∃ P : Params, P.Valid s := by
  set τ : ℝ := max 1 (1 / s) + 1 with hτ
  set ρ : ℝ := min (1 / 40) (s / (8 * (s + 1))) / 2 with hρ
  have hρ0 : 0 < ρ := by
    have : 0 < s / (8 * (s + 1)) := by positivity
    exact half_pos (lt_min (by norm_num) this)
  set θ : ℝ := ρ ^ 2 / 10 ^ 4 with hθ
  have hθ0 : 0 < θ := by positivity
  set a : ℝ := max 1 ((τ + 6) * s / θ) + 1 with ha
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 * (τ + 6))
  have hm1 : min (1 / 40) (s / (8 * (s + 1))) ≤ 1 / 40 := min_le_left _ _
  have hm2 : min (1 / 40) (s / (8 * (s + 1))) ≤ s / (8 * (s + 1)) := min_le_right _ _
  refine ⟨⟨τ, ρ, a, J⟩, ?_, ?_, hρ0, ?_, ?_, ?_, ?_, hJ⟩
  · exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  · exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  · change ρ < 1 / 40
    linarith
  · change ρ < s / (8 * (s + 1))
    linarith
  · exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  · change τ + 6 < a * θ / s
    have h1 : (τ + 6) * s / θ < a := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    rw [div_lt_iff₀ hθ0] at h1
    rwa [lt_div_iff₀ hs]

/-! ## Objects on the cube -/

/-- Independent exponential marks of mean one. -/
noncomputable def marks (d : ℕ) : Measure (Sym2 (Cube d) → ℝ) :=
  Measure.pi fun _ => expMeasure 1

/-- `(d Y_e)^{1/s}`. -/
noncomputable def wt (s : ℝ) (d : ℕ) (Y : Sym2 (Cube d) → ℝ) (e : Sym2 (Cube d)) : ℝ :=
  ((d : ℝ) * max (Y e) 0) ^ (1 / s)

def flipAt {d : ℕ} (i : Fin d) (x : Cube d) : Cube d := Function.update x i (!x i)

/-- The parallel neighbours of an edge. -/
def parNb {d : ℕ} (e : Sym2 (Cube d)) : Finset (Sym2 (Cube d)) :=
  (univ.image fun i => Sym2.map (flipAt i) e).erase e

/-- `V(R)`. -/
def vertsOf {d : ℕ} (R : Finset (Sym2 (Cube d))) : Finset (Cube d) :=
  univ.filter fun v => ∃ e ∈ R, v ∈ e

/-- Admissible reserved matchings (article, (3.7)). -/
structure Admissible (P : Params) (d : ℕ) (R : Finset (Sym2 (Cube d))) : Prop where
  edges : ∀ e ∈ R, e ∈ (Q d).edgeSet
  matching : ∀ v, #{e ∈ R | v ∈ e} ≤ 1
  near : ∀ v, (#((Q d).neighborFinset v ∩ vertsOf R) : ℝ) ≤ (d : ℝ) ^ P.ν
  par : ∀ e ∈ (Q d).edgeSet, #(parNb e ∩ R) ≤ P.J

lemma admissible_empty (P : Params) (d : ℕ) : Admissible P d ∅ :=
  ⟨by simp, by simp, fun v => by
    simpa [vertsOf] using Real.rpow_nonneg (Nat.cast_nonneg d) _, by simp⟩

/-- The graph with edge set `M`. -/
abbrev gr {d : ℕ} (M : Finset (Sym2 (Cube d))) : SimpleGraph (Cube d) :=
  SimpleGraph.fromEdgeSet (M : Set (Sym2 (Cube d)))

/-- The number of cycles of a `2`-factor (its connected components). -/
noncomputable def numCycles {d : ℕ} (M : Finset (Sym2 (Cube d))) : ℕ :=
  Nat.card (gr M).ConnectedComponent

/-- The number of cycles of length at most `l`. -/
noncomputable def numShort {d : ℕ} (M : Finset (Sym2 (Cube d))) (l : ℕ) : ℕ :=
  Nat.card {K : (gr M).ConnectedComponent // K.supp.ncard ≤ l}

/-- Eligible edges (article, Section 6.3). -/
def Eligible (P : Params) (d : ℕ) (R : Finset (Sym2 (Cube d))) (Y : Sym2 (Cube d) → ℝ)
    (e : Sym2 (Cube d)) : Prop :=
  e ∈ (Q d).edgeSet ∧ e ∉ R ∧ Y e ≤ P.h0 d ∧
    ∀ f ∈ parNb e, ({e' | e' ∈ parNb f ∧ Y e' ≤ P.h0 d}.ncard : ℝ) ≤ (d : ℝ) ^ (2 * P.θ)

/-- The class `𝒫(R)`. -/
def GoodFactor (P : Params) (d : ℕ) (R : Finset (Sym2 (Cube d))) (Y : Sym2 (Cube d) → ℝ)
    (M : Finset (Sym2 (Cube d))) : Prop :=
  IsTwoFactor (Q d) M ∧ R ⊆ M ∧
    (numShort M (P.ℓ d) : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-P.τ - 3) ∧
    ({e | e ∈ M \ R ∧ ¬ Eligible P d R Y e}.ncard : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-P.τ - 3)

/-- The cycle condition `ℬ` of Section 4: no short cycle made of cheap and reserved edges. -/
def noShort (P : Params) (d : ℕ) (R : Finset (Sym2 (Cube d))) : Set (Sym2 (Cube d) → ℝ) :=
  {Y | ∀ (v : Cube d)
    (w : (SimpleGraph.fromEdgeSet {e | e ∈ (Q d).edgeSet ∧ (e ∈ R ∨ Y e ≤ P.h0 d)}).Walk v v),
    w.IsCycle → P.ℓ d < w.length}

/-- The marks conditioned on `ℬ`. -/
noncomputable def condMarks (P : Params) (d : ℕ) (R : Finset (Sym2 (Cube d))) :
    Measure (Sym2 (Cube d) → ℝ) := (marks d)[|noShort P d R]

/-- `D_e` (article, (5.1)). -/
noncomputable def dcost (P : Params) (s L0 : ℝ) (d : ℕ) (Y : Sym2 (Cube d) → ℝ)
    (e : Sym2 (Cube d)) : ℝ := max (wt s d Y e) (L0 ^ (1 - P.a) * wt s d Y e ^ P.a)

def isEvenV {d : ℕ} (x : Cube d) : Prop := Even #{i | x i = true}

instance {d : ℕ} : DecidablePred (isEvenV (d := d)) := fun x =>
  inferInstanceAs (Decidable (Even #{i | x i = true}))

/-- Sum over the edges `ij` of the cube, `i` even, of `F i j`. -/
noncomputable def esum (d : ℕ) (F : Cube d → Cube d → ℝ) : ℝ :=
  ∑ x ∈ univ.filter (isEvenV (d := d)), ∑ i, F x (flipAt i x)

/-- The properties of the fractional completion `ψ` (article, Lemma 4.2). -/
structure IsFlow (P : Params) (d : ℕ) (R : Finset (Sym2 (Cube d))) (ψ : Sym2 (Cube d) → ℝ) :
    Prop where
  zero : ∀ e ∈ R, ψ e = 0
  deg : ∀ v, ∑ i, ψ s(v, flipAt i v) = 2 - if v ∈ vertsOf R then 1 else 0
  bounds : ∀ e ∈ (Q d).edgeSet, e ∉ R → 1 / (2 * d) ≤ ψ e ∧ ψ e ≤ (2 + 2 * P.J) / d
  close : esum d (fun x y => |ψ s(x, y) - 2 / d|) ≤ 4 * #R

/-- `α_λ = E (X' + X'')_+^s`. -/
noncomputable def alphaL (s lam : ℝ) : ℝ :=
  ∫ x, ppow s (Ulim 2 s (lam / 2) x.1 + Ulim 2 s (lam / 2) x.2) ∂(gam 2).prod (gam 2)

/-- `b_λ`, the limit of `C_λ / N`. -/
noncomputable def bL (s lam : ℝ) : ℝ := lam - gLim 2 s (lam / 2)

/-- `Φ(M) = W(M) + λ (V - |M|)`. -/
noncomputable def phi (s lam : ℝ) (d : ℕ) (Y : Sym2 (Cube d) → ℝ) (M : Finset (Sym2 (Cube d))) :
    ℝ := ∑ e ∈ M, wt s d Y e + lam * (2 ^ d - #M)

/-! ## The statements -/

/-- **Lemma 6.1**, the local rule. The last but one property says that the rule only looks at
the marks of the edges of the cube. -/
def LocalRule : Prop :=
  ∀ (s lam η : ℝ), 0 < s → 0 < lam → 0 < η → ∃ (D0 : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∃ M0 : (Sym2 (Cube d) → ℝ) → Finset (Sym2 (Cube d)),
      (∀ e, MeasurableSet {Y | e ∈ M0 Y}) ∧
      (∀ Y, (∀ e ∈ M0 Y, e ∈ (Q d).edgeSet ∧ wt s d Y e ≤ lam) ∧
        ∀ v, #{e ∈ M0 Y | v ∈ e} ≤ 2) ∧
      (∀ e ∈ (Q d).edgeSet, |(d : ℝ) * (marks d).real {Y | e ∈ M0 Y} - alphaL s lam| < η) ∧
      (marks d).real {Y | (bL s lam + η) * 2 ^ d < phi s lam d Y (M0 Y)}
        ≤ Real.exp (-c * 2 ^ d) ∧
      (∀ Y Y' : Sym2 (Cube d) → ℝ, (∀ e ∈ (Q d).edgeSet, Y e = Y' e) → M0 Y = M0 Y') ∧
      (∀ v : Cube d, isEvenV v → ∀ Y Y' : Sym2 (Cube d) → ℝ,
        (∀ e, v ∉ e → Y e = Y' e) → #(symmDiff (M0 Y) (M0 Y')) ≤ D0)

/-- **Lemma 5.3**, the prices. -/
def Prices : Prop :=
  ∀ (s : ℝ) (P : Params), 0 < s → P.Valid s → ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 0 < u → ∃ H : ℝ,
    ∀ δ : ℝ, 0 < δ → ∀ᶠ d : ℕ in atTop, ∀ R, Admissible P d R → ∀ L0 : ℝ, 1 ≤ L0 →
      ∀ ψ, IsFlow P d R ψ → (condMarks P d R).real {Y | ¬ ∀ f : Cube d → ℝ,
        -- the two inequalities (5.3)
        esum d (fun x y => ψ s(x, y) * |f x - f y|)
          ≤ 2 * esum d (fun x y => ψ s(x, y) * max (f x - f y) 0) →
        esum d (fun x y => if s(x, y) ∈ R then 0
            else max (f x - f y - dcost P s L0 d Y s(x, y)) 0)
          ≤ esum d (fun x y => ψ s(x, y) * max (f x - f y) 0) →
        esum d (fun x y => ψ s(x, y) * max (f x - f y) 0) ≤ B * (2 ^ d / 2) ∧
        esum d (fun x y => ψ s(x, y) * max (f x - f y - H) 0) ≤ u * (2 ^ d / 2)} ≤ δ

/-- **Lemma 6.2**, completing the reserved edges. -/
def Completion : Prop :=
  ∀ (s : ℝ) (μ : Measure ℝ) (P : Params), 0 < s → P.Valid s → IsSolution 2 s μ →
    ∀ ε : ℝ, 0 < ε → ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ d : ℕ in atTop,
      ∀ R, Admissible P d R → (condMarks P d R).real {Y | ¬ ∃ M : Finset (Sym2 (Cube d)),
        Disjoint M R ∧ IsTwoFactor (Q d) (M ∪ R) ∧
        ∑ e ∈ M, dcost P s L0 d Y e ≤ (beta s μ + ε) * 2 ^ d} ≤ δ

/-- **Lemma 6.3**, what one layer delivers. -/
def LayerFactors : Prop :=
  ∀ (s : ℝ) (μ : Measure ℝ) (P : Params), 0 < s → P.Valid s → IsSolution 2 s μ →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ d : ℕ in atTop,
      ∀ R, Admissible P d R → (marks d).real {Y | ¬ ∃ M, GoodFactor P d R Y M ∧
        ∑ e ∈ M \ R, wt s d Y e ≤ (beta s μ + ε) * 2 ^ d ∧
        ∑ e ∈ M \ R, wt s d Y e ^ P.a ≤ C * 2 ^ d} ≤ δ

/-! ### Layers, contacts, switches -/

/-- The level of a layer. -/
def level {b : ℕ} (y : Cube b) : ℕ := #{i | y i = true}

/-- The edge of layer `y` of `Q (d + b)` which copies `e`. -/
def inLayer {d b : ℕ} (y : Cube b) (e : Sym2 (Cube d)) : Sym2 (Cube (d + b)) :=
  e.map fun x => Fin.append x y

/-- The vertical edge at position `u` between the layers `y` and `z`. -/
def vert {d b : ℕ} (u : Cube d) (y z : Cube b) : Sym2 (Cube (d + b)) :=
  s(Fin.append u y, Fin.append u z)

/-- A contact: source layer, edge, target layer. -/
abbrev Contact (d b : ℕ) := Cube b × Sym2 (Cube d) × Cube b

/-- The edges reserved in layer `z` by a set of contacts. -/
def reservedBy {d b : ℕ} (C : Finset (Contact d b)) (z : Cube b) : Finset (Sym2 (Cube d)) :=
  (C.filter fun c => c.2.2 = z).image fun c => c.2.1

/-- The properties of a set of contacts which make the switches possible. -/
structure ValidContacts {d b : ℕ} (M : Cube b → Finset (Sym2 (Cube d)))
    (C : Finset (Contact d b)) : Prop where
  down : ∀ c ∈ C, (Q b).Adj c.1 c.2.2 ∧ level c.2.2 + 1 = level c.1
  source : ∀ c ∈ C, c.2.1 ∈ M c.1 \ reservedBy C c.1
  disjoint : ∀ c ∈ C, ∀ c' ∈ C, c.2.2 = c'.2.2 → ∀ u, u ∈ c.2.1 → u ∈ c'.2.1 → c = c'
  onePerCycle : ∀ c ∈ C, ∀ c' ∈ C, c.1 = c'.1 → ∀ u u', u ∈ c.2.1 → u' ∈ c'.2.1 →
    (gr (M c.1)).Reachable u u' → c = c'

/-- The number of cycles of layer `y` which send no contact. -/
noncomputable def unserved {d b : ℕ} (M : Cube b → Finset (Sym2 (Cube d)))
    (C : Finset (Contact d b)) (y : Cube b) : ℕ :=
  Nat.card {K : (gr (M y)).ConnectedComponent //
    ∀ c ∈ C, c.1 = y → ∀ u, u ∈ c.2.1 → u ∉ K.supp}

/-- **Lemma 7.1**, one level. The factors of level `h` being given, contacts towards level
`h - 1` are chosen from the vertical marks between the two levels. -/
def Contacts : Prop :=
  ∀ (s : ℝ) (P : Params), 0 < s → P.Valid s → ∀ᶠ d : ℕ in atTop, ∀ b : ℕ,
    (d : ℝ) ^ (1 - P.ρ) / 2 ≤ b → (b : ℝ) ≤ 2 * (d : ℝ) ^ (1 - P.ρ) →
    ∀ h : ℕ, (b : ℝ) / 3 ≤ h → h ≤ b →
    ∀ M R E : Cube b → Finset (Sym2 (Cube d)),
      (∀ y, level y = h → Admissible P d (R y) ∧ IsTwoFactor (Q d) (M y) ∧ R y ⊆ M y ∧
        E y ⊆ M y \ R y ∧
        (∀ f ∈ (Q d).edgeSet, (#(parNb f ∩ E y) : ℝ) ≤ (d : ℝ) ^ (2 * P.θ)) ∧
        (numShort (M y) (P.ℓ d) : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-P.τ - 3) ∧
        (#((M y \ R y) \ E y) : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-P.τ - 3)) →
    ∃ sel : (Sym2 (Cube (d + b)) → ℝ) → Finset (Contact d b),
      (∀ c, MeasurableSet {Y | c ∈ sel Y}) ∧
      (∀ Y Y', (∀ (u : Cube d) (y z : Cube b), level y = h → level z + 1 = h →
        Y (vert u y z) = Y' (vert u y z)) → sel Y = sel Y') ∧
      (∀ Y, (∀ c ∈ sel Y, level c.1 = h ∧ (Q b).Adj c.1 c.2.2 ∧ level c.2.2 + 1 = h ∧
          c.2.1 ∈ E c.1 ∧ (∀ u ∈ c.2.1, Y (vert u c.1 c.2.2) ≤ P.h1 d) ∧
          (∀ u ∈ c.2.1, P.ℓ d < ((gr (M c.1)).connectedComponentMk u).supp.ncard)) ∧
        (∀ c ∈ sel Y, ∀ c' ∈ sel Y, c.2.2 = c'.2.2 → ∀ u, u ∈ c.2.1 → u ∈ c'.2.1 → c = c') ∧
        (∀ c ∈ sel Y, ∀ c' ∈ sel Y, c.1 = c'.1 → ∀ u u', u ∈ c.2.1 → u' ∈ c'.2.1 →
          (gr (M c.1)).Reachable u u' → c = c') ∧
        (∀ z, Admissible P d (reservedBy (sel Y) z))) ∧
      ∫ Y, ∑ y ∈ univ.filter (fun y => level y = h), (unserved M (sel Y) y : ℝ) ∂marks (d + b)
        ≤ 4 * #(univ.filter fun y : Cube b => level y = h) * (2 ^ d * (d : ℝ) ^ (-P.τ - 2))

/-- **Switches** (article, Section 7): contacts merge the cycles of the layers along squares. -/
def Switching : Prop :=
  ∀ (d b : ℕ) (M : Cube b → Finset (Sym2 (Cube d))) (C : Finset (Contact d b)),
    (∀ y, IsTwoFactor (Q d) (M y) ∧ reservedBy C y ⊆ M y) → ValidContacts M C →
    ∃ M' : Finset (Sym2 (Cube (d + b))), IsTwoFactor (Q (d + b)) M' ∧
      numCycles M' ≤ ∑ y, unserved M C y ∧
      M' ⊆ (univ.biUnion fun y => (M y \ reservedBy C y).image (inLayer y)) ∪
        C.biUnion fun c => (univ.filter fun u => u ∈ c.2.1).image fun u => vert u c.1 c.2.2

/-- **Lemma 7.2**: many cycles become few. -/
def FewCycles : Prop :=
  ∀ (s : ℝ) (μ : Measure ℝ), 0 < s → IsSolution 2 s μ → ∀ ε : ℝ, 0 < ε →
    ∃ (τ a C : ℝ) (η : ℕ → ℝ), 1 < τ ∧ 1 / s < τ ∧ 1 < a ∧ 0 ≤ C ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ D : ℕ in atTop, ENNReal.ofReal (Real.exp (-C * 2 ^ D * (D : ℝ) ^ (-τ))) ≤
        marks D {Y | ∃ M, IsTwoFactor (Q D) M ∧
          (numCycles M : ℝ) ≤ C * 2 ^ D * (D : ℝ) ^ (-τ) ∧
          ∑ e ∈ M, max (Y e) 0 ^ (1 / s) ≤ (beta s μ + 2 * ε) * 2 ^ D * (D : ℝ) ^ (-(1 / s)) ∧
          ∑ e ∈ M, max (Y e) 0 ^ (a / s) ≤ η D * 2 ^ D * (D : ℝ) ^ (-(1 / s))}

end HyperTours
