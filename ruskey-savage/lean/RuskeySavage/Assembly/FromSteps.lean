module

public import RuskeySavage.Paths.OneRegion
public import RuskeySavage.Merging.ClosingTheCycle
public import RuskeySavage.Merging.OneCycle
public import RuskeySavage.Selection.Data
public import RuskeySavage.NearlyFull.Reduction

@[expose] public section

/-!
# The main theorem from the steps

`asymptoticRS_of_steps` deduces the main theorem from the statements of the steps, taken as explicit hypotheses. They are
all proved in this library; `Main.lean` puts them together.

A direction with fewer than `2^{freeExp · n}` free edges is treated in `NearlyFull/`, which enters through
`asymptoticRS_of_cases`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

/-- **The joining theorem**: a forest that satisfies (F1) to (F4) can be completed into a Hamiltonian cycle. -/
def StepJoin : Prop :=
  ∀ a B C : ℝ, 0 < a → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n))
    (P : Finset (Sym2 (V n))), IsMaximalMatchingOf (Q n) M → InCase M o → FinalData a B C M o P →
      ExtendsToHC (Q n) M

/-- The joining theorem from the levels theorem and `StepOneCycle`: `k` is chosen after the exponents of the levels
theorem, and the threshold on `n` after `k`. -/
theorem stepJoin_of (hL : StepLevels) (hC : StepOneCycle) : StepJoin := by
  intro a B C ha
  obtain ⟨a', B', C', ha', hB', hC', hL⟩ := hL a B C ha
  obtain ⟨k, hk, n₁, hC⟩ := hC a' B' C' ha' hB' hC'
  obtain ⟨n₂, hL⟩ := hL k hk
  refine ⟨max 2 (max n₁ n₂), fun n hn M o P hM ho hP => ?_⟩
  have h2 : 2 ≤ n := (le_max_left _ _).trans hn
  have h1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h3 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨P', Lk, ι, hι, inn, out, lev, W, l, -, hD⟩ := hL n h3 M o P hM ho hP
  obtain ⟨g, hg, hc, hl⟩ := hC n h1 M o P' Lk ι hι inn out lev W l hD
  exact hD.pieces.extendsToHC hM.1 h2 hg hc hl

/-- The selection theorem and the flow theorem give the hypotheses of the opening lemma. -/
theorem openHyp_of {n : ℕ} {B₀ B₁ c C : ℝ} {H p : ℕ} {M : Finset (Sym2 (V n))}
    {o : Option (Fin n)} {k : V n → ℝ} {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}
    {μ : FinDist (DrawState n)} (hD : DrawData B₀ M o k x Y BB) (hμ : LawT c C M k x Y BB μ)
    (hq : 2 * qP n ≤ (n : ℝ) ^ (-(1 / 200000) : ℝ)) {ω : DrawState n} (hω : ω ∈ μ.supp)
    (h5 : LateSparse M o H p ω.2) {W : Sym2 (V n) → ℝ} (hW : FlowOK B₁ M ω.1 ω.2 W) :
    OpenHyp (1 / 200000) B₁ 2 H p M o ω.1 W ω.2 where
  maximal := hD.maximal
  inCase := hD.inCase
  sel_free := (hμ.core.sub ω hω).trans fun _ he => hD.x_weight.mem_of_ne (mem_wsupp.1 he)
  sel_deg := hμ.core.deg_le ω hω
  weight := hW.weight
  deg_eq := hW.deg_eq
  floor := hW.floor
  quot := fun u v => (hW.quot u v).trans (mul_le_mul_of_nonneg_right hq
    (mul_nonneg (hW.weight.wdeg_nonneg _) (hW.weight.wdeg_nonneg _)))
  late := hμ.core.late ω hω
  cycles := hμ.cycles ω hω
  late_ball := fun v => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast h5.1 v
  late_vert := h5.2
  chord := hW.chord

/-- The prepared linear forest, in both cases (a) and (b). The exponents follow the rule `(a, B) → (a/2, B+1)` from
`(κ/2, B₁) = (1/200000, 53)`. They are `(κ/64, 58)` with two regions and `(κ/32, 57)` with one region, where
the crossing proposition is not needed. -/
theorem finalData_of_steps (hD : StepDrawData) (hT : InterfaceT) (hF : StepFlow) (hO : StepOpen)
    (hMk : StepMarks) (hP : StepPlaces) (hX : StepCross) (hTy : StepTypes) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Finset (Sym2 (V n)))
      (o : Option (Fin n)), IsMaximalMatchingOf (Q n) M → InCase M o →
        ∃ P, FinalData (1 / 3200000) 57 1 M o P ∨ FinalData (1 / 6400000) 58 C M o P := by
  classical
  -- constants
  obtain ⟨nD, hD⟩ := hD
  obtain ⟨c, C, hc, hC, nT, u, hu, hT⟩ := hT 33 (by norm_num)
  obtain ⟨v, hv, nF, hF⟩ := hF 33 c C (by norm_num) hc hC
  obtain ⟨H, hH, nO, hO⟩ := hO (1 / 200000) 53 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c₂, hc₂, hMk⟩ := hMk
  obtain ⟨nM, hMk⟩ := hMk (1 / 200000 / 2) (53 + 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨nP, hP⟩ := hP c₂ (1 / 200000 / 2 / 2) (53 + 1 + 1) hc₂ (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨n₄, h₄⟩ := finalData_one_region_exp (1 / 200000 / 2 / 2 / 2) (53 + 1 + 1 + 1) c₂
    (by norm_num) hc₂
  obtain ⟨c₅, hc₅, hX⟩ := hX c₂ hc₂
  obtain ⟨nX, hX⟩ := hX (1 / 200000 / 2 / 2 / 2) (53 + 1 + 1 + 1) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C₆, hC₆, hTy⟩ := hTy (1 / 200000 / 2 / 2 / 2 / 2) (53 + 1 + 1 + 1 + 1) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨nY, hTy⟩ := hTy c₂ c₅ hc₂ hc₅
  have hp : 1 ≤ ⌈2 * (53 : ℝ) + 3⌉₊ := Nat.one_le_ceil_iff.2 (by norm_num)
  generalize ⌈2 * (53 : ℝ) + 3⌉₊ = p at hO hp
  -- the two failure probabilities, and the quotient `2 q ≤ n^{-κ/2}`
  have hev : ∀ᶠ n in atTop, u H p n < 1 / 2 ∧ v n < 1 / 2 ∧
      2 * qP n ≤ (n : ℝ) ^ (-(1 / 200000) : ℝ) := by
    filter_upwards [(hu H p).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      hv.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      eventually_rpow_le (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (-(1 / 100000) : ℝ) < -(1 / 200000) by norm_num), eventually_ge_atTop 1]
      with n h1 h2 h3 h4
    exact ⟨h1, h2, by linarith [(qP_bounds h4).1]⟩
  obtain ⟨nE, hE⟩ := exists_forall_ge hev
  refine ⟨C₆, hC₆, nD ⊔ nT ⊔ nF ⊔ nO ⊔ nM ⊔ nP ⊔ n₄ ⊔ nX ⊔ nY ⊔ nE, fun n hn M o hM ho => ?_⟩
  simp only [ge_iff_le, sup_le_iff] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨gD, gT⟩, gF⟩, gO⟩, gM⟩, gP⟩, g₄⟩, gX⟩, gY⟩, gE⟩ := hn
  obtain ⟨hu1, hv1, hq⟩ := hE n gE
  -- the datum, the law, the state
  obtain ⟨k, x, Y, BB, hdata⟩ := hD n gD M o hM ho
  obtain ⟨μ, hμ, h5⟩ := hT n gT M o k x Y BB hdata
  obtain ⟨ω, hω, hs, W, hW⟩ := exists_both μ
    (A := fun ω => LateSparse M o H p ω.2)
    (B := fun ω => ∃ W, FlowOK (33 + 20) M ω.1 ω.2 W)
    (by linarith [h5 H _ hH hp, hF n gF M o k x Y BB hdata μ hμ.core])
  have hW' : FlowOK 53 M ω.1 ω.2 W := by norm_num at hW; exact hW
  -- opening, marking, places
  obtain ⟨F, Y₁, -, -, hF₁⟩ := hO n gO M o ω.1 W ω.2 (openHyp_of hdata hμ hq hω hs hW')
  obtain ⟨F', Y₂, K, -, hF₂, hlen, hmk⟩ := hMk n gM M o F Y₁ hM ho hF₁
  obtain ⟨P, Z, hPl⟩ := hP n gP M o F' Y₂ K hM ho hF₂ hlen hmk
  cases o with
  | none =>
    refine ⟨P, Or.inl ?_⟩
    have := h₄ n g₄ M F' P Z K hM.1 hmk hPl
    norm_num at this
    exact this
  | some s =>
    obtain ⟨D, W', Prot, priv, A, -, hW', hcp⟩ := hX n gX M s F' P Z K hM ho hmk hPl
    obtain ⟨P', -, hP'⟩ := hTy n gY M s (marked M F') K (P ∪ D) W' Prot priv A hM ho hmk hW' hcp
    refine ⟨P', Or.inr ?_⟩
    norm_num at hP'
    exact hP'

/-- **The main theorem, from the steps.** -/
theorem asymptoticRS_of_join (hD : StepDrawData) (hT : InterfaceT) (hF : StepFlow) (hO : StepOpen)
    (hMk : StepMarks) (hP : StepPlaces) (hX : StepCross) (hTy : StepTypes) (hJ : StepJoin) :
    AsymptoticRS := by
  refine FewHoles.asymptoticRS_of_cases ?_
  obtain ⟨C, hC, n₁, h⟩ := finalData_of_steps hD hT hF hO hMk hP hX hTy
  obtain ⟨n₂, h2⟩ := hJ (1 / 3200000) 57 1 (by norm_num)
  obtain ⟨n₃, h3⟩ := hJ (1 / 6400000) 58 C (by norm_num)
  refine ⟨n₁ ⊔ n₂ ⊔ n₃, fun n hn M hM o ho => ?_⟩
  simp only [ge_iff_le, sup_le_iff] at hn
  obtain ⟨P, hP | hP⟩ := h n hn.1.1 M o hM ho
  · exact h2 n hn.1.2 M o P hM ho hP
  · exact h3 n hn.2 M o P hM ho hP

/-- **The main theorem, from the levels theorem and the existence of a single cycle.** -/
theorem asymptoticRS_of_steps (hD : StepDrawData) (hT : InterfaceT) (hF : StepFlow)
    (hO : StepOpen) (hMk : StepMarks) (hP : StepPlaces) (hX : StepCross) (hTy : StepTypes)
    (hL : StepLevels) (hC : StepOneCycle) : AsymptoticRS :=
  asymptoticRS_of_join hD hT hF hO hMk hP hX hTy (stepJoin_of hL hC)

/-- **The main theorem, with the single cycle deduced from the connected squares and the landmarks.** -/
theorem asymptoticRS_of_landmarks (hD : StepDrawData) (hT : InterfaceT) (hF : StepFlow)
    (hO : StepOpen) (hMk : StepMarks) (hP : StepPlaces) (hX : StepCross) (hTy : StepTypes)
    (hL : StepLevels) (hSk : StepSkeleton) (hR : StepLandmarks) : AsymptoticRS :=
  asymptoticRS_of_steps hD hT hF hO hMk hP hX hTy hL (stepOneCycle_of hSk hR)

/-- **The main theorem, with the existence of selection data deduced from the reserve, the ordering, the grid and the
extreme ranks.** -/
theorem asymptoticRS_of_ranks (hRk : StepRanks) (hGr : StepGrid) (hEx : StepExtremes)
    (hT : InterfaceT) (hF : StepFlow) (hO : StepOpen) (hMk : StepMarks) (hP : StepPlaces)
    (hX : StepCross) (hTy : StepTypes) (hL : StepLevels) (hSk : StepSkeleton)
    (hR : StepLandmarks) : AsymptoticRS :=
  asymptoticRS_of_landmarks (stepDrawData_of hRk hGr hEx) hT hF hO hMk hP hX hTy hL hSk hR

end Combined
