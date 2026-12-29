module

public import Decomp.Large.Split
public import Decomp.Graphs.Johnson

@[expose] public section

/-!
# Large degree: statements, and how they give the theorem

* `IsBigHost`: the hypotheses on the host, without any bound on the degree.
* `ExactLaw τ`: a law of copies of the commutator with exactly uniform images, whose pairs are spread (`τ` is a large negative power of `w`).
* `Reservoir`: a regular subgraph `K` of polynomial degree such that the criterion applies to `K` together with any regular graph of small degree in
  the rest; the rest is close to the host.
* `Exhaustion`: a graph close to the host is decomposed in Hamilton cycles, up to a regular graph of small degree.
* `largeHost_of`: `HostCriterion`, `Reservoir` and `Exhaustion` give the decomposition of the big hosts.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Commutator Decomp.Extract

/-- Hypotheses on the host, for any degree. -/
structure IsBigHost {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (b : ℕ) (nn : ℕ → ℕ) (w : ℕ) (G : SimpleGraph V) (d : ℕ) (I J : Finset V) : Prop where
  regular : IsRegular G d
  shape : Shape G I J
  gap : HasBlockGap (walkMatrix G d) I J (((w : ℝ) ^ b)⁻¹)
  dispersion : ∀ E : ℕ, nn E ≤ w → ∀ S ⊆ I, ∀ T ⊆ J, (S.card : ℝ) ≤ (w : ℝ) ^ E → (T.card : ℝ) ≤ (w : ℝ) ^ E →
    LocalNormLE (walkMatrix G d) S T ((w : ℝ) ^ (-a))

/-- A law of copies of the commutator with exactly uniform images. -/
structure ExactLaw {V : Type} [Fintype V] [DecidableEq V] (τ : ℝ) (G : SimpleGraph V) (d : ℕ) (I J : Finset V) (ν : (Vertex → V) → ℝ) : Prop where
  nonneg : ∀ φ, 0 ≤ ν φ
  sum_one : ∑ φ, ν φ = 1
  injective : ∀ φ, ν φ ≠ 0 → Function.Injective φ
  edge : ∀ φ, ν φ ≠ 0 → ∀ p q, commutator.Arc p q → G.Adj (φ p) (φ q)
  even : ∀ φ, ν φ ≠ 0 → ∀ p, Even (commutator.stage p) → φ p ∈ I
  odd : ∀ φ, ν φ ≠ 0 → ∀ p, Odd (commutator.stage p) → φ p ∈ J
  one_even : ∀ p, Even (commutator.stage p) → ∀ x ∈ I, prob ν (fun φ => φ p = x) = (I.card : ℝ)⁻¹
  one_odd : ∀ p, Odd (commutator.stage p) → ∀ x ∈ J, prob ν (fun φ => φ p = x) = (I.card : ℝ)⁻¹
  arcs : ∀ p q, commutator.Arc p q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ ((I.card : ℝ) * d)⁻¹
  pair : ∀ p q, p ≠ q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ τ * (I.card : ℝ)⁻¹

/-- `L` is the disjoint union of Hamilton circuits and of a `2 h'`-regular graph `L'`. -/
structure Exhausted {V : Type} (L : SimpleGraph V) (h : ℕ) {κ : Type} [Fintype κ] (σ : κ → Equiv.Perm V) (L' : SimpleGraph V) (h' : ℕ) : Prop where
  circuit : ∀ i, Decomp.IsCircuit (σ i)
  regular : IsRegular L' (2 * h')
  number : Fintype.card κ + h' = h
  cover : ∀ x y, L.Adj x y ↔ (∃ i, σ i x = y ∨ σ i y = x) ∨ L'.Adj x y
  inj : ∀ i j x y, (σ i x = y ∨ σ i y = x) → (σ j x = y ∨ σ j y = x) → i = j
  rest : ∀ i x y, (σ i x = y ∨ σ i y = x) → ¬ L'.Adj x y

/-- **Exhaustion**: from a graph close to the host, one can remove Hamilton cycles until the degree is polynomial, with a fixed exponent. -/
def Exhaustion : Prop :=
  ∀ (a : ℝ) (b : ℕ), 0 < a → a < 1 → 1 ≤ b → ∃ θ : ℕ, ∀ nn : ℕ → ℕ, ∃ w₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (I J : Finset V), w₀ ≤ scale V → IsBigHost a b nn (scale V) G d I J → ∀ (L : SimpleGraph V) (h : ℕ), L ≤ G → IsRegular L (2 * h) →
      IsNear G d L (2 * h) (((scale V : ℝ) ^ (b + 2))⁻¹) → ∃ (κ : Type) (_ : Fintype κ) (σ : κ → Equiv.Perm V) (L' : SimpleGraph V) (h' : ℕ),
        h' ≤ scale V ^ θ ∧ Exhausted L h σ L' h'

/-- **The reservoir**: `θ` is the exponent of the degree of the graph which will be left by the exhaustion. -/
def Reservoir : Prop :=
  ∀ (a : ℝ) (b θ : ℕ), 0 < a → a < 1 → 1 ≤ b → ∃ (T A : ℕ) (a' B' A' : ℝ), 0 < a' ∧ a' < 1 ∧ 1 ≤ B' ∧ 1 ≤ A' ∧ ∀ nn : ℕ → ℕ, ∃ (nn' : ℕ → ℕ) (w₀ : ℕ),
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), w₀ ≤ scale V → IsBigHost a b nn (scale V) G d I J →
      scale V ^ A ≤ d → (∃ ν, ExactLaw (((scale V : ℝ) ^ T)⁻¹) G d I J ν) →
      ∃ (K : SimpleGraph V) (k h : ℕ), K ≤ G ∧ IsRegular K k ∧ d = k + 2 * h ∧ IsNear G d (G \ K) (2 * h) (((scale V : ℝ) ^ (b + 2))⁻¹) ∧
        ∀ (L' : SimpleGraph V) (u : ℕ), L' ≤ G \ K → IsRegular L' u → u ≤ 2 * scale V ^ θ →
          IsHost a' B' A' nn' (scale V) (K ⊔ L') (k + u) I J ∧ ∃ ν, PatternLaw a' A' 1 (scale V) (K ⊔ L') (k + u) I J ν

/-- **The criterion in large degree.** -/
def LargeHost : Prop :=
  ∀ (a : ℝ) (b : ℕ), 0 < a → a < 1 → 1 ≤ b → ∃ T A : ℕ, ∀ nn : ℕ → ℕ, ∃ w₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), w₀ ≤ scale V → IsBigHost a b nn (scale V) G d I J →
      scale V ^ A ≤ d → (∃ ν, ExactLaw (((scale V : ℝ) ^ T)⁻¹) G d I J ν) → HasExactDecomposition G d

/-- **The data for the Johnson graphs** of degree larger than a fixed power of `w`. -/
def JohnsonBig : Prop :=
  ∃ nn : ℕ → ℕ, ∀ T A : ℕ, ∃ (A₀ : ℝ) (v₀ : ℕ), ∀ v ≥ v₀, ∀ k s : ℕ, Graphs.Params v k s → (scale (Subsets v k) : ℝ) ^ A₀ < johnsonDegree v k s →
    (IsBigHost (1 / 4) 3 nn (scale (Subsets v k)) (johnson v k s) (johnsonDegree v k s) univ univ ∧ scale (Subsets v k) ^ A ≤ johnsonDegree v k s ∧
      ∃ ν, ExactLaw (((scale (Subsets v k) : ℝ) ^ T)⁻¹) (johnson v k s) (johnsonDegree v k s) univ univ ν) ∧
    (IsBigHost (1 / 4) 3 nn (scale (Subsets v k × Bool)) (doubleCover (johnson v k s)) (johnsonDegree v k s) (Graphs.side v k false) (Graphs.side v k true) ∧
      scale (Subsets v k × Bool) ^ A ≤ johnsonDegree v k s ∧ ∃ ν, ExactLaw (((scale (Subsets v k × Bool) : ℝ) ^ T)⁻¹) (doubleCover (johnson v k s))
        (johnsonDegree v k s) (Graphs.side v k false) (Graphs.side v k true) ν)

/-! ## Assembly -/

/-- Gluing a decomposition of `K ⊔ L'` with the circuits of `L`. -/
lemma glue_decomposition {V : Type} [Fintype V] [DecidableEq V] (h3 : 3 ≤ Nat.card V) {G K L' : SimpleGraph V} {d k h h' : ℕ} (hK : K ≤ G) (hG : IsRegular G d) (hd : d = k + 2 * h)
    {κ : Type} [Fintype κ] {σ : κ → Equiv.Perm V} (E : Exhausted (G \ K) h σ L' h') (H : HasExactDecomposition (K ⊔ L') (k + 2 * h')) : HasExactDecomposition G d := by
  obtain ⟨-, C, M, D⟩ := H
  have num := E.number
  have card : Fintype.card κ + (k + 2 * h') / 2 = d / 2 := by omega
  let e : Fin (d / 2) ≃ κ ⊕ Fin ((k + 2 * h') / 2) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, card])).symm
  have adj := fun i => cycleGraph_adj (E.circuit i) h3
  have sub : ∀ i x y, (σ i x = y ∨ σ i y = x) → (G \ K).Adj x y := fun i x y hh => (E.cover x y).2 (.inl ⟨i, hh⟩)
  have noK : ∀ i x y, (σ i x = y ∨ σ i y = x) → ¬ (K ⊔ L').Adj x y := fun i x y hh c => c.elim (sub i x y hh).2 (E.rest i x y hh)
  let F : κ ⊕ Fin ((k + 2 * h') / 2) → SimpleGraph V := Sum.elim (fun i => cycleGraph (σ i)) C
  refine ⟨hG, fun i => F (e i), M, ⟨fun i => ?_, fun ho => D.matching_odd ?_, fun he => D.matching_even ?_, fun x y => ?_, fun i j x y h1 h2 => ?_, fun i x y h1 => ?_⟩⟩
  · rcases e i with i | i
    exacts [isHamiltonCycle_cycleGraph (E.circuit i) h3, D.hamilton i]
  · rw [Nat.odd_iff] at ho ⊢; omega
  · rw [Nat.even_iff] at he ⊢; omega
  · constructor
    · intro hxy
      by_cases c : (K ⊔ L').Adj x y
      · rcases (D.cover x y).1 c with ⟨i, hi⟩ | hM
        · exact .inl ⟨e.symm (.inr i), by simp only [Equiv.apply_symm_apply]; exact hi⟩
        · exact .inr hM
      · have c1 : (G \ K).Adj x y := ⟨hxy, fun hh => c (.inl hh)⟩
        rcases (E.cover x y).1 c1 with ⟨i, hi⟩ | hh
        · exact .inl ⟨e.symm (.inl i), by simp only [Equiv.apply_symm_apply]; exact (adj i x y).2 hi⟩
        · exact absurd (.inr hh) c
    · have big : (K ⊔ L').Adj x y → G.Adj x y := fun hh => hh.elim (fun hh => hK hh) fun hh => ((E.cover x y).2 (.inr hh)).1
      rintro (⟨i, hi⟩ | hM)
      · rcases h1 : e i with j | j <;> rw [h1] at hi
        · exact (sub j x y ((adj j x y).1 hi)).1
        · exact big ((D.cover x y).2 (.inl ⟨j, hi⟩))
      · exact big ((D.cover x y).2 (.inr hM))
  · apply e.injective
    rcases h3 : e i with i' | i' <;> rcases h4 : e j with j' | j' <;> rw [h3] at h1 <;> rw [h4] at h2
    · exact congrArg _ (E.inj _ _ x y ((adj i' x y).1 h1) ((adj j' x y).1 h2))
    · exact absurd ((D.cover x y).2 (.inl ⟨j', h2⟩)) (noK i' x y ((adj i' x y).1 h1))
    · exact absurd ((D.cover x y).2 (.inl ⟨i', h1⟩)) (noK j' x y ((adj j' x y).1 h2))
    · exact congrArg _ (D.cycles_disjoint _ _ x y h1 h2)
  · intro hM
    rcases h3 : e i with i' | i' <;> rw [h3] at h1
    · exact noK i' x y ((adj i' x y).1 h1) ((D.cover x y).2 (.inr hM))
    · exact D.matching_disjoint i' x y h1 hM

/-- The number of vertices is large when the scale is large. -/
lemma card_large (N : ℕ) : ∃ w₀ : ℕ, ∀ (V : Type) [Fintype V], w₀ ≤ scale V → N ≤ Fintype.card V := by
  refine ⟨2 * N + 1, fun V _ h => ?_⟩
  by_contra c
  have h1 : Real.log (2 * Fintype.card V) ≤ 2 * N := by
    have h2 : (Fintype.card V : ℝ) ≤ N := by exact_mod_cast (not_le.1 c).le
    exact (Real.log_le_self (by positivity)).trans (by linarith)
  have h2 : scale V ≤ 2 * N := by
    rw [scale]; exact Nat.ceil_le.2 (by push_cast; exact h1)
  omega

/-- **Assembly of the criterion in large degree.** -/
theorem largeHost_of (hc : HostCriterion) (hR : Reservoir) (hE : Exhaustion) : LargeHost := by
  intro a b ha ha1 hb
  obtain ⟨θ, hE⟩ := hE a b ha ha1 hb
  obtain ⟨T, A, a', B', A', h1, h2, h3, h4, hR⟩ := hR a b θ ha ha1 hb
  refine ⟨T, A, fun nn => ?_⟩
  obtain ⟨w₁, hE⟩ := hE nn
  obtain ⟨nn', w₂, hR⟩ := hR nn
  obtain ⟨N₀, hc⟩ := hc a' B' A' 1 h1 h2 h3 h4 one_pos nn'
  obtain ⟨w₃, h5⟩ := card_large (max N₀ 3)
  refine ⟨max w₁ (max w₂ w₃), fun V _ _ G d I J hw hG hd hν => ?_⟩
  have hN := h5 V ((le_max_right _ _).trans ((le_max_right _ _).trans hw))
  obtain ⟨K, k, h, k1, k2, k3, k4, k5⟩ := hR V G d I J ((le_max_left _ _).trans ((le_max_right _ _).trans hw)) hG hd hν
  have hreg : IsRegular (G \ K) (2 * h) := by
    intro x
    have e : G.neighborSet x = K.neighborSet x ∪ (G \ K).neighborSet x := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, Set.mem_union, SimpleGraph.sdiff_adj]
      have := fun hh : K.Adj x y => k1 hh
      tauto
    have h6 := hG.regular x
    rw [e, Set.ncard_union_eq (Set.disjoint_left.2 fun y (h7 : K.Adj x y) (h8 : (G \ K).Adj x y) => h8.2 h7) (Set.toFinite _) (Set.toFinite _), k2 x] at h6
    omega
  obtain ⟨κ, _, σ, L', h', e1, e2⟩ := hE V G d I J ((le_max_left _ _).trans hw) hG (G \ K) h sdiff_le hreg k4
  have hL : L' ≤ G \ K := fun x y hh => (e2.cover x y).2 (.inr hh)
  obtain ⟨g1, g2⟩ := k5 L' (2 * h') hL e2.regular (by omega)
  exact glue_decomposition (by rw [Nat.card_eq_fintype_card]; exact (le_max_right _ _).trans hN) k1 hG.regular k3 e2
    (hc V (K ⊔ L') _ I J ((le_max_left _ _).trans hN) g1 g2)

/-- **The Johnson graphs of large degree.** -/
theorem johnsonLarge_of (hL : LargeHost) (hJ : JohnsonBig) : ∃ A₀ : ℝ, Graphs.JohnsonLargeDegree A₀ := by
  obtain ⟨T, A, hL⟩ := hL (1 / 4) 3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨nn, hJ⟩ := hJ
  obtain ⟨A₀, v₀, hJ⟩ := hJ T A
  obtain ⟨w₀, hL⟩ := hL nn
  refine ⟨A₀, max v₀ ⌈Real.exp w₀⌉₊, fun v hv k s h1 h2 h3 h4 hd => ?_⟩
  have h : Graphs.Params v k s := ⟨h1, h2, h3, by omega⟩
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hJ v ((le_max_left _ _).trans hv) k s h hd
  exact ⟨hL _ _ _ _ _ ((Graphs.isScale_one h).large h ((le_max_right _ _).trans hv)) a1 a2 a3,
    hL _ _ _ _ _ ((Graphs.isScale_two h).large h ((le_max_right _ _).trans hv)) b1 b2 b3⟩

end Decomp.Large
