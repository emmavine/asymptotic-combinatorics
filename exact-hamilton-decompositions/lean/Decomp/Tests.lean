module

public import Decomp.Final.Graphs
public import Decomp.Final.Johnson
public import Decomp.Count.Main
public import Decomp.Meaning
public import Decomp.Examples
public import Decomp.Count.Examples

@[expose] public section

/-!
# Consequences and tests of the final statements

* `biggs`, `middle_levels`, `johnson_walks`: the cycles as closed walks, in the words of Mathlib.
* `petersen`: the Petersen graph has no exact decomposition, so that a threshold for `k` is necessary.
* `degree_zero`, `degree_one`, `degree_two`, `excluded`: degenerate degrees, and the excluded case of the theorem on Johnson graphs.
* `complete_graphs`, `kneser_fixed`, `large_regime`: the theorem on Johnson graphs in large degree.
* `hypotheses_satisfied`: the hypotheses of the criterion hold for infinitely many graphs.
* `odd_many`: a consequence for the number of decompositions.
Small examples are in `Decomp/Examples.lean` and `Decomp/Count/Examples.lean`.

This file comes from the tests of the AI agents which audited the formal proof. Nothing here is used by the proof.
-/

namespace Decomp.Tests

open Decomp.Graphs Decomp.Count Decomp.Meaning SimpleGraph Filter Topology

variable {V : Type}

/-! ## The cycles as closed walks -/

/-- **Biggs's conjecture for large `k`, in the words of Mathlib**: `⌊(k + 1) / 2⌋` Hamiltonian cycles without common edges. -/
theorem biggs : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ v, ∃ p : Fin ((k + 1) / 2) → (oddGraph k).Walk v v,
    (∀ i, (p i).IsHamiltonianCycle) ∧ ∀ i j, i ≠ j → (p i).edges.Disjoint (p j).edges := by
  obtain ⟨k₀, h⟩ := oddGraphTheorem_unconditional
  exact ⟨k₀, fun k hk v => walks_of_decomposition (h k hk) v⟩

/-- The same for the middle levels. -/
theorem middle_levels : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ v, ∃ p : Fin ((k + 1) / 2) → (middleLevels k).Walk v v,
    (∀ i, (p i).IsHamiltonianCycle) ∧ ∀ i j, i ≠ j → (p i).edges.Disjoint (p j).edges := by
  obtain ⟨k₀, h⟩ := middleLevelsTheorem_unconditional
  exact ⟨k₀, fun k hk v => walks_of_decomposition (h k hk) v⟩

/-- **All generalized Johnson graphs on `v ≥ v₀` points**, with one `v₀`, no restriction on the degree. -/
theorem johnson_walks : ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, 1 ≤ s → s ≤ k → 2 * k ≤ v → ¬ (v = 2 * k ∧ s = k) → ∀ x : Subsets v k,
    ∃ p : Fin (k.choose s * (v - k).choose s / 2) → (johnson v k s).Walk x x,
      (∀ i, (p i).IsHamiltonianCycle) ∧ ∀ i j, i ≠ j → (p i).edges.Disjoint (p j).edges := by
  obtain ⟨v₀, h⟩ := johnsonTheorem_unconditional
  exact ⟨v₀, fun v hv k s a b c d x => walks_of_decomposition (h v hv k s a b c d).1 x⟩

/-! ## Degenerate degrees -/

theorem degree_zero (G : SimpleGraph V) [Finite V] : HasExactDecomposition G 0 ↔ G = ⊥ := by
  constructor
  · rintro ⟨-, C, M, H⟩
    ext x y
    rw [H.cover, H.matching_even (by decide)]
    exact ⟨fun h => h.elim (fun ⟨i, _⟩ => absurd i.2 (by norm_num)) id, fun h => .inr h⟩
  · rintro rfl
    refine ⟨fun v => ?_, fun _ => ⊥, ⊥, fun i => absurd i.2 (by norm_num), fun h => absurd h (by decide), fun _ => rfl, ?_, ?_, ?_⟩
    · have : (⊥ : SimpleGraph V).neighborSet v = ∅ := by ext; simp
      rw [this, Set.ncard_empty]
    all_goals simp

/-- In degree one the definition only says that `G` is a perfect matching (excluded case `v = 2k = 2s`). -/
theorem degree_one (G : SimpleGraph V) : HasExactDecomposition G 1 ↔ IsPerfectMatching G := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun _ => ⊥, G, fun i => absurd i.2 (by norm_num), fun _ => h, fun h => absurd h (by decide), ?_, ?_, ?_⟩⟩
  all_goals simp

theorem degree_two (G : SimpleGraph V) : HasExactDecomposition G 2 ↔ IsHamiltonCycle G := by
  constructor
  · rintro ⟨-, C, M, H⟩
    have : G = C ⟨0, by norm_num⟩ := by
      ext x y
      rw [H.cover, H.matching_even (by decide)]
      constructor
      · rintro (⟨i, h⟩ | h)
        · rwa [show (⟨0, by norm_num⟩ : Fin (2 / 2)) = i from Fin.ext (by have := i.2; omega)]
        · exact h.elim
      · exact fun h => .inl ⟨_, h⟩
    rw [this]; exact H.hamilton _
  · intro h
    refine ⟨h.two_neighbours, fun _ => G, ⊥, fun _ => h, fun h => absurd h (by decide), fun _ => rfl, ?_, ?_, ?_⟩
    · intro x y
      constructor
      · exact fun h => .inl ⟨⟨0, by norm_num⟩, h⟩
      · rintro (⟨_, h⟩ | h)
        · exact h
        · exact h.elim
    · intro i j _ _ _ _; exact Fin.ext (by have := i.2; have := j.2; omega)
    · simp

/-! ## The Petersen graph has no exact decomposition -/

open Commutator in
/-- The ten vertices. -/
def pt (i : Fin 10) : Subsets (2 * 2 + 1) 2 := ⟨pair i, pair_card i⟩

open Commutator in
lemma pt_surj (X : Subsets (2 * 2 + 1) 2) : ∃ i, pt i = X := by
  have : ∀ A : Finset (Fin 5), A.card = 2 → ∃ i, pair i = A := by decide +kernel
  obtain ⟨i, hi⟩ := this X.1 X.2
  exact ⟨i, Subtype.ext hi⟩

open Commutator in
lemma pt_inj {i j : Fin 10} (h : pt i = pt j) : i = j := pair_injective _ _ (congrArg Subtype.val h)

open Commutator in
lemma pt_adj (i j : Fin 10) : (oddGraph 2).Adj (pt i) (pt j) ↔ ∃ c, F c i = j := by
  have h : ∀ i j, (pair i ≠ pair j ∧ Disjoint (pair i) (pair j)) ↔ ∃ c, F c i = j := by decide +kernel
  rw [← h]
  exact and_congr_left fun _ => not_congr Subtype.ext_iff

/-- The six pentagons through the vertex `0`. -/
def pent : Fin 6 → Finset (Fin 10) :=
  ![{0, 1, 6, 7, 9}, {0, 2, 6, 7, 8}, {0, 3, 5, 7, 8}, {0, 3, 4, 7, 9}, {0, 2, 4, 8, 9}, {0, 1, 5, 8, 9}]

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
open Commutator in
/-- A perfect matching, given by the colour `x i` of the edge at `i`: the other edges do not leave some pentagon. -/
lemma pentagon : ∀ x0 : Fin 3,
      ∀ x1 : Fin 3, (F x0 0 = 1 ↔ F x1 1 = 0) →
      ∀ x2 : Fin 3, (F x0 0 = 2 ↔ F x2 2 = 0) → (F x1 1 = 2 ↔ F x2 2 = 1) →
      ∀ x3 : Fin 3, (F x0 0 = 3 ↔ F x3 3 = 0) → (F x1 1 = 3 ↔ F x3 3 = 1) → (F x2 2 = 3 ↔ F x3 3 = 2) →
      ∀ x4 : Fin 3, (F x0 0 = 4 ↔ F x4 4 = 0) → (F x1 1 = 4 ↔ F x4 4 = 1) → (F x2 2 = 4 ↔ F x4 4 = 2) → (F x3 3 = 4 ↔ F x4 4 = 3) →
      ∀ x5 : Fin 3, (F x0 0 = 5 ↔ F x5 5 = 0) → (F x1 1 = 5 ↔ F x5 5 = 1) → (F x2 2 = 5 ↔ F x5 5 = 2) → (F x3 3 = 5 ↔ F x5 5 = 3) → (F x4 4 = 5 ↔ F x5 5 = 4) →
      ∀ x6 : Fin 3, (F x0 0 = 6 ↔ F x6 6 = 0) → (F x1 1 = 6 ↔ F x6 6 = 1) → (F x2 2 = 6 ↔ F x6 6 = 2) → (F x3 3 = 6 ↔ F x6 6 = 3) → (F x4 4 = 6 ↔ F x6 6 = 4) → (F x5 5 = 6 ↔ F x6 6 = 5) →
      ∀ x7 : Fin 3, (F x0 0 = 7 ↔ F x7 7 = 0) → (F x1 1 = 7 ↔ F x7 7 = 1) → (F x2 2 = 7 ↔ F x7 7 = 2) → (F x3 3 = 7 ↔ F x7 7 = 3) → (F x4 4 = 7 ↔ F x7 7 = 4) → (F x5 5 = 7 ↔ F x7 7 = 5) → (F x6 6 = 7 ↔ F x7 7 = 6) →
      ∀ x8 : Fin 3, (F x0 0 = 8 ↔ F x8 8 = 0) → (F x1 1 = 8 ↔ F x8 8 = 1) → (F x2 2 = 8 ↔ F x8 8 = 2) → (F x3 3 = 8 ↔ F x8 8 = 3) → (F x4 4 = 8 ↔ F x8 8 = 4) → (F x5 5 = 8 ↔ F x8 8 = 5) → (F x6 6 = 8 ↔ F x8 8 = 6) → (F x7 7 = 8 ↔ F x8 8 = 7) →
      ∀ x9 : Fin 3, (F x0 0 = 9 ↔ F x9 9 = 0) → (F x1 1 = 9 ↔ F x9 9 = 1) → (F x2 2 = 9 ↔ F x9 9 = 2) → (F x3 3 = 9 ↔ F x9 9 = 3) → (F x4 4 = 9 ↔ F x9 9 = 4) → (F x5 5 = 9 ↔ F x9 9 = 5) → (F x6 6 = 9 ↔ F x9 9 = 6) → (F x7 7 = 9 ↔ F x9 9 = 7) → (F x8 8 = 9 ↔ F x9 9 = 8) →
      ∃ t, ∀ i ∈ pent t, ∀ c, c ≠ (![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] : Fin 10 → Fin 3) i → F c i ∈ pent t := by
  decide +kernel

open Commutator in
theorem petersen : ¬ HasExactDecomposition (oddGraph 2) 3 := by
  rintro ⟨-, C, M, H⟩
  have hM := H.matching_odd (by decide)
  have hC := H.hamilton ⟨0, by norm_num⟩
  have step : ∀ i : Fin 10, ∃ c : Fin 3, M.neighborSet (pt i) = {pt (F c i)} := by
    intro i
    obtain ⟨y, hy⟩ := Set.ncard_eq_one.1 (hM (pt i))
    obtain ⟨j, rfl⟩ := pt_surj y
    have : M.Adj (pt i) (pt j) := by
      have : pt j ∈ M.neighborSet (pt i) := by rw [hy]; rfl
      exact this
    obtain ⟨c, rfl⟩ := (pt_adj i j).1 ((H.cover _ _).2 (.inr this))
    exact ⟨c, hy⟩
  choose a ha using step
  have adj : ∀ i j, M.Adj (pt i) (pt j) ↔ F (a i) i = j := fun i j => by
    rw [← SimpleGraph.mem_neighborSet, ha, Set.mem_singleton_iff]
    exact ⟨fun h => (pt_inj h).symm, fun h => by rw [h]⟩
  have sym : ∀ i j, F (a i) i = j ↔ F (a j) j = i := fun i j => by rw [← adj, ← adj, M.adj_comm]
  obtain ⟨t, ht⟩ := pentagon (a 0) (a 1) (sym 0 1) (a 2) (sym 0 2) (sym 1 2) (a 3) (sym 0 3) (sym 1 3) (sym 2 3) (a 4) (sym 0 4) (sym 1 4) (sym 2 4) (sym 3 4) (a 5) (sym 0 5) (sym 1 5) (sym 2 5) (sym 3 5) (sym 4 5) (a 6) (sym 0 6) (sym 1 6) (sym 2 6) (sym 3 6) (sym 4 6) (sym 5 6) (a 7) (sym 0 7) (sym 1 7) (sym 2 7) (sym 3 7) (sym 4 7) (sym 5 7) (sym 6 7) (a 8) (sym 0 8) (sym 1 8) (sym 2 8) (sym 3 8) (sym 4 8) (sym 5 8) (sym 6 8) (sym 7 8) (a 9) (sym 0 9) (sym 1 9) (sym 2 9) (sym 3 9) (sym 4 9) (sym 5 9) (sym 6 9) (sym 7 9) (sym 8 9)
  have ea : (![a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9] : Fin 10 → Fin 3) = a := by funext i; fin_cases i <;> rfl
  rw [ea] at ht
  have closed : ∀ X Y, C ⟨0, by norm_num⟩ |>.Adj X Y → (∃ i ∈ pent t, pt i = X) → ∃ i ∈ pent t, pt i = Y := by
    rintro X Y h ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := pt_surj Y
    obtain ⟨c, rfl⟩ := (pt_adj i j).1 ((H.cover _ _).2 (.inl ⟨_, h⟩))
    refine ⟨_, ht i hi c ?_, rfl⟩
    rintro rfl
    exact H.matching_disjoint _ _ _ h ((adj _ _).2 rfl)
  have all : ∀ X Y, (C ⟨0, by norm_num⟩).Walk X Y → (∃ i ∈ pent t, pt i = X) → ∃ i ∈ pent t, pt i = Y := by
    intro X Y p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hX => ih (closed _ _ h hX)
  have h0 : ∀ t, (0 : Fin 10) ∈ pent t := by decide
  have h1 : ∀ t, ∃ j, j ∉ pent t := by decide
  obtain ⟨j, hj⟩ := h1 t
  obtain ⟨p⟩ := hC.connected.preconnected (pt 0) (pt j)
  obtain ⟨i, hi, e⟩ := all _ _ p ⟨0, h0 t, rfl⟩
  exact hj (pt_inj e ▸ hi)

/-- So the threshold `k₀` in `OddGraphTheorem` cannot be removed. -/
theorem threshold_needed : ¬ ∀ k, HasExactDecomposition (oddGraph k) (k + 1) := fun h => petersen (h 2)

/-! ## Johnson graphs of large degree -/

/-- `J(v, 1, 1)` is the complete graph. -/
noncomputable def isoComplete (v : ℕ) : (⊤ : SimpleGraph (Fin v)) ≃g johnson v 1 1 where
  toEquiv := Equiv.ofBijective (fun x => ⟨{x}, Finset.card_singleton x⟩) ⟨fun x y h => Finset.singleton_injective (congrArg Subtype.val h), fun X => by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 X.2
    exact ⟨x, Subtype.ext hx.symm⟩⟩
  map_rel_iff' := by
    intro x y
    change ((⟨{x}, _⟩ : Subsets v 1) ≠ ⟨{y}, _⟩ ∧ (({x} : Finset (Fin v)) \ {y}).card = 1) ↔ x ≠ y
    constructor
    · rintro ⟨h, -⟩ rfl; exact h rfl
    · intro h
      refine ⟨fun e => h (Finset.singleton_injective (congrArg Subtype.val e)), ?_⟩
      rw [Finset.sdiff_eq_self_of_disjoint (by simpa using h), Finset.card_singleton]

lemma degree_complete (v : ℕ) : johnsonDegree v 1 1 = v - 1 := by simp [johnsonDegree]

/-- The case `k = s = 1`: the classical decomposition of complete graphs, for large `v`. The degree `v - 1` is exponential in the scale. -/
theorem complete_graphs : ∃ v₀ : ℕ, ∀ v ≥ v₀, HasExactDecomposition (⊤ : SimpleGraph (Fin v)) (v - 1) := by
  obtain ⟨v₀, h⟩ := johnsonTheorem_unconditional
  refine ⟨v₀ + 3, fun v hv => ?_⟩
  have := (h v (by omega) 1 1 le_rfl le_rfl (by omega) (by rintro ⟨h1, -⟩; omega)).1
  rw [degree_complete] at this
  exact this.iso (isoComplete v).symm

/-- The Kneser graphs with `k` fixed, not covered by the theorem in polynomial degree. -/
theorem kneser_fixed (k : ℕ) (hk : 1 ≤ k) : ∃ v₀ : ℕ, ∀ v ≥ v₀, HasExactDecomposition (johnson v k k) ((v - k).choose k) := by
  obtain ⟨v₀, h⟩ := johnsonTheorem_unconditional
  refine ⟨v₀ + 2 * k + 1, fun v hv => ?_⟩
  have := (h v (by omega) k k hk le_rfl (by omega) (by omega)).1
  rwa [johnsonDegree, Nat.choose_self, one_mul] at this

/-- For every exponent `A`, the complete graphs are in the regime `d > w ^ A`. -/
theorem large_regime (A : ℕ) : ∃ v₀ : ℕ, ∀ v ≥ v₀, Params v 1 1 ∧ (scale (Subsets v 1) : ℝ) ^ (A : ℝ) < johnsonDegree v 1 1 := by
  have h := ((Real.isLittleO_pow_log_id_atTop (n := A)).def (show (0 : ℝ) < 1 / 24 by norm_num))
  obtain ⟨x₀, hx⟩ := eventually_atTop.1 h
  refine ⟨⌈x₀⌉₊ + 3, fun v hv => ⟨⟨le_rfl, le_rfl, by omega, by omega⟩, ?_⟩⟩
  have hP : Params v 1 1 := ⟨le_rfl, le_rfl, by omega, by omega⟩
  have v3 : (3 : ℝ) ≤ v := by exact_mod_cast (by omega : 3 ≤ v)
  have hv0 : x₀ ≤ v := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ v))
  have h1 := hx (4 * v * Real.exp 1) (hv0.trans (by nlinarith [Real.add_one_le_exp (1 : ℝ)]))
  have h2 := (isScale_one hP).upper
  rw [Nat.choose_one_right] at h2
  have e : Real.log (4 * v * Real.exp 1) = Real.log (4 * v) + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  have l0 : 0 ≤ Real.log (4 * v) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (by rw [e]; positivity), id, Real.norm_of_nonneg (by positivity), e] at h1
  have h3 : (scale (Subsets v 1) : ℝ) ^ A ≤ (Real.log (4 * v) + 1) ^ A := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 A
  rw [Real.rpow_natCast, degree_complete, Nat.cast_sub (by omega), Nat.cast_one]
  have h4 := Real.exp_one_lt_d9
  nlinarith

/-- In the excluded case `v = 2k = 2s` the definition holds, with one decomposition; the estimate of the count is false. -/
theorem excluded {k : ℕ} (hk : 1 ≤ k) : HasExactDecomposition (johnson (2 * k) k k) (johnsonDegree (2 * k) k k) ∧
    numDec (johnson (2 * k) k k) (johnsonDegree (2 * k) k k) = 1 ∧
      ∀ ε : ℝ, ε < 1 → ¬ CountEstimate (johnson (2 * k) k k) (johnsonDegree (2 * k) k k) ε := by
  have d1 : johnsonDegree (2 * k) k k = 1 := by
    rw [johnsonDegree, show 2 * k - k = k by omega, Nat.choose_self]
  have hreg : IsRegular (johnson (2 * k) k k) 1 := by have := johnson_regular (v := 2 * k) (k := k) hk; rwa [d1] at this
  have c0 : 0 < Fintype.card (Subsets (2 * k) k) := by rw [card_subsets]; exact Nat.choose_pos (by omega)
  have ne : Nonempty (Subsets (2 * k) k) := Fintype.card_pos_iff.1 c0
  have H : HasExactDecomposition (johnson (2 * k) k k) 1 := by
    refine ⟨hreg, fun _ => ⊥, johnson (2 * k) k k, fun i => absurd i.2 (by norm_num), fun _ => hreg, fun h => absurd h (by decide), ?_, ?_, ?_⟩
    all_goals simp
  have n1 : numDec (johnson (2 * k) k k) 1 = 1 := le_antisymm (numDec_le_one (by norm_num)) ((numDec_pos_iff hreg).2 H)
  rw [d1]
  refine ⟨H, n1, fun ε hε h => ?_⟩
  have h2 := h.2
  rw [n1, Nat.card_eq_fintype_card] at h2
  have c1 : (0 : ℝ) < Fintype.card (Subsets (2 * k) k) := by exact_mod_cast c0
  simp only [Nat.cast_one, Real.log_one, mul_one, zero_sub, mul_neg, neg_neg] at h2
  rw [div_mul_cancel₀ _ (two_ne_zero), abs_of_pos c1] at h2
  nlinarith

/-! ## The hypotheses of the criterion are satisfied by infinitely many graphs -/

theorem hypotheses_satisfied : ∃ nn : ℕ → ℕ, ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (d : ℕ) (I J : Finset V),
    N ≤ Fintype.card V ∧ IsHost (1 / 4) 3 2 nn (scale V) G d I J ∧ ∃ ν, PatternLaw (1 / 4) 2 1 (scale V) G d I J ν := by
  obtain ⟨nn, k₀, H⟩ := oddGraph_host 1
  refine ⟨nn, fun N => ⟨Subsets (2 * (k₀ + N + 1) + 1) (k₀ + N + 1), inferInstance, inferInstance, oddGraph _, _, _, _, ?_, H _ (by omega)⟩⟩
  rw [card_subsets]
  exact le_trans (by omega) (params_odd (show 1 ≤ k₀ + N + 1 by omega)).v_le_choose

/-! ## The number of decompositions -/

/-- The number of decompositions is really large: at least `2 ^ N`, `N = C(2k+1, k)`. -/
theorem odd_many : ∃ k₀ : ℕ, ∀ k ≥ k₀, 2 ^ (2 * k + 1).choose k ≤ numDec (oddGraph k) (k + 1) := by
  obtain ⟨k₀, h⟩ := oddGraph_log_count (1 / 2) (by norm_num)
  refine ⟨k₀ + ⌈Real.exp 5⌉₊, fun k hk => ?_⟩
  obtain ⟨h0, h1⟩ := h k (by omega)
  have N0 : (0 : ℝ) < (2 * k + 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have k5 : Real.exp 5 ≤ k + 1 := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp 5⌉₊ ≤ k + 1))
  have l5 : 5 ≤ Real.log (k + 1) := (Real.le_log_iff_exp_le (by positivity)).2 k5
  have h2 := (abs_le.1 h1).1
  have l2 := Real.log_two_lt_d9
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have k6 : (6 : ℝ) ≤ k + 1 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  have h3 : ((2 * k + 1).choose k : ℝ) * Real.log 2 ≤ Real.log (numDec (oddGraph k) (k + 1)) := by
    have h4 : ((2 * k + 1).choose k : ℝ) * (k + 1) * 1 ≤ (2 * k + 1).choose k * (k + 1) * (Real.log (k + 1) - 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h5 : Real.log ((2 : ℝ) ^ (2 * k + 1).choose k) ≤ Real.log (numDec (oddGraph k) (k + 1)) := by rw [Real.log_pow]; exact h3
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by exact_mod_cast h0)).1 h5

end Decomp.Tests
