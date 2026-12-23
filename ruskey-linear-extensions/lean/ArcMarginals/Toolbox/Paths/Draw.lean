module

public import ArcMarginals.Toolbox.Paths.Bridge
public import ArcMarginals.Toolbox.Paths.Select

@[expose] public section

/-!
# Drawing one conditioned walk for each demand
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Paths

open Finset ArcMarginals Toolbox Toolbox.Skel Toolbox.Mix Toolbox.Proofs
open Classical

variable {ι : Type} [Fintype ι] {A : ι → ι → ℝ} {l T L : ℕ} {S : Finset ι} {Δ : Type} [Fintype Δ]
  {st gl : Δ → ι} {len : Δ → ℕ}

/-- The end `e` of the demand `i`. -/
def en (st gl : Δ → ι) (e : Bool) (i : Δ) : ι := if e then st i else gl i

/-- The demands and the walk. -/
structure Dem (A : ι → ι → ℝ) (l T L : ℕ) (S : Finset ι) (st gl : Δ → ι) (len : Δ → ℕ) : Prop where
  nonneg : ∀ x y, 0 ≤ A x y
  row : ∀ x, ∑ y, A x y = 1
  col : ∀ y, ∑ x, A x y = 1
  l_pos : 0 < l
  max : ∀ s ≥ T, ∀ x y, powM A s x y ≤ 2 / l
  adm : ∀ i, 1 / (4 * (l : ℝ)) ≤ powM A (len i) (st i) (gl i)
  len_le : ∀ i, len i ≤ L
  st_inj : Function.Injective st
  gl_inj : Function.Injective gl
  ne : ∀ i j, st i ≠ gl j
  mem : ∀ i, st i ∈ S ∧ gl i ∈ S

/-! ## Sums over the demands -/

lemma iterP_sum (P : ι → ι → ℝ) (τ : ℕ) (φ : ι → ℝ) (y : ι) :
    iterP P τ φ y = ∑ w, powM P τ y w * φ w := by
  rw [iterP_mulVec]; simp only [powM_eq]; rfl

lemma sum_lt_le (N J : ℕ) {c : ℝ} (hc : 0 ≤ c) : ∑ τ ∈ range N, (if τ < J then c else 0) ≤ J * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have h : (range N).filter (· < J) ⊆ range J := fun τ h => mem_range.2 (mem_filter.1 h).2
  have := card_le_card h
  rw [card_range] at this
  exact_mod_cast this

/-- Probability of an event with a deterministic condition. -/
lemma prob_and_le (Pr : FinProd) {p : Prop} {B : Pr.Outcome → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : p → Pr.prob B ≤ c) : Pr.prob (fun ω => p ∧ B ω) ≤ c := by
  by_cases hp : p
  · exact (Pr.prob_mono fun ω h => h.2).trans (h hp)
  · refine (Pr.prob_mono (B := fun _ => False) fun ω h => hp h.1).trans ?_
    rw [Pr.prob_false]; exact hc

/-! ## The smallness hypotheses -/

/-- Smallness of the products of the walk and of its transpose. `N` stands for "at distance at most `2 H₀`". -/
structure Small (A : ι → ι → ℝ) (S BS : Finset ι) (N : ι → ι → Prop) (J bb : ℕ) (ε β : ℝ) : Prop where
  ε_nonneg : 0 ≤ ε
  β_nonneg : 0 ≤ β
  symm : ∀ x y, N x y → N y x
  /-- after at least one step -/
  one : ∀ e e' τ τ' x, 1 ≤ τ + τ' → τ + τ' < J →
    iterP (dir A e) τ (iterP (dir A e') τ' (indS S)) x ≤ ε
  /-- after at least `J` steps -/
  far : ∀ e e' τ τ' x, J ≤ τ + τ' → iterP (dir A e) τ (iterP (dir A e') τ' (indS S)) x ≤ β
  ball : ∀ e τ x, J ≤ τ → iterP (dir A e) τ (indS BS) x ≤ β
  back : ∀ e τ x, J ≤ τ → iterP (dir A e) τ (fun w => if N x w then 1 else 0) x ≤ β
  card : ∀ z, (univ.filter fun w => N z w).card ≤ bb

section

variable {BS : Finset ι} {N : ι → ι → Prop} {J bb : ℕ} {ε β : ℝ}

/-- Common bound of a product of `τ` steps on `S`, `τ ≥ 1`. -/
noncomputable def G (J : ℕ) (ε β : ℝ) (τ : ℕ) : ℝ := (if τ < J then ε else 0) + β

end

end Toolbox.Paths
