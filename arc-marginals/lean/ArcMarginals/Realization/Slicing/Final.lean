module

public import ArcMarginals.Realization.Slicing.ActiveGap

@[expose] public section

/-!
# Slicing from the existence of a law passing the tests
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Matrix Filter Topology

section Spectral

variable {N : Type} [Fintype N] [DecidableEq N]

open Classical in
/-- Span of the eigenvectors with eigenvalue of modulus at least `β` (zero if `P` is not symmetric). -/
noncomputable def slowSpace (P : N → N → ℝ) (β : ℝ) : Submodule ℝ (N → ℝ) :=
  if h : (Matrix.of P).IsHermitian then
    Submodule.span ℝ ((fun i => fun x => (h.eigenvectorUnitary : Matrix N N ℝ) x i) '' {i | β ≤ |h.eigenvalues i|})
  else ⊥

lemma slow_slowSpace (P : N → N → ℝ) (hPs : ∀ x y, P x y = P y x) {β : ℝ} (hβ : 0 ≤ β) :
    Slow P β Set.univ (slowSpace P β) := by
  set M : Matrix N N ℝ := Matrix.of P with hM
  have hH : M.IsHermitian := Matrix.IsHermitian.ext fun i j => by simp [hM, hPs j i]
  set U : Matrix N N ℝ := (hH.eigenvectorUnitary : Matrix N N ℝ) with hU
  set ev := hH.eigenvalues with hev
  have hV : slowSpace P β = Submodule.span ℝ ((fun i => fun x => U x i) '' {i | β ≤ |ev i|}) := by
    unfold slowSpace
    rw [dif_pos (show (Matrix.of P).IsHermitian from hH)]
  have happ : ∀ g, app P g = M *ᵥ g := fun g => rfl
  have hdec : M = U * diagonal ev * star U := (specFun_eigen hH).symm
  have hUU : star U * U = 1 := star_mul_U hH
  have heig : ∀ i, M *ᵥ (fun x => U x i) = ev i • fun x => U x i := by
    intro i
    have h1 : M * U = U * diagonal ev := by
      conv_lhs => arg 1; rw [hdec]
      rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    funext x
    have := congrFun (congrFun h1 x) i
    rw [mul_diagonal] at this
    change (M * U) x i = ev i * U x i
    rw [this, mul_comm]
  constructor
  · intro g hg
    rw [hV] at hg ⊢
    rw [happ]
    induction hg using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, hi, rfl⟩ := hv
      rw [heig]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mulVec_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mulVec_smul]; exact Submodule.smul_mem _ c ha
  · intro z hz
    set c : N → ℝ := star U *ᵥ z with hc
    have hc0 : ∀ i, β ≤ |ev i| → c i = 0 := by
      intro i hi
      have := hz (fun x => U x i) (by rw [hV]; exact Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [← this]
      change ∑ x, (star U) i x * z x = ∑ x, z x * U x i
      exact sum_congr rfl fun x _ => by rw [star_apply, star_trivial, mul_comm]
    have hzc : z = U *ᵥ c := by
      rw [hc, mulVec_mulVec, U_mul_star hH, one_mulVec]
    have hquad : ∀ d : N → ℝ, z ⬝ᵥ ((U * diagonal d * star U) *ᵥ z) = ∑ i, d i * c i ^ 2 := by
      intro d
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← hc, dotProduct_mulVec]
      have : z ᵥ* U = c := by
        rw [hc, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, mulVec_transpose]
      rw [this]
      unfold dotProduct
      exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
    have h1 : ∑ x, z x * app P z x = ∑ i, ev i * c i ^ 2 := by
      have := hquad ev
      rw [← hdec] at this
      exact this
    have h2 : ∑ x, z x ^ 2 = ∑ i, c i ^ 2 := by
      have := hquad 1
      rw [diagonal_one', Matrix.mul_one, U_mul_star hH, one_mulVec] at this
      simp only [Pi.one_apply, one_mul] at this
      rw [← this]
      exact sum_congr rfl fun x _ => sq (z x)
    rw [h1, h2, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : β ≤ |ev i|
    · rw [hc0 i hi]; simp
    · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (not_le.1 hi).le) (sq_nonneg _)

end Spectral

/-! ## The walk on the places of a block -/

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The symmetric walk on rows and columns. -/
noncomputable def placeWalk (W : α → β → ℝ) (u v : α ⊕ β) : ℝ := symW W s(u, v)

/-- Indicator of the active places. -/
def ind (I : Finset α) (J : Finset β) : α ⊕ β → ℝ :=
  Sum.elim (fun x => if x ∈ I then 1 else 0) (fun y => if y ∈ J then 1 else 0)

lemma Qf_placeWalk (W : α → β → ℝ) (ξ h : α ⊕ β → ℝ) :
    Qf (placeWalk W) ξ h = ∑ x, ∑ y, W x y * ξ (Sum.inl x) * ξ (Sum.inr y) * (h (Sum.inl x) - h (Sum.inr y)) ^ 2 := by
  have e : ∑ y, ∑ x, W x y * ξ (Sum.inr y) * ξ (Sum.inl x) * (h (Sum.inr y) - h (Sum.inl x)) ^ 2 =
      ∑ x, ∑ y, W x y * ξ (Sum.inl x) * ξ (Sum.inr y) * (h (Sum.inl x) - h (Sum.inr y)) ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  unfold Qf placeWalk
  simp only [Fintype.sum_sum_type, symW_lr, symW_rl, symW_ll, symW_rr, zero_mul, sum_const_zero,
    zero_add, add_zero]
  rw [e]; ring

/-- The tests on one copy with active sets `I`, `J`. -/
def EnergyTests (W : α → β → ℝ) (I : Finset α) (J : Finset β) (a B D p K : ℝ) (n : ℕ) : Prop :=
  (∀ u, ind I J u = 1 → p / 2 ≤ ∑ v, placeWalk W u v * ind I J v) ∧
  (∀ g ∈ slowSpace (placeWalk W) (p / 4),
    p ^ 2 / 2 * Qf (placeWalk W) 1 g ≤ Qf (placeWalk W) (ind I J) g ∧
    ∑ u, Rf (placeWalk W) (ind I J) p g u ^ 2 ≤ p ^ 3 / 32 * Qf (placeWalk W) 1 g) ∧
  ∃ F : α → β → ℝ, (∀ x y, F x y ≠ 0 → x ∈ I ∧ y ∈ J) ∧
    (∀ x y, |F x y| ≤ K * (n : ℝ) ^ (-a / 4) * (W x y / p)) ∧
    (∀ x ∈ I, |∑ y ∈ J, (W x y / p + F x y) - 1| ≤ (n : ℝ) ^ (-(B + 2 * D + 2))) ∧
    (∀ y ∈ J, |∑ x ∈ I, (W x y / p + F x y) - 1| ≤ (n : ℝ) ^ (-(B + 2 * D + 2)))

/-- The tests give the certificate, with `c_p = p/32`. -/
theorem certificate_of_tests {W : α → β → ℝ} (hW : Bistochastic₂ W) {I : Finset α} {J : Finset β}
    {a B D p K : ℝ} {n : ℕ} (hp : 0 < p) (hp1 : p ≤ 1) (hB : 1 ≤ B) (hn : 1 ≤ n)
    (hgap : HasBlockGap W univ univ ((n : ℝ) ^ (-B) / 2)) (h : EnergyTests W I J a B D p K n) :
    Certificate W I J a B D p (p / 32) K n := by
  obtain ⟨hdeg, hen, hF⟩ := h
  refine ⟨fun f g => ?_, hF⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 < (n : ℝ) ^ (-B) / 2 := by
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < n by linarith) (-B)
    linarith
  have hl1 : (n : ℝ) ^ (-B) / 2 ≤ 1 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hnR (show -B ≤ 0 by linarith)
    linarith
  have hPs : ∀ u v, placeWalk W u v = placeWalk W v u := fun u v => by
    unfold placeWalk; rw [Sym2.eq_swap]
  have hP0 : ∀ u v, 0 ≤ placeWalk W u v := fun u v => by
    cases u <;> cases v <;> simp [placeWalk, hW.nonneg]
  have hP1 : ∀ u, ∑ v, placeWalk W u v = 1 := by
    rintro (x | y)
    · simp only [placeWalk, Fintype.sum_sum_type, symW_ll, symW_lr, sum_const_zero, zero_add]
      exact hW.row x
    · simp only [placeWalk, Fintype.sum_sum_type, symW_rr, symW_rl, sum_const_zero, add_zero]
      exact hW.col y
  have hξ : ∀ u, ind I J u = 0 ∨ ind I J u = 1 := by
    rintro (x | y) <;> simp only [ind, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp
  have hgapP : ∀ h : α ⊕ β → ℝ, ∃ m : ℝ,
      (n : ℝ) ^ (-B) / 2 * ∑ u, (h u - m) ^ 2 ≤ Qf (placeWalk W) 1 h := by
    intro h
    obtain ⟨m, hm⟩ := hgap (fun x => h (Sum.inl x)) (fun y => h (Sum.inr y))
    refine ⟨m, ?_⟩
    rw [Qf_placeWalk, Fintype.sum_sum_type]
    simpa only [Pi.one_apply, mul_one] using hm
  obtain ⟨m, hm⟩ := active_gap (placeWalk W) hP0 hPs hP1 (ind I J) hξ (p := p)
    (l := (n : ℝ) ^ (-B) / 2) (τ := p ^ 3 / 32) hp hp1 hl0 hl1 le_rfl (slowSpace (placeWalk W) (p / 4))
    (slow_slowSpace _ hPs (by positivity)) hdeg hgapP (fun g hg => (hen g hg).1) (fun g hg => (hen g hg).2)
    (Sum.elim f g)
  refine ⟨m, ?_⟩
  have e1 : ∑ u, ind I J u * (Sum.elim f g u - m) ^ 2 =
      ∑ x ∈ I, (f x - m) ^ 2 + ∑ y ∈ J, (g y - m) ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [ind, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  have e2 : Qf (placeWalk W) (ind I J) (Sum.elim f g) =
      p * ∑ x ∈ I, ∑ y ∈ J, W x y / p * (f x - g y) ^ 2 := by
    rw [Qf_placeWalk, mul_sum]
    have : ∀ x, ∑ y, W x y * ind I J (Sum.inl x) * ind I J (Sum.inr y) *
        (Sum.elim f g (Sum.inl x) - Sum.elim f g (Sum.inr y)) ^ 2 =
        if x ∈ I then ∑ y ∈ J, W x y * (f x - g y) ^ 2 else 0 := by
      intro x
      split_ifs with hx
      · simp only [ind, Sum.elim_inl, Sum.elim_inr, if_pos hx, mul_one, mul_ite, mul_zero, ite_mul,
          zero_mul, sum_ite_mem, univ_inter]
      · simp only [ind, Sum.elim_inl, if_neg hx, mul_zero, zero_mul, sum_const_zero]
    simp only [this, sum_ite_mem, univ_inter]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by field_simp
  rw [e1, e2] at hm
  refine le_of_mul_le_mul_left ?_ hp
  refine le_trans (le_of_eq ?_) hm
  ring

/-- Statement with tests only, without a gap. -/
def SlicingEnergies : Prop :=
  ∀ (a B D C cd p : ℝ) (k : ℕ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → 0 < p → p ≤ 1 →
  ∀ nn : ℕ → ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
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
        (∀ ω, q ω ≠ 0 → ∀ j : Fin k,
          EnergyTests W (activeSet act ω j Sum.inl) (activeSet act ω j Sum.inr) a B D p K n) ∧
        (∀ ω, q ω ≤ Real.exp (ε n * (k * (Fintype.card α + Fintype.card β))) * P.weight ω) ∧
        (∀ e L : ℝ, nv e L ≤ n → ∀ (F : Finset P.ι) (E : P.Outcome → Prop), (F.card : ℝ) ≤ (n : ℝ) ^ e →
          (∀ ω ω', (∀ i ∈ F, ω i = ω' i) → (E ω ↔ E ω')) →
          |prob q E - P.prob E| ≤ (n : ℝ) ^ (-L))

lemma prob_le_one (P : ArcMarginals.FinProd) (A : P.Outcome → Prop) : P.prob A ≤ 1 := by
  unfold ArcMarginals.FinProd.prob
  rw [← P.sum_weight]
  refine sum_le_sum fun ω _ => ?_
  split_ifs
  · exact le_rfl
  · exact P.weight_nonneg ω

theorem slicingCertificate_of_energies (h : SlicingEnergies) : SlicingCertificate := by
  intro a B D C cd p k ha ha1 hB hD hcd hp
  refine ⟨p / 32, by positivity, fun nn => ?_⟩
  by_cases hp1 : p ≤ 1
  · obtain ⟨K, hK, ε, hε, nv, n₀, h⟩ := h a B D C cd p k ha ha1 hB hD hcd hp hp1 nn
    refine ⟨K, hK, ε, hε, nv, max n₀ 1, fun n hn => ?_⟩
    intro α β _ _ _ _ W P grp act hW hdisp hgap hsize hgrp hedge hdet hprob hbal
    obtain ⟨q, hq0, hq1, ht, hdens, htv⟩ :=
      h n (le_trans (le_max_left _ _) hn) α β W P grp act hW hdisp hgap hsize hgrp hedge hdet hprob hbal
    exact ⟨q, hq0, hq1, fun ω hω j => certificate_of_tests hW hp hp1 hB
      (le_trans (le_max_right _ _) hn) hgap (ht ω hω j), hdens, htv⟩
  · -- `p > 1`: there is no place, unless there is no copy
    refine ⟨0, le_rfl, fun _ => 0, tendsto_const_nhds, fun _ _ => 0, 0, fun n _ => ?_⟩
    intro α β _ _ _ _ W P grp act hW _ _ _ _ _ _ hprob _
    refine ⟨P.weight, P.weight_nonneg, P.sum_weight, fun ω _ j => ?_, fun ω => by simp,
      fun e L _ F E _ _ => ?_⟩
    · have hz : ∀ z : α ⊕ β, False := fun z => hp1 (hprob j z ▸ prob_le_one P _)
      haveI : IsEmpty α := ⟨fun x => hz (Sum.inl x)⟩
      haveI : IsEmpty β := ⟨fun y => hz (Sum.inr y)⟩
      refine ⟨fun f g => ⟨0, ?_⟩, fun _ _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x,
        fun x => isEmptyElim x, fun y => isEmptyElim y⟩
      simp [Finset.eq_empty_of_isEmpty]
    · have : prob P.weight E = P.prob E := rfl
      rw [this, sub_self, abs_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- **`StepSlicing`**, from the existence of a law passing the tests. -/
theorem stepSlicing_of_energies (h : SlicingEnergies) : StepSlicing :=
  stepSlicing_of (slicingCertificate_of_energies h)

end Realization.Slicing
