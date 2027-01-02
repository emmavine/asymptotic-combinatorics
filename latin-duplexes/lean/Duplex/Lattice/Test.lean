module

public import Duplex.Lattice.Lifts
public import Duplex.Lattice.Small
public import Duplex.Lattice.Determinant
public import Duplex.Scales.Logarithmic

@[expose] public section

/-!
# The test of the maximum

A `Test` on a domain is a family of coefficients of maximal determinant for the norm `cnorm`, with the best representatives of its
images. The cells where these representatives are large are removed. As long as the norm has not decreased by the factor `2 p` in some
direction, the section of every real combination of the list is bounded in maximum by its norm one, with a power of `n` of gain.
Otherwise a new test has a determinant at least twice as large.
-/

namespace Duplex.Lattice
open Finset ProperPlex Duplex.Dense Scales

noncomputable section

variable {n p : ℕ} {L : Square n} {C C' : Finset (Cell n)} {δ : ℕ → Cell n → ℝ} {ν : ℝ}

/-- The real combinations of the list. -/
def comb (δ : ℕ → Cell n → ℝ) (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] (Cell n → ℝ) := Fintype.linearCombination ℝ fun j : Fin p => δ j

theorem comb_apply (x : Fin p → ℝ) : comb δ p x = ∑ j : Fin p, x j • δ j := Fintype.linearCombination_apply ℝ _ _

/-- The combination with integer coefficients. -/
def icomb (δ : ℕ → Cell n → ℝ) (p : ℕ) (a : Fin p → ℤ) : Cell n → ℝ := comb δ p fun i => (a i : ℝ)

theorem icomb_apply (a : Fin p → ℤ) : icomb δ p a = ∑ j : Fin p, (a j : ℝ) • δ j := comb_apply _

theorem icomb_add (a b : Fin p → ℤ) : icomb δ p (a + b) = icomb δ p a + icomb δ p b := by
  simp only [icomb_apply, ← sum_add_distrib, ← add_smul, Pi.add_apply, Int.cast_add]

theorem icomb_neg (a : Fin p → ℤ) : icomb δ p (-a) = -icomb δ p a := by
  simp only [icomb_apply, ← sum_neg_distrib, ← neg_smul, Pi.neg_apply, Int.cast_neg]

/-- The distance to the additive functions, as a function of the coefficients, with a small term which makes it a norm. -/
def cnorm (L : Square n) (C : Finset (Cell n)) (δ : ℕ → Cell n → ℝ) (p : ℕ) (ν : ℝ) : Seminorm ℝ (Fin p → ℝ) :=
  (qnorm L C).comp (comb δ p) + Real.toNNReal ν • normSeminorm ℝ (Fin p → ℝ)

theorem cnorm_apply (hν : 0 < ν) (x : Fin p → ℝ) : cnorm L C δ p ν x = qnorm L C (comb δ p x) + ν * ‖x‖ := by
  change qnorm L C (comb δ p x) + (Real.toNNReal ν : ℝ) * ‖x‖ = _
  rw [Real.coe_toNNReal _ hν.le]

/-- The conditions of size on the list and on the small constant. -/
structure Sized (C : Finset (Cell n)) (δ : ℕ → Cell n → ℝ) (p : ℕ) (ν : ℝ) : Prop where
  two : 2 ≤ n
  len : p + 1 ≤ n
  pos : 0 < ν
  tiny : ν ≤ 1 / n ^ (8 * p + 5)
  le : ∀ j < p, ∀ e ∈ C, |δ j e| ≤ 1

namespace Sized

theorem mono (h : Sized C δ p ν) (hC : C' ⊆ C) : Sized C' δ p ν := { h with le := fun j hj e he => h.le j hj e (hC he) }

variable (h : Sized C δ p ν)
include h

theorem two' : (2 : ℝ) ≤ n := by exact_mod_cast h.two

theorem qnorm_le (L : Square n) (x : Fin p → ℝ) : qnorm L C (comb δ p x) ≤ n ^ 2 * ∑ i, |x i| := by
  refine qnorm_le_sup (sum_nonneg fun _ _ => abs_nonneg _) fun e he => ?_
  have h1 : comb δ p x e = ∑ j : Fin p, x j * δ j e := by rw [comb_apply, Finset.sum_apply]; rfl
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h.le i i.2 e he)

theorem le_cnorm (L : Square n) (x : Fin p → ℝ) : ν * ‖x‖ ≤ cnorm L C δ p ν x := by
  rw [cnorm_apply h.pos]
  exact le_add_of_nonneg_left (apply_nonneg _ _)

theorem cnorm_le (L : Square n) (x : Fin p → ℝ) : cnorm L C δ p ν x ≤ n ^ 3 * ‖x‖ := by
  have hn := h.two'
  rw [cnorm_apply h.pos]
  have h1 : ∑ i, |x i| ≤ p * ‖x‖ := by
    refine (sum_le_sum fun i _ => ?_).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x i
  have h2 : ν ≤ 1 := h.tiny.trans (by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith))
  have h3 : (p : ℝ) + 1 ≤ n := by exact_mod_cast h.len
  have h4 : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ (by linarith)
  have h5 := norm_nonneg x
  calc _ ≤ (n : ℝ) ^ 2 * (p * ‖x‖) + n ^ 2 * ‖x‖ := by
        refine add_le_add ((h.qnorm_le L x).trans (by gcongr)) ?_
        gcongr
        linarith
    _ = n ^ 2 * (p + 1) * ‖x‖ := by ring
    _ ≤ n ^ 2 * n * ‖x‖ := by gcongr
    _ = _ := by ring

end Sized

/-- A family of coefficients of maximal determinant. -/
structure Test (L : Square n) (C : Finset (Cell n)) (δ : ℕ → Cell n → ℝ) (p : ℕ) (ν : ℝ) where
  base : Fin p → Fin p → ℝ
  isMax : MaxBase (cnorm L C δ p ν) base

/-- **There is a test on every domain.** -/
theorem exists_test (L : Square n) (h : Sized C δ p ν) : Nonempty (Test L C δ p ν) := by
  obtain ⟨b, hb⟩ := exists_maxBase h.pos (h.le_cnorm L) (by positivity) (h.cnorm_le L)
  exact ⟨⟨b, hb⟩⟩

namespace Test

variable (T : Test L C δ p ν)

/-- The best representative of the image of a member of the family. -/
def best (j : Fin p) : Cell n → ℝ := comb δ p (T.base j) - add L (opt L C (comb δ p (T.base j)))

/-- The cells where the representatives are small. -/
def kept (t : ℝ) : Finset (Cell n) := {e ∈ C | ∑ j, |T.best j e| ≤ t}

theorem kept_sub (t : ℝ) : T.kept t ⊆ C := filter_subset _ _

theorem norm₁_best (hν : 0 < ν) (j : Fin p) : norm₁ C (T.best j) ≤ 1 := by
  refine le_trans ?_ (T.isMax.le j)
  rw [cnorm_apply hν]
  exact le_add_of_nonneg_right (by positivity)

/-- **Number of cells removed by the test.** -/
theorem card_lost (hν : 0 < ν) (t : ℝ) : (#(C \ T.kept t) : ℝ) * t ≤ p := by
  have h1 : ∑ e ∈ C, ∑ j, |T.best j e| ≤ p := by
    rw [sum_comm]
    refine (sum_le_sum fun j _ => T.norm₁_best hν j).trans_eq ?_
    simp
  refine le_trans ?_ h1
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ =>
    sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨h2, h3⟩ := mem_sdiff.mp he
  by_contra! hlt
  exact h3 (mem_filter.mpr ⟨h2, hlt.le⟩)

/-- The determinant of the test. -/
def size : ℝ := vol T.base

theorem size_ge (h : Sized C δ p ν) : ((n : ℝ) ^ 3)⁻¹ ^ p ≤ T.size :=
  T.isMax.ge (by have := h.two'; positivity) (h.cnorm_le L)

theorem size_pos (h : Sized C δ p ν) : 0 < T.size := lt_of_lt_of_le (by have := h.two'; positivity) (T.size_ge h)

theorem size_le (h : Sized C δ p ν) : T.size ≤ p.factorial * ν⁻¹ ^ p := T.isMax.vol_le h.pos (h.le_cnorm L)

/-- The test is still valid on a smaller domain: the norm has not decreased too much. -/
def Holds (T : Test L C δ p ν) (C' : Finset (Cell n)) : Prop := ∀ x, cnorm L C δ p ν x ≤ 2 * p * cnorm L C' δ p ν x

/-- **A test which does not hold any more is replaced by a test of twice the size.** -/
theorem restart (h : Sized C δ p ν) (hC : C' ⊆ C) (hT : ¬ T.Holds C') (T' : Test L C' δ p ν) : 2 * T.size ≤ T'.size := by
  simp only [Holds, not_forall, not_le] at hT
  obtain ⟨x, hx⟩ := hT
  refine T.isMax.double T'.isMax (fun y => ?_) h.pos (h.le_cnorm L) ((h.mono hC).le_cnorm L) (T.size_pos h) hx
  rw [cnorm_apply h.pos, cnorm_apply h.pos]
  exact add_le_add_left (qnorm_mono hC _) _

/-- **Number of tests for one list.** If the size has doubled `t` times, then `t` is at most a cube of the logarithm. -/
theorem rounds (T : Test L C δ p (Scales.tiny n)) {η Q : ℝ} (hL : Large η Q n) (hp : (p : ℝ) < 4 * Real.log n)
    (h : Sized C δ p (Scales.tiny n)) {t : ℕ} (ht : (2 : ℝ) ^ t * ((n : ℝ) ^ 3)⁻¹ ^ p ≤ T.size) :
    (t : ℝ) ≤ 1700 * (1 + Real.log n) ^ 3 := by
  refine hL.rounds_le hp (le_trans (le_of_eq ?_) (ht.trans (T.size_le h)))
  rw [hL.npow 3, hL.inv, hL.pow]
  congr 2
  push_cast
  ring

/-- **The maximum of the section**, for every real combination of the list. -/
theorem sup_le {F : Frame n} {ρ : Cell n → ℝ} {g κ : ℝ} (hF : F.Valid ρ g κ) {C₀ : Finset (Cell n)} (T : Test F.L C₀ δ p ν)
    (h : Sized C₀ δ p ν) {t : ℝ} (ht : 0 ≤ t) (hC : F.C ⊆ T.kept t) (hT : T.Holds F.C)
    (hmin : ∀ a : Fin p → ℤ, qnorm F.L F.C (icomb δ p a) ≤ 1 / n ^ 2 → qnorm F.L F.C (icomb δ p a) = 0)
    (x₀ : Fin p → ℝ) (e : Cell n) :
    |F.sect (comb δ p x₀) e| ≤ 16 * boundP g * p * t * qnorm F.L F.C (comb δ p x₀) := by
  have hC₀ : F.C ⊆ C₀ := hC.trans (T.kept_sub t)
  have hn := h.two'
  set d := qnorm F.L F.C (comb δ p x₀) with hd
  have hd0 : 0 ≤ d := apply_nonneg _ _
  -- a good vector of coefficients
  obtain ⟨x, h1, h2⟩ := exists_small ((qnorm F.L F.C).comp (comb δ p)) h.two (by have := h.len; omega)
    ((h.mono hC₀).qnorm_le F.L) hmin x₀
  have h1' : qnorm F.L F.C (comb δ p x₀ - comb δ p x) = 0 := by rw [← map_sub]; exact h1
  have h2' : ‖x‖ ≤ n ^ (8 * p + 5) * qnorm F.L F.C (comb δ p x) := h2
  have h3 : F.sect (comb δ p x₀) = F.sect (comb δ p x) := by
    rw [← sub_eq_zero, ← map_sub]
    exact hF.sect_eq_zero.mpr h1'
  have h4 : qnorm F.L F.C (comb δ p x) = d := by rw [← Frame.qnorm_sect, ← h3, Frame.qnorm_sect]
  have h5 : cnorm F.L F.C δ p ν x ≤ 2 * d := by
    rw [cnorm_apply h.pos, h4]
    have h6 : ν * ‖x‖ ≤ 1 / n ^ (8 * p + 5) * (n ^ (8 * p + 5) * d) := by
      rw [h4] at h2'
      exact mul_le_mul h.tiny h2' (norm_nonneg _) (by positivity)
    have h7 : (1 : ℝ) / n ^ (8 * p + 5) * (n ^ (8 * p + 5) * d) = d := by field_simp
    linarith
  -- its coordinates in the family of the test
  obtain ⟨c, h6, h7⟩ := T.isMax.coords h.pos (h.le_cnorm F.L) (T.size_pos h) x
  have h8 : ∀ j, |c j| ≤ 4 * p * d := fun j => by
    refine (h7 j).trans ((hT x).trans ?_)
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  let y : Cell n → ℝ := ∑ j, c j • T.best j
  let m : Letter n → ℝ := ∑ j, c j • opt F.L C₀ (comb δ p (T.base j))
  have h9 : comb δ p x = y + add F.L m := by
    conv_lhs => rw [h6]
    simp only [y, m, map_sum, map_smul, ← sum_add_distrib, ← smul_add, best, sub_add_cancel]
  have h10 : F.sect (comb δ p x) = F.sect y := by rw [h9, map_add, hF.sect_cell, add_zero]
  have h11 : ∀ e ∈ F.C, |y e| ≤ 4 * p * d * t := fun e he => by
    have h12 : y e = ∑ j, c j * T.best j e := by simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h12]
    calc _ ≤ ∑ j, 4 * p * d * |T.best j e| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (h8 j) (abs_nonneg _))
      _ = 4 * p * d * ∑ j, |T.best j e| := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (mem_filter.mp (hC he)).2 (by positivity)
  rw [h3, h10]
  refine (hF.sect_sup (by positivity) h11 e).trans_eq ?_
  ring

end Test

end

end Duplex.Lattice
