module

public import BoundedDegree.Local.Polymers.Theorem
public import BoundedDegree.Local.Core.Price.Log.Clusters

@[expose] public section

/-!
# Small one-site and growth bounds imply small gas weights (per-site densities)
-/

namespace BoundedDegree.Local.Core.PLog

open Finset Complex MeasureTheory BoundedDegree.Local BoundedDegree.Local.Polymers Filter
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ}

/-! ## Smallness of the weights -/

section
variable {S : Type*} [MeasurableSpace S] (D : Sys (Fin N) S)

lemma small_wz (hloc : Loc D) {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) {Sm : Fin N → Fin N → ℂ}
    (sym : ∀ u v, Sm u v = Sm v u) (op : Op δ Sm) (Z : Finset (Fin N) → ℂ) (hZ : ∀ A, D.Z Sm A = Z A)
    (Z0 : Z ∅ = 1) {Φ : ℕ → ℝ} {av q β : ℝ} {jj : ℕ} (hb : Bounds D Sm δ Φ av q β jj)
    (h1 : ∀ y : Fin N, ‖D.T {y} 0 Sm 1 ∅ - 1‖ ≤ Φ 0)
    (hs : 2 * Φ 0 + 4 * (q * av * Φ 1 * Φ 0 * Real.exp 4 + jj * β * Φ 0 ^ 2 * Real.exp 2) ≤ 1 / 10) :
    Small (wz Z) univ := by
  intro y _
  set KK : Finset (Fin N) → Fin N → ℂ := fun B y => D.K B {y} 0 Sm 1 ∅ with hKK
  have valid : ∀ y : Fin N, Valid Sm δ {y} 0 Sm 1 ∅ 1 := fun y =>
    { sym := sym, op := op, out := fun _ _ _ _ => rfl
      cross := fun _ _ _ _ => by simp
      lam01 := fun _ _ => by simp
      n0 := fun _ _ => rfl
      th := fun _ => by simp
      thout := fun _ _ _ _ => rfl
      thcross := fun _ _ _ _ => rfl
      hH := fun _ h => by simp at h }
  have wze : ∀ A, y ∈ A → wz Z A = KK A y - if A = {y} then 1 else 0 := by
    refine fun A => wz_unique Z Z0 KK (fun A z hz => ?_) A y
    have d := D.decomposition hloc hδ hδκ Sm A {z} (singleton_subset_iff.2 hz) 0 Sm 1 ∅ 1 (valid z)
    rw [← hZ A]
    refine (show D.Z Sm A = D.T A 0 Sm 1 ∅ from rfl).trans (d.trans (sum_congr rfl fun B _ => ?_))
    rw [hZ]
  set F := univ.powerset.filter (fun B : Finset (Fin N) => y ∈ B) with hF
  have yF : ({y} : Finset (Fin N)) ∈ F :=
    mem_filter.2 ⟨mem_powerset.2 (subset_univ _), mem_singleton_self _⟩
  have FF' : F = univ.powerset.filter (fun B : Finset (Fin N) => {y} ⊆ B) := by
    rw [hF]; exact filter_congr fun B _ => singleton_subset_iff.symm
  have Φ00 := hb.Φ0 0
  have Φ10 := hb.Φ0 1
  have a0 := hb.a0
  have β0 := hb.β0
  -- clusters with at least two points
  set c1 : ℝ := av * Φ 1 * Real.exp 3 * Φ 0 with hc1
  set c2 : ℝ := β * Φ 0 ^ 2 * Real.exp 1 with hc2
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  have ie : ∫ s in (0:ℝ)..1, Real.exp s ≤ Real.exp 1 := by
    rw [integral_exp, Real.exp_zero]; linarith
  have grow : ∀ v, v ≠ y → ∑ B ∈ univ.powerset.filter (fun B => insert v {y} ⊆ B),
        (2:ℝ) ^ (B \ insert v {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖
      ≤ Real.exp 1 * (‖Sm y v‖ * c1 + if D.G.Adj y v then c2 else 0) := by
    intro v hv
    have vy : v ∉ ({y} : Finset (Fin N)) := by simpa using hv
    have yy' : y ∈ ({y} : Finset (Fin N)) := mem_singleton_self _
    have inv0 : ∀ w ∈ ({y} : Finset (Fin N)), w ≠ y → 1 ≤ (0 : Fin N → ℕ) w ∨ ∃ e ∈ (∅ : Finset (Sym2 (Fin N))), w ∈ e :=
      fun w hw c => absurd (mem_singleton.1 hw) c
    have g := D.grow_le hδ hδκ (valid y) (u := y) (v := v) yy' vy (fun s => c1 * Real.exp s)
      (fun s => c2 * Real.exp s) (by fun_prop) (by fun_prop) (fun s hs => by
        have o := (valid y).cov yy' vy hs.1 hs.2
        refine (D.majorant hδ hδκ hb _ _ _ _ _ _ o (inv_cov inv0)).trans ?_
        rw [card_empty, pow_zero, one_mul]
        refine (weight_cov hb yy' vy (lam := 1) rfl ⟨zero_le_one, le_rfl⟩ hs).trans (le_of_eq ?_)
        simp [hc1]) (fun _ s hs => by
        have o := (valid y).edge yy' vy hs.1 hs.2
        refine (D.majorant hδ hδκ hb _ _ _ _ _ _ o (inv_edge inv0)).trans ?_
        rw [insert_empty, card_singleton, pow_one]
        refine le_of_eq ?_
        rw [weight_edge hb (lam := 1) vy rfl]
        simp [hc2]
        ring)
    refine g.trans ?_
    rw [Pi.one_apply, one_mul]
    have e : ∀ s : ℝ, (‖Sm y v‖ * (c1 * Real.exp s) + if D.G.Adj y v then c2 * Real.exp s else 0)
        = (‖Sm y v‖ * c1 + if D.G.Adj y v then c2 else 0) * Real.exp s := by
      intro s; split_ifs <;> ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, mul_comm (Real.exp 1)]
    refine mul_le_mul_of_nonneg_left ie (add_nonneg (mul_nonneg (norm_nonneg _) c10) ?_)
    split_ifs
    · exact c20
    · exact le_rfl
  have big : ∑ B ∈ F.erase {y}, (2:ℝ) ^ (B \ {y}).card * ‖KK B y‖
      ≤ 2 * Real.exp 1 * (q * c1 + jj * c2) := by
    have s1 : ∑ B ∈ F.erase {y}, (2:ℝ) ^ (B \ {y}).card * ‖KK B y‖
        ≤ ∑ B ∈ F, ∑ v ∈ B \ {y},
            (2:ℝ) ^ (B \ {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖ := by
      refine le_trans (sum_le_sum fun B hB => ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        fun _ _ _ => sum_nonneg fun _ _ => by positivity)
      have h' := mem_erase.1 hB
      have yB := (mem_filter.1 h'.2).2
      have nb : ¬B ⊆ {y} := fun c => h'.1 (Subset.antisymm c (singleton_subset_iff.2 yB))
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((norm_K_le nb _ _ _ _).trans (le_of_eq ?_)) (by positivity)
      rw [sum_singleton]
    refine s1.trans ?_
    rw [FF', sum_growth' {y} univ fun B v =>
      (2:ℝ) ^ (B \ {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖]
    have s2 : ∀ v ∈ univ \ ({y} : Finset (Fin N)),
        ∑ B ∈ univ.powerset.filter (fun B => insert v {y} ⊆ B),
          (2:ℝ) ^ (B \ {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖
        ≤ 2 * Real.exp 1 * (‖Sm y v‖ * c1 + if D.G.Adj y v then c2 else 0) := by
      intro v hv
      have vy := (mem_sdiff.1 hv).2
      have e : ∑ B ∈ univ.powerset.filter (fun B => insert v {y} ⊆ B),
            (2:ℝ) ^ (B \ {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖
          = 2 * ∑ B ∈ univ.powerset.filter (fun B => insert v {y} ⊆ B),
            (2:ℝ) ^ (B \ insert v {y}).card * ‖∫ s in (0:ℝ)..1, D.step B {y} 0 Sm 1 ∅ y v s‖ := by
        rw [mul_sum]
        refine sum_congr rfl fun B hB => ?_
        rw [two_pow_sdiff vy (mem_filter.1 hB).2, mul_assoc]
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left (grow v (by simpa using vy)) zero_le_two
    refine (sum_le_sum s2).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => ?_).trans ?_
    · refine add_nonneg (mul_nonneg (norm_nonneg _) c10) ?_
      split_ifs
      · exact c20
      · exact le_rfl
    rw [sum_add_distrib, ← sum_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (hb.row y) c10) ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb.deg y) c20
  -- assembling
  rw [← add_sum_erase F _ yF]
  have one : ‖wz Z {y}‖ * 2 ^ ({y} : Finset (Fin N)).card ≤ 2 * Φ 0 := by
    rw [wze {y} (mem_singleton_self _), if_pos rfl, card_singleton, pow_one, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have : KK {y} y = D.T {y} 0 Sm 1 ∅ := D.K_base Subset.rfl _ _ _ _
    rw [this]
    exact h1 y
  have rest : ∑ B ∈ F.erase {y}, ‖wz Z B‖ * 2 ^ B.card
      = 2 * ∑ B ∈ F.erase {y}, (2:ℝ) ^ (B \ {y}).card * ‖KK B y‖ := by
    rw [mul_sum]
    refine sum_congr rfl fun B hB => ?_
    have h' := mem_erase.1 hB
    have yB := (mem_filter.1 h'.2).2
    have c : B.card = (B \ {y}).card + 1 := by
      rw [sdiff_singleton_eq_erase, card_erase_add_one yB]
    rw [wze B yB, if_neg h'.1, sub_zero, c, pow_succ]
    ring
  rw [rest]
  refine (add_le_add one (mul_le_mul_of_nonneg_left big zero_le_two)).trans (le_trans (le_of_eq ?_) hs)
  have e4 : Real.exp 4 = Real.exp 1 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [hc1, hc2, e4, e2]
  ring

end

end

end BoundedDegree.Local.Core.PLog
