module

public import Resolutions.Final.Prescribed
public import Resolutions.AssemblyTools

/-!
# Prescribed lines in the two geometries: point 4 of `TheoremMain`
-/

@[expose] public section

namespace Resolutions.PrescribedP

open Finset FinalP

/-- The lines of `PG(2d-1, 2)`. -/
theorem geom_pg {d : ℕ} (d2 : 2 ≤ d) : Geom (pgPoints (2 * d)) (2 ^ (2 * d) - 1) := by
  set W := Fin (2 * d) → ZMod 2 with hW
  set V := pgPoints (2 * d) with hV
  have cW : Fintype.card W = 2 ^ (2 * d) := by
    show Fintype.card (Fin (2 * d) → ZMod 2) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have cV : V.card = 2 ^ (2 * d) - 1 := by
    rw [hV]; unfold pgPoints
    rw [card_erase_of_mem (mem_univ _), card_univ]
    exact congrArg (· - 1) cW
  have big : 16 ≤ 2 ^ (2 * d) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 4 ≤ 2 * d by omega)
    simpa using this
  have three : 3 ∣ 2 ^ (2 * d) - 1 := by
    rw [pow_mul]
    have h1 : (2 ^ 2) ^ d % 3 = 1 := by rw [Nat.pow_mod]; simp
    omega
  set D := (2 ^ (2 * d) - 2) / 2 with hD
  have even : 2 ∣ 2 ^ (2 * d) := dvd_pow_self 2 (by omega)
  have DN : 2 * D + 1 = 2 ^ (2 * d) - 1 := by omega
  have two : ∀ w : W, w + w = 0 := fun w => funext fun i => CharTwo.add_self_eq_zero (w i)
  have mV : ∀ w : W, w ∈ V ↔ w ≠ 0 := fun w => by simp [hV, pgPoints, W]
  have degs : ∀ v ∈ V, deg (zeroTriples V) v = D := by
    intro v hv
    refine deg_lines V v hv _ cV DN fun w hw => ?_
    obtain ⟨wv, wV⟩ := mem_erase.1 hw
    have v0 := (mV v).1 hv
    have w0 := (mV w).1 wV
    have neg : -(v + w) = v + w := neg_eq_of_add_eq_zero_left (two _)
    rw [neg, mV]
    refine ⟨fun q => wv ?_, fun q => w0 (add_left_cancel (q.trans (add_zero v).symm)),
      fun q => v0 (add_right_cancel (q.trans (zero_add w).symm))⟩
    have : v + w = v + v := q.trans (two v).symm
    exact add_left_cancel this
  have sys : ZeroSumSystem 2 V (zeroTriples V) := by
    refine ⟨fun t ht => ?_, ?_, fun v hv => ?_, Or.inr two⟩
    · obtain ⟨a, b⟩ := mem_filter.1 ht
      exact ⟨(mem_powersetCard.1 a).1, (mem_powersetCard.1 a).2, b⟩
    · rw [card_compl, cW, cV]; omega
    · rw [cW, degs v hv]; omega
  have bal : Balanced V := by
    refine ⟨cV ▸ three, ?_⟩
    have z : ∑ w : W, w = 0 := by
      have : Nontrivial (Fin (2 * d)) := Fin.nontrivial_iff_two_le.2 (by omega)
      funext i
      rw [Finset.sum_apply, Pi.zero_apply]
      obtain ⟨j, ji⟩ := exists_ne i
      refine sum_involution (fun w _ => w + Pi.single j 1) (fun w _ => ?_) (fun w _ _ q => ?_)
        (fun _ _ => mem_univ _) (fun w _ => ?_)
      · rw [Pi.add_apply, Pi.single_eq_of_ne ji.symm, add_zero]
        exact CharTwo.add_self_eq_zero _
      · have := congrFun q j
        rw [Pi.add_apply, Pi.single_eq_same] at this
        exact one_ne_zero (add_left_cancel (this.trans (add_zero _).symm))
      · rw [add_assoc, two, add_zero]
    have e := sum_erase (univ : Finset W) (f := fun w : W => w) (a := 0) rfl
    exact e.trans z
  exact ⟨cV, by rw [cW]; omega, by rw [cW]; omega, sys, fun v hv => by rw [degs v hv]; exact DN, bal⟩

/-- The lines of `AG(d, 3)`. -/
theorem geom_ag {d : ℕ} (d2 : 2 ≤ d) : Geom (univ : Finset (Fin d → ZMod 3)) (3 ^ d) := by
  set W := Fin d → ZMod 3 with hW
  have cW : Fintype.card W = 3 ^ d := by
    show Fintype.card (Fin d → ZMod 3) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have cV : (univ : Finset W).card = 3 ^ d := by rw [card_univ, cW]
  have big : 9 ≤ 3 ^ d := by
    have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) d2
    simpa using this
  have three : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
  have odd : 3 ^ d % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  set D := (3 ^ d - 1) / 2 with hD
  have DN : 2 * D + 1 = 3 ^ d := by omega
  have tri : ∀ w : W, w + w + w = 0 := fun w => funext fun i => by
    have : ∀ a : ZMod 3, a + a + a = 0 := by decide
    exact this (w i)
  have two : ∀ w : W, w + w = 0 → w = 0 := fun w q => by
    have := tri w
    rwa [q, zero_add] at this
  have degs : ∀ v ∈ (univ : Finset W), deg (zeroTriples univ) v = D := by
    intro v hv
    refine deg_lines univ v hv _ cV DN fun w hw => ?_
    obtain ⟨wv, -⟩ := mem_erase.1 hw
    refine ⟨mem_univ _, fun q => wv ?_, fun q => wv ?_⟩
    · have h3 : v + v + w = 0 := by
        have : -(v + w) + (v + w) = 0 := neg_add_cancel _
        rw [q, ← add_assoc] at this
        exact this
      exact add_left_cancel (h3.trans (tri v).symm)
    · have h3 : w + w + v = 0 := by
        have : -(v + w) + (v + w) = 0 := neg_add_cancel _
        rw [q, add_comm v w, ← add_assoc] at this
        exact this
      exact (add_left_cancel (h3.trans (tri w).symm)).symm
  have sys : ZeroSumSystem 2 (univ : Finset W) (zeroTriples univ) := by
    refine ⟨fun t ht => ?_, by simp, fun v hv => ?_, Or.inl ?_⟩
    · obtain ⟨a, b⟩ := mem_filter.1 ht
      exact ⟨(mem_powersetCard.1 a).1, (mem_powersetCard.1 a).2, b⟩
    · rw [cW, degs v hv]; omega
    · have : (univ.filter fun w : W => w + w = 0) ⊆ {0} := fun w hw =>
        mem_singleton.2 (two w (mem_filter.1 hw).2)
      exact (card_le_card this).trans (by simp)
  have bal : Balanced (univ : Finset W) := by
    refine ⟨cV ▸ three, ?_⟩
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    funext i
    rw [Finset.sum_apply, Pi.zero_apply]
    have s := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : W)) (fun w : W => w i)
    simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same] at s
    rw [sum_add_distrib, sum_const, card_univ, cW, nsmul_eq_mul] at s
    have z : ((3 ^ d : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 three
    rw [z, zero_mul, add_zero] at s
    -- the sum over all vectors of a coordinate
    have t := Equiv.sum_comp (Equiv.neg W) (fun w : W => w i)
    have t' : -(∑ w : W, w i) = ∑ w : W, w i := by
      rw [← sum_neg_distrib]; exact t
    have q : ∀ a : ZMod 3, -a = a → a = 0 := by decide
    exact q _ t'
  exact ⟨cV, by rw [cW], by rw [cW]; omega, sys, fun v hv => by rw [degs v hv]; exact DN, bal⟩

theorem prescribed_of {c : ℝ} (c0 : 0 < c)
    (hB : ∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (ι : Type) [Fintype ι]
      (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W), n₀ ≤ Fintype.card W → ZeroSumSystem K V E → Gaps K V E U →
        (∀ i, Balanced (V \ U i)) → 0 < numFamilies E (fun i => V \ U i) ∧
          |Real.log (numFamilies E fun i => V \ U i) - E.card * (Real.log (Fintype.card W / 2) - 3)| ≤
            C * (Fintype.card W : ℝ) ^ (2 - c)) (K : ℕ) :
    ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (ι : Type) [Fintype ι],
      (∀ F : ι → Finset (Finset (Fin (2 * d) → ZMod 2)), 2 * Fintype.card ι + 1 = 2 ^ (2 * d) - 1 → Prescribed K (pgLines (2 * d)) F →
        0 < numPrescribed (pgPoints (2 * d)) (pgLines (2 * d)) F ∧
          Estimate (min c (1 / 2)) C (2 ^ (2 * d) - 1) (numPrescribed (pgPoints (2 * d)) (pgLines (2 * d)) F)) ∧
      ∀ F : ι → Finset (Finset (Fin d → ZMod 3)), 2 * Fintype.card ι + 1 = 3 ^ d → Prescribed K (agLines d) F →
        0 < numPrescribed univ (agLines d) F ∧ Estimate (min c (1 / 2)) C (3 ^ d) (numPrescribed univ (agLines d) F) := by
  obtain ⟨C₀, n₀, h⟩ := hB (2 + 3 * K)
  refine ⟨4 * max C₀ 0 + 5 * K + 1, n₀ + 2, fun d hd ι _ => ⟨fun F hι P => ?_, fun F hι P => ?_⟩⟩
  · have g := geom_pg (d := d) (by omega)
    obtain ⟨a, -, -⟩ := large_pow d
    refine of_geom c0 (by omega) g hι P fun E U S Gp b => h _ ι _ E U ?_ S Gp b
    have := g.le
    omega
  · have g := geom_ag (d := d) (by omega)
    obtain ⟨-, a, -⟩ := large_pow d
    have three : 3 ≤ 3 ^ d := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine of_geom c0 three g hι P fun E U S Gp b => h _ ι _ E U ?_ S Gp b
    have := g.le
    omega

end Resolutions.PrescribedP
