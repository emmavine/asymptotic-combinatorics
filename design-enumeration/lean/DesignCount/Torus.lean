module

public import DesignCount.Pointwise

@[expose] public section

/-!
# Cutting the torus

A periodic function which is invariant under the peaks is a sum over the peaks of its
restriction to a box, up to an error which is bounded by a sum over the peaks (`cut`). The
integral of each term over a period does not depend on the peak (`integral_rep`).
-/

namespace DesignCount

open MeasureTheory Set Filter Topology

noncomputable section

/-! ## Translations -/

section Shift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Periodic in every coordinate. -/
def Periodic' {E : Type*} (f : (ι → ℝ) → E) : Prop :=
  ∀ (x : ι → ℝ) (k : ι → ℤ), f (fun a => x a + k a * (2 * Real.pi)) = f x

theorem integral_translate {f : (ι → ℝ) → ℂ} (hf : Periodic' f) (c : ι → ℝ) :
    ∫ x in period ι, f (x + c) = ∫ x in period ι, f x := by
  have h := real_deformation (μ := volume) (lattice ι) (g := fun _ => c) (differentiable_const c)
    (c := 0) zero_lt_one (fun x => by simp) (fun _ _ _ => rfl) (f := f) (fun l hl x => by
      obtain ⟨k, hk⟩ := mem_lattice hl
      have : l + x = fun a => x a + k a * (2 * Real.pi) := by
        funext a; rw [Pi.add_apply, hk a, add_comm]
      rw [this]; exact hf x k)
  rw [domain_eq] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h₁ : (ContinuousLinearMap.id ℝ (ι → ℝ) + fderiv ℝ (fun _ : ι → ℝ => c) x).det = 1 := by
    simp only [fderiv_fun_const, Pi.zero_apply, add_zero]
    exact LinearMap.det_id
  simp only [h₁, Complex.ofReal_one, one_mul]

/-- The representative in `[-π, π)`. -/
def rep (x : ℝ) : ℝ := x - 2 * Real.pi * ⌊(x + Real.pi) / (2 * Real.pi)⌋

theorem rep_mem (x : ℝ) : rep x ∈ Ico (-Real.pi) Real.pi := by
  have hp := Real.two_pi_pos
  have h₁ := Int.floor_le ((x + Real.pi) / (2 * Real.pi))
  have h₂ := Int.lt_floor_add_one ((x + Real.pi) / (2 * Real.pi))
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  unfold rep
  constructor <;> linarith

theorem rep_add (x : ℝ) (k : ℤ) : rep (x + k * (2 * Real.pi)) = rep x := by
  have hp := Real.two_pi_pos
  have : (x + k * (2 * Real.pi) + Real.pi) / (2 * Real.pi) = (x + Real.pi) / (2 * Real.pi) + k := by
    field_simp; ring
  rw [rep, rep, this, Int.floor_add_intCast]
  push_cast; ring

theorem rep_self {x : ℝ} (hx : x ∈ Ico (-Real.pi) Real.pi) : rep x = x := by
  have hp := Real.two_pi_pos
  have : ⌊(x + Real.pi) / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    refine ⟨div_nonneg (by linarith [hx.1]) hp.le, ?_⟩
    rw [div_lt_one hp]; linarith [hx.2]
  rw [rep, this]; simp

theorem rep_eq (x : ℝ) : ∃ k : ℤ, rep x = x + k * (2 * Real.pi) :=
  ⟨-⌊(x + Real.pi) / (2 * Real.pi)⌋, by rw [rep]; push_cast; ring⟩

theorem rep_measurable : Measurable rep := by unfold rep; fun_prop

/-- The representative of a point of the torus. -/
def repAll (x : ι → ℝ) (a : ι) : ℝ := rep (x a)

theorem repAll_measurable : Measurable (repAll (ι := ι)) :=
  measurable_pi_iff.mpr fun a => rep_measurable.comp (measurable_pi_apply a)

/-- The cube centred at the origin. -/
def cube (ι : Type*) : Set (ι → ℝ) := univ.pi fun _ => Ico (-Real.pi) Real.pi

theorem measurable_cube : MeasurableSet (cube ι) := MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem integral_rep (f : (ι → ℝ) → ℂ) (c : ι → ℝ) :
    ∫ x in period ι, f (repAll fun a => x a - c a) = ∫ x in cube ι, f x := by
  have hper : Periodic' fun x : ι → ℝ => f (repAll x) := fun x k =>
    congrArg f (funext fun a => rep_add _ _)
  have h₁ := integral_translate hper (fun a => -c a)
  have h₂ := integral_translate hper (fun _ => -Real.pi)
  have h₃ : ∫ x in period ι, f (repAll fun a => x a - c a) =
      ∫ x in period ι, f (repAll (x + fun a => -c a)) := rfl
  rw [h₃, h₁, ← h₂]
  have hmp := measurePreserving_add_right (volume : Measure (ι → ℝ)) (fun _ => -Real.pi)
  have hpre : (fun x : ι → ℝ => x + fun _ => -Real.pi) ⁻¹' cube ι = period ι := by
    ext x
    simp only [cube, period, Set.mem_preimage, Set.mem_univ_pi, Pi.add_apply, mem_Ico]
    refine forall_congr' fun a => ?_
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [← hpre, hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _)
    (fun x => f (repAll x)) (cube ι)]
  refine setIntegral_congr_fun measurable_cube fun x hx => ?_
  have : repAll x = x := funext fun a => rep_self (hx a (mem_univ a))
  change f (repAll x) = f x
  rw [this]

/-- The same for a nonnegative real function, with its integrability. -/
theorem integrable_rep {f : (ι → ℝ) → ℝ} (hf : Continuous f) (c : ι → ℝ) :
    IntegrableOn (fun x => f (repAll fun a => x a - c a)) (period ι) ∧
      ∫ x in period ι, f (repAll fun a => x a - c a) = ∫ x in cube ι, f x := by
  constructor
  · have hc : IsCompact (univ.pi fun _ : ι => Icc (-Real.pi) Real.pi) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
    have hfin : volume (period ι) < ⊤ := by
      refine (measure_mono (Set.pi_mono fun _ _ => Ico_subset_Icc_self)).trans_lt
        (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).measure_lt_top
    refine Measure.integrableOn_of_bounded (M := C) hfin.ne ?_ (Eventually.of_forall fun x => ?_)
    · have : Measurable fun x : ι → ℝ => repAll fun a => x a - c a :=
        repAll_measurable.comp (by fun_prop)
      exact (hf.measurable.comp this).aestronglyMeasurable
    · exact hC _ fun a _ => Ico_subset_Icc_self (rep_mem _)
  · have h := integral_rep (fun x => (f x : ℂ)) c
    rw [integral_complex_ofReal, integral_complex_ofReal] at h
    exact_mod_cast h

end Shift

/-! ## Peaks as translations -/

variable {t q n k h : ℕ} {p z ρ C₀ r : ℝ} {χ : ℝ → ℝ}

open Finset in
/-- The sum of two peaks. -/
def addPeak (P Q : Peaks t q n h) : Peaks t q n h :=
  ⟨fun a => P.1 a + Q.1 a, fun B => by
    have h₁ := P.2 B
    have h₂ := Q.2 B
    rw [← Finset.sum_filter] at h₁ h₂ ⊢
    rw [Finset.sum_add_distrib, h₁, h₂, add_zero]⟩

theorem coe_val_add [NeZero h] (a b : ZMod h) :
    ((2 * Real.pi * ((a + b).val : ℝ) / h : ℝ) : Circ) =
      ((2 * Real.pi * (a.val : ℝ) / h : ℝ) : Circ) + ((2 * Real.pi * (b.val : ℝ) / h : ℝ) : Circ) := by
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  have h₁ := ZMod.val_add a b
  have h₂ := Nat.div_add_mod (a.val + b.val) h
  rw [← h₁] at h₂
  generalize (a.val + b.val) / h = m at h₂
  have h₃ : (h : ℝ) * m + ((a + b).val : ℝ) = a.val + b.val := by exact_mod_cast h₂
  rw [← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-m, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  field_simp
  linear_combination -h₃

theorem peak_add [NeZero h] (P Q : Peaks t q n h) (a : Blocks t n) :
    ((peakPoint (addPeak P Q) a : ℝ) : Circ) =
      ((peakPoint P a : ℝ) : Circ) + ((peakPoint Q a : ℝ) : Circ) := coe_val_add _ _

/-- Different peaks are not close. -/
theorem peak_separated [NeZero h] {P Q : Peaks t q n h} (hPQ : P ≠ Q) :
    ∃ a, 1 ≤ h * turn (peakPoint P a - peakPoint Q a) := by
  have hhN : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  obtain ⟨a, ha⟩ : ∃ a, P.1 a ≠ Q.1 a := by
    by_contra hall
    push Not at hall
    exact hPQ (Subtype.ext (funext hall))
  refine ⟨a, torsion_large hhN ?_ ?_⟩
  · rw [AddCircle.coe_sub, smul_sub, peak_torsion, peak_torsion, sub_zero]
  · rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨m, hm⟩
    have h₁ := peakPoint_range P a
    have h₂ := peakPoint_range Q a
    have hp := Real.two_pi_pos
    rw [zsmul_eq_mul] at hm
    have h₃ : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith
    have h₄ : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h₃)
    rw [h₄, Int.cast_zero, zero_mul] at hm
    have h₅ : peakPoint P a = peakPoint Q a := by linarith
    rw [peakPoint, peakPoint, div_left_inj' hh, mul_right_inj' (by positivity)] at h₅
    exact ha (ZMod.val_injective h (by exact_mod_cast h₅))

theorem turn_shift (x : ℝ) (m : ℤ) : turn (x + m * (2 * Real.pi)) = turn x := by
  have : ((m * (2 * Real.pi) : ℝ) : Circ) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨m, by rw [zsmul_eq_mul]⟩
  rw [turn, turn, AddCircle.coe_add, this, add_zero]

theorem turn_rep' (x : ℝ) : turn (rep x) = turn x := by
  obtain ⟨m, hm⟩ := rep_eq x
  rw [hm, turn_shift]

/-- **Cutting a function into its peaks.** -/
theorem cut [NeZero h] {f : (Blocks t n → ℝ) → ℂ} {G : (Blocks t n → ℝ) → ℝ}
    (hf : Periodic' f) (hfP : ∀ (P : Peaks t q n h) x, f (fun a => x a - peakPoint P a) = f x)
    (hr : 2 * h * r < 1) (hG0 : ∀ x, 0 ≤ G x)
    (hG : ∀ x : Blocks t n → ℝ, (∀ a, |x a| ≤ Real.pi) → Minimal h q r x → large r x ≠ ∅ →
      ‖f x‖ ≤ G x) (x : Blocks t n → ℝ) :
    ‖f x - ∑ P : Peaks t q n h, (if large r (repAll fun a => x a - peakPoint P a) = ∅ then
        f (repAll fun a => x a - peakPoint P a) else 0)‖ ≤
      ∑ P : Peaks t q n h, G (repAll fun a => x a - peakPoint P a) := by
  classical
  have hlrep : ∀ y : Blocks t n → ℝ, large r (repAll y) = large r y := fun y => by
    ext a; rw [mem_large, mem_large, repAll, turn_rep']
  have hfrep : ∀ y, f (repAll y) = f y := fun y => by
    choose k hk using fun a => rep_eq (y a)
    rw [← hf y k]
    congr 1
    funext a
    exact hk a
  let zero : Peaks t q n h := ⟨fun _ => 0, fun B => by simp⟩
  have : Nonempty (Peaks t q n h) := ⟨zero⟩
  obtain ⟨P, hP⟩ := Finite.exists_min fun P : Peaks t q n h =>
    (large r fun a => x a - peakPoint P a).card
  set y := fun a => x a - peakPoint P a with hy
  have hmin : Minimal h q r (repAll y) := by
    intro Q
    rw [hlrep]
    have h₁ := hP (addPeak P Q)
    have h₂ : (large r fun a => repAll y a - peakPoint Q a) =
        large r fun a => x a - peakPoint (addPeak P Q) a := by
      ext a
      rw [mem_large, mem_large]
      have : turn (repAll y a - peakPoint Q a) = turn (x a - peakPoint (addPeak P Q) a) := by
        obtain ⟨m, hm⟩ := rep_eq (y a)
        rw [repAll, hm, show y a + m * (2 * Real.pi) - peakPoint Q a =
          (y a - peakPoint Q a) + m * (2 * Real.pi) by ring, turn_shift, turn, turn,
          AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_sub, peak_add, sub_sub]
      rw [this]
    rw [h₂]
    exact h₁
  have hsum0 : 0 ≤ ∑ P : Peaks t q n h, G (repAll fun a => x a - peakPoint P a) :=
    Finset.sum_nonneg fun _ _ => hG0 _
  by_cases hF : large r y = ∅
  · -- the point is close to the peak `P` and to no other one
    have hother : ∀ Q : Peaks t q n h, Q ≠ P →
        large r (repAll fun a => x a - peakPoint Q a) ≠ ∅ := by
      intro Q hQ he
      rw [hlrep] at he
      obtain ⟨a, ha⟩ := peak_separated hQ
      have n₁ : turn (x a - peakPoint P a) ≤ r := by
        by_contra hlt
        have : a ∈ large r y := mem_large.mpr (not_le.mp hlt)
        rw [hF] at this; simp at this
      have n₂ : turn (x a - peakPoint Q a) ≤ r := by
        by_contra hlt
        have : a ∈ large r fun a => x a - peakPoint Q a := mem_large.mpr (not_le.mp hlt)
        rw [he] at this; simp at this
      have n₃ : turn (peakPoint Q a - peakPoint P a) ≤ 2 * r := by
        have h₃ := turn_add (x a - peakPoint P a) (-(x a - peakPoint Q a))
        have h₄ : turn (-(x a - peakPoint Q a)) = turn (x a - peakPoint Q a) := by
          rw [turn, turn, AddCircle.coe_neg, norm_neg]
        rw [h₄, show x a - peakPoint P a + -(x a - peakPoint Q a) =
          peakPoint Q a - peakPoint P a by ring] at h₃
        linarith
      have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      nlinarith
    rw [Finset.sum_eq_single P (fun Q _ hQ => if_neg (hother Q hQ)) (by simp)]
    rw [if_pos (by rw [hlrep]; exact hF), hfrep, hfP, sub_self, norm_zero]
    exact hsum0
  · have hall : ∀ Q : Peaks t q n h, large r (repAll fun a => x a - peakPoint Q a) ≠ ∅ := by
      intro Q he
      rw [hlrep] at he
      have h₁ := hP Q
      rw [he, Finset.card_empty] at h₁
      exact hF (Finset.card_eq_zero.mp (Nat.le_zero.mp h₁))
    rw [Finset.sum_eq_zero fun Q _ => if_neg (hall Q), sub_zero, ← hfP P, ← hfrep]
    refine (hG (repAll y) (fun a => ?_) hmin (hall P)).trans
      (Finset.single_le_sum (f := fun P : Peaks t q n h => G (repAll fun a => x a - peakPoint P a))
        (fun _ _ => hG0 _) (Finset.mem_univ P))
    have := rep_mem (y a)
    exact abs_le.mpr ⟨this.1, this.2.le⟩

/-- **The integral over the torus, cut into peaks.** -/
theorem integral_cut [NeZero h] {f : (Blocks t n → ℝ) → ℂ} {G : (Blocks t n → ℝ) → ℝ}
    (hf : Periodic' f) (hfP : ∀ (P : Peaks t q n h) x, f (fun a => x a - peakPoint P a) = f x)
    (hfc : Continuous f) (hGc : Continuous G)
    (hr : 2 * h * r < 1) (hG0 : ∀ x, 0 ≤ G x)
    (hG : ∀ x : Blocks t n → ℝ, (∀ a, |x a| ≤ Real.pi) → Minimal h q r x → large r x ≠ ∅ →
      ‖f x‖ ≤ G x) :
    ‖(∫ x in period (Blocks t n), f x) - Fintype.card (Peaks t q n h) *
        ∫ x in cube (Blocks t n), (if large r x = ∅ then f x else 0)‖ ≤
      Fintype.card (Peaks t q n h) * ∫ x in cube (Blocks t n), G x := by
  classical
  let f₁ : (Blocks t n → ℝ) → ℂ := fun x => if large r x = ∅ then f x else 0
  have hset : MeasurableSet {x : Blocks t n → ℝ | large r x = ∅} := by
    have : {x : Blocks t n → ℝ | large r x = ∅} = ⋂ a, {x | turn (x a) ≤ r} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter, large, Finset.filter_eq_empty_iff,
        Finset.mem_univ, true_implies, not_lt]
    rw [this]
    exact MeasurableSet.iInter fun a => (isClosed_le
      (turn_continuous.comp (continuous_apply a)) continuous_const).measurableSet
  have hm₁ : Measurable f₁ := Measurable.ite hset hfc.measurable measurable_const
  have hcomp : IsCompact (univ.pi fun _ : Blocks t n => Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hfin : volume (period (Blocks t n)) < ⊤ :=
    (measure_mono (Set.pi_mono fun _ _ => Ico_subset_Icc_self)).trans_lt hcomp.measure_lt_top
  have i₀ : IntegrableOn f (period (Blocks t n)) :=
    (hfc.continuousOn.integrableOn_compact hcomp).mono_set (Set.pi_mono fun _ _ => Ico_subset_Icc_self)
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Blocks t n =>
    isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn hfc.continuousOn
  have i₁ : ∀ P : Peaks t q n h, IntegrableOn (fun x => f₁ (repAll fun a => x a - peakPoint P a))
      (period (Blocks t n)) := fun P => by
    refine Measure.integrableOn_of_bounded (M := C) hfin.ne ?_ (Eventually.of_forall fun x => ?_)
    · have : Measurable fun x : Blocks t n → ℝ => repAll fun a => x a - peakPoint P a :=
        repAll_measurable.comp (by fun_prop)
      exact (hm₁.comp this).aestronglyMeasurable
    · have h₁ := hC (repAll fun a => x a - peakPoint P a)
        fun a _ => Ico_subset_Icc_self (rep_mem _)
      simp only [f₁]
      split_ifs
      · exact h₁
      · rw [norm_zero]; exact (norm_nonneg _).trans h₁
  have i₂ := fun P : Peaks t q n h => integrable_rep hGc (peakPoint P)
  have e₁ : (∫ x in period (Blocks t n), f x) - Fintype.card (Peaks t q n h) *
      ∫ x in cube (Blocks t n), f₁ x = ∫ x in period (Blocks t n),
        (f x - ∑ P : Peaks t q n h, f₁ (repAll fun a => x a - peakPoint P a)) := by
    rw [integral_sub i₀ (integrable_finsetSum _ fun P _ => i₁ P),
      integral_finsetSum _ fun P _ => i₁ P]
    simp only [integral_rep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e₂ : Fintype.card (Peaks t q n h) * ∫ x in cube (Blocks t n), G x =
      ∫ x in period (Blocks t n), ∑ P : Peaks t q n h, G (repAll fun a => x a - peakPoint P a) := by
    rw [integral_finsetSum _ fun P _ => (i₂ P).1]
    simp only [fun P => (i₂ P).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [e₁, e₂]
  refine norm_integral_le_of_norm_le (integrable_finsetSum _ fun P _ => (i₂ P).1)
    (Eventually.of_forall fun x => ?_)
  exact cut hf hfP hr hG0 hG x

end

end DesignCount
