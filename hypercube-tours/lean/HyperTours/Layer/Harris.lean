module

public import Mathlib

/-!
# Harris' inequality for a product of laws on the line

An increasing and a decreasing event are negatively correlated. This replaces the coupling of
Lemma 4.1 (3) of the article in the proof of Lemma 6.3.
-/

@[expose] public section

open MeasureTheory Finset

namespace HyperTours
namespace Layer

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma harris_one {f g : ℝ → ℝ} (hf : Monotone f) (hg : Antitone g) (fm : Measurable f)
    (gm : Measurable g) (fb : ∀ x, |f x| ≤ 1) (gb : ∀ x, |g x| ≤ 1) :
    ∫ x, f x * g x ∂μ ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  have fi : Integrable f μ :=
    Integrable.of_bound fm.aestronglyMeasurable 1 (ae_of_all _ fb)
  have gi : Integrable g μ :=
    Integrable.of_bound gm.aestronglyMeasurable 1 (ae_of_all _ gb)
  have fgi : Integrable (fun x => f x * g x) μ :=
    fi.mul_bdd gm.aestronglyMeasurable (ae_of_all _ gb)
  have le : ∀ x y, f x * g x + f y * g y ≤ f x * g y + f y * g x := by
    intro x y
    rcases le_total x y with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 (hf h)) (sub_nonneg.2 (hg h))]
    · nlinarith [mul_nonneg (sub_nonneg.2 (hf h)) (sub_nonneg.2 (hg h))]
  have h1 : ∀ x, f x * g x + ∫ y, f y * g y ∂μ
      ≤ f x * ∫ y, g y ∂μ + (∫ y, f y ∂μ) * g x := by
    intro x
    have h := integral_mono (μ := μ) ((integrable_const (f x * g x)).add fgi)
      ((gi.const_mul (f x)).add (fi.mul_const (g x))) (fun y => le x y)
    rw [integral_add' (integrable_const _) fgi, integral_add' (gi.const_mul _) (fi.mul_const _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const] at h
    exact h
  have h2 := integral_mono (μ := μ) (fgi.add (integrable_const (∫ y, f y * g y ∂μ)))
    ((fi.mul_const (∫ y, g y ∂μ)).add (gi.const_mul (∫ y, f y ∂μ))) h1
  rw [integral_add' fgi (integrable_const _), integral_add' (fi.mul_const _) (gi.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const] at h2
  linarith

lemma harris_fin : ∀ (n : ℕ) (f g : (Fin n → ℝ) → ℝ), Monotone f → Antitone g → Measurable f →
    Measurable g → (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    ∫ x, f x * g x ∂(Measure.pi fun _ => μ)
      ≤ (∫ x, f x ∂(Measure.pi fun _ => μ)) * ∫ x, g x ∂(Measure.pi fun _ => μ) := by
  intro n
  induction n with
  | zero =>
    intro f g _ _ _ _ _ _
    have c : ∀ h : (Fin 0 → ℝ) → ℝ, ∫ x, h x ∂(Measure.pi fun _ : Fin 0 => μ) = h 0 := by
      intro h
      have : h = fun _ => h 0 := funext fun x => congrArg h (Subsingleton.elim _ _)
      rw [this, integral_const, probReal_univ, one_smul]
    rw [c, c f, c g]
  | succ n ih =>
    intro f g hf hg fm gm fb gb
    set ν := Measure.pi fun _ : Fin n => μ with hν
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have cm : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using measurable_fst
      · simp only [Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_snd
    have split : ∀ h : (Fin (n + 1) → ℝ) → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
        ∫ x, h x ∂(Measure.pi fun _ : Fin (n + 1) => μ)
          = ∫ t, ∫ y, h (Fin.cons t y) ∂ν ∂μ := by
      intro h hm hb
      rw [← mp.integral_comp' h, integral_prod]
      · simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_zero']
        rfl
      · refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun p => hb _)
        exact (hm.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable
    have mono : ∀ (s t : ℝ) (y z : Fin n → ℝ), s ≤ t → y ≤ z →
        (Fin.cons s y : Fin (n + 1) → ℝ) ≤ Fin.cons t z := by
      intro s t y z st yz i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using st
      · simpa using yz j
    have sec : ∀ t : ℝ, Measurable fun y : Fin n → ℝ => (Fin.cons t y : Fin (n + 1) → ℝ) :=
      fun t => cm.comp (measurable_const.prodMk measurable_id)
    have intg : ∀ h : (Fin (n + 1) → ℝ) → ℝ, Measurable h → (∀ x, |h x| ≤ 1) → ∀ t,
        Integrable (fun y => h (Fin.cons t y)) ν := fun h hm hb t =>
      Integrable.of_bound (hm.comp (sec t)).aestronglyMeasurable 1 (ae_of_all _ fun y => hb _)
    have avm : ∀ h : (Fin (n + 1) → ℝ) → ℝ, Measurable h →
        Measurable fun t => ∫ y, h (Fin.cons t y) ∂ν := fun h hm =>
      ((hm.comp cm).stronglyMeasurable.integral_prod_right').measurable
    have avb : ∀ h : (Fin (n + 1) → ℝ) → ℝ, (∀ x, |h x| ≤ 1) → ∀ t,
        |∫ y, h (Fin.cons t y) ∂ν| ≤ 1 := by
      intro h hb t
      have := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
        (f := fun y => h (Fin.cons t y)) (ae_of_all _ fun y => hb _)
      simpa [Real.norm_eq_abs] using this
    have fgm : Measurable fun x => f x * g x := fm.mul gm
    have fgb : ∀ x, |f x * g x| ≤ 1 := fun x => by
      rw [abs_mul]; exact mul_le_one₀ (fb x) (abs_nonneg _) (gb x)
    rw [split _ fgm fgb, split f fm fb, split g gm gb]
    have Fm : Monotone fun t => ∫ y, f (Fin.cons t y) ∂ν := fun s t st =>
      integral_mono (intg f fm fb s) (intg f fm fb t) fun y => hf (mono _ _ _ _ st le_rfl)
    have Ga : Antitone fun t => ∫ y, g (Fin.cons t y) ∂ν := fun s t st =>
      integral_mono (intg g gm gb t) (intg g gm gb s) fun y => hg (mono _ _ _ _ st le_rfl)
    have h1 := harris_one μ Fm Ga (avm f fm) (avm g gm) (avb f fb) (avb g gb)
    refine le_trans ?_ h1
    have ib : ∀ (h : ℝ → ℝ), Measurable h → (∀ t, |h t| ≤ 1) → Integrable h μ := fun h hm hb =>
      Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb)
    have i1 : Integrable (fun t => ∫ y, f (Fin.cons t y) * g (Fin.cons t y) ∂ν) μ :=
      ib (fun t => ∫ y, f (Fin.cons t y) * g (Fin.cons t y) ∂ν)
        (avm (fun x => f x * g x) fgm) (avb (fun x => f x * g x) fgb)
    have i2 : Integrable
        (fun t => (∫ y, f (Fin.cons t y) ∂ν) * ∫ y, g (Fin.cons t y) ∂ν) μ := by
      refine ib (fun t => (∫ y, f (Fin.cons t y) ∂ν) * ∫ y, g (Fin.cons t y) ∂ν)
        ((avm f fm).mul (avm g gm)) fun t => ?_
      rw [abs_mul]
      exact mul_le_one₀ (avb f fb t) (abs_nonneg _) (avb g gb t)
    have each : ∀ t, ∫ y, f (Fin.cons t y) * g (Fin.cons t y) ∂ν
        ≤ (∫ y, f (Fin.cons t y) ∂ν) * ∫ y, g (Fin.cons t y) ∂ν := fun t =>
      ih (fun y => f (Fin.cons t y)) (fun y => g (Fin.cons t y))
        (fun y z yz => hf (mono _ _ _ _ le_rfl yz))
        (fun y z yz => hg (mono _ _ _ _ le_rfl yz)) (fm.comp (sec t)) (gm.comp (sec t))
        (fun y => fb _) (fun y => gb _)
    exact integral_mono i1 i2 each

/-- An increasing event `B` and a decreasing event `A`. -/
theorem harris_events {ι : Type*} [Fintype ι] (A B : Set (ι → ℝ)) (Am : MeasurableSet A)
    (Bm : MeasurableSet B) (down : ∀ x y, x ≤ y → y ∈ A → x ∈ A)
    (up : ∀ x y, x ≤ y → x ∈ B → y ∈ B) :
    (Measure.pi fun _ : ι => μ).real (A ∩ B)
      ≤ (Measure.pi fun _ : ι => μ).real B * (Measure.pi fun _ : ι => μ).real A := by
  classical
  set e := Fintype.equivFin ι with he
  set T := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e with hT
  have mp : MeasurePreserving T (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : Fin (Fintype.card ι) => μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => μ) e
  set back : (Fin (Fintype.card ι) → ℝ) → (ι → ℝ) := fun z i => z (e i) with hback
  have bm : Measurable back := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have bT : ∀ y, back (T y) = y := by
    intro y
    funext i
    simp only [hback, hT]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (Fintype.card ι) => ℝ) e y i
  have bmono : Monotone back := fun x y h i => h (e i)
  have trans : ∀ S : Set (ι → ℝ), MeasurableSet S →
      (Measure.pi fun _ : ι => μ).real S
        = ∫ z, S.indicator (fun _ => (1:ℝ)) (back z)
            ∂(Measure.pi fun _ : Fin (Fintype.card ι) => μ) := by
    intro S Sm
    rw [← mp.integral_comp' (fun z => S.indicator (fun _ => (1:ℝ)) (back z))]
    simp only [bT]
    exact (integral_indicator_one Sm).symm
  have bnd : ∀ (S : Set (ι → ℝ)) (z), |S.indicator (fun _ => (1:ℝ)) (back z)| ≤ 1 := by
    intro S z
    by_cases h : back z ∈ S <;> simp [h]
  have meas : ∀ S : Set (ι → ℝ), MeasurableSet S →
      Measurable fun z => S.indicator (fun _ => (1:ℝ)) (back z) := fun S Sm =>
    (measurable_const.indicator Sm).comp bm
  have h := harris_fin μ _ (fun z => B.indicator (fun _ => (1:ℝ)) (back z))
    (fun z => A.indicator (fun _ => (1:ℝ)) (back z)) (fun x y xy => ?_) (fun x y xy => ?_)
    (meas B Bm) (meas A Am) (bnd B) (bnd A)
  · rw [trans _ (Am.inter Bm), trans B Bm, trans A Am]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) h
    by_cases ha : back z ∈ A <;> by_cases hb : back z ∈ B <;> simp [ha, hb]
  · by_cases hx : back x ∈ B
    · have hy := up _ _ (bmono xy) hx
      simp [hx, hy]
    · simp only [Set.indicator_of_notMem hx]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · by_cases hy : back y ∈ A
    · have hx := down _ _ (bmono xy) hy
      simp [hx, hy]
    · simp only [Set.indicator_of_notMem hy]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

end Layer
end HyperTours
