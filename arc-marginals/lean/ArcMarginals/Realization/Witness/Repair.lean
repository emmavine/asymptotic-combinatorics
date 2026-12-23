module

public import ArcMarginals.Realization.Steps
public import ArcMarginals.Realization.Witness.Uses

@[expose] public section

/-!
# The local lemma for replacements, for permutations
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Witness

open Finset Toolbox.Landmarks

noncomputable section

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

theorem repairOK_of_witness (R : Finset (ι × ι)) (Ps : ι → ι → ℝ) (n : ℕ) (M sx εn : ℝ)
    (μ : Equiv.Perm ι → ℝ) (μsum : ∑ h, μ h = 1)
    (S : Sys ι ι A) (mu : (ι → ι) → ℝ) (p : A → ℝ) (kap : (ι → ι) → A → ℝ) (ind : (ι → ι) → ι)
    (good : (ι → ι) → Prop) (s : ℕ) (G : ℝ) (H : Hyp S mu p kap ind good s G)
    (hOm : ∀ w, w ∈ S.Om ↔ ∃ h : Equiv.Perm ι, μ h ≠ 0 ∧ ⇑h = w)
    (hmu : ∀ h : Equiv.Perm ι, μ h ≠ 0 → mu h = μ h)
    (hwire : ∀ h : Equiv.Perm ι, μ h ≠ 0 →
      (∀ q ∈ R, h q.1 = q.2) ∧ ∀ x, x ∉ exits R → Ps x (h x) ≠ 0)
    (hgood : ∀ h : Equiv.Perm ι, good h → CyclesMeet R h)
    (hsupp : ∀ a, p a ≠ 0 → Disjoint (S.supp a) (exits R))
    (s0 : 0 < s) (hsx : (n : ℝ) ^ (-sx) ≤ 1 / (2 * (s : ℝ)))
    (hM : 4 * G ≤ (n : ℝ) ^ (-M)) (hε : 2 * G ≤ εn) :
    ∃ J, RepairOK R Ps n M sx εn μ J := by
  classical
  obtain ⟨J, W⟩ := witness_law H
  set g : Equiv.Perm ι → ι → ι := fun h => ⇑h with hg
  have inj : Function.Injective g := DFunLike.coe_injective
  have range : ∀ o, J o ≠ 0 → o.1 ∈ Set.range g ∧ o.2.1 ∈ Set.range g := by
    intro o ho
    obtain ⟨h1, h2, _⟩ := W.supp o ho
    obtain ⟨x, _, ex⟩ := (hOm _).1 h1
    obtain ⟨y, _, ey⟩ := (hOm _).1 h2
    exact ⟨⟨x, ex⟩, ⟨y, ey⟩⟩
  have pull := sum_pull g inj J range
  have massOm : ∑ z ∈ S.Om, mu z = 1 := by
    have e : S.Om = (univ.filter fun h => μ h ≠ 0).image g := by
      ext w
      rw [hOm, mem_image]
      simp only [mem_filter, mem_univ, true_and, hg]
    rw [e, sum_image fun x _ y _ h => inj h]
    rw [sum_congr rfl fun h hh => hmu h (mem_filter.1 hh).2, sum_filter_ne_zero, μsum]
  have muOm : ∀ h, (if g h ∈ S.Om then mu (g h) / ∑ z ∈ S.Om, mu z else 0) = μ h := by
    intro h
    rw [massOm, div_one]
    split_ifs with hm
    · obtain ⟨h', ne, e⟩ := (hOm _).1 hm
      have : h' = h := inj e
      exact hmu h (this ▸ ne)
    · by_contra c
      exact hm ((hOm _).2 ⟨h, Ne.symm c, rfl⟩)
  refine ⟨fun a => J (g a.1, g a.2.1, a.2.2), ?_⟩
  refine ⟨fun a => W.nonneg _, fun h => ?_, fun a ha => ?_, fun h => ?_, fun w hw => ?_⟩
  · simp only [prob]
    have e := pull fun o => if o.1 = g h then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, inj.eq_iff] at e
    rw [e, W.initial, muOm]
  · obtain ⟨_, h2, h3, h4, h5⟩ := W.supp _ ha
    obtain ⟨y, ne, e⟩ := (hOm _).1 h2
    have e' : y = a.2.1 := inj e
    subst e'
    refine ⟨(hwire _ ne).1, (hwire _ ne).2, hgood _ h3, fun x hx => h4 x hx, ?_⟩
    refine disjoint_left.2 fun x hx => ?_
    obtain ⟨b, hb, pb⟩ := h5 x hx
    exact disjoint_left.1 (hsupp b pb) hb
  · simp only [prob]
    have e := pull fun o => if o.2.1 = g h then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, inj.eq_iff] at e
    rw [e]
    refine (W.density univ (fun _ => mem_univ _) (g h)).trans ?_
    rw [card_univ]
    have m := muOm h
    have ex : Real.exp (2 * G * Fintype.card ι) ≤ Real.exp (εn * Fintype.card ι) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))
    have mh : 0 ≤ μ h := by
      rw [← m]
      split_ifs with hm
      · exact div_nonneg (H.mupos _ hm).le (sum_nonneg fun z hz => (H.mupos z hz).le)
      · exact le_rfl
    split_ifs at m ⊢ with hm
    · rw [m, mul_comm]; exact mul_le_mul_of_nonneg_right ex mh
    · exact mul_nonneg (Real.exp_pos _).le mh
  · have e := pull fun o => ∏ v ∈ o.2.2, (1 + w v)
    rw [e]
    refine (W.touched w fun v => ⟨(hw v).1, (hw v).2.trans hsx⟩).trans ?_
    have w0 : ∀ v, 0 ≤ w v := fun v => (hw v).1
    have G0 := H.G0
    have step : ∏ v, (1 + 4 * G * w v) ≤ ∏ v, Real.exp (4 * G * w v) :=
      prod_le_prod₀ (fun v _ => by
          have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) G0) (w0 v)
          linarith)
        fun v _ => by linarith [Real.add_one_le_exp (4 * G * w v)]
    refine step.trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum]
    exact mul_le_mul_of_nonneg_right hM (sum_nonneg fun v _ => w0 v)

end

end Realization.Witness
