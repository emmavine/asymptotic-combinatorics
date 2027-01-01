module

public import BlockLaws.Residues.Poisson
public import BlockLaws.Comparison.Fibres

@[expose] public section

/-!
# Congruences for an integer-valued observation on a finite sample space

A residue class is the disjoint union of the atoms on its progression.
The outside contribution is kept on the probability side only for the
upper bound. The lower bound uses a wider Gaussian instead.
-/

namespace BlockLaws.Residues

open Finset Comparison Real

noncomputable section

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {Y : Ω → ℤ}
    {l : ℕ} {W μ H e T : ℝ}

def progression (a : ℤ) (l : ℕ) (k : ℤ) := a + (l:ℤ)*k

def inClass (p : Ω → ℝ) (Y : Ω → ℤ) (l : ℕ) (a : ℤ) : ℝ :=
  mass p (fun w => a ≡ Y w [ZMOD (l:ℤ)])

def part (p : Ω → ℝ) (Y : Ω → ℤ) (B : ℤ → Prop) (y : ℤ) : ℝ :=
  mass p (fun w => Y w = y ∧ B (Y w))

theorem progression_inj (hl : 2 ≤ l) (a : ℤ) : Function.Injective (progression a l) := by
  intro i j h
  have hn : (l:ℤ) ≠ 0 := by omega
  exact mul_left_cancel₀ hn (add_left_cancel h)

theorem progression_iff (a y : ℤ) (l : ℕ) :
    a ≡ y [ZMOD (l:ℤ)] ↔ ∃ k, y = progression a l k := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by unfold progression; omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,by unfold progression at hk; omega⟩

theorem part_sum (p : Ω → ℝ) (Y : Ω → ℤ) (hl : 2 ≤ l) (a : ℤ) (B : ℤ → Prop) :
    HasSum (fun k => part p Y B (progression a l k))
      (mass p (fun w => a ≡ Y w [ZMOD (l:ℤ)] ∧ B (Y w))) := by
  classical
  let f (w : Ω) (k : ℤ) := if Y w = progression a l k ∧ B (Y w) then p w else 0
  have term (w : Ω) : HasSum (f w)
      (if a ≡ Y w [ZMOD (l:ℤ)] ∧ B (Y w) then p w else 0) := by
    split
    · next hw =>
      obtain ⟨k,hk⟩ := (progression_iff _ _ _).mp hw.1
      have he : f w k = p w := if_pos ⟨hk,hw.2⟩
      rw [← he]
      apply hasSum_single
      intro j hj
      have hne : Y w ≠ progression a l j := by
        intro h
        exact hj (progression_inj hl a (h.symm.trans hk))
      simp [f,hne]
    · next hw =>
      have he : f w = fun _ => 0 := by
        funext j
        exact if_neg fun h => hw ⟨(progression_iff _ _ _).mpr ⟨j,h.1⟩,h.2⟩
      rw [he]
      exact hasSum_zero
  have hs := hasSum_sum (s := univ) (fun w _ => term w)
  have mass_eq (E : Ω → Prop) [DecidablePred E] :
      mass p E = ∑ w, if E w then p w else 0 := by
    unfold mass
    exact sum_congr rfl fun w _ => by by_cases h : E w <;> simp [h]
  simp only [part,mass_eq]
  exact hs

theorem progression_sum (p : Ω → ℝ) (Y : Ω → ℤ) (hl : 2 ≤ l) (a : ℤ) :
    HasSum (fun k => fibre p Y (progression a l k)) (inClass p Y l a) := by
  simpa only [part,fibre,inClass,and_true] using part_sum p Y hl a (fun _ => True)

def radius (W μ : ℝ) (y : ℤ) := 2 * π * ((y:ℝ) - μ)^2 / W

def broader (H : ℝ) := 2 * exp (-(H^2)/4)

def LocalEstimate (p : Ω → ℝ) (Y : Ω → ℤ) (W μ H e T : ℝ) : Prop :=
  (∀ y, radius W μ y ≤ H^2 →
    |fibre p Y y - gauss W (y-μ)| ≤ e * gauss W (y-μ)) ∧
  mass p (fun w => H^2 < radius W μ (Y w)) ≤ T

theorem broader_nn (H : ℝ) : 0 ≤ broader H := by unfold broader; positivity

theorem far_gauss (hw : 0 < W) {y : ℤ} (hy : H^2 < radius W μ y) :
    gauss W (y-μ) ≤ broader H * gauss (2*W) (y-μ) := by
  have he : gauss W (y-μ) =
      sqrt 2 * exp (-radius W μ y / 4) * gauss (2*W) (y-μ) := by
    have hs : 0 < sqrt 2 := by positivity
    have hs' : 0 < sqrt W := by positivity
    unfold gauss
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← mul_div_assoc, mul_assoc, ← exp_add]
    rw [show -radius W μ y / 4 + -π * ((y:ℝ) - μ)^2 / (2 * W) =
        -π * ((y:ℝ) - μ)^2 / W by unfold radius; ring]
    field_simp
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (gauss_nn _ _)
  unfold broader
  exact mul_le_mul (by rw [sqrt_le_iff]; norm_num) (exp_le_exp.mpr (by linarith))
    (exp_pos _).le (by norm_num)

theorem lower_atom (hp : IsLaw p) (hw : 0 < W) (he : 0 ≤ e)
    (h : LocalEstimate p Y W μ H e T) (y : ℤ) :
    gauss W (y-μ) - fibre p Y y ≤
      e * gauss W (y-μ) + broader H * gauss (2*W) (y-μ) := by
  rcases le_or_gt (radius W μ y) (H^2) with hy | hy
  · have hh := (abs_le.mp (h.1 y hy)).1
    linarith [mul_nonneg (broader_nn H) (gauss_nn (2*W) (y-μ))]
  · have hh := far_gauss hw hy
    linarith [mul_nonneg he (gauss_nn W (y-μ)),fibre_nonneg hp Y y]

theorem upper_atom (hp : IsLaw p) (he : 0 ≤ e) (h : LocalEstimate p Y W μ H e T) (y : ℤ) :
    fibre p Y y - gauss W (y-μ) ≤
      e * gauss W (y-μ) + part p Y (fun z => H^2 < radius W μ z) y := by
  rcases le_or_gt (radius W μ y) (H^2) with hy | hy
  · exact (abs_le.mp (h.1 y hy)).2.trans (le_add_of_nonneg_right (mass_nonneg hp _))
  · have hpart : part p Y (fun z => H^2 < radius W μ z) y = fibre p Y y := by
      unfold part fibre
      congr 1
      funext w
      exact propext ⟨And.left,fun hw => ⟨hw,hw.symm ▸ hy⟩⟩
    rw [hpart]
    linarith [gauss_nn W (y-μ),mul_nonneg he (gauss_nn W (y-μ))]

end
end BlockLaws.Residues
