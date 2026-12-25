module

public import LargeDegrees.Imported.Basic

@[expose] public section

/-!
# One vertex, the others being fixed
-/

namespace LargeDegrees.Imported

open Finset BoundedDegree BoundedDegree.Local MeasureTheory LargeDegrees.Spectral
open scoped Classical Real ENNReal

noncomputable section

variable {N s : ℕ}

/-- Lebesgue measure on `(-π, π]`. -/
def per : Measure ℝ := volume.restrict (Set.Ioc (-π) π)

instance : IsFiniteMeasure per := by
  unfold per
  exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

lemma per_univ : per Set.univ = ENNReal.ofReal (2 * π) := by
  rw [per, Measure.restrict_apply_univ, Real.volume_Ioc]; ring_nf

/-- The chord `|e^{it} - 1|`. -/
def chord (t : ℝ) : ℝ := ‖circ t - 1‖

lemma chord_nonneg (t : ℝ) : 0 ≤ chord t := norm_nonneg _

lemma chord_sq (t : ℝ) : chord t ^ 2 = 2 * (1 - Real.cos t) := by
  rw [chord, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, circ_re, circ_im]
  linear_combination Real.sin_sq_add_cos_sq t

lemma chord_le (t : ℝ) : chord t ≤ |t| := by
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  rw [chord_sq, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

lemma abs_le_chord {t : ℝ} (ht : |t| ≤ π) : |t| ≤ 2 * chord t := by
  have h1 : chord t ^ 2 = (2 * Real.sin (|t| / 2)) ^ 2 := by
    rw [chord_sq]
    have h := Real.cos_two_mul' (|t| / 2)
    rw [show 2 * (|t| / 2) = |t| by ring, Real.cos_abs] at h
    have h' := Real.sin_sq_add_cos_sq (|t| / 2)
    linear_combination (-2 : ℝ) * h - 2 * h'
  have hs : 2 / π * (|t| / 2) ≤ Real.sin (|t| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h2 : |t| / π ≤ Real.sin (|t| / 2) := by
    refine le_trans (le_of_eq ?_) hs; ring
  have h3 : 0 ≤ Real.sin (|t| / 2) := le_trans (by positivity) h2
  have h4 : chord t = 2 * Real.sin (|t| / 2) := by
    exact (sq_eq_sq₀ (chord_nonneg _) (by positivity)).1 h1
  have h5 : |t| / 4 ≤ |t| / π := div_le_div_of_nonneg_left (abs_nonneg _) Real.pi_pos Real.pi_le_four
  rw [h4]; linarith

/-- `|cos (t/2)| < τ` only near `±π`. -/
lemma near_pi {t τ : ℝ} (ht : |t| ≤ π + 1) (h : |Real.cos (t / 2)| < τ) : |(|t| - π)| ≤ π * τ := by
  have hπ := Real.pi_gt_three
  set z := (π - |t|) / 2 with hz
  have hz1 : |z| ≤ π / 2 := by
    rw [abs_le]; constructor <;> [skip; skip] <;> rw [hz] <;> linarith [abs_nonneg t]
  have hc : Real.cos (t / 2) = Real.sin z := by
    have : Real.cos (t / 2) = Real.cos (|t| / 2) := by
      rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e]
      · rw [e, neg_div, Real.cos_neg]
    rw [this, ← Real.cos_pi_div_two_sub z]; congr 1; rw [hz]; ring
  have hj : 2 / π * |z| ≤ |Real.sin z| := Real.mul_abs_le_abs_sin hz1
  rw [hc] at h
  have h2 : 2 / π * |z| < τ := hj.trans_lt h
  have h3 : |(|t| - π)| = 2 * |z| := by
    rw [hz, abs_div, abs_two, abs_sub_comm]; ring
  rw [h3]
  have h4 := mul_lt_mul_of_pos_left h2 Real.pi_pos
  have h5 : π * (2 / π * |z|) = 2 * |z| := by field_simp
  linarith

/-- The factors which contain `v`, as a function of `θ_v`. -/
def star (H : SimpleGraph (Fin N)) (l : ℝ) (v : Fin N) (θ : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∏ u ∈ H.neighborFinset v, psi l (θ u + x)

/-- The other factors. -/
def rest (H : SimpleGraph (Fin N)) (l : ℝ) (v : Fin N) (θ : Fin N → ℝ) : ℝ :=
  ∏ e ∈ H.edgeFinset.filter (fun e => v ∉ e), psi l (esum θ e)

lemma fmod_update (H : SimpleGraph (Fin N)) (l : ℝ) (v : Fin N) (θ : Fin N → ℝ) (x : ℝ) :
    fmod H l (Function.update θ v x) = rest H l v θ * star H l v θ x := by
  have split := prod_filter_not_mul_prod_filter H.edgeFinset (fun e => v ∈ e)
    (fun e => psi l (esum (Function.update θ v x) e))
  refine (show fmod H l (Function.update θ v x) = _ from split.symm).trans (congrArg₂ (· * ·) ?_ ?_)
  · refine prod_congr rfl fun e he => ?_
    have hv := (mem_filter.1 he).2
    congr 1
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff, not_or] at hv
      rw [esum_mk, esum_mk, Function.update_of_ne (Ne.symm hv.1), Function.update_of_ne (Ne.symm hv.2)]
  · have h : H.edgeFinset.filter (fun e => v ∈ e) = (H.neighborFinset v).image (fun u => s(v, u)) := by
      ext e
      simp only [mem_filter, SimpleGraph.mem_edgeFinset, mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨he, hv⟩
        obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
        exact ⟨u, he, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, Sym2.mem_mk_left _ _⟩
    rw [h, prod_image (fun a _ b _ hab => Sym2.congr_right.1 hab), star]
    refine prod_congr rfl fun u hu => ?_
    have hne : u ≠ v := ((H.mem_neighborFinset v u).1 hu).ne'
    rw [esum_mk, Function.update_self, Function.update_of_ne hne, add_comm]

section

variable {H : SimpleGraph (Fin N)} {l k h : ℝ} {v : Fin N} {θ : Fin N → ℝ}

/-- The neighbours of `v` close to `0`. -/
def good (H : SimpleGraph (Fin N)) (v : Fin N) (θ : Fin N → ℝ) : Finset (Fin N) :=
  (H.neighborFinset v).filter fun u => chord (θ u) < 1 / 2

lemma card_bad (hk : ∑ u ∈ H.neighborFinset v, chord (θ u) ^ 2 ≤ k) :
    (((H.neighborFinset v).filter fun u => ¬chord (θ u) < 1 / 2).card : ℝ) ≤ 4 * k := by
  set B := (H.neighborFinset v).filter fun u => ¬chord (θ u) < 1 / 2 with hB
  have h1 : ∑ _u ∈ B, (1 / 4 : ℝ) ≤ ∑ u ∈ B, chord (θ u) ^ 2 := by
    refine sum_le_sum fun u hu => ?_
    have := not_lt.1 (mem_filter.1 hu).2
    nlinarith
  have h2 : ∑ u ∈ B, chord (θ u) ^ 2 ≤ ∑ u ∈ H.neighborFinset v, chord (θ u) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  rw [sum_const, nsmul_eq_mul] at h1
  linarith

lemma card_good (hH : IsRegular H s) (hk : ∑ u ∈ H.neighborFinset v, chord (θ u) ^ 2 ≤ k) (hks : 8 * k ≤ s) :
    (s : ℝ) / 2 ≤ (good H v θ).card := by
  have h1 := card_bad hk
  have h2 := card_filter_add_card_filter_not (s := H.neighborFinset v) (fun u => chord (θ u) < 1 / 2)
  rw [H.card_neighborFinset_eq_degree, isRegular_iff_degree.1 hH v] at h2
  have h3 : ((good H v θ).card : ℝ) + (((H.neighborFinset v).filter fun u => ¬chord (θ u) < 1 / 2).card : ℝ) = s := by
    rw [good]; exact_mod_cast h2
  linarith

/-- **Tail.** -/
lemma star_tail (hH : IsRegular H s) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hs : 0 < s) (hh : 0 ≤ h)
    (hk : ∑ u ∈ H.neighborFinset v, chord (θ u) ^ 2 ≤ k) (hks : 32 * k ≤ s * h ^ 2) (hks' : 8 * k ≤ s)
    {x : ℝ} (hx : h / 2 ≤ chord x) :
    star H l v θ x ≤ Real.exp (-(l * (1 - l) * s * h ^ 2 / 64)) := by
  set G := good H v θ with hG
  have hn := card_good hH hk hks'
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn0 : (0 : ℝ) < G.card := lt_of_lt_of_le (by linarith) hn
  have hL : 0 ≤ l * (1 - l) := mul_nonneg hl0 (by linarith)
  have h1 : star H l v θ x ≤ ∏ u ∈ G, Real.exp (-(l * (1 - l) * (1 - Real.cos (θ u + x)))) := by
    have e1 : star H l v θ x = (∏ u ∈ G, psi l (θ u + x))
        * ∏ u ∈ (H.neighborFinset v).filter (fun u => ¬chord (θ u) < 1 / 2), psi l (θ u + x) := by
      rw [star, hG, good, prod_filter_mul_prod_filter_not]
    rw [e1]
    refine le_trans (mul_le_of_le_one_right (prod_nonneg fun _ _ => psi_nonneg _ _) ?_) ?_
    · exact prod_le_one₀ (fun _ _ => psi_nonneg _ _) fun _ _ => psi_le_one hl0 hl1 _
    · exact Finset.prod_le_prod₀ (fun _ _ => psi_nonneg _ _) fun _ _ => psi_le_exp _
  refine h1.trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, neg_le_neg_iff, ← mul_sum]
  set z : Fin N → ℂ := fun u => (starRingEnd ℂ) (circ (θ u)) with hz
  set M : ℂ := (∑ u ∈ G, z u) / G.card with hM
  have hcos : ∀ u, 1 - Real.cos (θ u + x) = ‖circ x - z u‖ ^ 2 / 2 := by
    intro u
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz]
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, circ_re, circ_im]
    rw [Real.cos_add]
    linear_combination (-(1 : ℝ) / 2) * Real.sin_sq_add_cos_sq x - (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq (θ u)
  have hcz : ∀ u, ‖z u - 1‖ = chord (θ u) := by
    intro u
    rw [chord, ← Complex.norm_conj (circ (θ u) - 1), map_sub, map_one]
  have hMsum : ∑ u ∈ G, (z u - M) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hM]
    have : (G.card : ℂ) ≠ 0 := by
      have : G.card ≠ 0 := by
        intro e; rw [e] at hn0; simp at hn0
      exact_mod_cast this
    field_simp; ring
  have hM1 : ‖M - 1‖ ≤ h / 4 := by
    have e : M - 1 = (∑ u ∈ G, (z u - 1)) / G.card := by
      have : (G.card : ℂ) ≠ 0 := by
        have : G.card ≠ 0 := by
          intro e; rw [e] at hn0; simp at hn0
        exact_mod_cast this
      rw [hM, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; field_simp
    have h2 : ‖∑ u ∈ G, (z u - 1)‖ ≤ ∑ u ∈ G, chord (θ u) :=
      (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun u _ => hcz u))
    have h3 : (∑ u ∈ G, chord (θ u)) ^ 2 ≤ G.card * ∑ u ∈ G, chord (θ u) ^ 2 := sq_sum_le_card_mul_sum_sq
    have h4 : ∑ u ∈ G, chord (θ u) ^ 2 ≤ k :=
      le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) hk
    have h5 : ∑ u ∈ G, chord (θ u) ≤ G.card * (h / 4) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      refine h3.trans ?_
      have h6 : k ≤ G.card * (h / 4) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hn (sq_nonneg (h / 4))
        nlinarith
      calc (G.card : ℝ) * ∑ u ∈ G, chord (θ u) ^ 2 ≤ G.card * (G.card * (h / 4) ^ 2) :=
            mul_le_mul_of_nonneg_left (h4.trans h6) hn0.le
        _ = _ := by ring
    rw [e, norm_div, Complex.norm_natCast, div_le_iff₀ hn0, mul_comm]
    exact h2.trans h5
  have hfar : h / 4 ≤ ‖circ x - M‖ := by
    have : chord x ≤ ‖circ x - M‖ + ‖M - 1‖ := by
      rw [chord]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  have hvar : (G.card : ℝ) * ‖circ x - M‖ ^ 2 ≤ ∑ u ∈ G, ‖circ x - z u‖ ^ 2 := by
    have e : ∀ u, ‖circ x - z u‖ ^ 2 = ‖circ x - M‖ ^ 2 + ‖z u - M‖ ^ 2
        - 2 * (inner ℝ (circ x - M) (z u - M) : ℝ) := by
      intro u
      have := norm_sub_sq_real (circ x - M) (z u - M)
      rw [show circ x - M - (z u - M) = circ x - z u by ring] at this
      rw [this]; ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← inner_sum, hMsum, inner_zero_right,
      mul_zero, sub_zero, sum_const, nsmul_eq_mul]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have h7 : (s : ℝ) / 2 * (h / 4) ^ 2 ≤ ∑ u ∈ G, ‖circ x - z u‖ ^ 2 :=
    le_trans (mul_le_mul hn (pow_le_pow_left₀ (by positivity) hfar 2) (sq_nonneg _) hn0.le) hvar
  have h8 : (s : ℝ) * h ^ 2 / 64 ≤ ∑ u ∈ G, (1 - Real.cos (θ u + x)) := by
    simp only [hcos]
    rw [← sum_div]; linarith
  have := mul_le_mul_of_nonneg_left h8 hL
  refine le_trans (le_of_eq ?_) this
  ring

/-- **Mass near the center.** -/
lemma star_center (hH : IsRegular H s) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hN : 2 ≤ N) (hs : 0 < s) (hsN : s ≤ N)
    (hθ : ∀ u, |θ u| ≤ π) (hk1 : 1 ≤ k) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hk : ∑ u ∈ H.neighborFinset v, chord (θ u) ^ 2 ≤ k) (hks : 512 * k ≤ s * h ^ 2) (hks' : 8 * k ≤ s)
    (hNh : 8 / (N : ℝ) ≤ h) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ioc (-π) π ∧ ENNReal.ofReal (1 / N) ≤ volume S ∧
      (∀ x ∈ S, chord x < h / 2) ∧
      ∀ x ∈ S, Real.exp (-(k + 1) - 4 * k * Real.log (16 * π * k * N)) ≤ star H l v θ x := by
  have hπ := Real.pi_gt_three
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hL0 : 0 ≤ l * (1 - l) := mul_nonneg hl0 (by linarith)
  have hL : l * (1 - l) ≤ 1 / 4 := by nlinarith [sq_nonneg (l - 1 / 2)]
  set G := good H v θ with hG
  set B := (H.neighborFinset v).filter (fun u => ¬chord (θ u) < 1 / 2) with hB
  have hn := card_good hH hk hks'
  have hn0 : (0 : ℝ) < G.card := lt_of_lt_of_le (by linarith) hn
  have hnN : (G.card : ℝ) ≤ s := by
    have : G.card ≤ s := by
      refine (card_filter_le _ _).trans ?_
      rw [H.card_neighborFinset_eq_degree, isRegular_iff_degree.1 hH v]
    exact_mod_cast this
  set ℓ : ℝ := 1 / N with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓh : ℓ ≤ h / 8 := by
    have : 8 / (N : ℝ) = 8 * ℓ := by rw [hℓ]; ring
    linarith
  set x0 : ℝ := -(∑ u ∈ G, θ u) / G.card with hx0
  have hGk : ∑ u ∈ G, θ u ^ 2 ≤ 4 * k := by
    have h1 : ∑ u ∈ G, θ u ^ 2 ≤ ∑ u ∈ G, 4 * chord (θ u) ^ 2 := by
      refine sum_le_sum fun u _ => ?_
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_le_chord (hθ u)) 2
      rw [sq_abs] at this; linarith
    have h2 : ∑ u ∈ G, chord (θ u) ^ 2 ≤ k :=
      le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) hk
    rw [← mul_sum] at h1
    linarith
  have hx0b : |x0| ≤ h / 8 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 : x0 ^ 2 * (G.card : ℝ) ^ 2 = (∑ u ∈ G, θ u) ^ 2 := by
      rw [hx0]; field_simp
    have h2 : (∑ u ∈ G, θ u) ^ 2 ≤ G.card * ∑ u ∈ G, θ u ^ 2 := sq_sum_le_card_mul_sum_sq
    have h3 : 4 * k ≤ G.card * (h / 8) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hn (sq_nonneg (h / 8))
      nlinarith
    have h4 : x0 ^ 2 * (G.card : ℝ) ^ 2 ≤ (h / 8) ^ 2 * (G.card : ℝ) ^ 2 := by
      rw [h1]
      refine h2.trans ?_
      calc (G.card : ℝ) * ∑ u ∈ G, θ u ^ 2 ≤ G.card * (G.card * (h / 8) ^ 2) :=
            mul_le_mul_of_nonneg_left (hGk.trans h3) hn0.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right h4 (by positivity)
  set I := Set.Icc (x0 - ℓ) (x0 + ℓ) with hI
  have hIx : ∀ x ∈ I, |x| ≤ h / 4 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := abs_le.1 hx0b
    rw [abs_le]; constructor <;> linarith
  set τ : ℝ := 1 / (16 * π * k * N) with hτ
  have hbig : 1 ≤ 16 * π * k * N := by
    have : 1 ≤ 16 * π := by linarith
    have h2 : 1 ≤ (N : ℝ) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hk1) h2
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one (by positivity)]; exact hbig
  set E : Fin N → Set ℝ := fun u => Set.Icc (π - θ u - π * τ) (π - θ u + π * τ) ∪
    Set.Icc (-π - θ u - π * τ) (-π - θ u + π * τ) with hE
  set S := I \ ⋃ u ∈ B, E u with hS
  have hEm : MeasurableSet (⋃ u ∈ B, E u) :=
    B.measurableSet_biUnion fun u _ => (measurableSet_Icc.union measurableSet_Icc)
  have hSm : MeasurableSet S := measurableSet_Icc.diff hEm
  have hBk : (B.card : ℝ) ≤ 4 * k := card_bad hk
  have hEv : ∀ u, volume (E u) ≤ ENNReal.ofReal (4 * π * τ) := by
    intro u
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by ring_nf; positivity) (by ring_nf; positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hvol : ENNReal.ofReal ℓ ≤ volume S := by
    have h1 : volume (⋃ u ∈ B, E u) ≤ ENNReal.ofReal ℓ := by
      refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun u _ => hEv u).trans ?_)
      rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := mul_le_mul_of_nonneg_right hBk (show 0 ≤ 4 * π * τ by positivity)
      refine h2.trans (le_of_eq ?_)
      rw [hτ, hℓ]; field_simp; ring
    have h3 : volume I = ENNReal.ofReal ℓ + ENNReal.ofReal ℓ := by
      rw [hI, Real.volume_Icc, ← ENNReal.ofReal_add hℓ0.le hℓ0.le]; congr 1; ring
    have h4 : volume I ≤ volume S + volume (⋃ u ∈ B, E u) := by
      refine le_trans (measure_mono ?_) (measure_union_le _ _)
      intro x hx
      by_cases hc : x ∈ ⋃ u ∈ B, E u
      · exact Or.inr hc
      · exact Or.inl ⟨hx, hc⟩
    have h5 := h3 ▸ h4.trans (add_le_add le_rfl h1)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h5
  refine ⟨S, hSm, ?_, hvol, ?_, ?_⟩
  · intro x hx
    have := abs_le.1 (hIx x hx.1)
    constructor <;> linarith
  · intro x hx
    have h1 := hIx x hx.1
    have h2 : 0 < h := lt_of_lt_of_le (by positivity) hNh
    exact lt_of_le_of_lt ((chord_le x).trans h1) (by linarith)
  · intro x hx
    have hxh := hIx x hx.1
    have e1 : star H l v θ x = (∏ u ∈ G, psi l (θ u + x)) * ∏ u ∈ B, psi l (θ u + x) := by
      rw [star, hG, hB, good, prod_filter_mul_prod_filter_not]
    have hgood : Real.exp (-(k + 1)) ≤ ∏ u ∈ G, psi l (θ u + x) := by
      have h1 : ∀ u ∈ G, Real.exp (-(l * (1 - l) * (θ u + x) ^ 2)) ≤ psi l (θ u + x) := by
        intro u hu
        refine exp_le_psi hl0 hl1 ?_
        have h2 : |θ u| ≤ 3 / 4 := by
          have hc := (mem_filter.1 hu).2
          have h3 := abs_le_chord (hθ u)
          have h4 : chord (θ u) ^ 2 = 2 * (1 - Real.cos (θ u)) := chord_sq _
          -- the chord is `< 1/2`, so the angle is at most `3/4`... through `sin`
          by_contra hcon
          push Not at hcon
          have h5 : Real.cos (θ u) ≤ Real.cos (3 / 4) := by
            rw [← Real.cos_abs (θ u)]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (hθ u) hcon.le
          have h6 : Real.cos (3 / 4) ≤ 1 - (3 / 4) ^ 2 / 2 + (3 / 4) ^ 4 * (5 / 96) := by
            have := Real.cos_bound (x := 3 / 4) (by rw [abs_of_pos] <;> norm_num)
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at this
            have := (abs_le.1 this).2
            linarith
          have h7 := pow_lt_pow_left₀ hc (chord_nonneg _) (n := 2) two_ne_zero
          norm_num at h6
          linarith
        exact (abs_add_le _ _).trans (by linarith)
      refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) h1)
      rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, neg_le_neg_iff, ← mul_sum]
      have hsum : ∑ u ∈ G, (θ u + x) ^ 2 = ∑ u ∈ G, θ u ^ 2 - G.card * x0 ^ 2 + G.card * (x - x0) ^ 2 := by
        have h2 : ∑ u ∈ G, θ u = -(G.card * x0) := by rw [hx0]; field_simp
        have h3 : ∀ u, (θ u + x) ^ 2 = θ u ^ 2 + 2 * x * θ u + x ^ 2 := fun u => by ring
        simp only [h3, sum_add_distrib, ← mul_sum, h2, sum_const, nsmul_eq_mul]
        ring
      have hd : (x - x0) ^ 2 ≤ ℓ ^ 2 := by
        obtain ⟨h1, h2⟩ := hx.1
        exact sq_le_sq' (by linarith) (by linarith)
      have h4 : (G.card : ℝ) * (x - x0) ^ 2 ≤ 1 / 2 := by
        have h5 : (G.card : ℝ) ≤ N := hnN.trans (by exact_mod_cast hsN)
        have h6 := mul_le_mul h5 hd (sq_nonneg _) (by positivity)
        have h7 : (N : ℝ) * ℓ ^ 2 = 1 / N := by rw [hℓ]; field_simp
        have h8 : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hN'
        linarith
      have h9 : ∑ u ∈ G, (θ u + x) ^ 2 ≤ 4 * k + 1 / 2 := by
        rw [hsum]
        have : 0 ≤ (G.card : ℝ) * x0 ^ 2 := by positivity
        linarith
      have h10 := mul_le_mul hL h9 (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    have hbad : Real.exp (-(4 * k * Real.log (16 * π * k * N))) ≤ ∏ u ∈ B, psi l (θ u + x) := by
      have h1 : ∀ u ∈ B, τ ≤ psi l (θ u + x) := by
        intro u hu
        refine le_trans ?_ (cos_le_psi l _)
        by_contra hcon
        push Not at hcon
        have ht : |θ u + x| ≤ π + 1 := (abs_add_le _ _).trans (by linarith [hθ u])
        have h2 := near_pi ht hcon
        have h3 : x ∈ E u := by
          obtain ⟨h4, h5⟩ := abs_le.1 h2
          rcases abs_cases (θ u + x) with ⟨e, _⟩ | ⟨e, _⟩
          · left; constructor <;> linarith
          · right; constructor <;> linarith
        exact hx.2 (Set.mem_biUnion (x := u) hu h3)
      refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => hτ0.le) h1)
      rw [prod_const]
      have h2 : τ = Real.exp (-Real.log (16 * π * k * N)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), hτ, one_div]
      rw [h2, ← Real.exp_nat_mul, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right hBk (Real.log_nonneg hbig)
      linarith
    rw [e1, sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul hgood hbad (Real.exp_pos _).le (prod_nonneg fun _ _ => psi_nonneg _ _)

end

end

end LargeDegrees.Imported
