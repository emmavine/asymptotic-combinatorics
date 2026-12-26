module

public import LatinSeq.Steps
public import OneFactorizations.ColourNorm.NormColours

@[expose] public section

/-!
# `NormTailColours`

The colour matrix `M` of a set of rows is not symmetric. Its dilation, on the `2 n` vertices, is the colour matrix of the
involutions `inl u ↔ inr (F c u)`: the trace bound and the comparison with the norm proved for `K_N` apply as they are.
-/

namespace LatinSeq.NormColours

open Finset Filter Equiv Matrix
open OneFactorizations (colourMatrix centred sum_trace_le sq_norm_mulVec_le colourMatrix_transpose IsMatching)
open scoped Classical

noncomputable section

variable {n j : ℕ}

/-! ## The dilation -/

def dilFun (σ : Perm (Fin n)) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | Sum.inl u => Sum.inr (σ u)
  | Sum.inr v => Sum.inl (σ.symm v)

lemma dilFun_inv (σ : Perm (Fin n)) : Function.Involutive (dilFun σ) := by
  rintro (u | v) <;> simp [dilFun]

/-- The dilation of a permutation, on `Fin (n + n)`. -/
def dil (σ : Perm (Fin n)) : Perm (Fin (n + n)) := finSumFinEquiv.permCongr ((dilFun_inv σ).toPerm _)

lemma dil_apply (σ : Perm (Fin n)) (a : Fin n ⊕ Fin n) :
    dil σ (finSumFinEquiv a) = finSumFinEquiv (dilFun σ a) := by
  unfold dil
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

lemma dil_matching (σ : Perm (Fin n)) : IsMatching (dil σ) := by
  have key : ∀ i : Fin (n + n), ∃ a : Fin n ⊕ Fin n, finSumFinEquiv a = i := fun i => finSumFinEquiv.surjective i
  constructor
  · intro i
    obtain ⟨a, rfl⟩ := key i
    rw [dil_apply]
    intro h
    have := finSumFinEquiv.injective h
    rcases a with u | v <;> simp [dilFun] at this
  · intro i
    obtain ⟨a, rfl⟩ := key i
    rw [dil_apply, dil_apply, dilFun_inv σ a]

/-- The norm of the colour matrix is bounded by the trace of its dilation. -/
lemma norm_of_trace (F : Fin n → Perm (Fin n)) (a : Fin n → ℝ) {m : ℕ} (hm : 1 ≤ m) {τ : ℝ}
    (h : ∑ u, ∑ v, (colourMatrix (fun c => dil (F c)) a ^ m) u v ^ 2 ≤ (τ ^ 2) ^ m) (x : Fin n → ℝ) :
    ∑ u, (∑ v, (∑ c, if F c u = v then a c else 0) * x v) ^ 2 ≤ τ ^ 2 * ∑ v, x v ^ 2 := by
  set M := colourMatrix (fun c => dil (F c)) a with hM
  set y : Fin (n + n) → ℝ := fun i => Sum.elim (fun _ => 0) x (finSumFinEquiv.symm i) with hy
  have k := sq_norm_mulVec_le M (colourMatrix_transpose _ (fun c => dil_matching (F c)) a) m hm τ h y
  have yl : ∀ u : Fin n, y (finSumFinEquiv (Sum.inl u)) = 0 := fun u => by
    rw [hy]; dsimp only; rw [Equiv.symm_apply_apply]; rfl
  have yr : ∀ v : Fin n, y (finSumFinEquiv (Sum.inr v)) = x v := fun v => by
    rw [hy]; dsimp only; rw [Equiv.symm_apply_apply]; rfl
  have ys : ∑ i, y i ^ 2 = ∑ v, x v ^ 2 := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [yl, yr]
    simp
  have Me : ∀ u v : Fin n, M (finSumFinEquiv (Sum.inl u)) (finSumFinEquiv (Sum.inr v)) =
      ∑ c, if F c u = v then a c else 0 := by
    intro u v
    rw [hM]
    unfold colourMatrix
    rw [Matrix.of_apply]
    refine sum_congr rfl fun c _ => if_congr ?_ rfl rfl
    rw [dil_apply, finSumFinEquiv.injective.eq_iff]
    simp [dilFun]
  have Mv : ∀ u : Fin n, (M *ᵥ y) (finSumFinEquiv (Sum.inl u)) =
      ∑ v, (∑ c, if F c u = v then a c else 0) * x v := by
    intro u
    unfold Matrix.mulVec dotProduct
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [yl, yr, Me, mul_zero, sum_const_zero, zero_add]
  rw [ys] at k
  refine le_trans ?_ k
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [Mv]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-! ## The entries for a Latin square -/

lemma exists_colour {F : Fin n → Perm (Fin n)} (hF : IsPartial F) (u v : Fin n) :
    ∃ c, F c u = v ∧ ∀ c', F c' u = v → c' = c := by
  have inj : Function.Injective fun c => F c u := by
    intro a b h
    by_contra hne
    exact hF hne u h
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.1 inj) v
  exact ⟨c, hc, fun c' hc' => inj (hc'.trans hc.symm)⟩

lemma Ymat_eq {F : Fin n → Perm (Fin n)} (hF : IsPartial F) (S : Finset (Fin n)) {p : ℝ} (hp : p ≠ 0) (u v : Fin n) :
    Ymat (colourGraphOn F S) p u v = (∑ c, if F c u = v then centred p S c else 0) / p := by
  obtain ⟨c, hc, huniq⟩ := exists_colour hF u v
  have hs : (∑ c', if F c' u = v then centred p S c' else 0) = centred p S c := by
    rw [sum_eq_single c, if_pos hc]
    · exact fun b _ hb => if_neg fun h => hb (huniq b h)
    · exact fun h => absurd (mem_univ c) h
  have hg : colourGraphOn F S u v ↔ c ∈ S := by
    constructor
    · rintro ⟨i, hi, hiv⟩
      rwa [← huniq i hiv]
    · exact fun h => ⟨c, h, hc⟩
  rw [hs]
  unfold Ymat centred
  by_cases h : c ∈ S
  · rw [if_pos (hg.2 h), if_pos h]
    field_simp
  · rw [if_neg (fun h' => h (hg.1 h')), if_neg h]
    field_simp
    ring

/-! ## The theorem -/

lemma le_pow_of_bsize_le (hj1 : 1 ≤ j) (hj : bsize n ≤ j) : (n : ℝ) ≤ (2 * (j : ℝ)) ^ 200 := by
  have h1 : (n : ℝ) ^ ((1 : ℝ) / 200) < (bsize n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : (bsize n : ℝ) ≤ j := by exact_mod_cast hj
  have h3 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h4 : (n : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * j := by linarith
  have h5 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) h4 200
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
    show (1 : ℝ) / 200 * ((200 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h5

theorem normTailColours : NormTailColours := by
  intro c hc K
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 200 * (K + 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 3 * q := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  refine ⟨4 * ((m + 1) * (m : ℝ) ^ (2 * m)) * 2 ^ q / (c ^ 2) ^ m, ?_⟩
  filter_upwards [tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hb hn F hF j hj hjd
  have hFP : IsPartial F := (mem_filter.1 hF).2
  have hj1 : 1 ≤ j := hb.trans hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < pdens n j := by unfold pdens; positivity
  have hpn : pdens n j * n = j := by unfold pdens; field_simp
  -- the threshold
  set τ : ℝ := c * (j : ℝ) ^ ((2 : ℝ) / 3) with hτ
  have hτ0 : 0 < τ := mul_pos hc (Real.rpow_pos_of_pos hj0 _)
  have hτm : (τ ^ 2) ^ m = (c ^ 2) ^ m * (j : ℝ) ^ (4 * q) := by
    rw [hτ, mul_pow, mul_pow, ← pow_mul ((j : ℝ) ^ ((2 : ℝ) / 3)), ← Real.rpow_natCast ((j : ℝ) ^ ((2 : ℝ) / 3)),
      ← Real.rpow_mul hj0.le, ← Real.rpow_natCast (j : ℝ) (4 * q)]
    congr 2
    rw [hm]; push_cast; ring
  have hτm0 : 0 < (τ ^ 2) ^ m := by positivity
  set T : Finset (Fin n) → ℝ := fun S =>
    ∑ u, ∑ v, (colourMatrix (fun i => dil (F i)) (centred ((j : ℝ) / n) S) ^ m) u v ^ 2 with hT
  have hT0 : ∀ S, 0 ≤ T S := fun S => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have good : ∀ S : Finset (Fin n), T S ≤ (τ ^ 2) ^ m → NormBound c n j (colourGraphOn F S) := by
    intro S hS x
    have h := norm_of_trace F (centred ((j : ℝ) / n) S) hm1 hS x
    have e : ∀ u, ∑ v, Ymat (colourGraphOn F S) (pdens n j) u v / n * x v =
        (∑ v, (∑ i, if F i u = v then centred ((j : ℝ) / n) S i else 0) * x v) / j := by
      intro u
      rw [sum_div]
      refine sum_congr rfl fun v _ => ?_
      rw [Ymat_eq hFP S hp0.ne', div_div, hpn]
      unfold pdens
      ring
    simp only [e, div_pow]
    rw [← sum_div, div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    have e1 : (j : ℝ) ^ ((2 : ℝ) / 3) = (j : ℝ) ^ (-(1 / 3 : ℝ)) * j := by
      conv_rhs => arg 2; rw [← Real.rpow_one (j : ℝ)]
      rw [← Real.rpow_add hj0]
      norm_num
    rw [hτ, e1]
    ring
  have ind : ∀ S : Finset (Fin n),
      (if NormBound c n j (colourGraphOn F S) then (0 : ℝ) else 1) ≤ T S / (τ ^ 2) ^ m := by
    intro S
    split_ifs with h
    · exact div_nonneg (hT0 S) hτm0.le
    · rw [one_le_div hτm0]
      exact (not_le.1 fun hle => h (good S hle)).le
  have htr := sum_trace_le (fun i => dil (F i)) j m hj1 hjd
  have hC : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hjd
  unfold avgSub
  rw [card_powersetCard, card_univ, Fintype.card_fin, div_le_iff₀ hC]
  refine (sum_le_sum fun S _ => ind S).trans ?_
  rw [← sum_div, div_le_iff₀ hτm0]
  refine htr.trans ?_
  have hNj : (n : ℝ) ^ (K + 2) ≤ 2 ^ q * (j : ℝ) ^ q := by
    have := pow_le_pow_left₀ hn0.le (le_pow_of_bsize_le hj1 hj) (K + 2)
    rwa [← pow_mul, ← hq, mul_pow] at this
  rw [hτm]
  have hjm : (j : ℝ) ^ (4 * q) = (j : ℝ) ^ m * (j : ℝ) ^ q := by
    rw [← pow_add]; congr 1; omega
  rw [hjm]
  set A : ℝ := (m + 1) * (m : ℝ) ^ (2 * m) with hA
  have hA0 : 0 ≤ A := by positivity
  have hJ : 0 ≤ (j : ℝ) ^ m := by positivity
  have hcm : (c ^ 2) ^ m ≠ 0 := by positivity
  generalize (j : ℝ) ^ m = J at *
  have e : 4 * A * 2 ^ q / (c ^ 2) ^ m * ((n : ℝ) ^ K)⁻¹ * (n.choose j : ℝ) * ((c ^ 2) ^ m * (J * (j : ℝ) ^ q)) =
      2 * n * (n.choose j : ℝ) * (2 * n * (A * J)) * ((2 ^ q * (j : ℝ) ^ q) / (n : ℝ) ^ (K + 2)) := by
    rw [pow_add]
    field_simp
    ring
  rw [e]
  have one : 1 ≤ (2 ^ q * (j : ℝ) ^ q) / (n : ℝ) ^ (K + 2) := by rwa [one_le_div (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) one)
  push_cast
  have h1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have h2 : ((n : ℝ) + n) = 2 * n := by ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hC.le) (by positivity)

end

end LatinSeq.NormColours
