module

public import PerfectCovers.Full.Remainder
public import PerfectCovers.Full.TwinSum
public import NearTransversals.CubicSplit

@[expose] public section

/-! Fixed-degree comparison in every orientation, with explicit dependence on the loss. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {w : Array3 n}

variable {β D lam R : ℝ} {a u : Point n}

theorem chief_eq (w : Array3 n) (a : Point n) (lam : ℝ) :
    chief w a lam (fun _ : I => Kind.triple) =
    ∑ v : I → Box n, (twinWeight w v : ℂ) * blockWord n a (counts (tri v)) := by
  refine sum_congr rfl fun v _ => ?_
  have hcard : (fun _ : I => Kind.triple.places.card) = fun _ => 3 :=
    funext fun _ => Kind.triple_card
  have he : labels (fun _ : I => Kind.triple) v = tri v := rfl
  rw [rowWord_eq,hcard,he]
  by_cases hp : ∀ i, Twin (tri v) i
  · rw [if_pos hp, twinWeight,if_pos (show paired v from hp),probWord,Complex.ofReal_prod]
    rfl
  · rw [if_neg hp, twinWeight,if_neg (show ¬paired v from hp)]
    simp

theorem chief_zero (w : Array3 n) (a : Point n) (lam : ℝ) (K : I → Kind)
    (hk : ¬∀ i, K i = Kind.triple) : chief w a lam K = 0 := by
  refine sum_eq_zero fun v _ => ?_
  have hh : ¬∀ i, Twin (labels K v) i := by
    intro ht
    apply hk
    intro i
    have hc := (ht i).1
    rw [labels,tagged_card] at hc
    cases e : K i <;> simp [e] at hc ⊢
  rw [if_neg hh,mul_zero]

theorem twin_nonneg (hw : Polystochastic w) (v : I → Box n) :
    0 ≤ twinWeight w v := by
  unfold twinWeight
  split
  · exact probWord_nonneg hw v
  · exact le_rfl

theorem chief_bound (h : Frame w (scaled u) lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hu : UnitBlocks u) (hs : SmallScale n (Fintype.card I) β)
    (hD : 0 < D) (he : loss (1-lam) ≤ D) (K : I → Kind) :
    (n:ℝ)^Fintype.card I * ‖chief w (scaled u) lam K - Z u * chief w (fun _ => 1) 1 K‖ ≤
      twinError (Fintype.card I) β D := by
  by_cases hk : ∀ i, K i = Kind.triple
  · rw [show K = (fun _ => Kind.triple) from funext hk,chief_eq,chief_eq,mul_sum,← sum_sub_distrib]
    refine le_trans ?_ (twin_sum hw hs hD ((penalty_mean h hw hl).trans he))
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    refine sum_le_sum fun v _ => ?_
    rw [mul_left_comm (Z u),← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (twin_nonneg hw v)]
    by_cases hp : paired v
    · exact mul_le_mul_of_nonneg_left (paired_error h hw hl hu hp hs) (twin_nonneg hw v)
    · simp [twinWeight,hp]
  · rw [chief_zero _ _ _ _ hk,chief_zero _ _ _ _ hk,mul_zero,sub_zero,norm_zero,mul_zero]
    unfold twinError budgetFactor
    positivity

theorem central_frame (hw : Polystochastic w) (hn : 0 < n) :
    Frame w (fun _ => 1) 1 := by
  simpa only [scaled_center hn] using (Stationary.center hw hn).frame hn

theorem AtDegree.central {j : ℕ} {τ : ℝ} (h : AtDegree n j β R τ) :
    AtDegree n j β R (1-1) :=
  ⟨h.scale,h.one,h.small,by simpa using h.scale.pos.le,by norm_num⟩

def rowError (j : ℕ) (R β D : ℝ) : ℝ :=
  2 * ((2^35:ℝ)^j * (j:ℝ)^j / exp (log R/6)) + twinError j β D

theorem scaled_remainder (h : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hr : AtDegree n (Fintype.card I) β R (1-lam))
    (K : I → Kind) (hk : ∀ i, (K i).places.card = 2 ∨ (K i).places.card = 3) :
    (n:ℝ)^Fintype.card I * ‖rowMean w a lam K - chief w a lam K‖ ≤
      (2^35:ℝ)^Fintype.card I * (Fintype.card I:ℝ)^Fintype.card I / exp (log R/6) := by
  refine (mul_le_mul_of_nonneg_left (remainder h hw hl hr K hk) (by positivity :
    (0:ℝ) ≤ (n:ℝ)^Fintype.card I)).trans_eq ?_
  rw [pow_mul β,← hr.scale.square,mul_pow]
  ring

theorem row_compare (h : Frame w (scaled u) lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hu : UnitBlocks u) (hr : AtDegree n (Fintype.card I) β R (1-lam))
    (hD : 0 < D) (he : loss (1-lam) ≤ D)
    (K : I → Kind) (hk : ∀ i, (K i).places.card = 2 ∨ (K i).places.card = 3) :
    (n:ℝ)^Fintype.card I * ‖rowMean w (scaled u) lam K - Z u * rowMean w (fun _ => 1) 1 K‖ ≤
      rowError (Fintype.card I) R β D := by
  have h1 := scaled_remainder h hw hl hr K hk
  have h2 := chief_bound h hw hl hu hr.scale hD he K
  have h3 := scaled_remainder (central_frame hw h.size) hw (by norm_num) hr.central K hk
  have ht := norm_sub_le_norm_sub_add_norm_sub (rowMean w (scaled u) lam K)
    (chief w (scaled u) lam K) (Z u * rowMean w (fun _ => 1) 1 K)
  have he' := norm_sub_le_norm_sub_add_norm_sub (chief w (scaled u) lam K)
    (Z u * chief w (fun _ => 1) 1 K) (Z u * rowMean w (fun _ => 1) 1 K)
  rw [← mul_sub,norm_mul,norm_sub_rev (chief w (fun _ => 1) 1 K)] at he'
  have hu' := he'.trans (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (Z_le hu)))
  have hb := mul_le_mul_of_nonneg_left (ht.trans (add_le_add le_rfl hu'))
    (show (0:ℝ) ≤ (n:ℝ)^Fintype.card I by positivity)
  rw [rowError]
  linarith only [hb,h1,h2,h3]

end Full

end

end PerfectCovers
