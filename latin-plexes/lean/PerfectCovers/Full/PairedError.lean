module

public import PerfectCovers.Full.TripleWord
public import PerfectCovers.Full.DoubleLetter
public import PerfectCovers.Full.PhaseLoss
public import PerfectCovers.Directions.Phases

@[expose] public section

/-! Comparison with the constant frame on a word of paired triples. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {w : Array3 n}

variable {v : I → Box n} {u : Point n} {lam β : ℝ}

theorem scalar_amp {a : Point n} (ha : ∀ i, Amplitude (Reveal.slice a i)) : Amplitude a where
  unit := by
    rw [Fintype.sum_prod_type]
    have he (i : Fin 3) : ∑ x, ‖a (i,x)‖^2 = (n:ℝ) := by
      simpa only [Fintype.card_fin,Reveal.slice] using (ha i).unit
    simp [he,Coord,Fintype.card_prod]
  bounded x := (ha x.1).bounded x.2

theorem product_scaled (u : Point n) : (∏ x, conj (scaled u x)) = Z u := by
  rw [← map_prod,Z,test,Fintype.prod_prod_type]
  rfl

theorem sign_le (hp : paired v) : ‖mainTerm (counts (tri v))‖ ≤ 1 := by
  rw [mainTerm_double (tri_twice hp)]
  simp

theorem word_shift (h : Frame w (scaled u) lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hu : UnitBlocks u) (hp : paired v) :
    ‖target (scaled u) (counts (tri v)) - Z u * mainTerm (counts (tri v))‖ ≤
      8^Fintype.card I * ∑ i, ‖boxProd (scaled u) (v i)-1‖ := by
  rw [target,product_scaled,tri_product,← mul_sub_one,norm_mul]
  have hz : ‖Z u * mainTerm (counts (tri v))‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (Z_le hu) (norm_nonneg _) (sign_le hp)
  refine (mul_le_of_le_one_left (norm_nonneg _) hz).trans ?_
  have hd := prod_difference (s := univ) (f := fun i => boxProd (scaled u) (v i))
    (g := fun _ => 1) (by norm_num : (1:ℝ) ≤ 8) (fun _ _ => box_le h hw hl _)
    (fun _ _ => by norm_num)
  simpa only [prod_const_one,card_univ] using hd

def budgetFactor (j : ℕ) : ℝ := 32^(3*j)

theorem budgetFactor_pos (j : ℕ) : 0 < budgetFactor j := by unfold budgetFactor; positivity

theorem main_error (h : Frame w (scaled u) lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hu : UnitBlocks u) (hp : paired v) :
    ‖evaluate (scaled u) (counts (tri v)) - Z u * mainTerm (counts (tri v))‖ ≤
      budgetFactor (Fintype.card I) * (4 * ∑ i, penalty (scaled u) (v i)) := by
  have ha := scalar_amp (h.amplitude hw hl)
  have he := target_difference ha (tri_twice hp)
  rw [(tri_ordinary v).length] at he
  have ht := tri_defects (scaled u) v
  have hs := word_shift h hw hl hu hp
  have hs' : (8:ℝ)^Fintype.card I ≤ budgetFactor (Fintype.card I) := by
    rw [budgetFactor,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hn := sum_nonneg (s := univ) fun i _ => norm_nonneg (boxProd (scaled u) (v i)-1)
  have hb := budgetFactor_pos (Fintype.card I)
  have h4 : (8:ℝ)^Fintype.card I ≤ 4 * budgetFactor (Fintype.card I) := by linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (target (scaled u) (counts (tri v))) _).trans ?_
  refine (add_le_add he hs).trans ?_
  simp only [penalty,sum_add_distrib]
  change budgetFactor (Fintype.card I) * (4 * ∑ x ∈ present (counts (tri v)), defects (scaled u) x)
    + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left ht hb.le,mul_le_mul_of_nonneg_right h4 hn]

theorem paired_error (h : Frame w (scaled u) lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hu : UnitBlocks u) (hp : paired v) (hs : SmallScale n (Fintype.card I) β) :
    ‖blockWord n (scaled u) (counts (tri v)) - Z u * blockWord n (fun _ => 1) (counts (tri v))‖ ≤
      budgetFactor (Fintype.card I) * (144*β^2 + 4 * ∑ i, penalty (scaled u) (v i)) := by
  have hd := (tri_ordinary v).length
  have ha := block_read_error (h.amplitude hw hl) hs hd.le
  have hb := main_error h hw hl hu hp
  have hc := block_error hs hd.le
  rw [hd,Fintype.card_fin,Nat.cast_ofNat] at ha hc
  have ht : (16:ℝ)^(3*Fintype.card I) ≤ budgetFactor (Fintype.card I) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hp' : ‖Z u * mainTerm (counts (tri v)) - Z u * blockWord n (fun _ => 1) (counts (tri v))‖ ≤
      3 * (24*β^2) * budgetFactor (Fintype.card I) := by
    rw [← mul_sub,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Z_le hu)).trans
      (hc.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (evaluate (scaled u) (counts (tri v))) _).trans ?_
  refine (add_le_add ha ((norm_sub_le_norm_sub_add_norm_sub _
    (Z u * mainTerm (counts (tri v))) _).trans (add_le_add hb hp'))).trans_eq ?_
  unfold budgetFactor
  ring

end Full

end

end PerfectCovers
