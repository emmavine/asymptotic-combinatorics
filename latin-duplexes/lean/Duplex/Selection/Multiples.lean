module

public import Duplex.Selection.Spread

@[expose] public section

/-!
# Multiples of one direction, rounded in the lattice

If the norm of a member of the plane drops by the factor `n ^ E.l` on a smaller domain, its multiples, rounded to integer
combinations of the generators, give a family of phases which are separated on the old domain and small on the new one.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

/-- The multiple of a combination, after rounding of the coefficients. -/
theorem rounded {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Seminorm ℝ V) {d : ℕ} (hd : d ≤ 2) {w : Fin d → V} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i, N (w i) ≤ 2 * B) (c : Fin d → ℝ) (t : ℝ) :
    N (∑ i, (round (t * c i) : ℝ) • w i - t • ∑ i, c i • w i) ≤ 2 * B := by
  have h1 : ∑ i, (round (t * c i) : ℝ) • w i - t • ∑ i, c i • w i = ∑ i, ((round (t * c i) : ℝ) - t * c i) • w i := by
    simp only [smul_sum, smul_smul, sub_smul, sum_sub_distrib]
  have h2 : (d : ℝ) ≤ 2 := by exact_mod_cast hd
  calc _ ≤ ∑ i, N (((round (t * c i) : ℝ) - t * c i) • w i) := by rw [h1]; exact le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ ≤ ∑ _i : Fin d, B := by
      refine sum_le_sum fun i _ => ?_
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_sub_comm]
      nlinarith [abs_sub_round (t * c i), hw i, abs_nonneg (t * c i - round (t * c i)), apply_nonneg N (w i)]
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith

variable {n : ℕ} {L : Square n} {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {P : Pop n}
  {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p : ℕ}

theorem icomb_sum {d : ℕ} (m : Fin d → ℤ) (a : Fin d → Fin p → ℤ) :
    icomb δ p (∑ i, m i • a i) = ∑ i, (m i : ℝ) • icomb δ p (a i) := by
  have h1 : (fun j => ((∑ i, m i • a i) j : ℝ)) = ∑ i, (m i : ℝ) • fun j => (a i j : ℝ) := by
    ext j
    simp [Finset.sum_apply]
  rw [icomb, h1, map_sum]
  exact sum_congr rfl fun i _ => map_smul _ _ _

/-- **The multiples.** -/
theorem exists_multiples {F : Frame n} {c v g s : ℝ} {hot : Finset (Letter n)} {ρ : Cell n → ℝ}
    (st : Stage F E η Q c v J hot ρ g φ δ p) (hk : 20 * (E.cuts : ℝ) ≤ Q) {C₀ : Finset (Cell n)}
    (hC : Chain F.L C₀ (height E n) φ δ p) (T : Test F.L C₀ δ p (Scales.tiny n)) (hs : E.s₀ ≤ s)
    (hkept : F.C ⊆ T.kept (n ^ᵣ (-1 - s))) (hT : T.Holds F.C)
    (hd : Module.finrank ℝ (F.plane δ p (n ^ᵣ (1 + E.γ))) ≤ 2) {z : Cell n → ℝ} (hz : z ∈ F.plane δ p (n ^ᵣ (1 + E.γ)))
    (h0 : 0 < qnorm F.L F.C z) {C : Finset (Cell n)} (hsub : C ⊆ F.C)
    (h1 : qnorm F.L C z ≤ n ^ᵣ (-E.l) * qnorm F.L F.C z) :
    ∃ (ζ : Fin (width E n) → Phase n) (y : Fin (width E n) → Cell n → ℝ), (∀ q, Lift F.L F.C (spot E n) (ζ q) (y q)) ∧
      (∀ q, qnorm F.L C (y q) ≤ 3 * n ^ᵣ (1 + E.γ)) ∧
      ∀ q q', q ≠ q' → (10 * E.cuts - 4) * n ^ᵣ (1 + E.γ) ≤ qnorm F.L F.C (y q - y q') := by
  have hη := st.margin
  have hη0 := st.large.eta
  have hL := st.large
  have hk1 : (1 : ℝ) ≤ E.cuts := by exact_mod_cast E.cuts_pos
  have hk0 : (0 : ℝ) < E.cuts := by linarith
  set B : ℝ := n ^ᵣ (1 + E.γ) with hBdef
  have hB : 0 < B := hL.pos _
  obtain ⟨d, hd2, a, -, h3, h4, -, -⟩ := st.generators hd
  -- the normalised vector
  let x : Cell n → ℝ := (B / qnorm F.L F.C z) • z
  have hx : x ∈ F.plane δ p B := Submodule.smul_mem _ _ hz
  have hxC : qnorm F.L F.C x = B := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hxC' : qnorm F.L C x ≤ n ^ᵣ (-E.l) * B := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc _ ≤ B / qnorm F.L F.C z * (n ^ᵣ (-E.l) * qnorm F.L F.C z) := by gcongr
      _ = _ := by field_simp
  rw [← h3] at hx
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  let w (i : Fin d) : Cell n → ℝ := F.sect (icomb δ p (a i))
  let t (q : ℕ) : ℝ := 10 * E.cuts * q
  let m (q : ℕ) : Fin p → ℤ := ∑ i, round (t q * r i) • a i
  have hm (q : ℕ) : F.sect (icomb δ p (m q)) = ∑ i, (round (t q * r i) : ℝ) • w i := by
    simp only [m, icomb_sum, map_sum, map_smul, w]
  have hclose (C' : Finset (Cell n)) (hC' : C' ⊆ F.C) (q : ℕ) : qnorm F.L C' (F.sect (icomb δ p (m q)) - t q • x) ≤ 2 * B := by
    rw [hm, ← hr]
    refine rounded (qnorm F.L C') hd2 hB.le (fun i => (qnorm_mono hC' _).trans ?_) r (t q)
    rw [Frame.qnorm_sect]
    exact (h4 i).2
  have ht0 (q : ℕ) : 0 ≤ t q := by positivity
  have ht (q : Fin (width E n)) : t q ≤ n ^ᵣ E.l / 2 := by
    have h5 : ((q : ℕ) : ℝ) ≤ width E n := by exact_mod_cast q.2.le
    have h6 : (width E n : ℝ) ≤ n ^ᵣ E.l / (20 * E.cuts) := Nat.floor_le (by have := hL.pos E.l; positivity)
    calc t q ≤ 10 * E.cuts * (n ^ᵣ E.l / (20 * E.cuts)) := by
          simp only [t]
          exact mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)
      _ = _ := by field_simp; ring
  have hnorm (C' : Finset (Cell n)) (hC' : C' ⊆ F.C) (q : ℕ) :
      qnorm F.L C' (F.sect (icomb δ p (m q))) ≤ 2 * B + t q * qnorm F.L C' x := by
    have h5 := map_add_le_add (qnorm F.L C') (F.sect (icomb δ p (m q)) - t q • x) (t q • x)
    rw [sub_add_cancel, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (ht0 q)] at h5
    linarith [hclose C' hC' q]
  refine ⟨fun q => F.corr (Frame.iword φ p (m q)) (icomb δ p (m q)), fun q => F.sect (icomb δ p (m q)), fun q => ?_, fun q => ?_,
    fun q q' hq => ?_⟩
  · refine (st.valid.corr_lift (Frame.icomb_lift st.isLift _)).small fun e _ => (st.sup hC T hkept hT _ e).trans ?_
    have h5 : qnorm F.L F.C (comb δ p fun i => (m q i : ℝ)) ≤ n ^ᵣ (1 + E.γ + E.l + η) := by
      change qnorm F.L F.C (icomb δ p (m q)) ≤ _
      rw [← Frame.qnorm_sect]
      refine (hnorm _ subset_rfl q).trans ?_
      rw [hxC]
      have h6 := hL.one_le_pow E.l_pos.le
      have h7 : 2 * B + t q * B ≤ 3 * (n ^ᵣ (E.l) * B) := by nlinarith [ht q]
      refine h7.trans (hL.le_const_mul (a := 1 + E.γ + E.l) (by linarith) (hL.le_mul le_rfl le_rfl hB.le (by linarith)) ?_ le_rfl)
      have := hL.pos E.l
      positivity
    exact hL.le_mul le_rfl h5 (apply_nonneg _ _) (by expo E)
  · refine (hnorm C hsub q).trans ?_
    have h5 : t q * qnorm F.L C x ≤ n ^ᵣ E.l / 2 * (n ^ᵣ (-E.l) * B) := mul_le_mul (ht q) hxC' (apply_nonneg _ _) (by
      have := hL.pos E.l
      positivity)
    have h6 : n ^ᵣ E.l * n ^ᵣ (-E.l) = 1 := by rw [hL.mul, add_neg_cancel, Real.rpow_zero]
    have h7 : n ^ᵣ E.l / 2 * (n ^ᵣ (-E.l) * B) = B / 2 := by linear_combination (B / 2) * h6
    linarith
  · have h5 : (t q - t q') • x = (F.sect (icomb δ p (m q)) - F.sect (icomb δ p (m q'))) -
        ((F.sect (icomb δ p (m q)) - t q • x) - (F.sect (icomb δ p (m q')) - t q' • x)) := by
      rw [sub_smul]
      abel
    have h6 : 10 * E.cuts * B ≤ qnorm F.L F.C ((t q - t q') • x) := by
      rw [map_smul_eq_mul, hxC, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ hB.le
      have h7 : (1 : ℝ) ≤ |((q : ℕ) : ℝ) - ((q' : ℕ) : ℝ)| := by
        have h8 : ((q : ℕ) : ℤ) - ((q' : ℕ) : ℤ) ≠ 0 := by
          intro h
          exact hq (Fin.ext (by omega))
        exact_mod_cast Int.one_le_abs h8
      have h8 : t q - t q' = 10 * E.cuts * (((q : ℕ) : ℝ) - ((q' : ℕ) : ℝ)) := by simp only [t]; ring
      rw [h8, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 10 * E.cuts)]
      exact le_mul_of_one_le_right (by positivity) h7
    rw [h5] at h6
    have h7 := map_sub_le_add (qnorm F.L F.C) (F.sect (icomb δ p (m q)) - F.sect (icomb δ p (m q')))
      ((F.sect (icomb δ p (m q)) - t q • x) - (F.sect (icomb δ p (m q')) - t q' • x))
    have h8 := map_sub_le_add (qnorm F.L F.C) (F.sect (icomb δ p (m q)) - t q • x) (F.sect (icomb δ p (m q')) - t q' • x)
    have h9 := hclose _ subset_rfl q
    have h10 := hclose _ subset_rfl q'
    linarith

end

end Duplex.Selection
