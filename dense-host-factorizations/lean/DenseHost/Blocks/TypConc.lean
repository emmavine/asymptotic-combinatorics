module

public import DenseHost.Blocks.TypWeight
public import DenseHost.Blocks.Labels

@[expose] public section

/-!
# `StepTyp`, part 3: concentration under the weights `gaussW` (generalization of `GaussEstimate/Tail.lean`)
-/

namespace DenseHost.Blocks

open Finset Equiv MeasureTheory Filter OneFactorizations OneFactorizations.Sequential
open OneFactorizations.GaussEstimate
open scoped Nat Topology Classical

noncomputable section

variable {N k : ℕ}

lemma chernoff_sub {y : Mat k} (y0 : ∀ p, 0 ≤ y p) (F : Finset (Fin N)) (E : Finset (Perm (Fin k))) {q Δ lam dev : ℝ}
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (l0 : 0 ≤ lam) (l1 : lam ≤ 1)
    (hp : |∑ σ ∈ E, tp y σ - q * per y| ≤ Δ * per y) :
    ∑ π ∈ univ.filter (fun π : Fin N → Perm (Fin k) =>
        dev < |((F.filter fun v => π v ∈ E).card : ℝ) - F.card * q|), ∏ v, tp y (π v) ≤
      2 * Real.exp (-(lam * dev) + F.card * (lam * Δ + lam ^ 2)) * per y ^ N := by
  have t0 : ∀ σ, 0 ≤ tp y σ := fun σ => prod_nonneg fun i _ => y0 _
  have p0 : 0 ≤ per y := sum_nonneg fun σ _ => t0 σ
  set ind : Perm (Fin k) → ℝ := fun σ => if σ ∈ E then 1 else 0 with hind
  have one : ∀ s : ℝ, |s| = lam →
      ∑ σ, tp y σ * Real.exp (s * (ind σ - q)) ≤ per y * Real.exp (lam * Δ + lam ^ 2) := by
    intro s hs
    have h1 : ∀ σ, Real.exp (s * (ind σ - q)) ≤ 1 + s * (ind σ - q) + lam ^ 2 := by
      intro σ
      have b : |ind σ - q| ≤ 1 := by
        rw [abs_le]; simp only [hind]; split_ifs <;> constructor <;> linarith
      have z : |s * (ind σ - q)| ≤ lam := by
        rw [abs_mul, hs]; exact mul_le_of_le_one_right l0 b
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (z.trans l1))).2
      have z2 : (s * (ind σ - q)) ^ 2 ≤ lam ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) z 2
      linarith
    have h2 := sum_le_sum (s := univ) fun σ _ => mul_le_mul_of_nonneg_left (h1 σ) (t0 σ)
    refine h2.trans ?_
    have e : ∑ σ, tp y σ * (1 + s * (ind σ - q) + lam ^ 2) =
        per y * (1 + lam ^ 2) + s * (∑ σ ∈ E, tp y σ - q * per y) := by
      have e1 : ∑ σ ∈ E, tp y σ = ∑ σ, tp y σ * ind σ := by
        simp only [hind, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      rw [e1]
      unfold per
      rw [sum_mul, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun σ _ => by ring
    rw [e]
    have h3 : s * (∑ σ ∈ E, tp y σ - q * per y) ≤ lam * (Δ * per y) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs]
      exact mul_le_mul_of_nonneg_left hp l0
    have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (lam * Δ + lam ^ 2)) p0
    nlinarith
  have mgf : ∀ s : ℝ, |s| = lam →
      ∑ π : Fin N → Perm (Fin k), (∏ v, tp y (π v)) *
        Real.exp (s * (((F.filter fun v => π v ∈ E).card : ℝ) - F.card * q)) ≤
      per y ^ N * Real.exp (F.card * (lam * Δ + lam ^ 2)) := by
    intro s hs
    set f : Fin N → Perm (Fin k) → ℝ := fun v σ =>
      tp y σ * (if v ∈ F then Real.exp (s * (ind σ - q)) else 1) with hf
    have e : ∀ π : Fin N → Perm (Fin k), (∏ v, tp y (π v)) *
        Real.exp (s * (((F.filter fun v => π v ∈ E).card : ℝ) - F.card * q)) =
        ∏ v, f v (π v) := by
      intro π
      have h1 : s * (((F.filter fun v => π v ∈ E).card : ℝ) - F.card * q) =
          ∑ v ∈ F, s * (ind (π v) - q) := by
        rw [← mul_sum, sum_sub_distrib]
        simp only [hind, sum_boole, sum_const, nsmul_eq_mul]
      rw [hf]
      simp only
      rw [prod_mul_distrib, prod_ite_mem, univ_inter, h1, Real.exp_sum]
    rw [sum_congr rfl fun π _ => e π, ← Fintype.prod_sum f]
    have h2 : ∀ v, ∑ σ, f v σ ≤ per y * (if v ∈ F then Real.exp (lam * Δ + lam ^ 2) else 1) := by
      intro v
      simp only [hf]
      split_ifs
      · exact one s hs
      · simp only [mul_one]; exact le_of_eq rfl
    have f0 : ∀ v σ, 0 ≤ f v σ := fun v σ => by
      rw [hf]; exact mul_nonneg (t0 σ) (by split_ifs <;> positivity)
    refine (prod_le_prod₀ (fun v _ => sum_nonneg fun σ _ => f0 v σ) fun v _ => h2 v).trans_eq ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_mem, univ_inter, prod_const,
      ← Real.exp_nat_mul]
  have pt : ∀ π ∈ univ.filter (fun π : Fin N → Perm (Fin k) =>
        dev < |((F.filter fun v => π v ∈ E).card : ℝ) - F.card * q|),
      ∏ v, tp y (π v) ≤ Real.exp (-(lam * dev)) *
        ((∏ v, tp y (π v)) *
            Real.exp (lam * (((F.filter fun v => π v ∈ E).card : ℝ) - F.card * q)) +
          (∏ v, tp y (π v)) *
            Real.exp (-lam * (((F.filter fun v => π v ∈ E).card : ℝ) - F.card * q))) := by
    intro π hπ
    have hd := (mem_filter.1 hπ).2
    have P0 : 0 ≤ ∏ v, tp y (π v) := prod_nonneg fun v _ => t0 _
    set z := ((F.filter fun v => π v ∈ E).card : ℝ) - F.card * q with hz
    have : 1 ≤ Real.exp (-(lam * dev)) * (Real.exp (lam * z) + Real.exp (-lam * z)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      have l := mul_le_mul_of_nonneg_left hd.le l0
      rcases le_total 0 z with c | c
      · rw [abs_of_nonneg c] at l
        exact le_add_of_le_of_nonneg (Real.one_le_exp (by linarith)) (Real.exp_nonneg _)
      · rw [abs_of_nonpos c] at l
        exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.one_le_exp (by linarith))
    refine (le_mul_of_one_le_right P0 this).trans_eq (by ring)
  have nonneg : ∀ s : ℝ, ∀ π : Fin N → Perm (Fin k), 0 ≤ (∏ v, tp y (π v)) *
      Real.exp (s * (((F.filter fun v => π v ∈ E).card : ℝ) - F.card * q)) := fun s π =>
    mul_nonneg (prod_nonneg fun v _ => t0 _) (Real.exp_nonneg _)
  refine (sum_le_sum pt).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun π _ _ =>
    mul_nonneg (Real.exp_nonneg _) (add_nonneg (nonneg lam π) (nonneg (-lam) π))).trans ?_
  rw [← mul_sum, sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mgf lam (abs_of_nonneg l0))
    (mgf (-lam) (by rw [abs_neg, abs_of_nonneg l0]))) (Real.exp_nonneg _)).trans_eq ?_
  rw [Real.exp_add]
  ring

/-- `∑_{π ∈ S} ∏_v tp y (π v)`. -/
def Aex' (S : Finset (Fin N → Perm (Fin k))) (y : Mat k) : ℝ := ∑ π ∈ S, ∏ v, tp y (π v)

/-- The integrand for the set `S`. -/
def wS (S : Finset (Fin N → Perm (Fin k))) (x : Mat k) : ℝ :=
  Aex' S (fun p => |x p|) / (k ! : ℝ) ^ N * Real.exp (-(N : ℝ) * ((GaussEstimate.sq x - k ^ 2) / (2 * k)))

lemma Aex'_nonneg (S : Finset (Fin N → Perm (Fin k))) (x : Mat k) : 0 ≤ Aex' S (fun p => |x p|) :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _

lemma wS_le (S : Finset (Fin N → Perm (Fin k))) (x : Mat k) : wS S x ≤ GaussEstimate.wt N (fun p => |x p|) := by
  have F0 : (0 : ℝ) < (k ! : ℝ) ^ N := by
    have : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    positivity
  unfold wS GaussEstimate.wt
  rw [sq_abs', div_pow]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ F0.le) (Real.exp_nonneg _)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun π _ _ =>
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _).trans_eq ?_
  unfold per
  rw [← Fin.prod_const, Fintype.prod_sum]

lemma integrable_wS (S : Finset (Fin N → Perm (Fin k))) (hN : Even N) (hN0 : 0 < N) (hk : 0 < k) :
    Integrable (wS S) := by
  refine (integrable_wt_abs (k := k) hN hN0 hk).mono' ?_ (Eventually.of_forall fun x => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine (Continuous.div_const ?_ _).mul (Real.continuous_exp.comp ?_)
    · unfold Aex' tp
      fun_prop
    · unfold OneFactorizations.GaussEstimate.sq
      fun_prop
  · have h0 : 0 ≤ wS S x := by
      unfold wS
      have h1 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
      exact mul_nonneg (div_nonneg (Aex'_nonneg S x) (pow_nonneg h1.le N))
        (Real.exp_nonneg _)
    rw [Real.norm_of_nonneg h0]
    exact wS_le S x

lemma sum_gaussW_le_gen (S : Finset (Fin N → Perm (Fin k))) (hN : Even N) (hN0 : 0 < N) (hk : 0 < k) :
    ∑ π ∈ S, gaussW π ≤ Ik N k * ((∫ x : Mat k, wS S x) / ∫ x : Mat k, GaussEstimate.wt N x) := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have F0 : (0 : ℝ) < (k ! : ℝ) ^ N := by
    have : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    positivity
  have s1 : 0 < Real.sqrt (2 * Real.pi) ^ (k * k) := by
    have := Real.pi_pos
    exact pow_pos (Real.sqrt_pos.2 (by positivity)) _
  set c := Real.sqrt (N / k) ^ (k * N + k * k) * Real.exp (-((N : ℝ) * k / 2)) with hc
  have c0 : 0 < c := mul_pos (pow_pos (Real.sqrt_pos.2 (div_pos NR kR)) _) (Real.exp_pos _)
  -- integral representation of the exceptional sum
  have gwpos : ∀ x : Mat k, 0 ≤ gw x := fun x => Real.exp_nonneg _
  have e1 : Real.sqrt (2 * Real.pi) ^ (k * k) * ∑ π ∈ S, gaussW π =
      ∫ x : Mat k, ∑ π ∈ S, (∏ v, tp x (π v)) * gw x := by
    rw [integral_finsetSum _ fun π _ => integrable_prod_tp π, mul_sum]
    exact sum_congr rfl fun π _ => (integral_prod_tp π).symm
  have homog : ∀ (t : ℝ) (x : Mat k), Aex' S (fun p => |(t • x) p|) =
      |t| ^ (k * N) * Aex' S (fun p => |x p|) := by
    intro t x
    have e : (fun p => |(t • x) p|) = |t| • fun p => |x p| := by
      funext p; simp [abs_mul]
    rw [e]
    unfold Aex'
    rw [mul_sum]
    refine sum_congr rfl fun π _ => ?_
    have h : ∀ σ : Perm (Fin k), tp (|t| • fun p => |x p|) σ =
        |t| ^ k * tp (fun p => |x p|) σ := by
      intro σ
      unfold tp
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    simp only [h]
    rw [prod_mul_distrib, Fin.prod_const, pow_mul]
  have even : Even (k * N) := hN.mul_left k
  have scale := integral_scale hN hN0 hk (fun x => Aex' S (fun p => |x p|))
    (fun t x => by rw [homog, even.pow_abs])
  have le : ∫ x : Mat k, ∑ π ∈ S, (∏ v, tp x (π v)) * gw x ≤
      ∫ x : Mat k, Aex' S (fun p => |x p|) * gw x := by
    have i1 : Integrable (fun x : Mat k => ∑ π ∈ S, (∏ v, tp x (π v)) * gw x) :=
      integrable_finsetSum _ fun π _ => integrable_prod_tp π
    have i2 : Integrable (fun x : Mat k => Aex' S (fun p => |x p|) * gw x) := by
      unfold Aex'
      simp only [sum_mul]
      refine integrable_finsetSum _ fun π _ => ?_
      refine (integrable_prod_tp π).abs.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [abs_mul, abs_of_nonneg (gwpos x), abs_prod]
      congr 1
      exact prod_congr rfl fun v _ => abs_prod _ _
    refine integral_mono i1 i2 fun x => ?_
    unfold Aex'
    rw [sum_mul]
    refine sum_le_sum fun π _ => mul_le_mul_of_nonneg_right ?_ (gwpos x)
    refine (le_abs_self _).trans_eq ?_
    rw [abs_prod]
    exact prod_congr rfl fun v _ => abs_prod _ _
  have e2 : ∫ x : Mat k, Aex' S (fun p => |x p|) *
        Real.exp (-(N : ℝ) * ((GaussEstimate.sq x - k ^ 2) / (2 * k))) =
      (k ! : ℝ) ^ N * ∫ x : Mat k, wS S x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold wS
    dsimp only
    rw [← mul_assoc, mul_div_cancel₀ _ F0.ne']
  have I := Ik_eq (k := k) hN hN0 hk
  rw [← hc] at I scale
  rw [e2] at scale
  have J0 : 0 ≤ ∫ x : Mat k, GaussEstimate.wt N x := integral_nonneg fun x => wt_nonneg hN x
  have A := e1.le.trans (le.trans_eq scale)
  rcases J0.lt_or_eq with J0 | J0
  · have B : Real.sqrt (2 * Real.pi) ^ (k * k) *
        (Ik N k * ((∫ x : Mat k, wS S x) / ∫ x : Mat k, GaussEstimate.wt N x)) =
        c * ((k ! : ℝ) ^ N * ∫ x : Mat k, wS S x) := by
      rw [← mul_assoc, I]
      field_simp
    rw [← B] at A
    exact le_of_mul_le_mul_left A s1
  · -- impossible: the total mass is positive
    exfalso
    have wi := integrable_wt (k := k) hN hN0 hk
    have z := (integral_eq_zero_iff_of_nonneg (fun x => wt_nonneg hN x) wi).1 J0.symm
    have z' : GaussEstimate.wt (k := k) N = 0 := (continuous_wt.ae_eq_iff_eq volume continuous_zero).1 z
    have := congrFun z' (fun _ => 1)
    have p : per (fun _ : Fin k × Fin k => (1 : ℝ)) = k ! := by
      unfold per tp
      simp only [prod_const_one, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have f0 : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    unfold GaussEstimate.wt at this
    rw [p, div_self f0, one_pow, one_mul] at this
    exact (Real.exp_pos _).ne' this

end

end DenseHost.Blocks
