module

public import TwoFactorizations.GaussTypical

/-!
# The exceptional profiles, and the proof of `GaussIntegral`
-/

@[expose] public section

namespace TwoFactorizations.Gauss

open Finset Equiv MeasureTheory Filter
open OneFactorizations.GaussEstimate
open OneFactorizations (cell)
open scoped Nat Topology Classical

set_option maxRecDepth 20000

noncomputable section

variable {k N : ℕ} {a : ℝ}

/-! ## Deviations at one matrix -/

lemma K_le (R : Regime N k a) : ((k * 2 : ℕ) : ℝ) ≤ 4 * a := by
  rw [cast2]; linarith [R.ka]

lemma K_ge (R : Regime N k a) : (6 : ℝ) ≤ ((k * 2 : ℕ) : ℝ) := by
  rw [cast2]; linarith [R.kR]

lemma K_rho (R : Regime N k a) : ((k * 2 : ℕ) : ℝ) * rho a ≤ 1 / 4 := by
  have h := small2 R
  have K6 := K_ge R
  have h1 : ((k * 2 : ℕ) : ℝ) ≤ ((k * 2 : ℕ) : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have := mul_le_mul_of_nonneg_right h1 R.rho0.le
  linarith

/-- One deviation event, for matrices of size `2k`. -/
lemma event2 (R : Regime N k a) {y : Mat (k * 2)} (hy : ∀ p, |y p - 1| ≤ rho a)
    (E : Finset (Perm (Fin (k * 2)))) {D : ℝ} (D1 : 1 ≤ D) (D2 : D ≤ ((k * 2 : ℕ) : ℝ) ^ 2)
    (hE : (E.card : ℝ) = D⁻¹ * (k * 2)!) :
    ∑ π ∈ univ.filter (fun π : Fin N → Perm (Fin (k * 2)) =>
        (a ^ 20)⁻¹ * (N / D) < |((univ.filter fun v => π v ∈ E).card : ℝ) - N / D|),
      ∏ v, tp y (π v) ≤ 2 * Real.exp (-(a ^ 150)) * per y ^ N := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have ρ0 := R.rho0
  have kρ := K_rho R
  have K6 := K_ge R
  have K4 := K_le R
  have k3 := R.k3
  obtain ⟨K, hK⟩ : ∃ K, K = k * 2 := ⟨_, rfl⟩
  rw [← hK] at kρ K6 K4 D2
  revert y E
  rw [← hK]
  intro y hy E hE
  have k0 : (0 : ℝ) < K := by linarith
  have D0 : 0 < D := lt_of_lt_of_le one_pos D1
  have NR : (0 : ℝ) < N := by rw [R.eqN]; positivity
  have y0 : ∀ p, 0 ≤ y p := by
    intro p
    have h1 := (abs_le.1 (hy p)).1
    have h2 : rho a ≤ 1 / 4 := (le_mul_of_one_le_left ρ0.le (by linarith)).trans kρ
    linarith
  have q1 : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ D1
  have hp := weights_near ρ0.le kρ hy (by omega) E (inv_nonneg.2 D0.le) q1 hE
  set dev := (a ^ 20)⁻¹ * (N / D) with hdev
  have dev0 : 0 < dev := mul_pos (inv_pos.2 (pow_pos a0 _)) (div_pos NR D0)
  have devN : dev ≤ N := by
    have h1 : (a ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ a1)
    have h2 : (N : ℝ) / D ≤ N := div_le_self NR.le D1
    exact (mul_le_of_le_one_left (div_nonneg NR.le D0.le) h1).trans h2
  set lam := dev / (4 * N) with hlam
  have lam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (by positivity)]; linarith
  have h := chernoff (N := N) y0 E (q := D⁻¹) (Δ := 8 * K * rho a) (lam := lam) (dev := dev)
    (inv_nonneg.2 D0.le) q1 (div_nonneg dev0.le (by positivity)) lam1 hp
  rw [← div_eq_mul_inv] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 ?_) zero_le_two) (pow_nonneg (sum_nonneg fun σ _ =>
      prod_nonneg fun i _ => y0 _) _))
  have D4 : D ≤ (4 * a) ^ 2 := D2.trans (pow_le_pow_left₀ k0.le K4 2)
  have small : 32 * (N : ℝ) * K * rho a ≤ dev := by
    have h1 : 32 * (K : ℝ) * D * rho a * a ^ 20 ≤ 1 := by
      have h2 : (K : ℝ) * D ≤ (4 * a) * (4 * a) ^ 2 := mul_le_mul K4 D4 D0.le (by positivity)
      have h3 : (2048 : ℝ) ≤ a ^ 57 :=
        le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
      have e : rho a * a ^ 20 = (a ^ 60)⁻¹ := by
        unfold rho; field_simp
      have : 32 * (K : ℝ) * D * rho a * a ^ 20 = 32 * ((K : ℝ) * D) * (a ^ 60)⁻¹ := by
        rw [← e]; ring
      rw [this, ← div_eq_mul_inv, div_le_one (pow_pos a0 _)]
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg a0.le 3)
      rw [← pow_add] at h4
      calc 32 * ((K : ℝ) * D) ≤ 32 * ((4 * a) * (4 * a) ^ 2) := by linarith
        _ = 2048 * a ^ 3 := by ring
        _ ≤ a ^ (57 + 3) := h4
    have e : dev = (N : ℝ) / (a ^ 20 * D) := by
      rw [hdev]; field_simp
    rw [e, le_div_iff₀ (mul_pos (pow_pos a0 _) D0)]
    have := mul_le_mul_of_nonneg_left h1 NR.le
    nlinarith
  have expo : -(lam * dev) + N * (lam * (8 * K * rho a) + lam ^ 2) ≤ -(dev ^ 2 / (8 * N)) := by
    have e : -(lam * dev) + N * (lam * (8 * K * rho a) + lam ^ 2) =
        -(3 * dev ^ 2 / (16 * N)) + 2 * dev * K * rho a := by
      rw [hlam]; field_simp; ring
    have s : 2 * dev * K * rho a ≤ dev ^ 2 / (16 * N) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left small dev0.le
      nlinarith
    have : -(3 * dev ^ 2 / (16 * N)) + dev ^ 2 / (16 * N) = -(dev ^ 2 / (8 * N)) := by ring
    linarith
  refine expo.trans (neg_le_neg ?_)
  have big : a ^ 150 ≤ dev ^ 2 / (8 * N) := by
    have e : dev ^ 2 / (8 * N) = a ^ 160 / (8 * D ^ 2) := by
      rw [hdev, R.eqN]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : D ^ 2 ≤ ((4 * a) ^ 2) ^ 2 := pow_le_pow_left₀ D0.le D4 2
    have h2 : (2048 : ℝ) ≤ a ^ 6 :=
      le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg a0.le 154)
    rw [← pow_add] at h3
    calc a ^ 150 * (8 * D ^ 2) ≤ a ^ 150 * (8 * ((4 * a) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg a0.le _)
      _ = a ^ 154 * 2048 := by ring
      _ ≤ a ^ (154 + 6) := h3
  exact big

lemma Aex_near2 (R : Regime N k a) {y : Mat (k * 2)} (hy : ∀ p, |y p - 1| ≤ rho a)
    (hC : (N : ℝ) ^ (-(1 / 10 : ℝ)) = (a ^ 20)⁻¹) :
    Aex 1 N (k * 2) y ≤ 4 * ((k * 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(a ^ 150)) * per y ^ N := by
  have a0 := R.a0
  have K6 := K_ge R
  have ev := fun (E : Finset (Perm (Fin (k * 2)))) (D : ℝ) => event2 R hy E (D := D)
  have k3 := R.k3
  obtain ⟨K, hK⟩ : ∃ K, K = k * 2 := ⟨_, rfl⟩
  revert y
  rw [← hK] at K6 ⊢
  intro y hy ev
  have K2 : 2 ≤ K := by omega
  have y0 : ∀ p, 0 ≤ y p := by
    intro p
    have h1 := (abs_le.1 (hy p)).1
    have h2 : rho a ≤ 1 := by
      unfold rho
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_trans (by norm_num) R.big))
    linarith
  have P0 : ∀ π : Fin N → Perm (Fin K), 0 ≤ ∏ v, tp y (π v) :=
    fun π => prod_nonneg fun v _ => prod_nonneg fun i _ => y0 _
  set B := 2 * Real.exp (-(a ^ 150)) * per y ^ N with hB
  have B0 : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _))
    (pow_nonneg (sum_nonneg fun σ _ => prod_nonneg fun i _ => y0 _) _)
  set S := (univ : Finset ((Fin K × Fin K) × (Fin K × Fin K))).filter
    fun s => s.1.1 ≠ s.1.2 ∧ s.2.1 ≠ s.2.2 with hS
  set d1 : ℝ := (N : ℝ) / K with hd1
  set d2 : ℝ := (N : ℝ) / (K * (K - 1)) with hd2
  set P1 : Fin K × Fin K → (Fin N → Perm (Fin K)) → Prop := fun c π =>
    (a ^ 20)⁻¹ * d1 < |((cell π c.1 c.2).card : ℝ) - d1| with hP1
  set P2 : (Fin K × Fin K) × (Fin K × Fin K) → (Fin N → Perm (Fin K)) → Prop := fun s π =>
    (a ^ 20)⁻¹ * d2 < |((cell π s.1.1 s.2.1 ∩ cell π s.1.2 s.2.2).card : ℝ) - d2| with hP2
  have union : Aex 1 N K y ≤
      ∑ c : Fin K × Fin K, ∑ π ∈ univ.filter (P1 c), ∏ v, tp y (π v) +
      ∑ s ∈ S, ∑ π ∈ univ.filter (P2 s), ∏ v, tp y (π v) := by
    unfold Aex
    rw [sum_filter]
    simp only [sum_filter (s := (univ : Finset (Fin N → Perm (Fin K))))]
    rw [sum_comm, sum_comm (s := S), ← sum_add_distrib]
    refine sum_le_sum fun π _ => ?_
    have n1 : ∀ c, 0 ≤ if P1 c π then ∏ v, tp y (π v) else 0 := fun c => by
      split_ifs; exacts [P0 π, le_rfl]
    have n2 : ∀ s, 0 ≤ if P2 s π then ∏ v, tp y (π v) else 0 := fun s => by
      split_ifs; exacts [P0 π, le_rfl]
    have N1 := sum_nonneg (s := univ) fun c _ => n1 c
    have N2 := sum_nonneg (s := S) fun s _ => n2 s
    split_ifs with h
    swap
    · exact add_nonneg N1 N2
    rcases h with ⟨i, j, h⟩ | ⟨i, i', j, j', hi, hj, h⟩
    · rw [one_mul, hC] at h
      have : (∏ v, tp y (π v)) ≤ ∑ c, if P1 c π then ∏ v, tp y (π v) else 0 := by
        refine le_trans (le_of_eq ?_) (single_le_sum (fun c _ => n1 c) (mem_univ (i, j)))
        exact (ite_eq_left h).symm
      linarith
    · rw [one_mul, hC] at h
      have : (∏ v, tp y (π v)) ≤ ∑ s ∈ S, if P2 s π then ∏ v, tp y (π v) else 0 := by
        have mem : ((i, i'), (j, j')) ∈ S := mem_filter.2 ⟨mem_univ _, hi, hj⟩
        refine le_trans (le_of_eq ?_) (single_le_sum (fun s _ => n2 s) mem)
        exact (ite_eq_left h).symm
      linarith
  have e1 : ∀ c : Fin K × Fin K, ∑ π ∈ univ.filter (P1 c), ∏ v, tp y (π v) ≤ B := by
    rintro ⟨i, j⟩
    have card : ((univ.filter fun σ : Perm (Fin K) => σ i = j).card : ℝ) = (K : ℝ)⁻¹ * K ! := by
      rw [eq_inv_mul_iff_mul_eq₀ (by positivity), mul_comm]
      exact_mod_cast card_one_value i j
    have h := ev (univ.filter fun σ : Perm (Fin K) => σ i = j) K (by linarith)
      (le_self_pow₀ (by linarith) two_ne_zero) card
    refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) h
    refine filter_congr fun π _ => ?_
    have : (univ.filter fun v => π v ∈ univ.filter fun σ : Perm (Fin K) => σ i = j) =
        cell π i j := by
      unfold cell; exact filter_congr fun v _ => by simp
    rw [this]
  have e2 : ∀ s ∈ S, ∑ π ∈ univ.filter (P2 s), ∏ v, tp y (π v) ≤ B := by
    rintro ⟨⟨i, i'⟩, ⟨j, j'⟩⟩ hs
    obtain ⟨-, hi, hj⟩ := mem_filter.1 hs
    have k1 : (0 : ℝ) < K - 1 := by linarith
    have card : ((univ.filter fun σ : Perm (Fin K) => σ i = j ∧ σ i' = j').card : ℝ) =
        ((K : ℝ) * (K - 1))⁻¹ * K ! := by
      rw [eq_inv_mul_iff_mul_eq₀ (mul_pos (by positivity) k1).ne', mul_comm]
      have h1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [← h1]
      exact_mod_cast card_two_values hi hj
    have h := ev (univ.filter fun σ : Perm (Fin K) => σ i = j ∧ σ i' = j') ((K : ℝ) * (K - 1))
      (by nlinarith) (by nlinarith) card
    refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) h
    refine filter_congr fun π _ => ?_
    have : (univ.filter fun v => π v ∈
          univ.filter fun σ : Perm (Fin K) => σ i = j ∧ σ i' = j') =
        cell π i j ∩ cell π i' j' := by
      unfold cell
      rw [← filter_and]
      exact filter_congr fun v _ => by simp
    rw [this]
  have cS : (S.card : ℝ) ≤ (K : ℝ) ^ 4 := by
    have := card_filter_le (univ : Finset ((Fin K × Fin K) × (Fin K × Fin K)))
      (fun s => s.1.1 ≠ s.1.2 ∧ s.2.1 ≠ s.2.2)
    rw [← hS, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
    have h : S.card ≤ K ^ 4 := this.trans_eq (by ring)
    exact_mod_cast h
  have s1 := sum_le_sum (s := univ) fun c _ => e1 c
  have s2 := sum_le_sum e2
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at s1
  rw [sum_const, nsmul_eq_mul] at s2
  have h2 : (K : ℝ) ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h2 B0
  have h4 := mul_le_mul_of_nonneg_right cS B0
  have e : 4 * (K : ℝ) ^ 4 * Real.exp (-(a ^ 150)) * per y ^ N = 2 * ((K : ℝ) ^ 4 * B) := by
    rw [hB]; ring
  rw [e]
  push_cast at s1
  rw [← pow_two] at s1
  linarith

/-! ## The exceptional integrand -/

/-- The atypical part of `Φ₂(x)^N`. -/
def Aat (N k : ℕ) (x : Mat k) : ℝ := ∑ A ∈ (profiles N k).filter (Atypical 1), ∏ v, tm x (A v)

lemma tm_nonneg {x : Mat k} (hx : ∀ p, 0 ≤ x p) (A : Fin k → Fin k → Fin 3) : 0 ≤ tm x A :=
  prod_nonneg fun p _ => mul_nonneg (by positivity) (pow_nonneg (hx p) _)

lemma Aat_nonneg {x : Mat k} (hx : ∀ p, 0 ≤ x p) : 0 ≤ Aat N k x :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => tm_nonneg hx _

lemma Aat_le_all {x : Mat k} (hx : ∀ p, 0 ≤ x p) : Aat N k x ≤ (((4 : ℝ) ^ k)⁻¹ * per (dbl x)) ^ N := by
  rw [← sum_profiles_all]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => prod_nonneg fun _ _ => tm_nonneg hx _

lemma Aat_le_Aex (hk : 3 ≤ k) {x : Mat k} (hx : ∀ p, 0 ≤ x p) :
    Aat N k x ≤ (((4 : ℝ) ^ k)⁻¹) ^ N * Aex 1 N (k * 2) (dbl x) := by
  unfold Aat Aex
  rw [sum_profiles]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun _ _ _ =>
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => hx _
  exact mem_filter.2 ⟨mem_univ _, atypical_lift hk P (mem_filter.1 hP).2⟩

lemma continuous_tm (A : Fin k → Fin k → Fin 3) : Continuous fun x : Mat k => tm x A :=
  continuous_finsetProd _ fun p _ => continuous_const.mul ((continuous_apply p).pow _)

lemma continuous_Aat : Continuous (Aat N k) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun _ _ => continuous_tm _

lemma continuous_absM : Continuous fun x : Mat k => fun p => |x p| :=
  continuous_pi fun p => (continuous_apply p).abs

/-- The exceptional integrand. -/
def wA2 (N : ℕ) (x : Mat k) : ℝ :=
  Aat N k (fun p => |x p|) / (((k * 2)! : ℝ) / 4 ^ k) ^ N * Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / k))

lemma fac_pos (k : ℕ) : (0 : ℝ) < ((k * 2)! : ℝ) / 4 ^ k :=
  div_pos (by exact_mod_cast Nat.factorial_pos _) (by positivity)

/-- A bound of `Aat` gives a bound of `wA2`. -/
lemma wA2_le_of (hk : 0 < k) {x : Mat k} {δ : ℝ}
    (h : Aat N k (fun p => |x p|) ≤ δ * (((4 : ℝ) ^ k)⁻¹ * per (dbl fun p => |x p|)) ^ N) :
    wA2 N x ≤ δ * w2 N (fun p => |x p|) := by
  have P0 := pow_pos (fac_pos k) N
  have w := phi_wt hk N (fun p => |x p|)
  rw [sq_abs'] at w
  unfold wA2
  rw [div_mul_eq_mul_div, div_le_iff₀ P0]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, w]
  ring

lemma wA2_le (hk : 0 < k) (x : Mat k) : wA2 N x ≤ w2 N (fun p => |x p|) := by
  have h := wA2_le_of (N := N) hk (x := x) (δ := 1) (by rw [one_mul]; exact Aat_le_all fun p => abs_nonneg _)
  rwa [one_mul] at h

lemma wA2_nonneg (x : Mat k) : 0 ≤ wA2 N x :=
  mul_nonneg (div_nonneg (Aat_nonneg fun p => abs_nonneg _) (pow_pos (fac_pos k) N).le) (Real.exp_nonneg _)

lemma integrable_w2_abs (hN0 : 0 < N) (hk : 0 < k) : Integrable (fun x : Mat k => w2 N (fun p => |x p|)) := by
  have wi := integrable_w2 (N := N) (k := k) hN0 hk
  have h : Integrable (fun x : Mat k => ∑ σ : Fin k × Fin k → Bool, |w2 N (sg σ * x)|) :=
    integrable_finsetSum _ fun σ _ => ((measurePreserving_flip σ).integrable_comp_of_integrable wi).abs
  refine h.mono' ((continuous_w2.comp continuous_absM).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_eq_flip]
  exact single_le_sum (f := fun σ => |w2 N (sg σ * x)|) (fun σ _ => abs_nonneg _) (mem_univ _)

lemma integrable_wA2 (hN0 : 0 < N) (hk : 0 < k) : Integrable (wA2 (k := k) N) := by
  refine (integrable_w2_abs (k := k) hN0 hk).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (((continuous_Aat.comp continuous_absM).div_const _).mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_sq.sub continuous_const).div_const _)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (wA2_nonneg x)]
    exact wA2_le hk x

/-! ## Integration -/

lemma integral_wA2_le (R : Regime N k a) (hC : (N : ℝ) ^ (-(1 / 10 : ℝ)) = (a ^ 20)⁻¹) :
    ∫ x : Mat k, wA2 N x ≤
      4 * ((k * 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(a ^ 150)) * 2 ^ (k * k) * (∫ x in box1 k (rho a), w2 N x) +
        restE N k (rho a) := by
  have a0 := R.a0
  have k3 := R.k3
  have k0 : 0 < k := by omega
  have ρ0 := R.rho0
  have ρ1 : rho a ≤ 1 := by
    unfold rho
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_trans (by norm_num) R.big))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 4 * ((k * 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(a ^ 150)) := ⟨_, rfl⟩
  rw [← hδ]
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  set near : Set (Mat k) := ⋃ σ ∈ (univ : Finset (Fin k × Fin k → Bool)), box (rho a) σ
    with hnear
  have ms : MeasurableSet near :=
    Finset.measurableSet_biUnion _ fun σ _ => measurableSet_box _ σ
  have wAi := integrable_wA2 (N := N) (k := k) R.N0 k0
  have wai := integrable_w2_abs (N := N) (k := k) R.N0 k0
  have ri := integrable_dom2 (N := N) (k := k) k0 (rho a)
  have near_y : ∀ x ∈ near, ∀ p, |(|x p|) - 1| ≤ rho a := by
    intro x hx p
    obtain ⟨σ, _, hσ⟩ := Set.mem_iUnion₂.1 hx
    have h1 : (x p - sg σ p) ^ 2 < rho a ^ 2 :=
      lt_of_le_of_lt (single_le_sum (f := fun p => (x - sg σ) p ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ p)) hσ
    have h2 := (abs_lt_of_sq_lt_sq h1 ρ0.le).le
    refine le_trans ?_ h2
    have := abs_abs_sub_abs_le_abs_sub (x p) (sg σ p)
    rwa [abs_sg] at this
  have far : ∀ x ∈ nearᶜ, rho a ^ 2 ≤ sq ((fun p => |x p|) - 1) := by
    intro x hx
    by_contra c
    rw [not_le] at c
    set σ : Fin k × Fin k → Bool := fun p => decide (0 < x p) with hσ
    refine hx (Set.mem_iUnion₂.2 ⟨σ, mem_univ _, ?_⟩)
    have h := sq_flip σ (fun p => |x p|)
    have e : sg σ * (fun p => |x p|) = x := by
      rw [abs_eq_flip x]; exact (flipE σ).left_inv x
    rw [e] at h
    change sq (x - sg σ) < rho a ^ 2
    rw [h]; exact c
  have hn : ∫ x in near, wA2 N x ≤ δ * 2 ^ (k * k) * ∫ x in box1 k (rho a), w2 N x := by
    have h1 : ∫ x in near, wA2 N x ≤ ∫ x in near, δ * w2 N (fun p => |x p|) := by
      refine setIntegral_mono_on wAi.integrableOn (wai.const_mul _).integrableOn ms
        fun x hx => ?_
      refine wA2_le_of k0 ?_
      have h := Aex_near2 (N := N) R (y := dbl fun p => |x p|) (fun p => near_y x hx _) hC
      rw [← hδ] at h
      refine (Aat_le_Aex k3 fun p => abs_nonneg _).trans
        ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
      rw [mul_pow]; ring
    have h2 : ∫ x in near, w2 N (fun p => |x p|) =
        2 ^ (k * k) * ∫ x in box1 k (rho a), w2 N x := by
      rw [hnear, integral_biUnion_finset univ (fun σ _ => measurableSet_box _ σ)
        (fun σ _ τ _ h => box_disjoint ρ1 ρ0.le h) (fun σ _ => wai.integrableOn),
        sum_congr rfl fun σ _ => setIntegral_box ρ1 ρ0.le σ (w2 N), sum_const, card_univ,
        Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      ring
    refine h1.trans (le_of_eq ?_)
    rw [integral_const_mul, h2, ← mul_assoc]
  have hf : ∫ x in nearᶜ, wA2 N x ≤ restE N k (rho a) := by
    rw [← integral_dom2 (k := k) (N := N) k0 (rho a)]
    refine le_trans (setIntegral_mono_on wAi.integrableOn ri.integrableOn ms.compl fun x hx => ?_)
      (setIntegral_le_integral ri (Eventually.of_forall fun x => dom2_nonneg _ x))
    have y0 : ∀ p : Fin (k * 2) × Fin (k * 2), 0 ≤ dbl (fun p => |x p|) p := fun p => abs_nonneg _
    have p0 : 0 ≤ per (dbl fun p => |x p|) := per_dbl_nonneg fun p => abs_nonneg _
    have K3 : 3 ≤ k * 2 := by omega
    have f2 : (2 * rho a) ^ 2 ≤ sq (dbl (fun p => |x p|) - 1) := by
      have h := far x hx
      rw [← dbl_one, sq_dbl_sub]
      linarith
    have h1 := per_le_far K3 y0 (show 0 < 2 * rho a by positivity) (small2 R) f2
    have h2 := per_le_quarter K3 y0
    have e : dom2 N k (rho a) x = restDom N (k * 2) (2 * rho a) (dbl fun p => |x p|) := by
      unfold dom2 restDom; rw [sq_dbl, sq_dbl, sq_abs']
    rw [e]
    refine (wA2_le k0 x).trans ((le_abs_self _).trans (abs_wt_le_restDom K3 R.N0 ?_ ?_))
    · rw [abs_of_nonneg p0]; exact h1
    · rw [abs_of_nonneg p0]; exact h2
  rw [← integral_add_compl ms wAi]
  exact add_le_add hn hf

lemma tm_smul {A : Fin k → Fin k → Fin 3} (hA : A ∈ degMats k) (c : ℝ) (x : Mat k) :
    tm (c • x) A = c ^ (k * 2) * tm x A := by
  obtain ⟨-, h1, -⟩ := mem_filter.1 hA
  have e : ∑ p : Fin k × Fin k, (A p.1 p.2).val = k * 2 := by
    rw [Fintype.sum_prod_type, sum_congr rfl fun i _ => h1 i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  unfold tm
  rw [← e, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  ring

lemma sum_gaussW_le2 (hN0 : 0 < N) (hk : 0 < k) (J0 : 0 < ∫ x : Mat k, w2 N x) :
    ∑ A ∈ (profiles N k).filter (Atypical 1), gaussW A ≤
      Ik N k * ((∫ x : Mat k, wA2 N x) / ∫ x : Mat k, w2 N x) := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have F0 := pow_pos (fac_pos k) N
  have s1 : 0 < Real.sqrt (2 * Real.pi) ^ (k * k) := by
    have := Real.pi_pos
    exact pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have I := Ik_eq2 (k := k) hN0 hk
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (2 * N / k) ^ (k * (2 * N) + k * k) * Real.exp (-((N : ℝ) * k)) := ⟨_, rfl⟩
  have gwpos : ∀ x : Mat k, 0 ≤ gw x := fun x => Real.exp_nonneg _
  have e1 : Real.sqrt (2 * Real.pi) ^ (k * k) * ∑ A ∈ (profiles N k).filter (Atypical 1), gaussW A =
      ∫ x : Mat k, Aat N k x * gw x := by
    unfold Aat
    simp only [sum_mul]
    rw [integral_finsetSum _ fun A _ => integrable_prod_tm A, mul_sum]
    exact sum_congr rfl fun A _ => (integral_prod_tm A).symm
  have homog : ∀ (t : ℝ) (x : Mat k), Aat N k (fun p => |(t • x) p|) =
      t ^ (k * (2 * N)) * Aat N k (fun p => |x p|) := by
    intro t x
    have e : (fun p => |(t • x) p|) = |t| • fun p => |x p| := by
      funext p; simp [abs_mul]
    have ev : Even (k * (2 * N)) := (even_two_mul N).mul_left k
    rw [e, ← ev.pow_abs]
    unfold Aat
    rw [mul_sum]
    refine sum_congr rfl fun A hA => ?_
    have h3 := Fintype.mem_piFinset.1 (mem_filter.1 hA).1
    rw [prod_congr rfl fun v _ => tm_smul (h3 v) _ _, prod_mul_distrib, Fin.prod_const, ← pow_mul, mul_assoc]
  have scale := scale2 hN0 hk (fun x => Aat N k (fun p => |x p|)) fun t x => homog t x
  have absle : ∀ x : Mat k, |Aat N k x| ≤ Aat N k (fun p => |x p|) := by
    intro x
    unfold Aat
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun A _ => ?_)
    rw [abs_prod]
    refine prod_congr rfl fun v _ => ?_
    unfold tm
    rw [abs_prod]
    refine prod_congr rfl fun p _ => ?_
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ (((A v p.1 p.2).val ! : ℝ))⁻¹)]
  have i2 : Integrable (fun x : Mat k => Aat N k (fun p => |x p|) * gw x) := by
    have h : Integrable (fun x : Mat k => ∑ A ∈ (profiles N k).filter (Atypical 1), |(∏ v, tm x (A v)) * gw x|) :=
      integrable_finsetSum _ fun A _ => (integrable_prod_tm A).abs
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    unfold Aat
    rw [sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [abs_mul, abs_of_nonneg (gwpos x), abs_prod]
    congr 1
    refine prod_congr rfl fun v _ => ?_
    unfold tm
    rw [abs_prod]
    refine prod_congr rfl fun p _ => ?_
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ (((A v p.1 p.2).val ! : ℝ))⁻¹)]
  have le : ∫ x : Mat k, Aat N k x * gw x ≤ ∫ x : Mat k, Aat N k (fun p => |x p|) * gw x := by
    have i1 : Integrable (fun x : Mat k => Aat N k x * gw x) := by
      unfold Aat
      simp only [sum_mul]
      exact integrable_finsetSum _ fun A _ => integrable_prod_tm A
    exact integral_mono i1 i2 fun x =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (absle x)) (gwpos x)
  have e2 : ∫ x : Mat k, Aat N k (fun p => |x p|) * Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / k)) =
      (((k * 2)! : ℝ) / 4 ^ k) ^ N * ∫ x : Mat k, wA2 N x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold wA2
    dsimp only
    rw [← mul_assoc, mul_div_cancel₀ _ F0.ne']
  rw [← hc] at I scale
  rw [e2] at scale
  have A := e1.le.trans (le.trans_eq scale)
  have B : Real.sqrt (2 * Real.pi) ^ (k * k) *
      (Ik N k * ((∫ x : Mat k, wA2 N x) / ∫ x : Mat k, w2 N x)) =
      c * ((((k * 2)! : ℝ) / 4 ^ k) ^ N * ∫ x : Mat k, wA2 N x) := by
    rw [← mul_assoc, I]
    field_simp
  rw [← B] at A
  exact le_of_mul_le_mul_left A s1

end

end TwoFactorizations.Gauss
