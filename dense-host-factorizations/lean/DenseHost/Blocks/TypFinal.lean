module

public import DenseHost.Blocks.TypConc

@[expose] public section

/-!
# `StepTyp`, part 4: counts, Lam, and the conclusion
-/

namespace DenseHost.Blocks

open Finset Equiv MeasureTheory Filter OneFactorizations OneFactorizations.Common OneFactorizations.Sequential
open OneFactorizations.GaussEstimate
open scoped Nat Topology Classical

noncomputable section

variable {N k : ℕ}

/-! ## The ratio of integrals -/

lemma ratio_le (S : Finset (Fin N → Perm (Fin k))) {m : ℕ} (hkm : k = m + 1) (hm : 2 ≤ m) (hN : Even N)
    (hN2 : 2 ≤ N) {ρ P : ℝ} (hρ : 0 < ρ) (hP : 0 ≤ P) (hsmall : 81920 * (k : ℝ) ^ 3 * ρ ≤ 1)
    (hbig : (k : ℝ) ^ 2 + 1 ≤ N * ρ ^ 2 / (8 * k))
    (hev : ∀ y : Mat k, (∀ p, 0 ≤ y p) → (∀ p, |y p - 1| ≤ ρ) → Aex' S y ≤ P * per y ^ N) :
    ∑ π ∈ S, gaussW π ≤ Ik N k *
      (2 ^ (k * k) * P + 2 * (2 * k * N : ℝ) ^ (k * k) * Real.exp (k / 2 - N * ρ ^ 2 / (1024 * k))) := by
  have hN0 : 0 < N := by omega
  have NR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have k3 : 3 ≤ k := by omega
  have k0 : 0 < k := by omega
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast k3
  have h640 : 640 * (k : ℝ) ^ 3 * ρ ≤ 1 := by
    refine le_trans ?_ hsmall
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hρ.le
  have ρ1 : ρ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 640 * (k : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    exact (le_mul_of_one_le_left hρ.le h1).trans h640
  refine (sum_gaussW_le_gen S hN hN0 k0).trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun π _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split_ifs <;> positivity))
  set near : Set (Mat k) := ⋃ σ ∈ (univ : Finset (Fin k × Fin k → Bool)), GaussEstimate.box ρ σ with hnear
  have ms : MeasurableSet near := Finset.measurableSet_biUnion _ fun σ _ => measurableSet_box _ σ
  have wAi := integrable_wS (k := k) S hN hN0 k0
  have wai := integrable_wt_abs (k := k) hN hN0 k0
  have wi := integrable_wt (k := k) hN hN0 k0
  have ri := integrable_restDom (N := N) (k := k) k0 ρ
  have near_y : ∀ x ∈ near, ∀ p, |(|x p|) - 1| ≤ ρ := by
    intro x hx p
    obtain ⟨σ, _, hσ⟩ := Set.mem_iUnion₂.1 hx
    have h1 : (x p - sg σ p) ^ 2 < ρ ^ 2 :=
      lt_of_le_of_lt (single_le_sum (f := fun p => (x - sg σ) p ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ p)) hσ
    have h2 := (abs_lt_of_sq_lt_sq h1 hρ.le).le
    refine le_trans ?_ h2
    have := abs_abs_sub_abs_le_abs_sub (x p) (sg σ p)
    rwa [abs_sg] at this
  have far : ∀ x ∈ nearᶜ, ρ ^ 2 ≤ GaussEstimate.sq ((fun p => |x p|) - 1) := by
    intro x hx
    by_contra c
    rw [not_le] at c
    set σ : Fin k × Fin k → Bool := fun p => decide (0 < x p) with hσ
    refine hx (Set.mem_iUnion₂.2 ⟨σ, mem_univ _, ?_⟩)
    have h := sq_flip σ (fun p => |x p|)
    have e : sg σ * (fun p => |x p|) = x := by
      rw [abs_eq_flip x]; exact (flipE σ).left_inv x
    rw [e] at h
    change GaussEstimate.sq (x - sg σ) < ρ ^ 2
    rw [h]; exact c
  set J := ∫ x : Mat k, GaussEstimate.wt N x with hJ
  have hn : ∫ x in near, wS S x ≤ P * 2 ^ (k * k) * J := by
    have h1 : ∫ x in near, wS S x ≤ ∫ x in near, P * GaussEstimate.wt N (fun p => |x p|) := by
      refine setIntegral_mono_on wAi.integrableOn (wai.const_mul _).integrableOn ms fun x hx => ?_
      have h := hev (fun p => |x p|) (fun p => abs_nonneg _) (near_y x hx)
      have F0 : (0 : ℝ) < (k ! : ℝ) ^ N := by
        have : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
        positivity
      unfold wS GaussEstimate.wt
      rw [sq_abs', div_pow, ← mul_assoc, mul_div_assoc' P]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h F0.le) (Real.exp_nonneg _)
    have h2 : ∫ x in near, GaussEstimate.wt N (fun p => |x p|) =
        2 ^ (k * k) * ∫ x in box1 k ρ, GaussEstimate.wt N x := by
      rw [hnear, integral_biUnion_finset univ (fun σ _ => measurableSet_box _ σ)
        (fun σ _ τ _ h => box_disjoint ρ1 hρ.le h) (fun σ _ => wai.integrableOn),
        sum_congr rfl fun σ _ => setIntegral_box ρ1 hρ.le σ (GaussEstimate.wt N), sum_const, card_univ,
        Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      ring
    have h3 : ∫ x in box1 k ρ, GaussEstimate.wt N x ≤ J :=
      setIntegral_le_integral wi (Eventually.of_forall fun x => wt_nonneg hN x)
    refine h1.trans ?_
    rw [integral_const_mul, h2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hP (by positivity))
  set RD : ℝ := Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (256 * k)) + k / 2) *
    Real.sqrt (4 * Real.pi * k) ^ (k * k) with hRD
  have hf : ∫ x in nearᶜ, wS S x ≤ RD := by
    rw [hRD, ← integral_restDom (k := k) (N := N) ρ]
    refine le_trans (setIntegral_mono_on wAi.integrableOn ri.integrableOn ms.compl fun x hx => ?_)
      (setIntegral_le_integral ri (Eventually.of_forall fun x =>
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
    have y0 : ∀ p : Fin k × Fin k, 0 ≤ |x p| := fun p => abs_nonneg _
    have p0 : 0 ≤ per (fun p => |x p|) := sum_nonneg fun σ _ => prod_nonneg fun i _ => abs_nonneg _
    have h1 := per_le_far k3 y0 hρ h640 (far x hx)
    have h2 := per_le_quarter k3 y0
    have e : restDom N k ρ x = restDom N k ρ (fun p => |x p|) := by
      unfold restDom; rw [sq_abs']
    rw [e]
    refine (wS_le S x).trans (wt_le_restDom k3 hN hN0 ?_ ?_)
    · rw [abs_of_nonneg p0]; exact h1
    · rw [abs_of_nonneg p0]; exact h2
  -- lower bound for `J`
  set s : ℝ := Real.sqrt (2 * Real.pi / N) ^ (k * k) with hs
  have s0 : 0 < s := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have JB : Real.exp (-etaE N k ρ) / 2 * s ≤ J := by
    have h := (J_bounds (N := N) (m := m) hm hN hN0 hρ (by rw [← hkm]; exact h640)).1
    rw [← hkm] at h
    rw [hJ]
    refine le_trans ?_ h
    have hG : s ≤ Gc k (N / 2) := by
      have d0 := det_Tm_pos k3
      have d1 := det_Tm_le_one k3
      unfold Gc
      rw [show Real.pi / ((N : ℝ) / 2) = 2 * Real.pi / N by field_simp, ← hs]
      exact le_mul_of_one_le_left s0.le ((one_le_inv₀ d0).2 d1)
    have htail : tailE N k ρ ≤ 1 / 2 := by
      have hh2 : 1 / (2 * (k : ℝ)) ≤ hh k := by
        unfold GaussEstimate.hh
        rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      have h2 : Real.sqrt 2 ≤ Real.exp (1 / 2) := by
        rw [Real.exp_half]
        exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (1 : ℝ)])
      unfold tailE
      refine (mul_le_mul (Real.exp_le_exp.2 (show -((N : ℝ) / 2 / 2 * hh k * ρ ^ 2) ≤
        -(N * ρ ^ 2 / (8 * k)) from ?_)) (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 (k * k))
        (by positivity) (Real.exp_nonneg _)).trans ?_
      · have := mul_le_mul_of_nonneg_left hh2 (show (0 : ℝ) ≤ N / 4 * ρ ^ 2 by positivity)
        rw [neg_le_neg_iff]
        calc (N : ℝ) * ρ ^ 2 / (8 * k) = N / 4 * ρ ^ 2 * (1 / (2 * k)) := by ring
          _ ≤ N / 4 * ρ ^ 2 * hh k := this
          _ = N / 2 / 2 * hh k * ρ ^ 2 := by ring
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have h3 : -(N * ρ ^ 2 / (8 * k)) + ((k * k : ℕ) : ℝ) * (1 / 2) ≤ -1 := by
        push_cast
        nlinarith
      refine (Real.exp_le_exp.2 h3).trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (1 : ℝ) ≤ 2 ^ (2 * m + 1) := one_le_pow₀ one_le_two
    have h5 : s / 2 ≤ (1 - tailE N k ρ) * Gc k (N / 2) := by
      have := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - tailE N k ρ by linarith) hG s0.le (by linarith)
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg (-etaE N k ρ))
    refine le_trans (le_of_eq (by ring)) (h6.trans (le_mul_of_one_le_left ?_ h4))
    exact mul_nonneg (Real.exp_nonneg _) (le_trans (by positivity) h5)
  have J0 : 0 < J := lt_of_lt_of_le (by positivity) JB
  -- the far part relative to `J`
  have hfar : RD ≤ (2 * (2 * k * N : ℝ) ^ (k * k) * Real.exp (k / 2 - N * ρ ^ 2 / (1024 * k))) * J := by
    have hsq : Real.sqrt (4 * Real.pi * k) ^ (k * k) ≤ (2 * k * N : ℝ) ^ (k * k) * s := by
      rw [hs, ← mul_pow]
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _
      have h1 : (1 : ℝ) ≤ 2 * k * N := by nlinarith
      have e : Real.sqrt (4 * Real.pi * k) = Real.sqrt (2 * k * N) * Real.sqrt (2 * Real.pi / N) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (by positivity)]
      exact le_self_pow₀ h1 two_ne_zero
    have hexp : Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (256 * k)) + k / 2) ≤
        Real.exp (k / 2 - N * ρ ^ 2 / (1024 * k)) * Real.exp (-etaE N k ρ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : etaE N k ρ ≤ N * ρ ^ 2 / (2048 * k) := by
        unfold etaE
        have h2 : Real.sqrt k ≤ k := by
          rw [Real.sqrt_le_left (by positivity)]; exact le_self_pow₀ (by linarith) two_ne_zero
        have h3 : (Real.sqrt k * ρ) ^ 3 ≤ (k : ℝ) ^ 2 * ρ ^ 3 := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ.le _)
          rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg _), _root_.sq (k : ℝ)]
          exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        rw [le_div_iff₀ (by positivity)]
        have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ N * 40 * (2048 * k) by positivity)
        have h5 := mul_le_mul_of_nonneg_left hsmall (show (0 : ℝ) ≤ N * ρ ^ 2 by positivity)
        calc (N : ℝ) * (40 * (Real.sqrt k * ρ) ^ 3) * (2048 * k)
            = N * 40 * (2048 * k) * (Real.sqrt k * ρ) ^ 3 := by ring
          _ ≤ N * 40 * (2048 * k) * ((k : ℝ) ^ 2 * ρ ^ 3) := h4
          _ = N * ρ ^ 2 * (81920 * (k : ℝ) ^ 3 * ρ) := by ring
          _ ≤ N * ρ ^ 2 * 1 := h5
          _ = N * ρ ^ 2 := mul_one _
      have h6 : N * ρ ^ 2 / (512 * k) ≤ ((N : ℝ) - 1) * (ρ ^ 2 / (256 * k)) := by
        have := mul_le_mul_of_nonneg_right (show (N : ℝ) / 2 ≤ N - 1 by linarith)
          (show (0 : ℝ) ≤ ρ ^ 2 / (256 * k) by positivity)
        refine le_trans (le_of_eq (by ring)) this
      have e1 : (N : ℝ) * ρ ^ 2 / (512 * k) = 4 * (N * ρ ^ 2 / (2048 * k)) := by ring
      have e2 : (N : ℝ) * ρ ^ 2 / (1024 * k) = 2 * (N * ρ ^ 2 / (2048 * k)) := by ring
      have e3 : (0 : ℝ) ≤ N * ρ ^ 2 / (2048 * k) := by positivity
      rw [neg_mul]
      linarith
    rw [hRD]
    refine (mul_le_mul hexp hsq (by positivity) (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_left JB (show (0 : ℝ) ≤
      2 * (2 * k * N : ℝ) ^ (k * k) * Real.exp (k / 2 - N * ρ ^ 2 / (1024 * k)) by positivity)
    refine le_trans (le_of_eq ?_) this
    ring
  rw [div_le_iff₀ J0, ← integral_add_compl ms wAi]
  refine (add_le_add hn (hf.trans hfar)).trans (le_of_eq ?_)
  ring

/-! ## The events -/

/-- `σ a = l`. -/
def E1 (a l : Fin k) : Finset (Perm (Fin k)) := univ.filter fun σ => σ a = l

/-- `σ i = l` and `σ j = m`. -/
def E2 (i j l m : Fin k) : Finset (Perm (Fin k)) := univ.filter fun σ => σ i = l ∧ σ j = m

lemma card_E1 (a l : Fin k) : k * (E1 a l).card = k ! := by
  have h : ∀ l', (E1 a l').card = (E1 a l).card := by
    intro l'
    refine card_equiv (Equiv.mulLeft (swap l' l)) fun σ => ?_
    simp only [E1, mem_filter, mem_univ, true_and, coe_mulLeft, Perm.mul_apply]
    rw [swap_apply_eq_iff, swap_apply_right]
  have h1 := card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin k) => σ a) (s := univ) (t := univ)
    fun _ _ => mem_univ _
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  change k ! = ∑ l', (E1 a l').card at h1
  rw [h1, sum_congr rfl fun l' _ => h l', sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

lemma card_E2 {i j l m : Fin k} (hij : i ≠ j) (hlm : l ≠ m) : (k * k - k) * (E2 i j l m).card = k ! := by
  have h : ∀ x ∈ (univ : Finset (Fin k)).offDiag, (E2 i j x.1 x.2).card = (E2 i j l m).card := by
    rintro ⟨l', m'⟩ hx
    rw [mem_offDiag] at hx
    have hlm' : l' ≠ m' := hx.2.2
    obtain ⟨τ, h1, h2⟩ : ∃ τ : Perm (Fin k), τ l' = l ∧ τ m' = m := by
      refine ⟨swap (swap l' l m') m * swap l' l, ?_, ?_⟩
      · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne _ hlm]
        intro h
        have : swap l' l m' = l := h.symm
        rw [swap_apply_eq_iff, swap_apply_right] at this
        exact hlm' this.symm
      · rw [Perm.mul_apply, swap_apply_left]
    refine card_equiv (Equiv.mulLeft τ) fun σ => ?_
    simp only [E2, mem_filter, mem_univ, true_and, coe_mulLeft, Perm.mul_apply]
    constructor
    · rintro ⟨a, b⟩; rw [a, b]; exact ⟨h1, h2⟩
    · rintro ⟨a, b⟩; exact ⟨τ.injective (a.trans h1.symm), τ.injective (b.trans h2.symm)⟩
  have h1 := card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin k) => (σ i, σ j)) (s := univ)
    (t := (univ : Finset (Fin k)).offDiag) fun σ _ =>
    mem_offDiag.2 ⟨mem_univ _, mem_univ _, fun h => hij (σ.injective h)⟩
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  have h2 : ∀ x ∈ (univ : Finset (Fin k)).offDiag,
      (univ.filter fun σ : Perm (Fin k) => (σ i, σ j) = x).card = (E2 i j l m).card := by
    intro x hx
    rw [← h x hx]
    exact congrArg card (filter_congr fun σ _ => Prod.ext_iff)
  rw [h1, sum_congr rfl h2, sum_const, offDiag_card, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The events. -/
def Evs (k : ℕ) : Finset (Finset (Perm (Fin k))) :=
  (univ.image fun x : Fin k × Fin k => E1 x.1 x.2) ∪
    ((univ.filter fun x : (Fin k × Fin k) × (Fin k × Fin k) => x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2).image
      fun x => E2 x.1.1 x.1.2 x.2.1 x.2.2)

lemma card_Evs (hk : 1 ≤ k) : (Evs k).card ≤ 2 * k ^ 4 := by
  unfold Evs
  refine (card_union_le _ _).trans ?_
  have h1 : (univ.image fun x : Fin k × Fin k => E1 x.1 x.2).card ≤ k ^ 4 := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, ← _root_.sq]
    exact Nat.pow_le_pow_right hk (by norm_num)
  have h2 : ((univ.filter fun x : (Fin k × Fin k) × (Fin k × Fin k) => x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2).image
      fun x => E2 x.1.1 x.1.2 x.2.1 x.2.2).card ≤ k ^ 4 := by
    refine card_image_le.trans ((card_le_univ _).trans_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  omega

/-- The density of an event. -/
def qE (E : Finset (Perm (Fin k))) : ℝ := E.card / k !

lemma qE_E1 (a l : Fin k) : qE (E1 a l) = 1 / k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast a.pos
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  unfold qE
  rw [div_eq_div_iff F0.ne' k0.ne', one_mul, mul_comm]
  exact_mod_cast card_E1 a l

lemma qE_E2 {i j l m : Fin k} (hij : i ≠ j) (hlm : l ≠ m) : qE (E2 i j l m) = 1 / ((k : ℝ) * k - k) := by
  have k2 : 2 ≤ k := by
    have h1 := i.isLt
    have h2 := j.isLt
    have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  have kk : (0 : ℝ) < (k : ℝ) * k - k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast k2
    nlinarith
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h := card_E2 hij hlm
  unfold qE
  rw [div_eq_div_iff F0.ne' kk.ne', one_mul, mul_comm]
  have h' := congrArg (fun x : ℕ => (x : ℝ)) h
  simp only [Nat.cast_mul, Nat.cast_sub (Nat.le_mul_self k)] at h'
  exact h'

lemma qE_Evs {E : Finset (Perm (Fin k))} (hE : E ∈ Evs k) : 1 / (k : ℝ) ^ 2 ≤ qE E ∧ qE E ≤ 1 := by
  have h1 : qE E ≤ 1 := by
    have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    unfold qE
    rw [div_le_one F0]
    exact_mod_cast (card_le_univ E).trans_eq (by rw [Fintype.card_perm, Fintype.card_fin])
  refine ⟨?_, h1⟩
  rcases mem_union.1 hE with h | h
  · obtain ⟨⟨a, l⟩, _, rfl⟩ := mem_image.1 h
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast a.pos
    rw [qE_E1]
    exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ k1 two_ne_zero)
  · obtain ⟨⟨⟨i, j⟩, l, m⟩, hx, rfl⟩ := mem_image.1 h
    obtain ⟨hij, hlm⟩ := (mem_filter.1 hx).2
    have k2 : 2 ≤ k := by
      have h1 := i.isLt
      have h2 := j.isLt
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    have k2R : (2 : ℝ) ≤ k := by exact_mod_cast k2
    rw [qE_E2 hij hlm]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)

/-- The labellings for which the event `E` deviates on the vertex set `F`. -/
def bad (η : ℝ) (F : Finset (Fin N)) (E : Finset (Perm (Fin k))) : Finset (Fin N → Perm (Fin k)) :=
  univ.filter fun π => η * F.card * qE E < |((F.filter fun v => π v ∈ E).card : ℝ) - F.card * qE E|

lemma bad_le {y : Mat k} (y0 : ∀ p, 0 ≤ y p) {ρ η : ℝ} (hρ : 0 ≤ ρ) (hk : 1 ≤ k) (hkρ : (k : ℝ) * ρ ≤ 1 / 4)
    (hy : ∀ p, |y p - 1| ≤ ρ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hρη : 64 * (k : ℝ) ^ 3 * ρ ≤ η)
    (F : Finset (Fin N)) {E : Finset (Perm (Fin k))} (hE : E ∈ Evs k) :
    ∑ π ∈ bad η F E, ∏ v, tp y (π v) ≤
      2 * Real.exp (-(F.card * η ^ 2 / (8 * (k : ℝ) ^ 4))) * per y ^ N := by
  obtain ⟨q1, q2⟩ := qE_Evs hE
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set q := qE E with hq
  have q0 : 0 ≤ q := le_trans (by positivity) q1
  have hEc : (E.card : ℝ) = q * k ! := by
    have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    rw [hq, qE, div_mul_cancel₀ _ F0.ne']
  have hΔ := weights_near hρ hkρ hy hk E q0 q2 hEc
  set lam := η * q / 2 with hlam
  have l0 : 0 ≤ lam := by positivity
  have l1 : lam ≤ 1 := by
    have := mul_le_one₀ hη1 q0 q2
    rw [hlam]; linarith
  have h := chernoff_sub (N := N) y0 F E (q := q) (Δ := 8 * k * ρ) (lam := lam) (dev := η * F.card * q)
    q0 q2 l0 l1 hΔ
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
    (pow_nonneg (sum_nonneg fun σ _ => prod_nonneg fun i _ => y0 _) _))
  have small : 8 * (k : ℝ) * ρ ≤ η * q / 8 := by
    have h1 : η / (k : ℝ) ^ 2 ≤ η * q := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left q1 hη
    have h2 : 64 * (k : ℝ) * ρ ≤ η / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq (by ring)) hρη
    linarith
  have h3 : (η * q) ^ 2 ≥ η ^ 2 / (k : ℝ) ^ 4 := by
    have h4 : η / (k : ℝ) ^ 2 ≤ η * q := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left q1 hη
    have h5 := pow_le_pow_left₀ (div_nonneg hη (by positivity)) h4 2
    rw [div_pow, ← pow_mul] at h5
    exact h5
  have h6 : lam * (8 * k * ρ) ≤ (η * q) ^ 2 / 16 := by
    refine (mul_le_mul_of_nonneg_left small l0).trans (le_of_eq ?_)
    rw [hlam]; ring
  have F0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h6 F0
  have h8 := mul_le_mul_of_nonneg_left h3 F0
  have e1 : (F.card : ℝ) * η ^ 2 / (8 * (k : ℝ) ^ 4) = F.card * (η ^ 2 / (k : ℝ) ^ 4) / 8 := by ring
  have e2 : lam * (η * F.card * q) = F.card * (η * q) ^ 2 / 2 := by rw [hlam]; ring
  have e3 : lam ^ 2 = (η * q) ^ 2 / 4 := by rw [hlam]; ring
  have e4 : (0 : ℝ) ≤ F.card * (η * q) ^ 2 := by positivity
  rw [e1, e2, e3, mul_add]
  linarith

/-! ## Typical labellings -/

lemma typ_of_good (G : SimpleGraph (Fin N)) {g : ℕ} (hreg : IsRegular G g) (hN0 : 0 < N) (hg : 0 < g)
    (hk : 3 ≤ k) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 10) (σ : Fin N → Perm (Fin k))
    (H1 : ∀ a l : Fin k, |((univ.filter fun v => σ v ∈ E1 a l).card : ℝ) - N / k| ≤ η * (N / k))
    (H2 : ∀ (u : Fin N) (a l : Fin k),
      |(((univ.filter (G.Adj u)).filter fun v => σ v ∈ E1 a l).card : ℝ) - g / k| ≤ η * (g / k))
    (H3 : ∀ (u : Fin N) (i j l m : Fin k), i ≠ j → l ≠ m →
      |(((univ.filter (G.Adj u)).filter fun v => σ v ∈ E2 i j l m).card : ℝ) - g / ((k : ℝ) * k - k)| ≤
        η * (g / ((k : ℝ) * k - k))) :
    TypLab G ((g : ℝ) / N) (4 * η) (labP σ) ∧
      |Lam G ((g : ℝ) / N) (labP σ) - (k : ℝ) ^ 2 / (4 * ((g : ℝ) / N))| ≤ 8 * η * (k : ℝ) ^ 2 / ((g : ℝ) / N) := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have gR : (0 : ℝ) < g := by exact_mod_cast hg
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set p : ℝ := (g : ℝ) / N with hp
  have p0 : 0 < p := div_pos gR NR
  set c : ℝ := N / k with hc
  have c0 : 0 < c := div_pos NR (by linarith)
  have hMs : ∀ a : Pl N k, Ms (labP σ) a = (univ.filter fun v => σ v ∈ E1 a.2 (σ a.1 a.2)).card := by
    intro a
    have h : (univ.filter fun b : Pl N k => labP σ b = labP σ a) =
        (univ.filter fun v => σ v ∈ E1 a.2 (σ a.1 a.2)).image fun v => (v, a.2) := by
      ext ⟨v, i⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, E1, labP, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨v, h, rfl, rfl⟩
      · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨rfl, hw⟩
    have h2 := congrArg card h
    rw [card_image_of_injective _ fun u v h => (Prod.ext_iff.1 h).1] at h2
    unfold Ms
    convert h2
  have hdg : ∀ a : Pl N k, dg' G (labP σ) a =
      ((univ.filter (G.Adj a.1)).filter fun v => σ v ∈ E1 a.2 (σ a.1 a.2)).card := by
    intro a
    have h : (univ.filter fun b : Pl N k => LK G (labP σ) a b) =
        ((univ.filter (G.Adj a.1)).filter fun v => σ v ∈ E1 a.2 (σ a.1 a.2)).image fun v => (v, a.2) := by
      ext ⟨v, i⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, E1, labP, LK, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, h⟩, hadj⟩; exact ⟨v, ⟨hadj, h.symm⟩, rfl, rfl⟩
      · rintro ⟨w, ⟨hadj, hw⟩, rfl, rfl⟩; exact ⟨⟨rfl, hw.symm⟩, hadj⟩
    have h2 := congrArg card h
    rw [card_image_of_injective _ fun u v h => (Prod.ext_iff.1 h).1] at h2
    unfold dg'
    convert h2
  have Mb : ∀ a : Pl N k, (1 - η) * c ≤ Ms (labP σ) a ∧ (Ms (labP σ) a : ℝ) ≤ (1 + η) * c := by
    intro a
    have h := abs_le.1 (H1 a.2 (σ a.1 a.2))
    rw [hMs]
    constructor <;> linarith [h.1, h.2]
  have M0 : ∀ a : Pl N k, (0 : ℝ) < Ms (labP σ) a := fun a =>
    lt_of_lt_of_le (mul_pos (by linarith) c0) (Mb a).1
  refine ⟨fun a => ⟨?_, ?_⟩, ?_⟩
  · refine le_trans ?_ (Mb a).1
    rw [show (N : ℝ) / (2 * k) = 1 / 2 * c by rw [hc]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) c0.le
  · have h := abs_le.1 (H2 a.1 a.2 (σ a.1 a.2))
    rw [← hdg] at h
    have pc : p * c = g / k := by rw [hp, hc]; field_simp
    have h1 := mul_le_mul_of_nonneg_left (Mb a).1 p0.le
    have h2 := mul_le_mul_of_nonneg_left (Mb a).2 p0.le
    have e1 : p * ((1 - η) * c) = (1 - η) * (g / k) := by rw [← pc]; ring
    have e2 : p * ((1 + η) * c) = (1 + η) * (g / k) := by rw [← pc]; ring
    rw [e1] at h1
    rw [e2] at h2
    have d0 : (0 : ℝ) ≤ g / k := by positivity
    have h3 : 2 * η * (g / k) ≤ 4 * η * ((1 - η) * (g / k)) := by
      have := mul_nonneg (mul_nonneg hη d0) (show (0 : ℝ) ≤ 2 - 4 * η by linarith)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * η by linarith)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  -- `Lam`
  set d : ℝ := g / ((k : ℝ) * k - k) with hd
  have kk : (0 : ℝ) < (k : ℝ) * k - k := by nlinarith
  have d0 : 0 ≤ d := div_nonneg gR.le kk.le
  set T : Fin N → Fin k → Fin k → ℝ := fun v i j =>
    ((univ.filter (G.Adj v)).filter fun u => σ u ∈ E2 i j (σ v i) (σ v j)).card /
      (p ^ 2 * (Ms (labP σ) (v, i) * Ms (labP σ) (v, j))) with hT
  have eL : Lam G p (labP σ) = (∑ v, ∑ x ∈ (univ : Finset (Fin k)).offDiag, T v x.1 x.2) / 4 := by
    unfold Lam
    congr 1
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [show (univ : Finset (Fin k)).offDiag = (univ ×ˢ univ).filter fun x => x.1 ≠ x.2 from by
      ext x; simp [mem_offDiag], sum_filter, sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, sum_eq_single v]
    rotate_left
    · intro w _ hw
      refine sum_eq_zero fun j _ => sum_eq_zero fun a' _ => sum_eq_zero fun b' _ => if_neg fun h => hw h.2.1.symm
    · exact fun h => absurd (mem_univ _) h
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    split_ifs with hij
    swap
    · refine sum_eq_zero fun a' _ => sum_eq_zero fun b' _ => if_neg fun h => h.1 ?_
      rw [not_not.1 hij]
    have inner : ∀ a' b' : Pl N k, ((v, i) ≠ (v, j) ∧ (v, i).1 = (v, j).1 ∧ a' ≠ b' ∧ a'.1 = b'.1 ∧
        LK G (labP σ) (v, i) a' ∧ LK G (labP σ) (v, j) b') ↔
        (a' = (a'.1, i) ∧ b' = (a'.1, j)) ∧ G.Adj v a'.1 ∧ σ a'.1 ∈ E2 i j (σ v i) (σ v j) := by
      rintro ⟨u, i'⟩ ⟨u', j'⟩
      simp only [LK, labP, E2, mem_filter, mem_univ, true_and, Prod.mk.injEq, ne_eq]
      constructor
      · rintro ⟨-, -, h4, ⟨⟨h5, h1⟩, h2⟩, ⟨h6, h3⟩, -⟩
        subst h4 h5 h6
        exact ⟨⟨rfl, rfl, rfl⟩, h2, h1.symm, h3.symm⟩
      · rintro ⟨⟨h5, h4, h6⟩, h2, h1, h3⟩
        subst h4 h5 h6
        exact ⟨hij, fun h => hij h.2, rfl, ⟨⟨rfl, h1.symm⟩, h2⟩, ⟨rfl, h3.symm⟩, h2⟩
    set x : ℝ := 1 / (p ^ 2 * (Ms (labP σ) (v, i) * Ms (labP σ) (v, j))) with hx
    have e3 : ∀ a' : Pl N k, (∑ b' : Pl N k, if (v, i) ≠ (v, j) ∧ (v, i).1 = (v, j).1 ∧ a' ≠ b' ∧
        a'.1 = b'.1 ∧ LK G (labP σ) (v, i) a' ∧ LK G (labP σ) (v, j) b' then x else 0) =
        if a' = (a'.1, i) ∧ G.Adj v a'.1 ∧ σ a'.1 ∈ E2 i j (σ v i) (σ v j) then x else 0 := by
      intro a'
      rw [sum_congr rfl fun b' _ => if_congr (inner a' b') rfl rfl, sum_eq_single (a'.1, j)]
      · simp only [and_true]
      · intro b' _ hb
        exact if_neg fun h => hb h.1.2
      · exact fun h => absurd (mem_univ _) h
    rw [sum_congr rfl fun a' _ => e3 a', Fintype.sum_prod_type]
    have e4 : ∀ u : Fin N, (∑ i' : Fin k, if (u, i') = ((u, i').1, i) ∧ G.Adj v (u, i').1 ∧
        σ (u, i').1 ∈ E2 i j (σ v i) (σ v j) then x else 0) =
        if G.Adj v u ∧ σ u ∈ E2 i j (σ v i) (σ v j) then x else 0 := by
      intro u
      rw [sum_eq_single i]
      · simp only [true_and]
      · intro i' _ hi
        exact if_neg fun h => hi (Prod.ext_iff.1 h.1).2
      · exact fun h => absurd (mem_univ _) h
    rw [sum_congr rfl fun u _ => e4 u, ← sum_filter, sum_const, nsmul_eq_mul, hx]
    simp only [hT, filter_filter]
    ring
  -- each term
  set t : ℝ := d / (p ^ 2 * c ^ 2) with ht
  have t0 : 0 ≤ t := div_nonneg d0 (by positivity)
  have Tb : ∀ v, ∀ x ∈ (univ : Finset (Fin k)).offDiag, |T v x.1 x.2 - t| ≤ 8 * η * t := by
    intro v x hx
    have hij : x.1 ≠ x.2 := (mem_offDiag.1 hx).2.2
    have hlm : σ v x.1 ≠ σ v x.2 := fun h => hij ((σ v).injective h)
    have h := abs_le.1 (H3 v x.1 x.2 _ _ hij hlm)
    set n : ℝ := (((univ.filter (G.Adj v)).filter fun u => σ u ∈ E2 x.1 x.2 (σ v x.1) (σ v x.2)).card : ℝ) with hn
    have n1 : (1 - η) * d ≤ n := by linarith [h.1]
    have n2 : n ≤ (1 + η) * d := by linarith [h.2]
    set A : ℝ := (Ms (labP σ) (v, x.1) : ℝ) with hA
    set B : ℝ := (Ms (labP σ) (v, x.2) : ℝ) with hB
    have A0 : 0 < A := M0 _
    have B0 : 0 < B := M0 _
    have m1 : (1 - η) ^ 2 * c ^ 2 ≤ A * B := by
      have := mul_le_mul (Mb (v, x.1)).1 (Mb (v, x.2)).1 (mul_nonneg (by linarith) c0.le) A0.le
      exact le_trans (le_of_eq (by ring)) this
    have m2 : A * B ≤ (1 + η) ^ 2 * c ^ 2 := by
      have := mul_le_mul (Mb (v, x.1)).2 (Mb (v, x.2)).2 B0.le (mul_nonneg (by linarith) c0.le)
      exact le_trans this (le_of_eq (by ring))
    have n0 : 0 ≤ n := Nat.cast_nonneg _
    have eT : T v x.1 x.2 = n / (p ^ 2 * (A * B)) := rfl
    have D0 : 0 < p ^ 2 * (A * B) := mul_pos (pow_pos p0 2) (mul_pos A0 B0)
    have et : t * (p ^ 2 * c ^ 2) = d := by rw [ht]; exact div_mul_cancel₀ _ (by positivity)
    have up : T v x.1 x.2 ≤ (1 + 8 * η) * t := by
      rw [eT, div_le_iff₀ D0]
      have h1 : (1 + η) ≤ (1 + 8 * η) * (1 - η) ^ 2 := by
        nlinarith [mul_nonneg hη (sub_nonneg.2 hη1), mul_nonneg (mul_nonneg hη hη) hη]
      have h2 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ (1 + 8 * η) * t * p ^ 2 by positivity)
      have h3 := mul_le_mul_of_nonneg_right h1 d0
      refine n2.trans (h3.trans (le_trans (le_of_eq ?_) (h2.trans (le_of_eq (by ring)))))
      rw [← et]; ring
    have lo : (1 - 8 * η) * t ≤ T v x.1 x.2 := by
      rw [eT, le_div_iff₀ D0]
      rcases le_or_gt (1 - 8 * η) 0 with h0 | h0
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 t0) D0.le) n0
      have h1 : (1 - 8 * η) * (1 + η) ^ 2 ≤ 1 - η := by
        nlinarith [mul_nonneg hη hη, mul_nonneg (mul_nonneg hη hη) hη]
      have h2 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ (1 - 8 * η) * t * p ^ 2 from
        mul_nonneg (mul_nonneg h0.le t0) (sq_nonneg _))
      have h3 := mul_le_mul_of_nonneg_right h1 d0
      refine le_trans (le_trans (le_of_eq (by ring)) (h2.trans (le_trans (le_of_eq ?_) h3))) n1
      rw [← et]; ring
    rw [abs_le]
    constructor <;> linarith
  have hsum : (∑ v : Fin N, ∑ x ∈ (univ : Finset (Fin k)).offDiag, t) = (k : ℝ) ^ 2 / p := by
    have hc2 : (((univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) = (k : ℝ) * k - k := by
      rw [offDiag_card, card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self k), Nat.cast_mul]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc2]
    rw [ht, hd, hc, hp]
    field_simp
    exact div_self (by linarith : (k : ℝ) - 1 ≠ 0)
  have hdiff : |(∑ v, ∑ x ∈ (univ : Finset (Fin k)).offDiag, T v x.1 x.2) - (k : ℝ) ^ 2 / p| ≤
      8 * η * ((k : ℝ) ^ 2 / p) := by
    rw [← hsum]
    simp only [mul_sum]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => Tb v x hx)
  have e5 : Lam G p (labP σ) - (k : ℝ) ^ 2 / (4 * p) =
      ((∑ v, ∑ x ∈ (univ : Finset (Fin k)).offDiag, T v x.1 x.2) - (k : ℝ) ^ 2 / p) / 4 := by
    rw [eL]; ring
  rw [e5, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have h0 : (0 : ℝ) ≤ 8 * η * ((k : ℝ) ^ 2 / p) := by
    have : (0 : ℝ) ≤ (k : ℝ) ^ 2 / p := div_nonneg (sq_nonneg _) p0.le
    positivity
  rw [mul_div_assoc]
  linarith

/-! ## The conclusion -/

lemma ev_rpow {e τ : ℝ} (he : 0 < e) (hτ : 0 < τ) : ∀ᶠ n : ℕ in atTop, ((2 * n : ℕ) : ℝ) ^ (-e) ≤ τ :=
  ((tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id))).eventually_le_const hτ

lemma beat {N C c d a : ℝ} (N0 : 0 < N) (C0 : 0 < C) (h : N ^ (-(a - d)) ≤ c / C) :
    C * N ^ d ≤ c * N ^ a := by
  have e : N ^ d = N ^ (-(a - d)) * N ^ a := by
    rw [← Real.rpow_add N0]; ring_nf
  have h1 := mul_le_mul_of_nonneg_left h C0.le
  rw [mul_div_cancel₀ c C0.ne'] at h1
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg N0.le a)

set_option maxHeartbeats 2000000 in
theorem typK : TypK := by
  intro c₀ hc δ hδ hδ1 ε hε
  set t : ℝ := δ / 10 ^ 6 with ht
  have t0 : 0 < t := by positivity
  have tδ : δ = 10 ^ 6 * t := by rw [ht]; ring
  set d : ℝ := 1 - δ / 2 + 3 * t with hd
  set a : ℝ := 1 - δ / 4 - t with ha
  set b : ℝ := 1 - 184 * t with hb
  set L : ℝ := |Real.log (ε / 2)| with hL
  set C : ℝ := 60 + 1 / c₀ + L with hC
  have L0 : 0 ≤ L := abs_nonneg _
  have C0 : 0 < C := by
    have : 0 < 1 / c₀ := by positivity
    linarith
  have E := (ev_rpow (e := δ / 8 - 93 * t) (τ := 1 / 1000000) (by linarith) (by norm_num)).and <|
    (ev_rpow (e := 1 - δ / 4 - 3 * t) (τ := 1 / 128) (by linarith) (by norm_num)).and <|
    (ev_rpow (e := 88 * t) (τ := ε * c₀ / 2) (by linarith) (by positivity)).and <|
    (ev_rpow (e := a - d) (τ := (1 / 2048) / C) (by linarith) (by positivity)).and <|
    (ev_rpow (e := b - d) (τ := (c₀ / 32768) / C) (by linarith) (by positivity)).and <|
    eventually_ge_atTop 1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 E
  refine ⟨n₀, fun n hn g G hG k _ hkT hk3 => ?_⟩
  obtain ⟨E1', E2', E3', E4', E5', hn1⟩ := hn₀ n hn
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have N2 : (2 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 2 ≤ 2 * n)
  have N0 : 0 < N := by linarith
  have N1 : (1 : ℝ) ≤ N := by linarith
  set T : ℝ := Tn δ n with hT
  have eT : T = N ^ t := rfl
  have T1 : 1 ≤ T := by rw [eT]; exact Real.one_le_rpow N1 t0.le
  have T0 : 0 < T := by linarith
  have Tp : ∀ j : ℕ, T ^ j = N ^ (t * j) := fun j => by rw [eT, ← Real.rpow_natCast, ← Real.rpow_mul N0.le]
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have kk0 : (0 : ℝ) ≤ k := by linarith
  have kpow : ∀ j : ℕ, (k : ℝ) ^ j ≤ 2 ^ j * T ^ j := fun j => by
    rw [← mul_pow]; exact pow_le_pow_left₀ kk0 hkT j
  -- the host
  have hreg := hG.regular
  have gN : c₀ * N ≤ g := hG.dense
  have gR : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) gN
  have hg : 0 < g := by exact_mod_cast gR
  have hp : pp n g = (g : ℝ) / N := rfl
  have pc : c₀ ≤ pp n g := by rw [hp, le_div_iff₀ N0]; exact gN
  have p0 : 0 < pp n g := lt_of_lt_of_le hc pc
  -- parameters
  set η : ℝ := (T ^ 90)⁻¹ / 16 with hη
  have T90 : 1 ≤ T ^ 90 := one_le_pow₀ T1
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 / 16 := div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ T90) (by norm_num)
  set ρ : ℝ := N ^ (-(δ / 8)) with hρd
  have ρ0 : 0 < ρ := Real.rpow_pos_of_pos N0 _
  have ρ2 : ρ ^ 2 = N ^ (-(δ / 4)) := by
    rw [hρd, ← Real.rpow_natCast, ← Real.rpow_mul N0.le]; ring_nf
  have k3ρ : 64 * (k : ℝ) ^ 3 * ρ ≤ η := by
    have h1 : (k : ℝ) ^ 3 * ρ ≤ 8 * T ^ 3 * ρ := by
      refine mul_le_mul_of_nonneg_right ((kpow 3).trans_eq (by norm_num)) ρ0.le
    have h2 : 8192 * (T ^ 93 * ρ) ≤ 1 := by
      have e : T ^ 93 * ρ = N ^ (-(δ / 8 - 93 * t)) := by
        rw [Tp, hρd, ← Real.rpow_add N0]; congr 1; push_cast; ring
      rw [e]; linarith
    rw [hη, inv_eq_one_div, div_div, le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 64 * (T ^ 90 * 16) by positivity)
    refine le_trans (le_of_eq (by ring)) (h3.trans (le_trans (le_of_eq ?_) h2))
    ring
  have h81920 : 81920 * (k : ℝ) ^ 3 * ρ ≤ 1 := by
    have h1 : (k : ℝ) ^ 3 * ρ ≤ 8 * T ^ 3 * ρ :=
      mul_le_mul_of_nonneg_right ((kpow 3).trans_eq (by norm_num)) ρ0.le
    have h2 : T ^ 3 * ρ ≤ 1 / 1000000 := by
      refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ T1 (show 3 ≤ 93 by norm_num)) ρ0.le) ?_
      have e : T ^ 93 * ρ = N ^ (-(δ / 8 - 93 * t)) := by
        rw [Tp, hρd, ← Real.rpow_add N0]; congr 1; push_cast; ring
      rw [e]; exact E1'
    linarith
  have hkρ : (k : ℝ) * ρ ≤ 1 / 4 := by
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 ρ0.le
    linarith
  have hbig : (k : ℝ) ^ 2 + 1 ≤ N * ρ ^ 2 / (8 * k) := by
    have e : N * ρ ^ 2 = N ^ (1 - δ / 4) := by
      rw [ρ2, sub_eq_add_neg, Real.rpow_add N0, Real.rpow_one]
    have h1 : 128 * T ^ 3 ≤ N ^ (1 - δ / 4) := by
      have h2 := beat (N := N) (C := 128) (c := 1) (d := t * 3) (a := 1 - δ / 4) N0 (by norm_num)
        (by rw [show 1 - δ / 4 - t * 3 = 1 - δ / 4 - 3 * t by ring]; exact E2')
      rw [one_mul] at h2
      rw [Tp]; exact_mod_cast h2
    rw [le_div_iff₀ (by positivity), e]
    refine le_trans ?_ h1
    have h3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h4 := kpow 3
    have : ((k : ℝ) ^ 2 + 1) * (8 * k) = 8 * (k : ℝ) ^ 3 + 8 * k := by ring
    rw [this]
    norm_num at h4
    linarith
  -- the events
  set Fs : Finset (Finset (Fin (2 * n))) := insert univ (univ.image fun u => univ.filter (G.Adj u)) with hFs
  have Fsc : (Fs.card : ℝ) ≤ N + 1 := by
    have : Fs.card ≤ 2 * n + 1 := by
      rw [hFs]
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
      rw [card_univ, Fintype.card_fin]
    rw [hN]; exact_mod_cast this
  have Fg : ∀ F ∈ Fs, (g : ℝ) ≤ F.card := by
    intro F hF
    have : g ≤ F.card := by
      rcases mem_insert.1 hF with rfl | h
      · obtain ⟨u⟩ : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
        rw [← hreg u]; exact card_le_univ _ |>.trans_eq (by rw [card_univ])
      · obtain ⟨u, _, rfl⟩ := mem_image.1 h
        rw [hreg u]
    exact_mod_cast this
  set S := (univ : Finset (Fin (2 * n) → Perm (Fin k))).filter (fun σ => ¬ TypState δ n g G ε σ) with hS
  have sub : S ⊆ (Fs ×ˢ Evs k).biUnion fun x => bad η x.1 x.2 := by
    intro σ hσ
    have hnt := (mem_filter.1 hσ).2
    by_contra hcon
    have good : ∀ F ∈ Fs, ∀ E ∈ Evs k,
        |((F.filter fun v => σ v ∈ E).card : ℝ) - F.card * qE E| ≤ η * F.card * qE E := by
      intro F hF E hE
      by_contra h
      rw [not_le] at h
      exact hcon (mem_biUnion.2 ⟨(F, E), mem_product.2 ⟨hF, hE⟩, mem_filter.2 ⟨mem_univ _, h⟩⟩)
    have mU : (univ : Finset (Fin (2 * n))) ∈ Fs := mem_insert_self _ _
    have mN : ∀ u, univ.filter (G.Adj u) ∈ Fs := fun u =>
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ u))
    have m1 : ∀ x y : Fin k, E1 x y ∈ Evs k := fun x y =>
      mem_union_left _ (mem_image.2 ⟨(x, y), mem_univ _, rfl⟩)
    have m2 : ∀ i j l m : Fin k, i ≠ j → l ≠ m → E2 i j l m ∈ Evs k := fun i j l m h1 h2 =>
      mem_union_right _ (mem_image.2 ⟨((i, j), (l, m)), mem_filter.2 ⟨mem_univ _, h1, h2⟩, rfl⟩)
    have T1' := typ_of_good (N := 2 * n) (k := k) G (g := g) hreg (by omega) hg hk3 (η := η) η0.le
      (η1.trans (by norm_num)) σ
      (fun x y => by
        have h := good univ mU _ (m1 x y)
        rw [qE_E1, card_univ, Fintype.card_fin] at h
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
        · rw [mul_one_div]
        · ring)
      (fun u x y => by
        have h := good _ (mN u) _ (m1 x y)
        rw [qE_E1, hreg u] at h
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
        · rw [mul_one_div]
        · ring)
      (fun u i j l m h1 h2 => by
        have h := good _ (mN u) _ (m2 i j l m h1 h2)
        rw [qE_E2 h1 h2, hreg u] at h
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
        · rw [mul_one_div]
        · ring)
    rw [← hN, ← hp] at T1'
    refine hnt ⟨fun x => ⟨(T1'.1 x).1, (T1'.1 x).2.trans ?_⟩, T1'.2.trans ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg p0.le (Nat.cast_nonneg _))
      have : 0 ≤ (T ^ 90)⁻¹ := by positivity
      rw [hη, ← hT]; linarith
    · have h1 : 8 * η * (k : ℝ) ^ 2 / pp n g ≤ 8 * η * (4 * T ^ 2) / c₀ := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
          ((kpow 2).trans_eq (by norm_num)) (by positivity)) hc pc
      have h2 : (T ^ 88)⁻¹ ≤ ε * c₀ / 2 := by
        have e : (T ^ 88)⁻¹ = N ^ (-(88 * t)) := by
          rw [Tp, ← Real.rpow_neg N0.le]; congr 1; push_cast; ring
        rw [e]; exact E3'
      have h3 : 8 * η * (4 * T ^ 2) / c₀ = 2 * (T ^ 88)⁻¹ / c₀ := by
        rw [hη, show T ^ 90 = T ^ 88 * T ^ 2 from by rw [← pow_add]]
        field_simp
        ring
      refine h1.trans ?_
      rw [h3, div_le_iff₀ hc]
      linarith
  -- the weight near `1`
  set P : ℝ := 4 * (N + 1) * (k : ℝ) ^ 4 * Real.exp (-(g * η ^ 2 / (8 * (k : ℝ) ^ 4))) with hP
  have P0 : 0 ≤ P := by positivity
  have hev : ∀ y : Mat k, (∀ q, 0 ≤ y q) → (∀ q, |y q - 1| ≤ ρ) → Aex' S y ≤ P * per y ^ (2 * n) := by
    intro y y0 hy
    have per0 : 0 ≤ per y ^ (2 * n) := pow_nonneg (sum_nonneg fun σ _ => prod_nonneg fun i _ => y0 _) _
    have nn : ∀ π : Fin (2 * n) → Perm (Fin k), 0 ≤ ∏ v, tp y (π v) := fun π =>
      prod_nonneg fun v _ => prod_nonneg fun _ _ => y0 _
    have ub : Aex' S y ≤ ∑ x ∈ Fs ×ˢ Evs k, ∑ π ∈ bad η x.1 x.2, ∏ v, tp y (π v) := by
      refine (sum_le_sum_of_subset_of_nonneg sub fun π _ _ => nn π).trans ?_
      have : ∀ (I : Finset (Finset (Fin (2 * n)) × Finset (Perm (Fin k)))),
          ∑ π ∈ I.biUnion (fun x => bad η x.1 x.2), ∏ v, tp y (π v) ≤
            ∑ x ∈ I, ∑ π ∈ bad η x.1 x.2, ∏ v, tp y (π v) := by
        intro I
        induction I using Finset.induction_on with
        | empty => simp
        | insert x I hx ih =>
          rw [biUnion_insert, sum_insert hx]
          have h := sum_union_inter (s₁ := bad η x.1 x.2) (s₂ := I.biUnion fun x => bad η x.1 x.2)
            (f := fun π => ∏ v, tp y (π v))
          have h2 : 0 ≤ ∑ π ∈ bad η x.1 x.2 ∩ I.biUnion fun x => bad η x.1 x.2, ∏ v, tp y (π v) :=
            sum_nonneg fun π _ => nn π
          linarith
      exact this _
    have one : ∀ x ∈ Fs ×ˢ Evs k, ∑ π ∈ bad η x.1 x.2, ∏ v, tp y (π v) ≤
        2 * Real.exp (-(g * η ^ 2 / (8 * (k : ℝ) ^ 4))) * per y ^ (2 * n) := by
      intro x hx
      obtain ⟨hF, hE⟩ := mem_product.1 hx
      refine (bad_le (N := 2 * n) y0 (ρ := ρ) (η := η) ρ0.le (by omega) hkρ hy η0.le (η1.trans (by norm_num))
        k3ρ x.1 hE).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
        zero_le_two) per0
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Fg _ hF) (sq_nonneg _)) (by positivity)
    refine ub.trans ((sum_le_sum one).trans ?_)
    rw [sum_const, nsmul_eq_mul, card_product, hP]
    have h1 : (((Fs.card * (Evs k).card : ℕ)) : ℝ) ≤ (N + 1) * (2 * (k : ℝ) ^ 4) := by
      rw [Nat.cast_mul]
      refine mul_le_mul Fsc ?_ (Nat.cast_nonneg _) (by positivity)
      exact_mod_cast card_Evs (k := k) (by omega)
    refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity) per0)).trans_eq ?_
    ring
  have R := ratio_le (N := 2 * n) (k := k) S (m := k - 1) (by omega) (by omega) (even_two_mul n) (by omega)
    ρ0 P0 h81920 (by rw [← hN]; exact hbig) hev
  refine R.trans ?_
  rw [← hN]
  set Z : ℝ := (k : ℝ) ^ 2 / (4 * pp n g) + ((k * k : ℕ) : ℝ) * (6 * N * Real.sqrt (N ^ (-δ))) with hZ
  have eRHS : ε * Real.exp (-((k : ℝ) ^ 2 / (4 * pp n g))) /
      Real.exp (6 * N * Real.sqrt (N ^ (-δ))) ^ (k * k) = ε * Real.exp (-Z) := by
    rw [← Real.exp_nat_mul, hZ, neg_add, Real.exp_add, Real.exp_neg (((k * k : ℕ) : ℝ) * _)]
    ring
  rw [eRHS, mul_comm (ε * Real.exp (-Z))]
  refine mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun π _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split_ifs <;> positivity)
  -- exponents
  have Nd1 : 1 ≤ N ^ d := Real.one_le_rpow N1 (by linarith)
  have T2d : T ^ 2 ≤ N ^ d := by
    rw [Tp]; exact Real.rpow_le_rpow_of_exponent_le N1 (by push_cast; linarith)
  have Td : T ≤ N ^ d := le_trans (le_self_pow₀ T1 two_ne_zero) T2d
  have sN : Real.sqrt N ≤ N ^ d := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le N1 (by linarith)
  have T2sN : T ^ 2 * Real.sqrt N ≤ N ^ d := by
    rw [Tp, Real.sqrt_eq_rpow, ← Real.rpow_add N0]
    exact Real.rpow_le_rpow_of_exponent_le N1 (by push_cast; linarith)
  have logN : Real.log N ≤ 2 * Real.sqrt N := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 N0)
    rw [Real.log_sqrt N0.le] at h
    linarith
  have l2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have l20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have kk2 : (k : ℝ) ^ 2 ≤ 4 * T ^ 2 := (kpow 2).trans_eq (by norm_num)
  have Zb : Z ≤ (1 / c₀ + 24) * N ^ d := by
    have h1 : (k : ℝ) ^ 2 / (4 * pp n g) ≤ 1 / c₀ * N ^ d := by
      refine (div_le_div₀ (by positivity) kk2 (by positivity) (mul_le_mul_of_nonneg_left pc (by norm_num))).trans ?_
      rw [show 4 * T ^ 2 / (4 * c₀) = 1 / c₀ * T ^ 2 by field_simp]
      exact mul_le_mul_of_nonneg_left T2d (by positivity)
    have h2 : ((k * k : ℕ) : ℝ) * (6 * N * Real.sqrt (N ^ (-δ))) ≤ 24 * N ^ d := by
      have e : N * Real.sqrt (N ^ (-δ)) = N ^ (1 - δ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul N0.le]
        conv_lhs => arg 1; rw [← Real.rpow_one N]
        rw [← Real.rpow_add N0]; ring_nf
      have e2 : T ^ 2 * N ^ (1 - δ / 2) ≤ N ^ d := by
        rw [Tp, ← Real.rpow_add N0]
        exact Real.rpow_le_rpow_of_exponent_le N1 (by push_cast; linarith)
      rw [show 6 * N * Real.sqrt (N ^ (-δ)) = 6 * N ^ (1 - δ / 2) by rw [← e]; ring, Nat.cast_mul, ← _root_.sq]
      have := mul_le_mul_of_nonneg_right kk2 (show 0 ≤ 6 * N ^ (1 - δ / 2) by positivity)
      linarith
    rw [hZ, add_mul]; exact add_le_add h1 h2
  have logε : -Real.log (ε / 2) ≤ L * N ^ d :=
    (neg_le_abs _).trans (le_mul_of_one_le_right L0 Nd1)
  have key : ∀ X : ℝ, X ≤ Real.log (ε / 2) - Z → Real.exp X ≤ ε / 2 * Real.exp (-Z) := by
    intro X hX
    refine (Real.exp_le_exp.2 hX).trans_eq ?_
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
  have T1a : (2 : ℝ) ^ (k * k) * P ≤ ε / 2 * Real.exp (-Z) := by
    have e : (2 : ℝ) ^ (k * k) * P = Real.exp (((k * k : ℕ) : ℝ) * Real.log 2 + Real.log 4 + Real.log (N + 1) +
        4 * Real.log k - g * η ^ 2 / (8 * (k : ℝ) ^ 4)) := by
      have k0' : (0 : ℝ) < k := by linarith
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log two_pos, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_log (by positivity),
        show (4 : ℝ) * Real.log k = ((4 : ℕ) : ℝ) * Real.log k by norm_num, Real.exp_nat_mul,
        Real.exp_log k0', hP]
      ring
    rw [e]
    refine key _ ?_
    have h1 : ((k * k : ℕ) : ℝ) * Real.log 2 ≤ 4 * N ^ d := by
      rw [Nat.cast_mul, ← _root_.sq]
      have := mul_le_mul kk2 l2 l20 (by positivity)
      linarith
    have h2 : Real.log (N + 1) ≤ 5 * N ^ d := by
      have h3 : Real.log (N + 1) ≤ Real.log (2 * N) := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul two_ne_zero N0.ne'] at h3
      linarith
    have h4 : Real.log k ≤ 2 * N ^ d := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by linarith)
      linarith
    have h5 : C * N ^ d ≤ g * η ^ 2 / (8 * (k : ℝ) ^ 4) := by
      have h6 := beat (N := N) (C := C) (c := c₀ / 32768) (d := d) (a := b) N0 C0 E5'
      refine h6.trans ?_
      have e1 : N ^ b = N / T ^ 184 := by
        rw [Tp, hb, Real.rpow_sub N0, Real.rpow_one]; congr 2; push_cast; ring
      have e2 : c₀ / 32768 * N ^ b = (c₀ * N) * η ^ 2 / (8 * (16 * T ^ 4)) := by
        rw [e1, hη, show T ^ 184 = (T ^ 90) ^ 2 * T ^ 4 from by rw [← pow_mul, ← pow_add]]
        field_simp
        ring
      rw [e2]
      refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right gN (sq_nonneg _))
        (by positivity) (mul_le_mul_of_nonneg_left ((kpow 4).trans_eq (by norm_num)) (by norm_num))
    rw [hC] at h5
    nlinarith [Nd1]
  have T2a : 2 * (2 * (k : ℝ) * N) ^ (k * k) * Real.exp (k / 2 - N * ρ ^ 2 / (1024 * k)) ≤
      ε / 2 * Real.exp (-Z) := by
    have k0' : (0 : ℝ) < k := by linarith
    have e : 2 * (2 * (k : ℝ) * N) ^ (k * k) * Real.exp (k / 2 - N * ρ ^ 2 / (1024 * k)) =
        Real.exp (Real.log 2 + ((k * k : ℕ) : ℝ) * Real.log (2 * k * N) + (k / 2 - N * ρ ^ 2 / (1024 * k))) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log (by positivity)]
    rw [e]
    refine key _ ?_
    have h1 : ((k * k : ℕ) : ℝ) * Real.log (2 * k * N) ≤ 28 * N ^ d := by
      have hkN : 2 * (k : ℝ) * N ≤ 4 * N ^ 2 := by
        have hTN : T ≤ N := by
          have := Real.rpow_le_rpow_of_exponent_le N1 (show t ≤ 1 by linarith)
          rwa [Real.rpow_one] at this
        have := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 * N by linarith) N0.le
        linarith
      have h2 : Real.log (2 * k * N) ≤ 2 + 4 * Real.sqrt N := by
        refine (Real.log_le_log (by positivity) hkN).trans ?_
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; linarith
      have h3 : 0 ≤ Real.log (2 * k * N) := Real.log_nonneg (by
        have := mul_le_mul (show (1 : ℝ) ≤ 2 * k by linarith) N1 zero_le_one (by positivity)
        linarith)
      rw [Nat.cast_mul, ← _root_.sq]
      have h4 := mul_le_mul kk2 h2 h3 (by positivity)
      nlinarith [T2d, T2sN]
    have h5 : C * N ^ d ≤ N * ρ ^ 2 / (1024 * k) := by
      have h6 := beat (N := N) (C := C) (c := 1 / 2048) (d := d) (a := a) N0 C0 E4'
      refine h6.trans ?_
      have e1 : N ^ a = N * ρ ^ 2 / T := by
        rw [ρ2, eT, ha, Real.rpow_sub N0, sub_eq_add_neg, Real.rpow_add N0, Real.rpow_one]
      rw [e1, show 1 / 2048 * (N * ρ ^ 2 / T) = N * ρ ^ 2 / (1024 * (2 * T)) by field_simp; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hkT (by norm_num))
    rw [hC] at h5
    have h7 : (k : ℝ) / 2 ≤ N ^ d := by linarith
    nlinarith [Nd1]
  have := add_le_add T1a T2a
  linarith

theorem stepTyp : StepTyp := stepTyp_of_typK typK

end

end DenseHost.Blocks
