module

public import Mathlib

/-!
# The Poisson equation for a lazy walk with a spectral gap, in the supremum norm

`Ω` is a finite set with involutions `σ i`. If the graph of the moves satisfies a Poincaré inequality, the equation
`(∑ i, (g x - g (σ i x))) / (2 M) = h x`, with `∑ h = 0`, has a solution bounded by a polynomial times `sup |h|`.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] {σ : ι → Ω → Ω}

/-- Lazy walk. -/
noncomputable def lz (σ : ι → Ω → Ω) (f : Ω → ℝ) (x : Ω) : ℝ := (∑ i, (f x + f (σ i x))) / (2 * Fintype.card ι)

/-- Walk. -/
noncomputable def wk (σ : ι → Ω → Ω) (f : Ω → ℝ) (x : Ω) : ℝ := (∑ i, f (σ i x)) / Fintype.card ι

section

variable (hσ : ∀ i, Function.Involutive (σ i)) (hι : 0 < Fintype.card ι)
include hσ hι

omit hι in
lemma sum_move (i : ι) (f : Ω → ℝ) : ∑ x, f (σ i x) = ∑ x, f x :=
  Equiv.sum_comp (Function.Involutive.toPerm (σ i) (hσ i)) f

omit hσ in
lemma lz_eq (f : Ω → ℝ) (x : Ω) : lz σ f x = (f x + wk σ f x) / 2 := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hι.ne'
  unfold lz wk
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma sum_wk (f : Ω → ℝ) : ∑ x, wk σ f x = ∑ x, f x := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hι.ne'
  unfold wk
  rw [← sum_div, sum_comm]
  simp only [sum_move hσ, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma sum_lz (f : Ω → ℝ) : ∑ x, lz σ f x = ∑ x, f x := by
  simp only [lz_eq hι]
  rw [← sum_div, sum_add_distrib, sum_wk hσ hι]; ring

lemma wk_sq_le (f : Ω → ℝ) : ∑ x, wk σ f x ^ 2 ≤ ∑ x, f x ^ 2 := by
  rw [← sum_wk hσ hι fun x => f x ^ 2]
  refine sum_le_sum fun x _ => ?_
  have hM : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  unfold wk
  rw [div_pow, div_le_div_iff₀ (by positivity) hM]
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => f (σ i x))
  rw [card_univ] at this
  nlinarith

lemma lz_sq_le (f : Ω → ℝ) : ∑ x, lz σ f x ^ 2 ≤ ∑ x, f x * lz σ f x := by
  have h := wk_sq_le hσ hι f
  have e1 : ∑ x, lz σ f x ^ 2 = (∑ x, f x ^ 2 + 2 * ∑ x, f x * wk σ f x + ∑ x, wk σ f x ^ 2) / 4 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun x _ => by rw [lz_eq hι]; ring
  have e2 : ∑ x, f x * lz σ f x = (∑ x, f x ^ 2 + ∑ x, f x * wk σ f x) / 2 := by
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun x _ => by rw [lz_eq hι]; ring
  rw [e1, e2]; linarith

/-- Energy identity. -/
lemma energy_eq (f : Ω → ℝ) :
    ∑ x, f x * (f x - lz σ f x) = (∑ x, ∑ i, (f x - f (σ i x)) ^ 2) / (4 * Fintype.card ι) := by
  have hM : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hι.ne'
  have e1 : ∑ x, ∑ i, (f x - f (σ i x)) ^ 2 =
      2 * (Fintype.card ι * ∑ x, f x ^ 2) - 2 * (Fintype.card ι * ∑ x, f x * wk σ f x) := by
    have k1 : ∀ x, ∑ i, (f x - f (σ i x)) ^ 2 =
        Fintype.card ι * f x ^ 2 - 2 * (Fintype.card ι * (f x * wk σ f x)) + Fintype.card ι * wk σ (fun y => f y ^ 2) x := by
      intro x
      have k2 : (Fintype.card ι : ℝ) * (f x * wk σ f x) = ∑ i, f x * f (σ i x) := by
        unfold wk; rw [← mul_sum]; field_simp
      have k3 : (Fintype.card ι : ℝ) * wk σ (fun y => f y ^ 2) x = ∑ i, f (σ i x) ^ 2 := by
        unfold wk; field_simp
      have k4 : (Fintype.card ι : ℝ) * f x ^ 2 = ∑ _i : ι, f x ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      rw [k2, k3, k4, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl fun x _ => k1 x, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_wk hσ hι]
    ring
  rw [e1, eq_div_iff (by positivity)]
  have e2 : ∑ x, f x * (f x - lz σ f x) = (∑ x, f x ^ 2 - ∑ x, f x * wk σ f x) / 2 := by
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun x _ => by rw [lz_eq hι]; ring
  rw [e2]; ring

omit hσ in
lemma lz_abs_le {f : Ω → ℝ} {H : ℝ} (h : ∀ x, |f x| ≤ H) (x : Ω) : |lz σ f x| ≤ H := by
  have hM : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  unfold lz
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Fintype.card ι), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * H) fun i _ => ?_).trans_eq ?_)
  · have := abs_add_le (f x) (f (σ i x))
    linarith [h x, h (σ i x)]
  · rw [card_univ, nsmul_eq_mul]; ring

variable {K : ℝ} (hK : 0 < K)
  (hP : ∀ f : Ω → ℝ, ∃ c : ℝ, ∑ x, (f x - c) ^ 2 ≤ K * ∑ x, ∑ i, (f x - f (σ i x)) ^ 2)
include hK hP

/-- Coercivity on functions of sum zero. -/
lemma coercive (f : Ω → ℝ) (h0 : ∑ x, f x = 0) :
    1 / (4 * Fintype.card ι * K) * ∑ x, f x ^ 2 ≤ ∑ x, f x * (f x - lz σ f x) := by
  have hM : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  obtain ⟨c, hc⟩ := hP f
  have h1 : ∑ x, f x ^ 2 ≤ ∑ x, (f x - c) ^ 2 := by
    have : ∑ x, (f x - c) ^ 2 = ∑ x, f x ^ 2 - 2 * c * ∑ x, f x + Fintype.card Ω * c ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [this, h0]
    have : 0 ≤ (Fintype.card Ω : ℝ) * c ^ 2 := by positivity
    linarith
  rw [energy_eq hσ hι, one_div, inv_mul_le_iff₀ (by positivity), mul_div_assoc']
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right (h1.trans hc) (by positivity : (0 : ℝ) ≤ 4 * Fintype.card ι)
  linarith

lemma contraction (f : Ω → ℝ) (h0 : ∑ x, f x = 0) :
    ∑ x, lz σ f x ^ 2 ≤ (1 - 1 / (4 * Fintype.card ι * K)) * ∑ x, f x ^ 2 := by
  have h1 := lz_sq_le hσ hι f
  have h2 := coercive hσ hι hK hP f h0
  have h3 : ∑ x, f x * (f x - lz σ f x) = ∑ x, f x ^ 2 - ∑ x, f x * lz σ f x := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [h3] at h2
  linarith

/-- **Poisson equation in the supremum norm.** -/
theorem poisson_sup {h : Ω → ℝ} (h0 : ∑ x, h x = 0) {H : ℝ} (hH : ∀ x, |h x| ≤ H) (T : ℕ)
    (hT : (1 - 1 / (4 * Fintype.card ι * K)) ^ T * Fintype.card Ω ≤ 1) (hε : 1 / (4 * Fintype.card ι * K) ≤ 1) :
    ∃ g : Ω → ℝ, (∀ x, g x - lz σ g x = h x) ∧ ∀ x, |g x| ≤ (T + 4 * Fintype.card ι * K) * H := by
  classical
  have hM : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  set ε := 1 / (4 * Fintype.card ι * K) with hεd
  have hε0 : 0 < ε := by positivity
  rcases isEmpty_or_nonempty Ω with hE | ⟨⟨x0⟩⟩
  · exact ⟨fun _ => 0, fun x => hE.elim x, fun x => hE.elim x⟩
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨x0⟩).ne'
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH x0)
  let L : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) :=
    { toFun := fun f x => f x - lz σ f x + ∑ y, f y
      map_add' := fun f g => by
        funext x; simp only [lz, Pi.add_apply, sum_add_distrib]; ring
      map_smul' := fun c f => by
        funext x; simp only [lz, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum, ← mul_add]; ring }
  have hLsum : ∀ f, ∑ x, L f x = Fintype.card Ω * ∑ y, f y := fun f => by
    change ∑ x, (f x - lz σ f x + ∑ y, f y) = _
    rw [sum_add_distrib, sum_sub_distrib, sum_lz hσ hι, sub_self, zero_add, sum_const, card_univ, nsmul_eq_mul]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun f hLf => ?_
    have h1 : ∑ y, f y = 0 := by
      have := hLsum f
      rw [hLf] at this
      simp only [Pi.zero_apply, sum_const_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hN
    have h2 : ∀ x, f x - lz σ f x = 0 := fun x => by
      have h3 : f x - lz σ f x + ∑ y, f y = 0 := congrFun hLf x
      linarith
    have h3 := coercive hσ hι hK hP f h1
    simp only [h2, mul_zero, sum_const_zero] at h3
    have h4 : ∑ x, f x ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h3 hε0
    funext x
    have h5 := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (f x)).1 (le_antisymm h4 (sum_nonneg fun x _ =>
      sq_nonneg (f x))) x (mem_univ x)
    exact pow_eq_zero_iff two_ne_zero |>.1 h5
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective.1 hinj) h
  have hs : ∑ y, g y = 0 := by
    have := hLsum g
    rw [hg, h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hN
  have hg' : ∀ x, g x - lz σ g x = h x := fun x => by
    have : g x - lz σ g x + ∑ y, g y = h x := congrFun hg x
    linarith
  refine ⟨g, hg', ?_⟩
  -- bound of the Euclidean norm
  have hsq : ε ^ 2 * ∑ x, g x ^ 2 ≤ Fintype.card Ω * H ^ 2 := by
    have h1 := coercive hσ hι hK hP g hs
    simp only [hg'] at h1
    have h2 : ∑ x, h x ^ 2 ≤ Fintype.card Ω * H ^ 2 := by
      refine (sum_le_card_nsmul _ _ (H ^ 2) fun x _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
      exact sq_le_sq' (abs_le.1 (hH x)).1 (abs_le.1 (hH x)).2
    have h3 := sum_mul_sq_le_sq_mul_sq univ g h
    set A := ∑ x, g x ^ 2
    have hA : 0 ≤ A := sum_nonneg fun x _ => sq_nonneg _
    have h4 : (ε * A) ^ 2 ≤ A * ∑ x, h x ^ 2 :=
      (pow_le_pow_left₀ (mul_nonneg hε0.le hA) h1 2).trans h3
    rcases hA.eq_or_lt with h5 | h5
    · rw [← h5, mul_zero]; positivity
    · refine le_trans ?_ h2
      have : A * (ε ^ 2 * A) ≤ A * ∑ x, h x ^ 2 := by linarith
      exact le_of_mul_le_mul_left this h5
  -- iteration
  have hit : ∀ t : ℕ, ∃ r : Ω → ℝ, ∑ x, r x = 0 ∧ (∑ x, r x ^ 2 ≤ (1 - ε) ^ t * ∑ x, g x ^ 2) ∧
      ∀ x, |g x - r x| ≤ t * H := by
    intro t
    induction t with
    | zero => exact ⟨g, hs, by simp, fun x => by simp⟩
    | succ t ih =>
      obtain ⟨r, hr1, hr2, hr3⟩ := ih
      refine ⟨lz σ r, by rw [sum_lz hσ hι, hr1], ?_, fun x => ?_⟩
      · refine (contraction hσ hι hK hP r hr1).trans ?_
        exact (mul_le_mul_of_nonneg_left hr2 (sub_nonneg.2 hε)).trans_eq (by rw [pow_succ']; ring)
      · have e : g x - lz σ r x = h x + lz σ (fun y => g y - r y) x := by
          rw [← hg' x]
          have : lz σ (fun y => g y - r y) x = lz σ g x - lz σ r x := by
            unfold lz; rw [← sub_div, ← sum_sub_distrib]; congr 1
            exact sum_congr rfl fun i _ => by ring
          rw [this]; ring
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add (hH x) (lz_abs_le hι hr3 x)).trans_eq ?_)
        push_cast; ring
  obtain ⟨r, -, hr2, hr3⟩ := hit T
  intro x
  have hrx : |r x| ≤ 1 / ε * H := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 : r x ^ 2 ≤ ∑ x, r x ^ 2 := single_le_sum (f := fun x => r x ^ 2) (fun x _ => sq_nonneg _) (mem_univ x)
    have h2 : ε ^ 2 * r x ^ 2 ≤ H ^ 2 := by
      have hp : 0 ≤ (1 - ε) ^ T := pow_nonneg (by linarith) T
      calc ε ^ 2 * r x ^ 2 ≤ ε ^ 2 * ((1 - ε) ^ T * ∑ x, g x ^ 2) :=
            mul_le_mul_of_nonneg_left (h1.trans hr2) (sq_nonneg _)
        _ = (1 - ε) ^ T * (ε ^ 2 * ∑ x, g x ^ 2) := by ring
        _ ≤ (1 - ε) ^ T * (Fintype.card Ω * H ^ 2) := mul_le_mul_of_nonneg_left hsq hp
        _ = (1 - ε) ^ T * Fintype.card Ω * H ^ 2 := by ring
        _ ≤ 1 * H ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
        _ = H ^ 2 := one_mul _
    rw [mul_pow, div_pow, one_pow, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  have e : 1 / ε = 4 * Fintype.card ι * K := by rw [hεd, one_div_one_div]
  rw [e] at hrx
  have := abs_add_le (g x - r x) (r x)
  rw [sub_add_cancel] at this
  have h2 := hr3 x
  rw [add_mul]
  linarith

end

end IndepPos
