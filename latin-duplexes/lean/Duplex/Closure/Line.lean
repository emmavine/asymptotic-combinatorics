module

public import Duplex.Closure.Capture

@[expose] public section

/-!
# The direction of a closed domain

If some projection of a word on the closed domain is not zero, all of them are multiples of one function `h` of norm one, and the
projections of the phases of cost at most `T` are the integer multiples of `t • h`. The number `t` is the least norm of such a
projection. The same holds on masked domains, with the projection of `h`; and exact phases extend from a masked domain.
-/

namespace Duplex.Closure
open Finset ProperPlex Duplex.Dense Duplex.Lattice Scales

noncomputable section

variable {n : ℕ} {L : Square n} {D R : Finset (Cell n)} {act act' hot A : Finset (Letter n)} {ρ : Cell n → ℝ} {g : ℝ}
  {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p : ℕ} {cut m r T ε t : ℝ} {θ ψ : Phase n} {z q y : Cell n → ℝ} {c : ℕ → ℤ}

structure Line (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) (g cut T : ℝ) (φ : ℕ → Phase n)
    (δ : ℕ → Cell n → ℝ) (p : ℕ) (t : ℝ) (y : Cell n → ℝ) (ψ : Phase n) : Prop where
  pos : 0 < t
  off : ∀ e ∉ D, y e = 0
  sum : ∀ v, ∑ e ∈ D with v ∈ latin L e, y e = 0
  one : ∑ e, |y e| = 1
  lift : Lift L D (boundP g * (p * cut)) ψ (t • y)
  /-- All words have projections on the line. -/
  span : ∀ c : ℕ → ℤ, ∃ s : ℝ, proj L act D (comb δ p c) = s • y
  /-- The number `t` is the least norm, among the words close to a phase of cost at most `T`. -/
  least : ∀ c : ℕ → ℤ, (∀ i, |c i| ≤ 1) → ∀ s : ℝ, proj L act D (comb δ p c) = s • y → s ≠ 0 →
    (∃ θ, cost L D θ ≤ T ∧ Near (θ - word φ p c)) → t ≤ |s|
  cheap : t ≤ boundP g * (3000 * T)
  sup : ∀ e, |y e| ≤ 2 * (boundP g * (p * cut)) / T

/-- A function with zero sums on `D`, zero off `D`, is its own projection. -/
theorem proj_fix (hD : Duplex.Dense L act D ρ g) (h1 : ∀ e ∉ D, y e = 0) (h2 : ∀ v, ∑ e ∈ D with v ∈ latin L e, y e = 0) :
    proj L act D y = y := by
  ext e
  by_cases he : e ∈ D
  · exact hD.proj_self h2 he
  · rw [proj_of_notMem he, h1 e he]

theorem sum_off (h1 : ∀ e ∉ D, y e = 0) : ∑ e ∈ D, |y e| = ∑ e, |y e| :=
  sum_subset (subset_univ _) fun e _ he => by rw [h1 e he, abs_zero]

namespace Closed

variable (h : Closed L act D ρ g hot ε cut T m r φ δ p)
include h

/-- Multiples of a projection stay small as long as their norm is at most `T`. -/
theorem multiple_sup (hq : Lift L D (boundP g * (p * cut)) ψ q) (hp : proj L act D q = q) (j : ℕ) (hj : 1 ≤ j)
    (hT : j * ∑ e, |q e| ≤ T) : ∀ e ∈ D, |j * q e| ≤ boundP g * (p * cut) := by
  have hb := h.dense.boundP_pos
  have hpc : 0 ≤ (p : ℝ) * cut := mul_nonneg (Nat.cast_nonneg _) h.cut_nonneg
  have hq0 : 0 ≤ ∑ e, |q e| := sum_nonneg fun _ _ => abs_nonneg _
  induction j, hj using Nat.le_induction with
  | base => exact fun e he => by simpa using hq.le e he
  | succ j hj ih =>
    have h1 := ih (by
      refine le_trans ?_ hT
      gcongr
      exact Nat.le_succ j)
    have h2 : Lift L D (1 / 100) (((j + 1 : ℕ) : ℤ) • ψ) (((((j + 1 : ℕ) : ℤ) : ℝ)) • q) :=
      ((IsLift.of_lift hq).zsmul _).small fun e he => by
        refine le_trans ?_ h.small
        rw [Pi.smul_apply, smul_eq_mul]
        push_cast
        rw [add_mul, one_mul, two_mul]
        exact (abs_add_le _ _).trans (add_le_add (h1 e he) (hq.le e he))
    obtain ⟨c, hc, -, h3⟩ := h.capture_self h2 (by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ D)
        fun e _ _ => abs_nonneg (q e)) (Nat.cast_nonneg (j + 1))).trans hT)
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]
      push_cast
      rw [abs_of_nonneg (by positivity)])
    rw [map_smul, hp] at h3
    intro e _
    have h4 := h.dense.proj_sup hpc (comb_lift h.chain hc h.cut_nonneg).le e
    rw [← h3, Pi.smul_apply, smul_eq_mul] at h4
    exact_mod_cast h4

/-- **All projections vanish, or there is a line.** -/
theorem zero_or_line {J N : ℕ} (hJ : 0 < J) (hε : (10 ^ 13 * J * ε) ^ J * n ≤ 1) (hN : 8 * 12 ^ J * (n : ℝ) < N ^ 2)
    (h1 : 2 * N * cut ≤ 1 / 100) (h2 : 2 * N * cut ≤ ε) :
    Zero L act D δ p ∨ ∃ t y ψ, Line L act D g cut T φ δ p t y ψ := by
  classical
  by_cases h0 : ∀ j < p, proj L act D (δ j) = 0
  · exact .inl (zero_of_units h0)
  right
  push Not at h0
  obtain ⟨j₀, hj₀, h0⟩ := h0
  have hpc : 0 ≤ (p : ℝ) * cut := mul_nonneg (Nat.cast_nonneg _) h.cut_nonneg
  have hT := h.cost_pos
  -- the finite set of projections of cheap words
  let S : Set (Cell n → ℝ) := {x | x ≠ 0 ∧ ∃ c : ℕ → ℤ, (∀ i, |c i| ≤ 1) ∧ x = proj L act D (comb δ p c) ∧
    ∃ θ, cost L D θ ≤ T ∧ Near (θ - word φ p c)}
  have hfin : S.Finite := by
    refine (Set.finite_range fun c : range p → Icc (-1 : ℤ) 1 =>
      proj L act D (∑ i : range p, ((c i : ℤ) : ℝ) • δ i)).subset ?_
    rintro x ⟨-, c, hc, rfl, -⟩
    refine ⟨fun i => ⟨c i, mem_Icc.mpr (abs_le.mp (hc i))⟩, ?_⟩
    change proj L act D (∑ i : range p, (c i : ℝ) • δ i) = _
    rw [comb, sum_coe_sort (range p) fun i => (c i : ℝ) • δ i]
  have hne : S.Nonempty := ⟨_, h0, unit j₀, unit_le j₀, by rw [comb_unit hj₀], φ j₀, h.cheap j₀ hj₀, by
    rw [word_unit hj₀, sub_self]
    have := h.dense.pos
    exact ⟨0, by simp, by simp; positivity⟩⟩
  obtain ⟨q, ⟨hq0, c₀, hc₀, hq, θ₀, hθ₀, hn₀⟩, hmin⟩ := Set.exists_min_image S (fun x => ∑ e, |x e|) hfin hne
  have hoff : ∀ e ∉ D, q e = 0 := fun e he => by rw [hq, proj_of_notMem he]
  have hsum : ∀ v, ∑ e ∈ D with v ∈ latin L e, q e = 0 := fun v => by rw [hq]; exact h.dense.proj_sum _ v
  have hpq : proj L act D q = q := proj_fix h.dense hoff hsum
  have hw := comb_lift h.chain hc₀ h.cut_nonneg
  have hl := (h.dense.correct_lift hpc hw).1
  rw [← hq] at hl
  set t := ∑ e, |q e| with ht
  have htp : 0 < t := by
    obtain ⟨e, he⟩ := Function.ne_iff.mp hq0
    exact lt_of_lt_of_le (abs_pos.mpr he) (single_le_sum (f := fun e => |q e|) (fun _ _ => abs_nonneg _) (mem_univ e))
  have hty : t • (t⁻¹ • q) = q := by rw [smul_smul, mul_inv_cancel₀ htp.ne', one_smul]
  have hspan : ∀ c : ℕ → ℤ, ∃ s : ℝ, proj L act D (comb δ p c) = s • proj L act D (δ j₀) := fun c => by
    have h3 (i : ℕ) : ∃ s : ℝ, i < p → proj L act D (δ i) = s • proj L act D (δ j₀) := by
      by_cases hi : i < p
      · obtain ⟨s, hs⟩ := dependent h hJ hε hN h1 h2 hj₀ hi h0
        exact ⟨s, fun _ => hs⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose s hs using h3
    refine ⟨∑ i ∈ range p, c i * s i, ?_⟩
    rw [comb, map_sum, sum_smul]
    exact sum_congr rfl fun i hi => by rw [map_smul, hs i (mem_range.mp hi), smul_smul]
  obtain ⟨s₀, hs₀⟩ := hspan c₀
  rw [← hq] at hs₀
  have hs₀' : s₀ ≠ 0 := fun he => hq0 (by rw [hs₀, he, zero_smul])
  refine ⟨t, t⁻¹ • q, _, ⟨htp, fun e he => ?_, fun v => ?_, ?_, by rw [hty]; exact hl, fun c => ?_, fun c hc s hs hs0 hθ => ?_, ?_,
    fun e => ?_⟩⟩
  · rw [Pi.smul_apply, hoff e he, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hsum v, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum, abs_inv, abs_of_pos htp, ← ht]
    exact inv_mul_cancel₀ htp.ne'
  · obtain ⟨s, hs⟩ := hspan c
    refine ⟨s * s₀⁻¹ * t, ?_⟩
    rw [mul_smul, hty, hs, hs₀, smul_smul, mul_assoc, inv_mul_cancel₀ hs₀', mul_one]
  · have h3 : s • (t⁻¹ • q) ≠ 0 := smul_ne_zero hs0 (smul_ne_zero (inv_ne_zero htp.ne') hq0)
    have h4 := hmin (s • (t⁻¹ • q)) ⟨h3, c, hc, hs.symm, hθ⟩
    refine h4.trans_eq ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum, abs_inv, abs_of_pos htp, ← ht]
    rw [inv_mul_cancel₀ htp.ne', mul_one]
  · have h3 := h.dense.norm_proj_le (hw.mono (subset_refl _) h.small') (near_sub_comm.mp hn₀)
    rw [← hq] at h3
    exact h3.trans (by have := h.dense.boundP_pos; gcongr)
  · -- the maximum
    by_cases he : e ∈ D
    swap
    · rw [Pi.smul_apply, hoff e he, smul_zero, abs_zero]
      have := h.dense.boundP_pos
      positivity
    have hB : 0 ≤ boundP g * (p * cut) := mul_nonneg h.dense.boundP_pos.le hpc
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos htp, inv_mul_eq_div, div_le_div_iff₀ htp hT]
    rcases lt_or_ge T (2 * t) with h3 | h3
    · have h4 := hl.le e he
      nlinarith [abs_nonneg (q e)]
    · let j := ⌊T / t⌋₊
      have h4 : (j : ℝ) * t ≤ T := by
        rw [← le_div_iff₀ htp]
        exact Nat.floor_le (by positivity)
      have h5 : T < (j + 1) * t := by
        rw [← div_lt_iff₀ htp]
        exact Nat.lt_floor_add_one _
      have h6 : 1 ≤ j := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ htp]; linarith)
      have h7 := h.multiple_sup hl hpq j h6 h4 e he
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)] at h7
      have h8 : T ≤ 2 * (j * t) := by linarith
      calc |q e| * T ≤ |q e| * (2 * (j * t)) := by gcongr
        _ = 2 * (j * |q e|) * t := by ring
        _ ≤ 2 * (boundP g * (p * cut)) * t := by gcongr

end Closed

namespace Line

variable (l : Line L act D g cut T φ δ p t y ψ)
include l

theorem sum_univ (v : Letter n) : ∑ e with v ∈ latin L e, y e = 0 := by
  rw [← l.sum v]
  refine (sum_subset (filter_subset_filter _ (subset_univ D)) fun e he h1 => l.off e fun hD => h1 ?_).symm
  exact mem_filter.mpr ⟨hD, (mem_filter.mp he).2⟩

theorem ne_zero : y ≠ 0 := fun h0 => by
  have := l.one
  simp [h0] at this

/-- **Number of exact phases**, times the number of small multiples of the line. -/
theorem group (h : Closed L act D ρ g hot ε cut T m r φ δ p) {J k : ℕ} (hJ : 0 < J) (hε : (10 ^ 13 * J * ε) ^ J * n ≤ 1)
    {M : ℝ} (hM : ∀ e, |y e| ≤ M) (h1 : k * (t * M) ≤ 1 / 100) (h2 : k * (t * M) ≤ ε) {a b : Letter n} (ha : a ∈ act)
    (hb : b ∈ act) (hab : a.1 ≠ b.1) : (Nat.card (exactGroup L act D a b) : ℝ) * k ≤ 8 * 12 ^ J * n := by
  have h3 := box h.dense h.isHot hJ hε ha hb hab (θ := fun _ : Fin 1 => ψ) (z := fun _ => t • y) (M := fun _ => t * M)
    (N := fun _ => k) (fun _ => l.lift.eq) ?_ (fun _ e _ => ?_) (by simpa using h1) (by simpa using h2) fun _ => ?_
  · simpa using h3
  · rw [linearIndependent_unique_iff, map_smul, proj_fix h.dense l.off l.sum]
    exact smul_ne_zero l.pos.ne' l.ne_zero
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos l.pos]
    exact mul_le_mul_of_nonneg_left (hM e) l.pos.le
  · exact mul_nonneg l.pos.le ((abs_nonneg _).trans (hM (⟨0, h.dense.pos⟩, ⟨0, h.dense.pos⟩)))

/-- **Integer multiples.** The projection of a small lift of small norm on a masked domain is an integer multiple of `t` times the
projection of `y`, and the word close to the phase has the corresponding projection on `D`. -/
theorem multiple (h : Closed L act D ρ g hot ε cut T m r φ δ p) (hR : (#R : ℝ) ≤ r) (hA : (#A : ℝ) ≤ m)
    (hD' : Duplex.Dense L act' (mask L D R A) ρ g) (hl : boundP g * ∑ e ∈ D \ mask L D R A, |y e| ≤ 1 / 2)
    (hz : Lift L (mask L D R A) (1 / 100) θ z) (hT : 2 * boundP g * ∑ e ∈ mask L D R A, |z e| ≤ T) :
    ∃ (k : ℤ) (c : ℕ → ℤ), (∀ i, |c i| ≤ 1) ∧ Near (θ - word φ p c) ∧ proj L act D (comb δ p c) = (k * t) • y ∧
      proj L act' (mask L D R A) z = (k * t) • proj L act' (mask L D R A) y ∧
        |(k : ℝ)| * t ≤ 2 * boundP g * ∑ e ∈ mask L D R A, |z e| := by
  set D' := mask L D R A with hDD
  have hs : D' ⊆ D := mask_sub _ _ _ _
  have hb := one_le_boundP h.dense
  have hz0 : 0 ≤ ∑ e ∈ D', |z e| := sum_nonneg fun _ _ => abs_nonneg _
  have hTp := h.cost_pos
  obtain ⟨c, hc, hn, h1⟩ := h.capture hR hA hD' hz (by nlinarith)
  obtain ⟨s, hs1⟩ := l.span c
  rw [← hDD, hs1, map_smul] at h1
  -- the projection of `y` has norm at least one half
  have h2 : 1 / 2 ≤ ∑ e, |proj L act' D' y e| := by
    have h3 := near_mask hD' hs l.sum
    have h4 : ∑ e ∈ D', |y e| + ∑ e ∈ D \ D', |y e| = 1 := by
      rw [add_comm, sum_sdiff hs, sum_off l.off, l.one]
    have h5 : ∑ e ∈ D', |y e| ≤ ∑ e ∈ D', |proj L act' D' y e| + ∑ e ∈ D', |proj L act' D' y e - y e| := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun e _ => by
        have := abs_sub (proj L act' D' y e) (proj L act' D' y e - y e)
        rwa [sub_sub_cancel] at this
    have h6 : ∑ e ∈ D', |proj L act' D' y e| ≤ ∑ e, |proj L act' D' y e| :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
    linarith
  have h3 : |s| ≤ 2 * boundP g * ∑ e ∈ D', |z e| := by
    have h4 := hD'.proj_one z
    rw [h1] at h4
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum] at h4
    nlinarith [abs_nonneg s]
  -- remove the nearest multiple
  let k := round (s / t)
  have hk1 : |s - k * t| ≤ t / 2 := by
    have h4 := abs_sub_round (s / t)
    have h5 : s - k * t = (s / t - k) * t := by rw [sub_mul, div_mul_cancel₀ _ l.pos.ne']
    rw [h5, abs_mul, abs_of_pos l.pos]
    nlinarith [l.pos]
  have hk2 : |s - k * t| ≤ |s| := by
    have h4 := round_le (s / t) 0
    have h5 : s - k * t = (s / t - k) * t := by rw [sub_mul, div_mul_cancel₀ _ l.pos.ne']
    rw [Int.cast_zero, sub_zero] at h4
    rw [h5, abs_mul, abs_of_pos l.pos]
    calc _ ≤ |s / t| * t := mul_le_mul_of_nonneg_right h4 l.pos.le
      _ = |s| := by rw [abs_div, abs_of_pos l.pos, div_mul_cancel₀ _ l.pos.ne']
  have hw := comb_lift h.chain hc h.cut_nonneg
  have h4 : IsLift L D (correct L act D (word φ p c) (comb δ p c) - k • ψ) ((s - k * t) • y) := by
    have h5 := (h.dense.correct_lift (mul_nonneg (Nat.cast_nonneg _) h.cut_nonneg) hw).1
    rw [hs1] at h5
    have h6 := (IsLift.of_lift h5).sub ((IsLift.of_lift l.lift).zsmul k)
    rwa [smul_smul, ← sub_smul] at h6
  have hsT : |s - k * t| ≤ T := hk2.trans (h3.trans hT)
  have h5 : Lift L D (1 / 100) (correct L act D (word φ p c) (comb δ p c) - k • ψ) ((s - k * t) • y) :=
    h4.small fun e _ => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      calc _ ≤ T * (2 * (boundP g * (p * cut)) / T) := mul_le_mul hsT (l.sup e) (abs_nonneg _) hTp.le
        _ = 2 * (boundP g * (p * cut)) := mul_div_cancel₀ _ hTp.ne'
        _ ≤ 1 / 100 := h.small
  have h6 : ∑ e ∈ D, |((s - k * t) • y) e| = |s - k * t| := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]
    rw [sum_off l.off, l.one, mul_one]
  obtain ⟨c', hc', hn', h7⟩ := h.capture_self h5 (h6.trans_le hsT)
  rw [map_smul, proj_fix h.dense l.off l.sum] at h7
  have h8 : s - k * t = 0 := by
    by_contra h0
    have h9 := l.least c' hc' _ h7.symm h0 ⟨_, h5.cost_le.trans (h6.trans_le hsT), hn'⟩
    linarith [l.pos]
  have h9 : s = k * t := sub_eq_zero.mp h8
  refine ⟨k, c, hc, hn, by rw [hs1, h9], by rw [h1, h9], ?_⟩
  rw [← abs_of_pos l.pos, ← abs_mul, ← h9]
  exact h3

/-- **Extension of exact phases.** -/
theorem extend (h : Closed L act D ρ g hot ε cut T m r φ δ p) (hR : (#R : ℝ) ≤ r) (hA : (#A : ℝ) ≤ m)
    (hD' : Duplex.Dense L act' (mask L D R A) ρ g) (hl : boundP g * ∑ e ∈ D \ mask L D R A, |y e| ≤ 1 / 2)
    (hθ : ∀ e ∈ mask L D R A, cellSum (latin L) θ e = 0) : ∃ χ : Phase n, (∀ e ∈ D, cellSum (latin L) χ e = 0) ∧
      ∃ γ : Fin 3 → UnitAddCircle, ∑ i, γ i = 0 ∧ ∀ v ∈ act', θ v = χ v + γ v.1 := by
  obtain ⟨k, c, hc, hn, h1, -, h2⟩ := l.multiple h hR hA hD' hl ((Lift.zero hθ).mono (subset_refl _) (by norm_num))
    (by simpa using h.cost_pos.le)
  refine h.extend_of_zero hD' hθ hc hn ?_
  have h3 : |(k : ℝ)| * t ≤ 0 := by simpa using h2
  have h4 : (k : ℝ) * t = 0 := by
    rw [← abs_eq_zero, abs_mul, abs_of_pos l.pos]
    exact le_antisymm h3 (mul_nonneg (abs_nonneg _) l.pos.le)
  rw [h1, h4, zero_smul]

end Line

end

end Duplex.Closure
