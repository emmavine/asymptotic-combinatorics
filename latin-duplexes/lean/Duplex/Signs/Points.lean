module

public import Duplex.Signs.Paint

@[expose] public section

/-!
# Stationary points of a painted law

Above the value `5/8` a stationary point takes the same value on both copies of a letter, so the original and the
painted law have the same stationary points. The phase conditions follow.
-/

namespace Duplex.Signs
open Finset Function Duplex
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {T : Twins m} {η : ℝ} {s μ : Triple m → ℝ}

/-- Test of the stationary equations against a function of one coordinate. -/
theorem test_equation {W : Triple m → ℝ} {u : Vect m} {lam : ℝ} (hs : Stationary W u lam) (i : Fin 3) (w : Fin m → ℂ) :
    (lam : ℂ) * ∑ a, w a * conj (u i a) = m * cubic W (update u i w) := by
  have h1 : ∀ e : Triple m, ∏ j, update u i w j (e j) = w (e i) * ∏ j ∈ univ.erase i, u j (e j) := by
    intro e
    rw [← mul_prod_erase _ _ (mem_univ i), update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [cubic, mul_sum, mul_sum, ← sum_fiberwise univ (fun e : Triple m => e i)]
  refine sum_congr rfl fun a _ => ?_
  have h2 := hs.2.2 i a
  calc _ = w a * (lam * conj (u i a)) := by ring
    _ = _ := by
      rw [← h2, mul_sum, mul_sum]
      refine sum_congr rfl fun e he => ?_
      rw [h1, (mem_filter.mp he).2]; ring

theorem odd_fixed {i : Fin 3} {x : Fin m} (f : Fin m → ℂ) (h : T.twin i x = x) : T.odd i f x = 0 := by
  rw [T.odd_eq, T.sign_fixed h]; simp

theorem even_signed (i : Fin 3) (f : Fin m → ℂ) : T.even i (fun x => T.sign i x * T.odd i f x) = 0 := by
  funext x
  simp only [Twins.even, T.sign_twin, T.odd_twin]
  push_cast; simp

theorem odd_signed (i : Fin 3) (f : Fin m → ℂ) : T.odd i (fun x => T.sign i x * T.odd i f x) = T.odd i f := by
  funext x
  by_cases h : T.twin i x = x
  · rw [odd_fixed _ h, odd_fixed _ h]
  · have hs := T.sign_sq i x
    rw [if_neg h] at hs
    have hs' : (T.sign i x : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    rw [T.odd_eq i (fun x => T.sign i x * T.odd i f x)]
    simp only [T.sign_twin, T.odd_twin]
    push_cast
    linear_combination T.odd i f x * hs'

theorem inner_signed (i : Fin 3) (f : Fin m → ℂ) :
    ∑ a, T.sign i a * T.odd i f a * conj (f a) = ((∑ a, ‖T.odd i f a‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := T.sum_twin i fun a => T.sign i a * T.odd i f a * conj (f a)
  simp only [T.sign_twin, T.odd_twin] at h1
  have h2 : ∀ a, ((‖T.odd i f a‖ ^ 2 : ℝ) : ℂ) = (T.sign i a * T.odd i f a * conj (f a) +
      ((-T.sign i a : ℝ) : ℂ) * T.odd i f a * conj (f (T.twin i a))) / 2 := by
    intro a
    have h3 : conj (T.odd i f a) = T.sign i a * (conj (f a) - conj (f (T.twin i a))) / 2 := by
      rw [T.odd_eq]; simp [Complex.conj_ofNat]
    have h4 : ((‖T.odd i f a‖ ^ 2 : ℝ) : ℂ) = T.odd i f a * conj (T.odd i f a) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h4, h3]; push_cast; ring
  rw [Complex.ofReal_sum, sum_congr rfl fun a _ => h2 a, ← sum_div, sum_add_distrib, h1]
  ring

/-- The odd parts satisfy a cubic relation. -/
theorem Colored.odd_relation (h : Colored T η s μ) {u : Vect m} {lam : ℝ} (hs : Stationary (paint T η s μ) u lam)
    (i : Fin 3) : ((lam * ∑ a, ‖T.odd i (u i) a‖ ^ 2 : ℝ) : ℂ) =
      m * (η * cubic (fun e => μ e * s e) fun j => T.odd j (u j)) := by
  have h1 := test_equation hs i fun x => T.sign i x * T.odd i (u i) x
  rw [inner_signed, h.cubic_eq] at h1
  have h2 : cubic μ (fun j => T.even j (update u i (fun x => T.sign i x * T.odd i (u i) x) j)) = 0 := by
    refine sum_eq_zero fun e _ => ?_
    rw [prod_eq_zero (mem_univ i), mul_zero]
    change T.even i (update u i _ i) (e i) = 0
    rw [update_self, even_signed]; rfl
  have h3 : (fun j => T.odd j (update u i (fun x => T.sign i x * T.odd i (u i) x) j)) = fun j => T.odd j (u j) := by
    funext j
    by_cases hj : j = i
    · subst hj; rw [update_self, odd_signed]
    · rw [update_of_ne hj]
  rw [h2, h3, zero_add] at h1
  rw [Complex.ofReal_mul]
  exact h1

theorem Colored.odd_zero (h : Colored T η s μ) (hm : 0 < m) (hn : ∀ u, Unit u → ‖cubic μ u‖ ≤ 5 / 2) {u : Vect m}
    {lam : ℝ} (hs : Stationary (paint T η s μ) u lam) (hl : 5 / 8 < lam) (i : Fin 3) : size (T.odd i (u i)) = 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2 := cubic_le_of_abs hm hn h.signed_abs fun i => T.odd i (u i)
  have h1 : ∀ i, lam * size (T.odd i (u i)) ^ 2 ≤ 5 / 8 * ∏ j, size (T.odd j (u j)) := by
    intro i
    have h3 := congrArg norm (h.odd_relation hs i)
    rw [Complex.norm_real, norm_mul (m : ℂ), norm_mul (η : ℂ), Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg h.nonneg, abs_of_nonneg (mul_nonneg hs.2.1.le (sum_nonneg fun _ _ => by positivity))] at h3
    rw [size_sq, ← mul_div_assoc, h3, mul_div_cancel_left₀ _ hm'.ne']
    have := mul_le_mul h.small h2 (norm_nonneg _) (by norm_num)
    linarith
  rw [Fin.prod_univ_three] at h1
  have b : ∀ i, size (T.odd i (u i)) ≤ 1 := fun i => by
    nlinarith [h.size_split hm hs.1 i, size_nonneg (T.odd i (u i)), sq_nonneg (size (T.even i (u i)))]
  have n : ∀ i, 0 ≤ size (T.odd i (u i)) := fun i => size_nonneg _
  have e0 := h1 0; have e1 := h1 1; have e2 := h1 2
  have b0 := b 0; have b1 := b 1; have b2 := b 2
  have n0 := n 0; have n1 := n 1; have n2 := n 2
  have key : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → z ≤ 1 → x ≤ 1 → y ≤ 1 →
      lam * x ^ 2 ≤ 5 / 8 * (x * y * z) → lam * y ^ 2 ≤ 5 / 8 * (x * y * z) → x = 0 ∧ y = 0 := by
    intro x y z hx hy hz hz1 _ _ h1 h2
    have h3 : x * y * z ≤ x * y := mul_le_of_le_one_right (mul_nonneg hx hy) hz1
    have h4 : (lam - 5 / 8) * (x ^ 2 + y ^ 2) ≤ 0 := by nlinarith [sq_nonneg (x - y)]
    have h5 : x ^ 2 + y ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos (sub_pos.mpr hl) hc]
    constructor <;> nlinarith
  obtain ⟨k0, k1⟩ := key _ _ _ n0 n1 n2 b2 b0 b1 e0 e1
  obtain ⟨-, k2⟩ := key _ _ _ n0 n2 n1 b1 b0 b2 (by convert e0 using 1; ring) (by convert e2 using 1; ring)
  fin_cases i
  · exact k0
  · exact k1
  · exact k2

/-- A stationary point of value more than `5/8` is constant on the copies of a letter. -/
theorem Colored.constant (h : Colored T η s μ) (hm : 0 < m) (hn : ∀ u, Unit u → ‖cubic μ u‖ ≤ 5 / 2) {u : Vect m}
    {lam : ℝ} (hs : Stationary (paint T η s μ) u lam) (hl : 5 / 8 < lam) (i : Fin 3) (x : Fin m) :
    u i (T.twin i x) = u i x := by
  by_cases hx : T.twin i x = x
  · rw [hx]
  have h0 := size_sq (T.odd i (u i))
  rw [h.odd_zero hm hn hs hl i, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff,
    or_iff_left (Nat.cast_pos.mpr hm).ne', sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h0
  have h1 : T.odd i (u i) x = 0 := by simpa using h0 x (mem_univ x)
  have hs := T.sign_sq i x
  rw [if_neg hx] at hs
  have hs' : (T.sign i x : ℂ) ≠ 0 := by
    intro h
    have : T.sign i x = 0 := by exact_mod_cast h
    rw [this] at hs; norm_num at hs
  rw [T.odd_eq, div_eq_zero_iff, or_iff_left two_ne_zero, mul_eq_zero, or_iff_right hs', sub_eq_zero] at h1
  exact h1.symm

/-- On such points both laws have the same equations. -/
theorem Colored.equations (h : Colored T η s μ) {u : Vect m} (hu : ∀ i x, u i (T.twin i x) = u i x) (i : Fin 3)
    (a : Fin m) : ∑ e : Triple m with e i = a, (paint T η s μ e : ℂ) * ∏ j ∈ univ.erase i, u j (e j) =
      ∑ e : Triple m with e i = a, (μ e : ℂ) * ∏ j ∈ univ.erase i, u j (e j) := by
  obtain ⟨k, hki⟩ : ∃ k : Fin 3, k ≠ i := by revert i; decide
  have h0 : ∑ e : Triple m, (if e i = a then
      (μ e : ℂ) * ((η * (s e * signs T e) : ℝ) : ℂ) * ∏ j ∈ univ.erase i, u j (e j) else 0) = 0 := by
    apply T.sum_zero' k
    intro e
    have hp : ∏ j ∈ univ.erase i, u j (T.flip k e j) = ∏ j ∈ univ.erase i, u j (e j) := by
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j = k
      · subst hj; rw [T.flip_same, hu]
      · rw [T.flip_other hj]
    rw [T.flip_other hki.symm, h.flat, h.colors, signs_flip, hp]
    split_ifs
    · push_cast; ring
    · simp
  rw [sum_filter, sum_filter, ← add_zero (∑ e : Triple m, if e i = a then (μ e : ℂ) * _ else 0), ← h0,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs
  · rw [paint]; push_cast; ring
  · ring

theorem Colored.stationary (h : Colored T η s μ) (hm : 0 < m) (hn : ∀ u, Unit u → ‖cubic μ u‖ ≤ 5 / 2) (u : Vect m)
    {lam : ℝ} (hl : 5 / 8 < lam) : Stationary μ u lam ↔ Stationary (paint T η s μ) u lam := by
  constructor
  · intro hs
    have h1 : Stationary (paint T 0 s μ) u lam := by rwa [paint_zero]
    refine ⟨hs.1, hs.2.1, fun i a => ?_⟩
    rw [h.equations fun i x => h.plain.constant hm hn h1 hl i x]
    exact hs.2.2 i a
  · intro hs
    refine ⟨hs.1, hs.2.1, fun i a => ?_⟩
    rw [← h.equations fun i x => h.constant hm hn hs hl i x]
    exact hs.2.2 i a

/-- The peaks are the same. -/
theorem Colored.peak (h : Colored T η s μ) (hm : 0 < m) (hn : ∀ u, Unit u → ‖cubic μ u‖ ≤ 5 / 2)
    (hlog : 30 * Real.log m < 3 / 8 * m) (t : ℝ) (u : Vect m) (lam : ℝ) :
    Peak t μ u lam ↔ Peak t (paint T η s μ) u lam := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : m * (1 - lam) ≤ 30 * Real.log m → 5 / 8 < lam := fun h => by
    by_contra hc
    nlinarith [not_lt.mp hc]
  exact ⟨fun ⟨a, b, c⟩ => ⟨(h.stationary hm hn u (h1 b)).mp a, b, c⟩,
    fun ⟨a, b, c⟩ => ⟨(h.stationary hm hn u (h1 b)).mpr a, b, c⟩⟩

theorem Colored.coherent (h : Colored T η s μ) (hm : 0 < m) (hn : ∀ u, Unit u → ‖cubic μ u‖ ≤ 5 / 2)
    (hlog : 30 * Real.log m < 3 / 8 * m) {t δ : ℝ} (hc : Coherent t δ μ) : Coherent t δ (paint T η s μ) := by
  intro u lam hp
  obtain ⟨a, b, c⟩ := hc u lam ((h.peak hm hn hlog t u lam).mpr hp)
  exact ⟨a, b, fun e he => c e ((h.support e).mp he)⟩

/-- The energy of phases decreases by a factor at most `4/3`. -/
theorem Colored.fewPhases (h : Colored T η s μ) {c θ : ℝ} (hf : FewPhases c (4 / 3 * θ) μ) :
    FewPhases c θ (paint T η s μ) := by
  intro P hP hsep
  refine hf P (fun φ hφ => ⟨(hP φ hφ).1, ?_⟩) hsep
  have h1 := (hP φ hφ).2
  have h2 : 3 / 4 * ∑ e, μ e * ‖1 - ∏ i, φ i (e i)‖ ^ 2 ≤
      ∑ e, paint T η s μ e * ‖1 - ∏ i, φ i (e i)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.lower e) (by positivity)
  linarith

end

end Duplex.Signs
