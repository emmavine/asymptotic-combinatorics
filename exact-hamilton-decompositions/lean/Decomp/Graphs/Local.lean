module

public import Mathlib
public import Decomp.Graphs.Sphere
public import Decomp.Graphs.Numbers

@[expose] public section

/-!
# Dispersion of the generalized Johnson graphs of polynomial degree

If `d ≤ w ^ A`, then `s` or `v - k - s` is at most `⌈2 A⌉ + 1`. The comparison with the cube then bounds the norm on the sets of
size `w ^ E` by `w ^ (-1/4)`, as soon as `w` is large in terms of `A` and `E` alone.
-/

namespace Decomp.Graphs

open Finset Filter Realization

variable {v k s w : ℕ}

lemma choose_mono {m c : ℕ} : ∀ s, c ≤ s → s ≤ m / 2 → m.choose c ≤ m.choose s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ s _ ih => exact fun h => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma choose_mono' {m c s : ℕ} (h1 : c ≤ s) (h2 : c ≤ m - s) (h3 : s ≤ m) : m.choose c ≤ m.choose s := by
  rcases le_total s (m / 2) with h | h
  · exact choose_mono s h1 h
  · rcases h.eq_or_lt with h | h
    · exact choose_mono s h1 (by omega)
    · rw [← Nat.choose_symm h3]
      exact choose_mono (m - s) h2 (by omega)

/-- One of the two numbers `s`, `v - k - s` is bounded. -/
lemma Params.bounded (h : Params v k s) {A : ℝ} (hd : (johnsonDegree v k s : ℝ) ≤ (w : ℝ) ^ A) (hw : 2 ≤ w) {C : ℕ}
    (hC : 2 * A < C) (hC1 : 1 ≤ C) (hk : (C : ℝ) * (w : ℝ) ^ (1 / 2 : ℝ) ≤ k) : s ≤ C ∨ v - k - s ≤ C := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : (v - k).choose C ≤ johnsonDegree v k s :=
    (choose_mono' (m := v - k) hc.1.le hc.2.le (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.choose_pos h2))
  have e2 := pow_le_pow_mul_choose C (v - k) (by omega)
  have hw1 : (1 : ℝ) < w := by exact_mod_cast (show 1 < w by omega)
  have hw0 : (0 : ℝ) < w := by linarith
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC1
  have e3 : (C : ℝ) ^ C * ((w : ℝ) ^ (1 / 2 : ℝ)) ^ C ≤ (C : ℝ) ^ C * johnsonDegree v k s := by
    rw [← mul_pow]
    calc ((C : ℝ) * (w : ℝ) ^ (1 / 2 : ℝ)) ^ C ≤ (k : ℝ) ^ C := pow_le_pow_left₀ (by positivity) hk C
      _ ≤ ((v - k : ℕ) : ℝ) ^ C := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show k ≤ v - k by omega)) C
      _ ≤ (C : ℝ) ^ C * ((v - k).choose C : ℕ) := by exact_mod_cast e2
      _ ≤ _ := by gcongr
  have e4 := (le_of_mul_le_mul_left e3 (by positivity)).trans hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le] at e4
  have e5 := (Real.rpow_le_rpow_left_iff hw1).1 e4
  linarith

lemma final_ineq {x k q u d c : ℝ} {l : ℕ} (hl : 1 ≤ l) (hk : 0 < k) (hx : 0 ≤ x) (hq : 0 ≤ q) (hu : 1 ≤ u) (hc : 0 ≤ c)
    (h1 : (k * x) ^ l ≤ c ^ l * d ^ 2) (h2 : 16 * c * q * u ≤ k) : (16 * x * q) ^ l ≤ u⁻¹ * d ^ 2 := by
  have hu0 : 0 < u := by linarith
  refine le_of_mul_le_mul_left ?_ (pow_pos hk l)
  have h3 : 16 * q * c ≤ k * u⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hu0]
    linarith
  have h4 : (u⁻¹) ^ l ≤ u⁻¹ := pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hu) (by omega)
  calc k ^ l * (16 * x * q) ^ l = (16 * q) ^ l * (k * x) ^ l := by rw [← mul_pow, ← mul_pow]; ring
    _ ≤ (16 * q) ^ l * (c ^ l * d ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (16 * q * c) ^ l * d ^ 2 := by rw [← mul_assoc, ← mul_pow]
    _ ≤ (k * u⁻¹) ^ l * d ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 l) (sq_nonneg d)
    _ = k ^ l * ((u⁻¹) ^ l * d ^ 2) := by rw [mul_pow]; ring
    _ ≤ k ^ l * (u⁻¹ * d ^ 2) := by gcongr

/-- **Dispersion.** The threshold function `nn` depends on `A` only. -/
theorem johnson_local {A : ℝ} (hA : 1 ≤ A) : ∃ nn : ℕ → ℕ, ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ v k s : ℕ, Params v k s → IsScale w v k →
    (johnsonDegree v k s : ℝ) ≤ (w : ℝ) ^ A → ∀ E : ℕ, nn E ≤ w → ∀ S T : Finset (Subsets v k),
      (S.card : ℝ) ≤ (w : ℝ) ^ E → (T.card : ℝ) ≤ (w : ℝ) ^ E →
        LocalNormLE (walkMatrix (johnson v k s) (johnsonDegree v k s)) S T ((w : ℝ) ^ (-(1 / 4 : ℝ))) := by
  set C : ℕ := ⌈2 * A⌉₊ + 1 with hC
  have hCA : 2 * A < C := by
    have := Nat.le_ceil (2 * A)
    rw [hC]; push_cast; linarith
  have hC1 : 1 ≤ C := by omega
  have hC1' : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  choose nn hnn using fun E : ℕ => eventually_atTop.1
    (eventually_k hA (show (0 : ℝ) ≤ 16 * (3 * C ^ 2) by positivity) (Nat.cast_nonneg (2 * E + 2 * C)))
  refine ⟨nn, max 2 (nn 0), fun w hw v k s h hsc hd E hE S T hS hT => ?_⟩
  have hw2 : 2 ≤ w := (le_max_left _ _).trans hw
  have hw2' : (2 : ℝ) ≤ w := by exact_mod_cast hw2
  have hw0 : (0 : ℝ) < w := by linarith
  have hd0 : 0 < johnsonDegree v k s := degree_pos h.s_le h.lt.le
  have hv3 : 3 ≤ v := by have := h.s_pos; have := h.s_le; have := h.two_k; have := h.lt; omega
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h.s_pos.trans h.s_le
  have hvd : (v : ℝ) ≤ 2 * (w : ℝ) ^ A := by
    have : (v : ℝ) ≤ 2 * johnsonDegree v k s := by exact_mod_cast h.v_le_degree
    linarith
  have hkw := hsc.le_k_log h
  set u : ℝ := (w : ℝ) ^ (1 / 2 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow (by linarith) (by norm_num)
  have hlog : 0 ≤ Real.logb 2 v := Real.logb_nonneg one_lt_two hv1
  -- the bounded parameter
  have hbdd : (C : ℝ) * u ≤ k := by
    have h1 := hnn 0 w ((le_max_right _ _).trans hw) k v hk0.le hv1 hvd hkw
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) h1
    have h2 : 0 ≤ ((2 * 0 + 2 * C : ℕ) : ℝ) * Real.logb 2 v := mul_nonneg (Nat.cast_nonneg _) hlog
    have h3 : (C : ℝ) ≤ 16 * (3 * C ^ 2) := by nlinarith
    exact h3.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hCk : C ≤ k := by
    have : (C : ℝ) ≤ k := (le_mul_of_one_le_right (by positivity) hu1).trans hbdd
    exact_mod_cast this
  set q : ℝ := 1 + ((2 * E + 2 * C : ℕ) : ℝ) * Real.logb 2 v with hq
  have hq0 : 0 ≤ q := by positivity
  have hmain : 16 * (3 * (C : ℝ) ^ 2) * q * u ≤ k := hnn E w hE k v hk0.le hv1 hvd hkw
  have hb : ((w : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = u⁻¹ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le, ← Real.rpow_neg hw0.le]; norm_num
  -- sizes
  have hsize : ∀ l ≤ 2 * C, S.card * v ^ l ≤ v ^ (2 * E + 2 * C) := by
    intro l hl
    have h1 : S.card ≤ w ^ E := by exact_mod_cast hS
    have h2 : w ≤ v ^ 2 := (hsc.le_v h).trans (by nlinarith)
    rw [pow_add]
    refine Nat.mul_le_mul (h1.trans ?_) (Nat.pow_le_pow_right (by omega) hl)
    rw [pow_mul]
    exact Nat.pow_le_pow_left h2 E
  rcases h.bounded hd hw2 hCA hC1 hbdd with hs | hs
  · refine localNorm_of_cube h.s_pos (by omega) (l := 2 * s) (C := 2 * E + 2 * C) ind ind ind_injective ind_injective
      (fun X Y hXY => by rw [dist_ind, hXY]) (hsize _ (by omega)) hd0 ?_
    rw [hb]
    refine final_ineq (by have := h.s_pos; omega) hk0 (by linarith) hq0 hu1 (by positivity) ?_ hmain
    exact_mod_cast h.degree_first hs
  · have h5 := h.s_le
    have h6 := h.lt
    have h7 := h.two_k
    refine localNorm_of_cube h.s_pos (by omega) (l := v - 2 * s) (C := 2 * E + 2 * C) ind ind' ind_injective ind'_injective
      (fun X Y hXY => by rw [dist_ind', hXY]) (hsize _ (by omega)) hd0 ?_
    rw [hb]
    refine final_ineq (by omega) hk0 (by linarith) hq0 hu1 (by positivity) ?_ hmain
    exact_mod_cast h.degree_second hs hCk

end Decomp.Graphs
