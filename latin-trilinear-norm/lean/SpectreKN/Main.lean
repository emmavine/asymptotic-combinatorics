module

public import SpectreKN.Consequences
public import SpectreKN.Light
public import SpectreKN.Heavy
public import Spectre.Net.Main

/-!
# The theorem: first rounds (net, light and heavy triples), then all the rounds (classes and exchangeability)
-/

@[expose] public section


namespace SpectreKN

open Finset Equiv DiscrepancyKN Sequential OneFactorizations Filter
open Spectre (along)
open scoped Classical Topology

variable {N T : ℕ}

/-- The form restricted to the first rounds. -/
noncomputable def firstTri (σ : Fin T → Perm (Fin N)) (x : Fin T → ℝ) (y z : Fin N → ℝ) : ℝ :=
  ∑ j, x j * (∑ v, y v * z (σ j v) - (∑ v, y v) * (∑ w, z w) / N)

noncomputable def ext0 (x : Fin T → ℝ) (r : ℕ) : ℝ := if h : r < T then x ⟨r, h⟩ else 0

theorem ext0_val (x : Fin T → ℝ) (j : Fin T) : ext0 x j.val = x j := by
  unfold ext0; rw [dif_pos j.isLt]

/-- The light triples. -/
noncomputable def lightF (x : Fin T → ℝ) (y z : Fin N → ℝ) (r : ℕ) (u v : Fin N) : ℝ :=
  if u ≠ v ∧ |ext0 x r * y u * z v| ≤ 16 / N then ext0 x r * y u * z v else 0

theorem lightF_diag (x : Fin T → ℝ) (y z : Fin N → ℝ) (r : ℕ) (u : Fin N) : lightF x y z r u u = 0 :=
  if_neg fun h => h.1 rfl

theorem lightF_le (x : Fin T → ℝ) (y z : Fin N → ℝ) (r : ℕ) (u v : Fin N) : |lightF x y z r u v| ≤ 16 / N := by
  unfold lightF
  split_ifs with h
  · exact h.2
  · rw [abs_zero]; positivity

theorem lightF_sq (x : Fin T → ℝ) (y z : Fin N → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1) (hy : ∑ i, y i ^ 2 ≤ 1)
    (hz : ∑ i, z i ^ 2 ≤ 1) : ∑ r ∈ range T, ∑ u, ∑ v, lightF x y z r u v ^ 2 ≤ 1 := by
  have le : ∀ r u v, lightF x y z r u v ^ 2 ≤ ext0 x r ^ 2 * (y u ^ 2 * z v ^ 2) := by
    intro r u v
    unfold lightF
    split_ifs
    · exact le_of_eq (by ring)
    · rw [zero_pow two_ne_zero]; positivity
  have X : ∑ r ∈ range T, ext0 x r ^ 2 = ∑ i, x i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => ext0 x r ^ 2)]
    simp only [ext0_val]
  refine (sum_le_sum fun r _ => sum_le_sum fun u _ => sum_le_sum fun v _ => le r u v).trans ?_
  simp only [← mul_sum]
  rw [← sum_mul, ← sum_mul, X]
  refine mul_le_one₀ hx (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_le_one₀ hy (sum_nonneg fun _ _ => sq_nonneg _) hz)

theorem firstTri_le (hN : 1000 ≤ N) (TN : 1000 * T ≤ N) {σ : Fin T → Perm (Fin N)} (hσ : IsPartial σ)
    (x : Fin T → ℝ) (y z : Fin N → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1) (hy : ∑ i, y i ^ 2 ≤ 1) (hz : ∑ i, z i ^ 2 ≤ 1)
    (x' : Fin N → ℝ) (hx' : ∀ j : Fin T, ∀ h : j.val < N, x' ⟨j.val, h⟩ = x j) :
    |firstTri σ x y z| ≤ |dev (T := T) (lightF x y z) σ| + heavySum σ x' y z + 2 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have m0 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have me : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  set m : ℝ := ((N - 1 : ℕ) : ℝ) with hm
  set T3 : Fin T → Fin N → Fin N → ℝ := fun j u v => x j * y u * z v with hT3
  set H : Fin T → Fin N → Fin N → ℝ := fun j u v =>
    if u ≠ v ∧ ¬|x j * y u * z v| ≤ 16 / N then x j * y u * z v else 0 with hH
  have nofix : ∀ (j : Fin T) v, σ j v ≠ v := fun j v => (hσ.1 j).1 v
  have split : ∀ (j : Fin T) u v, u ≠ v → x j * y u * z v = lightF x y z j.val u v + H j u v := by
    intro j u v ne
    unfold lightF
    simp only [hH, ext0_val]
    by_cases s : |x j * y u * z v| ≤ 16 / N
    · rw [if_pos ⟨ne, s⟩, if_neg (fun h => h.2 s), add_zero]
    · rw [if_neg (fun h => s h.2), if_pos ⟨ne, s⟩, zero_add]
  set SY := ∑ v, y v with hSY
  set SZ := ∑ w, z w with hSZ
  set SX := ∑ j, x j with hSX
  set D := ∑ v, y v * z v with hD
  have tot_j : ∀ j : Fin T, total (lightF x y z j.val) = x j * (SY * SZ - D) - ∑ u, ∑ v, H j u v := by
    intro j
    have e : ∀ u v, lightF x y z j.val u v = x j * y u * z v - (if u = v then x j * y u * z v else 0) - H j u v := by
      intro u v
      by_cases q : u = v
      · subst q
        have h0 : H j u u = 0 := if_neg fun h => h.1 rfl
        rw [lightF_diag, h0, if_pos rfl]; ring
      · rw [if_neg q, split j u v q]; ring
    unfold total
    simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    have a : ∑ u, ∑ v, x j * y u * z v = x j * (SY * SZ) := by
      rw [hSY, hSZ, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by ring
    have b : ∑ u, x j * y u * z u = x j * D := by
      rw [hD, mul_sum]; exact sum_congr rfl fun u _ => by ring
    rw [a, b]; ring
  have row : ∀ j : Fin T, x j * ∑ v, y v * z (σ j v) =
      along (lightF x y z j.val) (σ j) + ∑ v, H j v (σ j v) := by
    intro j
    unfold along
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← split j v (σ j v) (nofix j v).symm]; ring
  have dv : dev (T := T) (lightF x y z) σ =
      ∑ j : Fin T, (along (lightF x y z j.val) (σ j) - total (lightF x y z j.val) / m) := by
    unfold dev
    rw [← Fin.sum_univ_eq_sum_range (fun r => along (lightF x y z r) (rnd σ r) - total (lightF x y z r) / m)]
    simp only [rnd_val]
  set HS := ∑ j : Fin T, ∑ v, H j v (σ j v) with hHS
  set HM := ∑ j : Fin T, ∑ u, ∑ v, H j u v with hHM
  have main : firstTri σ x y z = dev (T := T) (lightF x y z) σ +
      (SX * (SY * SZ - D) / m - SX * (SY * SZ) / N) - HM / m + HS := by
    have a : firstTri σ x y z = ∑ j : Fin T, (x j * ∑ v, y v * z (σ j v)) - SX * (SY * SZ) / N := by
      have r : ∀ j : Fin T, x j * (∑ v, y v * z (σ j v) - SY * SZ / N) =
          x j * ∑ v, y v * z (σ j v) - x j * (SY * SZ / N) := fun j => by ring
      show ∑ j : Fin T, x j * (∑ v, y v * z (σ j v) - SY * SZ / N) = _
      rw [sum_congr rfl fun j _ => r j, sum_sub_distrib, ← sum_mul (s := univ) (f := x), ← hSX]
      ring
    have b : ∑ j : Fin T, total (lightF x y z j.val) / m = SX * (SY * SZ - D) / m - HM / m := by
      rw [← sum_div]
      simp only [tot_j]
      rw [sum_sub_distrib, ← sum_mul, ← hSX, ← hHM, sub_div]
    rw [a, dv, sum_sub_distrib, b, sum_congr rfl fun j _ => row j, sum_add_distrib, ← hHS]
    ring
  -- the centering
  have SY2 : SY ^ 2 ≤ N := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := y)
    rw [card_univ, Fintype.card_fin] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hy n0.le)
  have SZ2 : SZ ^ 2 ≤ N := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := z)
    rw [card_univ, Fintype.card_fin] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hz n0.le)
  have YZ : |SY * SZ| ≤ N := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|SY| - |SZ|), sq_abs SY, sq_abs SZ]
  have D1 : |D| ≤ 1 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N)) y z
    rw [← hD] at h
    refine abs_le_of_sq_le_sq ?_ zero_le_one
    rw [one_pow]
    exact h.trans (mul_le_one₀ hy (sum_nonneg fun _ _ => sq_nonneg _) hz)
  have SXT : |SX| ≤ T := by
    have one : ∀ j : Fin T, |x j| ≤ 1 := by
      intro j
      refine abs_le_of_sq_le_sq ?_ zero_le_one
      rw [one_pow]
      exact (single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans hx
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => one j).trans (le_of_eq ?_))
    simp
  have centre : |SX * (SY * SZ - D) / m - SX * (SY * SZ) / N| ≤ 1 := by
    have e : SX * (SY * SZ - D) / m - SX * (SY * SZ) / N = SX * (SY * SZ / N - D) / m := by
      rw [me]
      have h1 : (N : ℝ) - 1 ≠ 0 := by rw [← me]; exact m0.ne'
      have := n0.ne'
      field_simp
      ring
    have b : |SY * SZ / N - D| ≤ 2 := by
      have a : |SY * SZ / N| ≤ 1 := by
        rw [abs_div, abs_of_pos n0, div_le_one n0]; exact YZ
      exact (abs_sub _ _).trans (by linarith)
    rw [e, abs_div, abs_of_pos m0, div_le_one m0, abs_mul]
    refine (mul_le_mul SXT b (abs_nonneg _) (Nat.cast_nonneg _)).trans ?_
    rw [hm]
    exact_mod_cast (show T * 2 ≤ N - 1 by omega)
  -- the mean of the heavy triples
  have HMb : |HM / m| ≤ 1 := by
    have cell : ∀ j u v, |H j u v| ≤ N / 16 * (x j ^ 2 * (y u ^ 2 * z v ^ 2)) := by
      intro j u v
      simp only [hH]
      split_ifs with h
      swap
      · rw [abs_zero]; positivity
      have big := (not_le.1 h.2).le
      have e : x j ^ 2 * (y u ^ 2 * z v ^ 2) = |x j * y u * z v| ^ 2 := by rw [sq_abs]; ring
      rw [e, sq, ← mul_assoc]
      refine le_mul_of_one_le_left (abs_nonneg _) ?_
      have := mul_le_mul_of_nonneg_left big (show (0 : ℝ) ≤ N / 16 by positivity)
      refine le_trans (le_of_eq ?_) this
      have := n0.ne'
      field_simp
    have s : |HM| ≤ N / 16 := by
      have a : |HM| ≤ ∑ j : Fin T, ∑ u, ∑ v, N / 16 * (x j ^ 2 * (y u ^ 2 * z v ^ 2)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => cell j u v)
      refine a.trans ?_
      simp only [← mul_sum]
      rw [← sum_mul]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← sum_mul]
      exact mul_le_one₀ hx (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
        (mul_le_one₀ hy (sum_nonneg fun _ _ => sq_nonneg _) hz)
    rw [abs_div, abs_of_pos m0, div_le_one m0]
    refine s.trans ?_
    rw [me]
    have : (1000 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have HSb : |HS| ≤ heavySum σ x' y z := by
    unfold heavySum
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have jN : j.val < N := by have := j.isLt; omega
    rw [dif_pos jN, hx' j jN]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    simp only [hH]
    by_cases s : |x j * y v * z (σ j v)| ≤ 16 / N
    · rw [if_neg (fun h => h.2 s), if_neg (not_lt.2 s), abs_zero]
    · rw [if_pos ⟨(nofix j v).symm, s⟩, if_pos (not_le.1 s)]
  rw [main]
  have t1 := abs_add_le (dev (T := T) (lightF x y z) σ + (SX * (SY * SZ - D) / m - SX * (SY * SZ) / N) - HM / m) HS
  have t2 := abs_sub (dev (T := T) (lightF x y z) σ + (SX * (SY * SZ - D) / m - SX * (SY * SZ) / N)) (HM / m)
  have t3 := abs_add_le (dev (T := T) (lightF x y z) σ) (SX * (SY * SZ - D) / m - SX * (SY * SZ) / N)
  linarith

/-- The bound for the first rounds, built one after the other. -/
theorem firstRows : ∃ C ≥ 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ T : ℕ, 0 < T → 1000 * T ≤ N →
    ∑ σ : Fin T → Perm (Fin N), (if ∃ x : Fin T → ℝ, ∃ y z : Fin N → ℝ,
      C * (norm2 x * norm2 y * norm2 z) < |firstTri σ x y z| then qW σ else 0) ≤
      2 * Real.exp (-(N : ℝ)) + 4 / (N : ℝ) := by
  obtain ⟨C, nl, light⟩ := lightTail 13
  set M := |C| + 3526 with hM
  have M0 : 0 ≤ M := by have := abs_nonneg C; rw [hM]; linarith
  refine ⟨8 * M, by linarith, max nl 1000, fun N hN even T T0 TN => ?_⟩
  have h1 : nl ≤ N := le_trans (le_max_left _ _) hN
  have h2 : 1000 ≤ N := le_trans (le_max_right _ _) hN
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have TleN : T ≤ N := by omega
  obtain ⟨SX, cx, bx, netx⟩ := Spectre.Net.net T T0
  obtain ⟨SN, cn, bn, netn⟩ := Spectre.Net.net N (by omega)
  set P := SX ×ˢ SN ×ˢ SN with hP
  set L : (Fin T → Perm (Fin N)) → (Fin T → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) → Prop :=
    fun σ p => C < |dev (T := T) (lightF p.1 p.2.1 p.2.2) σ| with hL
  set HV : (Fin T → Perm (Fin N)) → Prop := fun σ => ∃ x y z : Fin N → ℝ, ∑ i, x i ^ 2 ≤ 1 ∧ ∑ i, y i ^ 2 ≤ 1 ∧
      ∑ i, z i ^ 2 ≤ 1 ∧ 3524 < heavySum σ x y z with hHV
  have pt : ∀ σ : Fin T → Perm (Fin N), (if ∃ x : Fin T → ℝ, ∃ y z : Fin N → ℝ,
      8 * M * (norm2 x * norm2 y * norm2 z) < |firstTri σ x y z| then qW σ else 0) ≤
      (∑ p ∈ P, qW σ * (if L σ p then (1 : ℝ) else 0)) + qW σ * (if HV σ then (1 : ℝ) else 0) := by
    intro σ
    have q0 := qW_nonneg σ
    have nn : ∀ p ∈ P, 0 ≤ qW σ * (if L σ p then (1 : ℝ) else 0) :=
      fun p _ => mul_nonneg q0 (by split_ifs <;> norm_num)
    have nh : 0 ≤ qW σ * (if HV σ then (1 : ℝ) else 0) := mul_nonneg q0 (by split_ifs <;> norm_num)
    have S0 := sum_nonneg nn
    by_cases hσ : IsPartial σ
    swap
    · rw [show qW σ = 0 by unfold qW; rw [if_neg hσ]]; simp
    by_cases bad : ∃ x : Fin T → ℝ, ∃ y z : Fin N → ℝ, 8 * M * (norm2 x * norm2 y * norm2 z) < |firstTri σ x y z|
    swap
    · rw [if_neg bad]; linarith
    rw [if_pos bad]
    by_cases hv : HV σ
    · rw [if_pos hv, mul_one]; linarith
    rw [if_neg hv, mul_zero, add_zero]
    by_cases lb : ∃ p ∈ P, L σ p
    · obtain ⟨p, hp, l⟩ := lb
      have := single_le_sum nn hp
      rw [if_pos l, mul_one] at this
      linarith
    exfalso
    have onNet : ∀ x ∈ SX, ∀ y ∈ SN, ∀ z ∈ SN, |firstTri σ x y z| ≤ M := by
      intro x hx y hy z hz
      set x' : Fin N → ℝ := fun i => if h : i.val < T then x ⟨i.val, h⟩ else 0 with hx'
      have e : ∀ j : Fin T, ∀ h : j.val < N, x' ⟨j.val, h⟩ = x j := by
        intro j h
        simp only [hx']
        rw [dif_pos j.isLt]
      have x'1 : ∑ i, x' i ^ 2 ≤ 1 := by
        have s : ∑ i, x' i ^ 2 = ∑ j : Fin T, x j ^ 2 := by
          rw [← sum_subset (subset_univ (univ.image (Fin.castLE TleN)))]
          · rw [sum_image fun a _ b _ q => Fin.castLE_injective TleN q]
            refine sum_congr rfl fun j _ => ?_
            have q : x' (Fin.castLE TleN j) = x j := e j (lt_of_lt_of_le j.isLt TleN)
            rw [q]
          · intro i _ hi
            have : ¬i.val < T := fun h => hi (mem_image.2 ⟨⟨i.val, h⟩, mem_univ _, Fin.ext rfl⟩)
            simp only [hx']
            rw [dif_neg this, zero_pow two_ne_zero]
        rw [s]; exact bx x hx
      have main := firstTri_le h2 TN hσ x y z (bx x hx) (bn y hy) (bn z hz) x' e
      have a : |dev (T := T) (lightF x y z) σ| ≤ C :=
        le_of_not_gt fun w => lb ⟨(x, y, z), mem_product.2 ⟨hx, mem_product.2 ⟨hy, hz⟩⟩, w⟩
      have b : heavySum σ x' y z ≤ 3524 :=
        le_of_not_gt fun w => hv ⟨x', y, z, x'1, bn y hy, bn z hz, w⟩
      have := le_abs_self C
      rw [hM]; linarith
    obtain ⟨x, y, z, lt⟩ := bad
    have sn : ∀ {k : ℕ} (w : Fin k → ℝ), Spectre.norm2 w = norm2 w := fun _ => rfl
    have lin : ∀ (x : Fin T → ℝ) (y z : Fin N → ℝ),
        firstTri σ x y z = (∑ j, (∑ v, y v * z (σ j v) - (∑ v, y v) * (∑ w, z w) / N) * x j) ∧
        firstTri σ x y z = (∑ u, (∑ j, x j * (z (σ j u) - (∑ w, z w) / N)) * y u) ∧
        firstTri σ x y z = (∑ w, (∑ j, x j * (y ((σ j).symm w) - (∑ v, y v) / N)) * z w) := by
      intro x y z
      refine ⟨sum_congr rfl fun j _ => mul_comm _ _, ?_, ?_⟩
      · have e : ∀ j, x j * (∑ v, y v * z (σ j v) - (∑ v, y v) * (∑ w, z w) / N) =
            ∑ u, x j * (z (σ j u) - (∑ w, z w) / N) * y u := by
          intro j
          rw [sum_mul, sum_div, ← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun u _ => by ring
        unfold firstTri
        rw [sum_congr rfl fun j _ => e j, sum_comm]
        exact sum_congr rfl fun u _ => (sum_mul _ _ _).symm
      · have e : ∀ j, x j * (∑ v, y v * z (σ j v) - (∑ v, y v) * (∑ w, z w) / N) =
            ∑ w, x j * (y ((σ j).symm w) - (∑ v, y v) / N) * z w := by
          intro j
          have r : ∑ v, y v * z (σ j v) = ∑ w, y ((σ j).symm w) * z w := by
            rw [← Equiv.sum_comp (σ j) fun w => y ((σ j).symm w) * z w]
            exact sum_congr rfl fun v _ => by rw [symm_apply_apply]
          have c : (∑ v, y v) * (∑ w, z w) / N = ∑ w, (∑ v, y v) / N * z w := by
            rw [← mul_sum]; ring
          rw [r, c, ← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun w _ => by ring
        unfold firstTri
        rw [sum_congr rfl fun j _ => e j, sum_comm]
        exact sum_congr rfl fun u _ => (sum_mul _ _ _).symm
    have s1 : ∀ y ∈ SN, ∀ z ∈ SN, ∀ x : Fin T → ℝ, |firstTri σ x y z| ≤ 2 * M * norm2 x := by
      intro y hy z hz x
      rw [(lin x y z).1, ← sn]
      refine netx _ M (fun v hv => ?_) x
      rw [← (lin v y z).1]; exact onNet v hv y hy z hz
    have s2 : ∀ z ∈ SN, ∀ (x : Fin T → ℝ) (y : Fin N → ℝ), |firstTri σ x y z| ≤ 2 * (2 * M * norm2 x) * norm2 y := by
      intro z hz x y
      rw [(lin x y z).2.1, ← sn y]
      refine netn _ _ (fun v hv => ?_) y
      rw [← (lin x v z).2.1]; exact s1 v hv z hz x
    have s3 : |firstTri σ x y z| ≤ 2 * (2 * (2 * M * norm2 x) * norm2 y) * norm2 z := by
      rw [(lin x y z).2.2, ← sn z]
      refine netn _ _ (fun v hv => ?_) z
      rw [← (lin x y v).2.2]; exact s2 v hv x y
    refine absurd lt (not_lt.2 (s3.trans (le_of_eq (by ring))))
  refine (sum_le_sum fun σ _ => pt σ).trans ?_
  rw [sum_add_distrib, sum_comm]
  refine add_le_add ?_ (heavyBound (T := T) h2 even TN)
  have each : ∀ p ∈ P, ∑ σ : Fin T → Perm (Fin N), qW σ * (if L σ p then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(13 * N)) := by
    intro p hp
    obtain ⟨a, b⟩ := mem_product.1 hp
    obtain ⟨b, c⟩ := mem_product.1 b
    exact light N h1 even T TN (lightF p.1 p.2.1 p.2.2) (lightF_diag _ _ _) (lightF_le _ _ _)
      (lightF_sq _ _ _ (bx _ a) (bn _ b) (bn _ c))
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have card : (P.card : ℝ) ≤ Real.exp (12 * N) := by
    have c1 : P.card ≤ 48 ^ (3 * N) := by
      rw [hP, card_product, card_product]
      have e : 48 ^ (3 * N) = 48 ^ N * (48 ^ N * 48 ^ N) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [e]
      exact Nat.mul_le_mul (cx.trans (Nat.pow_le_pow_right (by norm_num) TleN)) (Nat.mul_le_mul cn cn)
    have c2 : (48 : ℝ) ≤ Real.exp 4 := by
      have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      calc (48 : ℝ) ≤ 2.7 ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    have c3 : (P.card : ℝ) ≤ 48 ^ (3 * N) := by exact_mod_cast c1
    refine c3.trans ((pow_le_pow_left₀ (by norm_num) c2 _).trans (le_of_eq ?_))
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine (mul_le_mul_of_nonneg_right card (by positivity)).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)

/-- The bound for the vectors `x` supported on a set of rounds. -/
def Good (C : ℝ) (J : Finset (Fin (N - 1))) (F : Fin (N - 1) → Perm (Fin N)) : Prop :=
  ∀ x : Fin (N - 1) → ℝ, (∀ i ∉ J, x i = 0) → ∀ y z : Fin N → ℝ, |tri F x y z| ≤ C * (norm2 x * norm2 y * norm2 z)

theorem tri_rows (F : Fin (N - 1) → Perm (Fin N)) (x : Fin (N - 1) → ℝ) (y z : Fin N → ℝ) :
    tri F x y z = ∑ i, x i * (∑ v, y v * z (F i v) - (∑ v, y v) * (∑ w, z w) / N) := by
  unfold tri
  rw [sum_mul, sum_mul, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : ∑ v, x i * y v * z (F i v) = x i * ∑ v, y v * z (F i v) := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  rw [e]; ring

theorem bad_class (TN : T ≤ N - 1) (C : ℝ) {J : Finset (Fin (N - 1))} (hJ : J.card ≤ T) :
    prob N (fun F => ¬Good C J F) ≤
      (∑ σ : Fin T → Perm (Fin N), (if ∃ x : Fin T → ℝ, ∃ y z : Fin N → ℝ,
        C * (norm2 x * norm2 y * norm2 z) < |firstTri σ x y z| then qW σ else 0)) + 2 * tvDist N T := by
  set E : (Fin T → Perm (Fin N)) → Prop := fun σ => ∃ x : Fin T → ℝ, ∃ y z : Fin N → ℝ,
    C * (norm2 x * norm2 y * norm2 z) < |firstTri σ x y z| with hE
  have t := transfer (N := N) TN E
  obtain ⟨ρ, hρ⟩ := exists_first J
  have key : prob N (fun F => ¬Good C J F) ≤ prob N (fun F => E fun i => F (Fin.castLE TN i)) := by
    refine le_trans (prob_mono (Q := fun F => E fun i => (F ∘ ρ) (Fin.castLE TN i)) fun F bad => ?_)
      (prob_perm ρ (fun F => E fun i => F (Fin.castLE TN i))).le
    unfold Good at bad
    simp only [not_forall, not_le] at bad
    obtain ⟨x, sx, y, z, lt⟩ := bad
    have inj : Function.Injective fun i : Fin T => ρ (Fin.castLE TN i) :=
      fun a b e => Fin.castLE_injective TN (ρ.injective e)
    have re : ∀ g : Fin (N - 1) → ℝ, (∀ s ∉ J, g s = 0) → ∑ i : Fin T, g (ρ (Fin.castLE TN i)) = ∑ s, g s := by
      intro g g0
      rw [← sum_image (s := univ) (g := fun i : Fin T => ρ (Fin.castLE TN i)) (f := g) fun a _ b _ e => inj e]
      refine sum_subset (subset_univ _) fun s _ hs => g0 s fun sJ => hs ?_
      have l : (ρ.symm s).val < T := lt_of_lt_of_le (hρ s sJ) hJ
      refine mem_image.2 ⟨⟨_, l⟩, mem_univ _, ?_⟩
      have : Fin.castLE TN ⟨_, l⟩ = ρ.symm s := Fin.ext rfl
      rw [this, apply_symm_apply]
    refine ⟨fun i => x (ρ (Fin.castLE TN i)), y, z, ?_⟩
    have n2 : norm2 (fun i : Fin T => x (ρ (Fin.castLE TN i))) = norm2 x := by
      unfold norm2
      rw [re (fun s => x s ^ 2) fun s hs => by rw [sx s hs, zero_pow two_ne_zero]]
    have ft : firstTri (fun i => (F ∘ ρ) (Fin.castLE TN i)) (fun i => x (ρ (Fin.castLE TN i))) y z = tri F x y z := by
      rw [tri_rows]
      exact re (fun s => x s * (∑ v, y v * z (F s v) - (∑ v, y v) * (∑ w, z w) / N))
        fun s hs => by rw [sx s hs, zero_mul]
    rw [n2, ft]
    exact lt
  exact key.trans t

theorem trilinear : TheoremTrilinear := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2001 := ⟨_, rfl⟩
  have m0 : 0 < m := by omega
  obtain ⟨C, C0, N₀, first⟩ := firstRows
  refine ⟨m * C, ?_⟩
  set err : ℕ → ℝ := fun n => 2 * Real.exp (-((2 * n : ℕ) : ℝ)) + 4 / ((2 * n : ℕ) : ℝ) +
    2 * tvDist (2 * n) (2 * n / 2000) with herr
  have double : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_atTop_mono (fun n => by simp; omega) tendsto_id
  have e0 : Tendsto err atTop (𝓝 0) := by
    have a : Tendsto (fun n : ℕ => 2 * Real.exp (-((2 * n : ℕ) : ℝ))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp double)).const_mul 2
      simpa only [Function.comp_def, mul_zero] using this
    have b : Tendsto (fun n : ℕ => 4 / ((2 * n : ℕ) : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).comp double
      simpa only [Function.comp_def] using this
    have c := tv_tendsto.const_mul 2
    simpa only [herr, mul_zero, add_zero] using (a.add b).add c
  have low : Tendsto (fun n => 1 - (m : ℝ) * err n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (e0.const_mul (m : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [eventually_nonempty, eventually_ge_atTop (max N₀ 5000000)] with n ne hn
  have hn1 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 5000000 ≤ n := le_trans (le_max_right _ _) hn
  set N := 2 * n with hN
  set T := N / 2000 with hT
  have NT : 1000 * T ≤ N - 1 := by omega
  have each : ∀ a ∈ range m,
      prob N (fun F => ¬Good C (univ.filter fun i : Fin (N - 1) => i.val % m = a) F) ≤ err n := by
    intro a _
    have card : (univ.filter fun i : Fin (N - 1) => i.val % m = a).card ≤ T := class_small hm (by omega) a
    have b := bad_class (T := T) (N := N) (by omega) C card
    have f := first N (by omega) (even_two_mul n) T (by omega) (by omega)
    exact b.trans (add_le_add f le_rfl)
  have good : ∀ F : Fin (N - 1) → Perm (Fin N),
      (∀ a ∈ range m, Good C (univ.filter fun i : Fin (N - 1) => i.val % m = a) F) →
      ∀ (x : Fin (N - 1) → ℝ) (y z : Fin N → ℝ), |tri F x y z| ≤ m * C * (norm2 x * norm2 y * norm2 z) := by
    intro F h x y z
    set xa : ℕ → Fin (N - 1) → ℝ := fun a i => if i.val % m = a then x i else 0 with hxa
    have split : tri F x y z = ∑ a ∈ range m, tri F (xa a) y z := by
      simp only [tri_rows]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul]
      congr 1
      simp only [hxa]
      rw [sum_ite_eq, if_pos (mem_range.2 (Nat.mod_lt _ m0))]
    have each' : ∀ a ∈ range m, |tri F (xa a) y z| ≤ C * (norm2 x * norm2 y * norm2 z) := by
      intro a ha
      have g := h a ha (xa a) (fun i hi => if_neg fun q => hi (mem_filter.2 ⟨mem_univ _, q⟩)) y z
      refine g.trans (mul_le_mul_of_nonneg_left ?_ C0)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm2_nonneg _)) (norm2_nonneg _)
      unfold norm2
      refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
      simp only [hxa]
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    rw [split]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each').trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  have F0 : (0 : ℝ) < (factorizations N).card := by exact_mod_cast card_pos.2 ne
  have union : (1 : ℝ) - ∑ a ∈ range m,
      prob N (fun F => ¬Good C (univ.filter fun i : Fin (N - 1) => i.val % m = a) F) ≤
      prob N (fun F => ∀ (x : Fin (N - 1) → ℝ) (y z : Fin N → ℝ),
        |tri F x y z| ≤ m * C * (norm2 x * norm2 y * norm2 z)) := by
    unfold prob
    rw [← sum_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ F0, one_mul, ← Nat.cast_sum, ← Nat.cast_add,
      Nat.cast_le]
    set W := (factorizations N).filter (fun F => ∀ (x : Fin (N - 1) → ℝ) (y z : Fin N → ℝ),
        |tri F x y z| ≤ m * C * (norm2 x * norm2 y * norm2 z)) with hW
    have cover : factorizations N ⊆ W ∪ (range m).biUnion fun a =>
        (factorizations N).filter fun F => ¬Good C (univ.filter fun i : Fin (N - 1) => i.val % m = a) F := by
      intro F hF
      rw [mem_union]
      by_cases q : ∀ a ∈ range m, Good C (univ.filter fun i : Fin (N - 1) => i.val % m = a) F
      · exact Or.inl (mem_filter.2 ⟨hF, good F q⟩)
      · simp only [not_forall] at q
        obtain ⟨a, ha, b⟩ := q
        exact Or.inr (mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨hF, b⟩⟩)
    exact (card_le_card cover).trans ((card_union_le _ _).trans (add_le_add le_rfl (by convert card_biUnion_le)))
  have s := sum_le_sum each
  rw [sum_const, card_range, nsmul_eq_mul] at s
  exact le_trans (by linarith) union

theorem sections : TheoremSections := sections_of_trilinear trilinear

theorem discrepancy : TheoremDiscrepancy := discrepancy_of_trilinear trilinear

end SpectreKN
