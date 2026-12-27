module

public import Intercalates.Lemma2Base
public import Schedules.Tools

@[expose] public section

/-!
# Lemma 2(b): the second order expansion under regularity
-/

namespace Intercalates

open Finset Equiv
open Schedules (eta_bound solve depth)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} [DecidableRel G]
  {n t m : ℕ} {A : Finset V} {ρ : Perm V} {u v v' w x : V}

private theorem base_b (H : Sub G n t m A ρ) (hm : 5000 * m ≤ n) (hu : u ∈ A) (hv : v ∈ nC G A ρ u) :
    |dev G n t m ((t : ℝ) / n) A ρ u v| ≤ 1 := by
  have hN : (10000000000 : ℝ) ≤ n := by exact_mod_cast H.large
  have htN : 1000 * (t : ℝ) ≤ n := by exact_mod_cast H.small
  have hmN : 5000 * (m : ℝ) ≤ n := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < n := by linarith
  have hj0 : (0 : ℝ) < (n : ℝ) - t := by linarith
  have c := H.coarse hm hu hv
  have c' : |((n : ℝ) - t) * prE G A ρ u v - 1| ≤ 1 / 2 := by
    refine c.trans ?_
    rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  have hq : (t : ℝ) / n ≤ 1 / 1000 := by rw [div_le_iff₀ hN0]; linarith
  have hq0 : (0 : ℝ) ≤ (t : ℝ) / n := by positivity
  have f1 : (fdC G A ρ u : ℝ) ≤ m := by exact_mod_cast H.fdC_le u
  have f2 : (fdS G A v : ℝ) ≤ m := by exact_mod_cast H.fdS_le v
  have f10 : (0 : ℝ) ≤ fdC G A ρ u := Nat.cast_nonneg _
  have f20 : (0 : ℝ) ≤ fdS G A v := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have a : |((m : ℝ) * (1 + (t : ℝ) / n) - fdC G A ρ u - fdS G A v) / ((n : ℝ) - t)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hj0, div_le_div_iff₀ hj0 (by norm_num)]
    have : |(m : ℝ) * (1 + (t : ℝ) / n) - fdC G A ρ u - fdS G A v| ≤ 5 * m := by
      have := mul_le_mul_of_nonneg_left hq hm0
      have := mul_nonneg hm0 hq0
      rw [abs_le]; constructor <;> nlinarith
    linarith
  unfold dev
  exact (abs_sub _ _).trans (by linarith)

/-- The end of the second order step, in real numbers. -/
private theorem final_b {N t m R θ M j p a E : ℝ} (hN : 10000000000 ≤ N) (ht0 : 0 ≤ t) (htN : 1000 * t ≤ N)
    (hm0 : 0 ≤ m) (hR0 : 0 ≤ R) (hθ0 : 0 ≤ θ) (hjN : 998 / 1000 * N ≤ j) (hj0 : 0 < j)
    (hM : M = (m + 1) ^ 2 * (R + 1)) (main : p * (j - a + E) = 1) (X1 : 96 / 100 ≤ j * p)
    (X2 : j * p ≤ 104 / 100) (a5 : |a| ≤ 5 * m) (E200 : |E| ≤ 200 * (m + 1))
    (Ebound : |E| ≤ 51 * M / N + 22 / 10 * t * θ) :
    |j * p - 1 - a / j| ≤ 1215 * (M / N ^ 2) + θ / 370 := by
  have hN0 : 0 < N := by linarith
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have z1 : 0 ≤ t * θ := mul_nonneg ht0 hθ0
  have s1 := solve (X := j * p) rfl hj0 main (by linarith) (by linarith) a5 (le_min Ebound E200)
  set E0 := min (51 * M / N + 22 / 10 * t * θ) (200 * (m + 1)) with hE0
  have E00 : 0 ≤ E0 := le_min (by positivity) (by positivity)
  have l : E0 ≤ 51 * M / N + 22 / 10 * t * θ := min_le_left _ _
  have r : E0 ≤ 200 * (m + 1) := min_le_right _ _
  clear_value E0
  have first : 11 / 10 * (5 * m + E0) * (5 * m) / j ^ 2 ≤ 1145 * (M / N ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hj0 2) (pow_pos hN0 2)]
    have n1 : 11 / 10 * (5 * m + E0) * (5 * m) ≤ 1128 * (m + 1) ^ 2 := by
      have h1 : 11 / 10 * (5 * m + E0) * (5 * m) ≤ 11 / 10 * (5 * m + 200 * (m + 1)) * (5 * m) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine h1.trans ?_
      nlinarith [mul_nonneg hm0 hm0]
    have n2 : (m + 1) ^ 2 ≤ M := by
      rw [hM]; exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
    have n3 : 996 / 1000 * N ^ 2 ≤ j ^ 2 := by
      have h := mul_le_mul hjN hjN (by positivity) hj0.le
      have e1 : 998 / 1000 * N * (998 / 1000 * N) = 996004 / 1000000 * N ^ 2 := by ring
      have e2 : j * j = j ^ 2 := by ring
      rw [e1, e2] at h
      linarith [sq_nonneg N]
    have h1 := mul_le_mul_of_nonneg_right (n1.trans (mul_le_mul_of_nonneg_left n2 (by norm_num))) (sq_nonneg N)
    have h2 := mul_le_mul_of_nonneg_left n3 (show 0 ≤ 1145 * M by positivity)
    have h3 : 0 ≤ M * N ^ 2 := mul_nonneg M0 (sq_nonneg _)
    linarith
  have second : 11 / 10 * E0 / j ≤ 57 * (M / N ^ 2) + θ / 370 := by
    have e : 57 * (M / N ^ 2) + θ / 370 = (57 * M / N + θ * N / 370) / N := by
      field_simp
    rw [e, div_le_div_iff₀ hj0 hN0]
    have h1 := mul_le_mul_of_nonneg_right l hN0.le
    have h2 : (51 * M / N + 22 / 10 * t * θ) * N = 51 * M + 22 / 10 * (t * θ * N) := by field_simp
    rw [h2] at h1
    have h4 : 1000 * (t * θ * N) ≤ θ * N * N := by
      have := mul_le_mul_of_nonneg_right htN (mul_nonneg hθ0 hN0.le)
      linarith
    have Y : 0 ≤ 57 * M / N + θ * N / 370 := by positivity
    have h5 := mul_le_mul_of_nonneg_left hjN Y
    have h6 : (57 * M / N + θ * N / 370) * (998 / 1000 * N) =
        998 / 1000 * (57 * M) + 998 / 1000 * (θ * N * N / 370) := by
      field_simp
    have h7 : 0 ≤ θ * N * N := mul_nonneg (mul_nonneg hθ0 hN0.le) hN0.le
    linarith
  have z : 0 ≤ M / N ^ 2 := div_nonneg M0 (sq_nonneg _)
  linarith

set_option maxHeartbeats 1600000 in
private theorem step_b (H : Sub G n t m A ρ) {R θ : ℝ} (hR : Reg G n t R) (hR0 : 0 ≤ R) (hm : 5000 * (m + 1) ≤ n)
    (hθ0 : 0 ≤ θ)
    (hθ : ∀ (A' : Finset V) (ρ' : Perm V), Sub G n t (m + 1) A' ρ' → ∀ a ∈ A', ∀ b ∈ nC G A' ρ' a,
      |dev G n t (m + 1) ((t : ℝ) / n) A' ρ' a b| ≤ θ)
    (hu : u ∈ A) (hv : v ∈ nC G A ρ u) :
    |dev G n t m ((t : ℝ) / n) A ρ u v| ≤
      1215 * (((m : ℝ) + 1) ^ 2 * (R + 1) / (n : ℝ) ^ 2) + θ / 370 := by
  have hN : (10000000000 : ℝ) ≤ n := by exact_mod_cast H.large
  have htN : 1000 * (t : ℝ) ≤ n := by exact_mod_cast H.small
  have hmN : 5000 * ((m : ℝ) + 1) ≤ n := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < n := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set j := (n : ℝ) - t with hj
  have hj0 : 0 < j := by rw [hj]; linarith
  have hjN : 998 / 1000 * (n : ℝ) ≤ j := by rw [hj]; linarith
  have hjN' : j ≤ n := by rw [hj]; linarith
  set q := (t : ℝ) / n with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 1000 := by rw [hq, div_le_iff₀ hN0]; linarith
  have eτ : (t : ℝ) - (t : ℝ) ^ 2 / n = q * j := by rw [hq, hj]; field_simp
  set M := ((m : ℝ) + 1) ^ 2 * (R + 1) with hM
  have M0 : 0 ≤ M := by positivity
  have hm' : 5000 * m ≤ n := by omega
  have pex := H.nonempty hm'
  have cb : ∀ z, (fdC G A ρ z : ℝ) ≤ m := fun z => by exact_mod_cast H.fdC_le z
  have cb0 : ∀ z, (0 : ℝ) ≤ fdC G A ρ z := fun z => Nat.cast_nonneg _
  have fb : ∀ z, (fdS G A z : ℝ) ≤ m := fun z => by exact_mod_cast H.fdS_le z
  have fb0 : ∀ z, (0 : ℝ) ≤ fdS G A z := fun z => Nat.cast_nonneg _
  -- the ratio of two edges at `u`
  have ratio : ∀ b ∈ nC G A ρ u, ∃ η : ℝ, |η| ≤ (40 * M / n + 21 / 10 * t * θ) / n ∧
      prE G A ρ u b = prE G A ρ u v * (1 - ((fdS G A b : ℝ) - fdS G A v) / j - η) := by
    intro b hb
    by_cases hbv : b = v
    · refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
      rw [hbv, sub_self, zero_div, sub_zero, sub_zero, mul_one]
    have vb : v ≠ b := Ne.symm hbv
    set s1 := ∑ x ∈ diffS G A v b, prE G (A.erase u) (rep ρ u v) x b with hs1
    set s2 := ∑ x ∈ diffS G A b v, prE G (A.erase u) (rep ρ u b) x v with hs2
    have ident := prE_identity (G := G) hu hv hb vb ((H.erase hu v).nonempty hm) ((H.erase hu b).nonempty hm)
    rw [← hs1, ← hs2] at ident
    -- one of the two sums
    have data : ∀ a c : V, a ∈ nC G A ρ u → c ∈ nC G A ρ u → a ≠ c →
        ∃ E : ℝ, |E| ≤ t * θ ∧
          j * (∑ x ∈ diffS G A a c, prE G (A.erase u) (rep ρ u a) x c) =
            (diffS G A a c).card * (1 + (((m + 1) * (1 + q) - 1) - fdS G A c) / j) -
            (∑ x ∈ diffS G A a c, (fdC G A ρ x : ℝ)) / j + E := by
      intro a c ha hc hac
      obtain ⟨saA, aua⟩ := mem_nC.1 ha
      refine ⟨∑ x ∈ diffS G A a c, dev G n t (m + 1) q (A.erase u) (rep ρ u a) x c, ?_, ?_⟩
      · have each : ∀ x ∈ diffS G A a c, |dev G n t (m + 1) q (A.erase u) (rep ρ u a) x c| ≤ θ := by
          intro x hx
          obtain ⟨h1, h2⟩ := edge_of_diffS hu ha hc hac hx
          exact hθ _ _ (H.erase hu a) x h1 c h2
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.card_diffS_le a c) hθ0
      · have each : ∀ x ∈ diffS G A a c, j * prE G (A.erase u) (rep ρ u a) x c =
            (1 + (((m + 1) * (1 + q) - 1) - fdS G A c) / j) -
              (fdC G A ρ x : ℝ) / j + dev G n t (m + 1) q (A.erase u) (rep ρ u a) x c := by
          intro x hx
          have e1 : (fdS G (A.erase u) c : ℝ) = fdS G A c := by
            rw [fdS_erase hu, if_pos (mem_nC.1 hc).2, add_zero]
          have e2 : (fdC G (A.erase u) (rep ρ u a) x : ℝ) = fdC G A ρ x + 1 := by
            rw [fdC_erase hu saA, if_neg (mem_diffS.1 hx).2]; push_cast; ring
          unfold dev
          rw [e1, e2, ← hj]
          push_cast
          ring
        rw [mul_sum, sum_congr rfl each, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_div]
    obtain ⟨E1, hE1, e1⟩ := data v b hv hb vb
    obtain ⟨E2, hE2, e2⟩ := data b v hb hv vb.symm
    rw [← hs1] at e1
    rw [← hs2] at e2
    have T1 := H.card_diffS vb hR
    have T2 := H.card_diffS vb.symm hR
    have dT := H.card_diffS_sub v b
    have S1 := H.sum_diffS_fdC (mem_nC.1 hv).1 (mem_nC.1 hb).1 vb hR
    have S2 := H.sum_diffS_fdC (mem_nC.1 hb).1 (mem_nC.1 hv).1 vb.symm hR
    have K : |((m : ℝ) + 1) * (1 + q) - 1| ≤ 5 * (m + 1) := by
      have a1 := mul_le_mul_of_nonneg_left hq1 (show (0 : ℝ) ≤ m + 1 by positivity)
      have a2 := mul_nonneg (show (0 : ℝ) ≤ m + 1 by positivity) hq0
      rw [abs_le]; constructor <;> nlinarith
    have D := ratio_alg (n := (n : ℝ)) (t := (t : ℝ)) (m := (m : ℝ)) (j := j)
      (s := s2) (s' := s1) (R := R) (θ := θ) hN ht0 htN hm0 hR0 hj T2 T1 dT (fb0 v) (fb v) (fb0 b) (fb b) K
      S2 S1 hE2 hE1 e2 e1
    rw [← hq] at D
    -- `s2` is close to `q`
    have s2close : |s2 - q| ≤ 4 * (((m : ℝ) + 1) * (R + 1)) / n ∧ s2 ≤ 1 / 100 := by
      have each : ∀ x ∈ diffS G A b v, |j * prE G (A.erase u) (rep ρ u b) x v - 1| ≤ 243 * (m + 1) / n := by
        intro x hx
        obtain ⟨h1, h2⟩ := edge_of_diffS hu hb hv vb.symm hx
        have c := (H.erase hu b).coarse hm h1 h2
        rw [← hj] at c
        refine c.trans (div_le_div_of_nonneg_right ?_ hN0.le)
        push_cast; linarith
      set T := ((diffS G A b v).card : ℝ) with hT
      have Tt : T ≤ t := by rw [hT]; exact_mod_cast H.card_diffS_le b v
      have T0 : 0 ≤ T := by positivity
      have close : |j * s2 - T| ≤ T * (243 * (m + 1) / n) := by
        have e : j * s2 - T = ∑ x ∈ diffS G A b v, (j * prE G (A.erase u) (rep ρ u b) x v - 1) := by
          rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
        rw [e]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_))
        rw [nsmul_eq_mul]
      have w : 243 * ((m : ℝ) + 1) / n ≤ 5 / 100 := by
        rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
      have s2le : s2 ≤ 1 / 100 := by
        have a := (abs_le.1 close).2
        have b' := mul_le_mul_of_nonneg_left w T0
        have : j * s2 ≤ j * (1 / 100) := by linarith
        exact le_of_mul_le_mul_left this hj0
      refine ⟨?_, s2le⟩
      have Tq : |T - q * j| ≤ R + 2 * m + 2 := by
        rw [← eτ]; exact T2.trans (by linarith)
      have w2 : T * (243 * (m + 1) / n) ≤ 25 / 100 * (m + 1) := by
        refine (mul_le_mul_of_nonneg_right Tt (by positivity)).trans ?_
        rw [mul_div_assoc', div_le_iff₀ hN0]
        nlinarith [mul_le_mul_of_nonneg_left htN (show (0 : ℝ) ≤ m + 1 by positivity)]
      have tot : |j * (s2 - q)| ≤ R + 3 * (m + 1) := by
        have e : j * (s2 - q) = (j * s2 - T) + (T - q * j) := by ring
        rw [e]
        refine (abs_add_le _ _).trans (le_trans (add_le_add (close.trans w2) Tq) ?_)
        linarith
      rw [abs_mul, abs_of_pos hj0] at tot
      rw [le_div_iff₀ hN0]
      have a := mul_le_mul_of_nonneg_right hjN (abs_nonneg (s2 - q))
      have b' : R + 3 * ((m : ℝ) + 1) ≤ 3 * (((m : ℝ) + 1) * (R + 1)) := by
        nlinarith [mul_nonneg hm0 hR0]
      have : 0 ≤ ((m : ℝ) + 1) * (R + 1) := by positivity
      nlinarith
    have δs : |((fdS G A b : ℝ) - fdS G A v) * (s2 - q)| ≤ 8 * M / n := by
      have d : |(fdS G A b : ℝ) - fdS G A v| ≤ 2 * m := by
        rw [abs_le]; constructor <;> linarith [fb0 v, fb v, fb0 b, fb b]
      rw [abs_mul]
      refine (mul_le_mul d s2close.1 (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hN0.le
      rw [hM]
      have : 0 ≤ ((m : ℝ) + 1) * (R + 1) := by positivity
      nlinarith
    have eta := eta_bound (N := (n : ℝ)) (j := j) (s := s2) (s' := s1)
      (δ := (fdS G A b : ℝ) - fdS G A v) (q := q) (M := 40 * M / n + 21 / 10 * t * θ)
      hN hjN s2close.2 D δs (by
        have a1 : 0 ≤ M / n := by positivity
        have a2 : 0 ≤ (t : ℝ) * θ := mul_nonneg ht0 hθ0
        have e : (30 * M / n + 2 * t * θ + 8 * M / n) * (102 / 100) =
            3876 / 100 * (M / n) + 204 / 100 * (t * θ) := by ring
        have e' : 40 * M / n + 21 / 10 * t * θ = 40 * (M / n) + 21 / 10 * (t * θ) := by ring
        rw [e, e']; linarith)
    refine ⟨(s1 - s2) / (1 - s2) - ((fdS G A b : ℝ) - fdS G A v) / j, eta, ?_⟩
    have h1 : 0 < 1 - s2 := by linarith [s2close.2]
    have : prE G A ρ u b = prE G A ρ u v * (1 - s1) / (1 - s2) := by
      rw [eq_div_iff h1.ne', ident]
    rw [this]
    have := h1.ne'
    field_simp
    ring
  choose! η hη hrat using ratio
  have main := sum_ratios hu pex η hrat
  set p := prE G A ρ u v with hp
  set fu := (fdC G A ρ u : ℝ) with hfu
  set fv := (fdS G A v : ℝ) with hfv
  set a := (m : ℝ) * (1 + q) - fu - fv with ha
  set S := ∑ b ∈ nC G A ρ u, (fdS G A b : ℝ) with hS
  have deg := H.card_nC u
  rw [← hj, ← hfu] at deg
  set E := (fu - m) * fv / j - (S - m * ((t : ℝ) - (t : ℝ) ^ 2 / n)) / j - ∑ b ∈ nC G A ρ u, η b with hE
  have bracket : ((nC G A ρ u).card : ℝ) * (1 + fv / j) - S / j - ∑ b ∈ nC G A ρ u, η b = j - a + E := by
    rw [deg, hE, ha, eτ]
    have := hj0.ne'
    field_simp
    ring
  rw [bracket] at main
  have sumη : |∑ b ∈ nC G A ρ u, η b| ≤ 40 * M / n + 21 / 10 * t * θ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hη).trans ?_)
    rw [nsmul_eq_mul]
    have c : ((nC G A ρ u).card : ℝ) ≤ n := by
      have : (nC G A ρ u).card ≤ n := by
        have a1 := card_nC_add (G := G) A ρ u
        have a2 := H.card
        omega
      exact_mod_cast this
    have z : 0 ≤ (40 * M / n + 21 / 10 * t * θ) / n := by positivity
    refine (mul_le_mul_of_nonneg_right c z).trans (le_of_eq ?_)
    rw [mul_div_cancel₀ _ hN0.ne']
  have S1 := H.abs_sum_fdS_sub_le hu hR
  rw [← hS] at S1
  have Ebound : |E| ≤ 51 * M / n + 22 / 10 * t * θ := by
    have b1 : |(fu - m) * fv / j| ≤ (m * m) / j := by
      rw [abs_div, abs_of_pos hj0, abs_mul, abs_of_nonneg (fb0 v)]
      refine div_le_div_of_nonneg_right (mul_le_mul ?_ (fb v) (fb0 v) (by positivity)) hj0.le
      rw [abs_le]; constructor <;> linarith [cb0 u, cb u]
    have b3 : |(S - m * ((t : ℝ) - (t : ℝ) ^ 2 / n)) / j| ≤ (m * (R + m)) / j := by
      rw [abs_div, abs_of_pos hj0]
      exact div_le_div_of_nonneg_right S1 hj0.le
    have c : ((m : ℝ) * m) / j + (m * (R + m)) / j ≤ 11 * M / n := by
      rw [← add_div, div_le_div_iff₀ hj0 hN0]
      have q' : (m : ℝ) * m + m * (R + m) ≤ 10 * M := by
        rw [hM]; nlinarith [mul_nonneg hm0 hR0, mul_nonneg (mul_nonneg hm0 hm0) hR0]
      have := mul_le_mul_of_nonneg_right q' hN0.le
      have := mul_le_mul_of_nonneg_left hjN M0
      nlinarith
    have tri : |E| ≤ |(fu - m) * fv / j| + |(S - m * ((t : ℝ) - (t : ℝ) ^ 2 / n)) / j| +
        |∑ b ∈ nC G A ρ u, η b| := by
      rw [hE]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have z1 : 0 ≤ (t : ℝ) * θ := mul_nonneg ht0 hθ0
    have e : 51 * M / n = 11 * M / n + 40 * M / n := by ring
    have e2 : 22 / 10 * (t : ℝ) * θ = 22 / 10 * (t * θ) := by ring
    have e3 : 21 / 10 * (t : ℝ) * θ = 21 / 10 * (t * θ) := by ring
    rw [e, e2]; rw [e3] at sumη
    linarith
  -- the coarse bounds from lemma 1
  have c := H.coarse hm' hu hv
  rw [← hj, ← hp] at c
  have c' : |j * p - 1| ≤ 4 / 100 := by
    refine c.trans ?_
    rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  obtain ⟨X1, X2⟩ := abs_le.1 c'
  have a5 : |a| ≤ 5 * m := by
    have z1 := mul_le_mul_of_nonneg_left hq1 hm0
    have z2 := mul_nonneg hm0 hq0
    rw [ha, abs_le]; constructor <;> nlinarith [cb0 u, cb u, fb0 v, fb v]
  have E200 : |E| ≤ 200 * (m + 1) := by
    have p0 : 0 < p := pos_of_mul_pos_right (show 0 < j * p by linarith) hj0.le
    have e : p * E = (1 - j * p) + p * a := by linear_combination main
    have h1 : j * p * |E| ≤ j * |1 - j * p| + j * p * |a| := by
      have : p * |E| ≤ |1 - j * p| + p * |a| :=
        calc p * |E| = |p * E| := by rw [abs_mul, abs_of_pos p0]
          _ = |(1 - j * p) + p * a| := by rw [e]
          _ ≤ |1 - j * p| + |p * a| := abs_add_le _ _
          _ = |1 - j * p| + p * |a| := by rw [abs_mul p a, abs_of_pos p0]
      have := mul_le_mul_of_nonneg_left this hj0.le
      linarith
    have h2 : |1 - j * p| ≤ 81 * (m + 1) / n := by rw [abs_sub_comm]; exact c
    have h3 : j * |1 - j * p| ≤ 162 * (m + 1) := by
      refine (mul_le_mul hjN' h2 (abs_nonneg _) hN0.le).trans ?_
      rw [mul_div_cancel₀ _ hN0.ne']; linarith
    have h4 : j * p * |a| ≤ 52 / 10 * (m + 1) := by
      refine (mul_le_mul (show j * p ≤ 104 / 100 by linarith) a5 (abs_nonneg _) (by norm_num)).trans ?_
      linarith
    have h5 : 96 / 100 * |E| ≤ j * p * |E| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have fin := final_b (N := (n : ℝ)) (t := (t : ℝ)) (m := (m : ℝ)) (R := R) (θ := θ) (M := M) (j := j) (p := p)
    (a := a) (E := E) hN ht0 htN hm0 hR0 hθ0 hjN hj0 hM main (by linarith) (by linarith) a5 E200 Ebound
  have e : 1215 * (((m : ℝ) + 1) ^ 2 * (R + 1) / (n : ℝ) ^ 2) = 1215 * (M / (n : ℝ) ^ 2) := by rw [hM]
  unfold dev
  rw [← hj, ← hp, ← hfu, ← hfv, ← ha, e]
  exact fin

private theorem rec_b {R : ℝ} (hR : Reg G n t R) (hR0 : 0 ≤ R) : ∀ (k m : ℕ), 5000 * (m + k) ≤ n →
    ∀ (A : Finset V) (ρ : Perm V), Sub G n t m A ρ → ∀ u ∈ A, ∀ v ∈ nC G A ρ u,
      |dev G n t m ((t : ℝ) / n) A ρ u v| ≤ 1500 * (((m : ℝ) + 1) ^ 2 * (R + 1) / (n : ℝ) ^ 2) + (1 / 100) ^ k := by
  intro k
  induction k with
  | zero =>
    intro m hm A ρ H u hu v hv
    have := base_b H (by omega) hu hv
    have : (0 : ℝ) ≤ 1500 * (((m : ℝ) + 1) ^ 2 * (R + 1) / (n : ℝ) ^ 2) := by positivity
    rw [pow_zero]; linarith
  | succ k ih =>
    intro m hm A ρ H u hu v hv
    set θ := 1500 * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (R + 1) / (n : ℝ) ^ 2) + (1 / 100) ^ k with hθ
    have θ0 : 0 ≤ θ := by rw [hθ]; positivity
    have st := step_b H hR hR0 (by omega) θ0
      (fun A' ρ' H' a ha b hb => ih (m + 1) (by omega) A' ρ' H' a ha b hb) hu hv
    refine st.trans ?_
    set B := ((m : ℝ) + 1) ^ 2 * (R + 1) / (n : ℝ) ^ 2 with hB
    have B0 : 0 ≤ B := by positivity
    have le4 : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (R + 1) / (n : ℝ) ^ 2 ≤ 4 * B := by
      rw [hB, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ R + 1 by linarith)
      linarith
    have pk : (0 : ℝ) ≤ (1 / 100) ^ k := by positivity
    rw [pow_succ]
    linarith

/-- **Lemma 2(b)**, one edge: under regularity, the edge probability to second order. -/
theorem abs_dev_le (H : Sub G n t m A ρ) {R : ℝ} (hR : Reg G n t R) (hR0 : 0 ≤ R) (hm : 10000 * m ≤ n) (hu : u ∈ A)
    (hv : v ∈ nC G A ρ u) :
    |dev G n t m ((t : ℝ) / n) A ρ u v| ≤ 1501 * (((m : ℝ) + 1) ^ 2 * (R + 1) / (n : ℝ) ^ 2) := by
  obtain ⟨d1, d2⟩ := depth H.large
  have r := rec_b hR hR0 ⌈Real.log n⌉₊ m (by omega) A ρ H u hu v hv
  refine r.trans ?_
  have : (1 : ℝ) / (n : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * (R + 1) / (n : ℝ) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have a : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
    exact one_le_mul_of_one_le_of_one_le a (by linarith)
  linarith

end Intercalates
