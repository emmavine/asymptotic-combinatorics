module

public import Intercalates.Lemma2Base

@[expose] public section

/-!
# Lemma 2(a): the expansion without regularity
-/

namespace Intercalates

open Finset Equiv
open Schedules (eta_bound solve)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} [DecidableRel G]
  {n t m : ℕ} {A : Finset V} {ρ : Perm V} {u v v' w x : V}

set_option maxHeartbeats 1600000 in
/-- **Lemma 2(a)**, one edge: without regularity. -/
theorem abs_dev_zero_le (H : Sub G n t m A ρ) (hm : 10000 * m ≤ n) (hu : u ∈ A) (hv : v ∈ nC G A ρ u) :
    |dev G n t m 0 A ρ u v| ≤ 1600 * (((m : ℝ) + 1) ^ 2 * ((t : ℝ) + 1) / (n : ℝ) ^ 2) := by
  have hN : (10000000000 : ℝ) ≤ n := by exact_mod_cast H.large
  have htN : 1000 * (t : ℝ) ≤ n := by exact_mod_cast H.small
  have hmN : 10000 * (m : ℝ) ≤ n := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < n := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set j := (n : ℝ) - t with hj
  have hj0 : 0 < j := by rw [hj]; linarith
  have hjN : 998 / 1000 * (n : ℝ) ≤ j := by rw [hj]; linarith
  have hjN' : j ≤ n := by rw [hj]; linarith
  have hm' : 5000 * m ≤ n := by omega
  have hm1 : 5000 * (m + 1) ≤ n := by have := H.large; omega
  have pex := H.nonempty hm'
  have cb : ∀ z, (fdC G A ρ z : ℝ) ≤ m := fun z => by exact_mod_cast H.fdC_le z
  have cb0 : ∀ z, (0 : ℝ) ≤ fdC G A ρ z := fun z => Nat.cast_nonneg _
  have fb : ∀ z, (fdS G A z : ℝ) ≤ m := fun z => by exact_mod_cast H.fdS_le z
  have fb0 : ∀ z, (0 : ℝ) ≤ fdS G A z := fun z => Nat.cast_nonneg _
  set W := ((m : ℝ) + 1) * t with hW
  have W0 : 0 ≤ W := by positivity
  have ratio : ∀ b ∈ nC G A ρ u, ∃ η : ℝ, |η| ≤ (520 * W / n) / n ∧
      prE G A ρ u b = prE G A ρ u v * (1 - ((fdS G A b : ℝ) - fdS G A v) / j - η) := by
    intro b hb
    by_cases hbv : b = v
    · refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
      rw [hbv, sub_self, zero_div, sub_zero, sub_zero, mul_one]
    have vb : v ≠ b := Ne.symm hbv
    set s1 := ∑ x ∈ diffS G A v b, prE G (A.erase u) (rep ρ u v) x b with hs1
    set s2 := ∑ x ∈ diffS G A b v, prE G (A.erase u) (rep ρ u b) x v with hs2
    have ident := prE_identity (G := G) hu hv hb vb ((H.erase hu v).nonempty hm1) ((H.erase hu b).nonempty hm1)
    rw [← hs1, ← hs2] at ident
    have data : ∀ a c : V, a ∈ nC G A ρ u → c ∈ nC G A ρ u → a ≠ c →
        |j * (∑ x ∈ diffS G A a c, prE G (A.erase u) (rep ρ u a) x c) - (diffS G A a c).card| ≤ 243 * W / n := by
      intro a c ha hc hac
      have each : ∀ x ∈ diffS G A a c, |j * prE G (A.erase u) (rep ρ u a) x c - 1| ≤ 243 * (m + 1) / n := by
        intro x hx
        obtain ⟨h1, h2⟩ := edge_of_diffS hu ha hc hac hx
        have c' := (H.erase hu a).coarse hm1 h1 h2
        rw [← hj] at c'
        refine c'.trans (div_le_div_of_nonneg_right ?_ hN0.le)
        push_cast; linarith
      have e : j * (∑ x ∈ diffS G A a c, prE G (A.erase u) (rep ρ u a) x c) - (diffS G A a c).card =
          ∑ x ∈ diffS G A a c, (j * prE G (A.erase u) (rep ρ u a) x c - 1) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
      rw [nsmul_eq_mul]
      have Tt : ((diffS G A a c).card : ℝ) ≤ t := by exact_mod_cast H.card_diffS_le a c
      refine (mul_le_mul_of_nonneg_right Tt (by positivity)).trans (le_of_eq ?_)
      rw [hW]; ring
    have e1 := data v b hv hb vb
    have e2 := data b v hb hv vb.symm
    rw [← hs1] at e1
    rw [← hs2] at e2
    have dT := H.card_diffS_sub v b
    have D : |j * (s1 - s2) - ((fdS G A b : ℝ) - fdS G A v) * (1 - 0)| ≤ 243 * W / n + 243 * W / n := by
      have e : j * (s1 - s2) - ((fdS G A b : ℝ) - fdS G A v) * (1 - 0) =
          (j * s1 - (diffS G A v b).card) - (j * s2 - (diffS G A b v).card) := by
        rw [← dT]; ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add e1 e2)
    have s2bound : 0 ≤ s2 ∧ s2 ≤ 11 / 10 * t / n := by
      refine ⟨sum_nonneg fun _ _ => prE_nonneg, ?_⟩
      have Tt : ((diffS G A b v).card : ℝ) ≤ t := by exact_mod_cast H.card_diffS_le b v
      have w : 243 * W / n ≤ 3 / 100 * t := by
        rw [div_le_iff₀ hN0, hW]
        have := mul_le_mul_of_nonneg_right (show 243 * ((m : ℝ) + 1) ≤ 3 / 100 * n by linarith) ht0
        linarith
      have a := (abs_le.1 e2).2
      have : j * s2 ≤ j * (11 / 10 * t / n) := by
        have h1 : j * s2 ≤ 103 / 100 * t := by linarith
        have h2 : 103 / 100 * (t : ℝ) ≤ j * (11 / 10 * t / n) := by
          rw [mul_div_assoc', le_div_iff₀ hN0]
          have := mul_le_mul_of_nonneg_right hjN (show (0 : ℝ) ≤ 11 / 10 * t by positivity)
          nlinarith [mul_nonneg ht0 hN0.le]
        exact h1.trans h2
      exact le_of_mul_le_mul_left this hj0
    have s2small : s2 ≤ 1 / 100 := by
      refine s2bound.2.trans ?_
      rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
    have δs : |((fdS G A b : ℝ) - fdS G A v) * (s2 - 0)| ≤ 22 / 10 * W / n := by
      have d : |(fdS G A b : ℝ) - fdS G A v| ≤ 2 * m := by
        rw [abs_le]; constructor <;> linarith [fb0 v, fb v, fb0 b, fb b]
      rw [sub_zero, abs_mul, abs_of_nonneg s2bound.1]
      refine (mul_le_mul d s2bound.2 s2bound.1 (by positivity)).trans ?_
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hN0.le
      rw [hW]; nlinarith [mul_nonneg hm0 ht0]
    have eta := eta_bound (N := (n : ℝ)) (j := j) (s := s2) (s' := s1)
      (δ := (fdS G A b : ℝ) - fdS G A v) (q := 0) (M := 520 * W / n) hN hjN s2small D δs (by
        have a1 : 0 ≤ W / n := by positivity
        have e : (243 * W / n + 243 * W / n + 22 / 10 * W / n) * (102 / 100) = 497964 / 1000 * (W / n) := by ring
        have e' : 520 * W / n = 520 * (W / n) := by ring
        rw [e, e']; linarith)
    refine ⟨(s1 - s2) / (1 - s2) - ((fdS G A b : ℝ) - fdS G A v) / j, eta, ?_⟩
    have h1 : 0 < 1 - s2 := by linarith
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
  set a := (m : ℝ) - fu - fv with ha
  set S := ∑ b ∈ nC G A ρ u, (fdS G A b : ℝ) with hS
  have deg := H.card_nC u
  rw [← hj, ← hfu] at deg
  set E := (fu - m) * fv / j - S / j - ∑ b ∈ nC G A ρ u, η b with hE
  have bracket : ((nC G A ρ u).card : ℝ) * (1 + fv / j) - S / j - ∑ b ∈ nC G A ρ u, η b = j - a + E := by
    rw [deg, hE, ha]
    have := hj0.ne'
    field_simp
    ring
  rw [bracket] at main
  have sumη : |∑ b ∈ nC G A ρ u, η b| ≤ 520 * W / n := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hη).trans ?_)
    rw [nsmul_eq_mul]
    have c : ((nC G A ρ u).card : ℝ) ≤ n := by
      have : (nC G A ρ u).card ≤ n := by
        have a1 := card_nC_add (G := G) A ρ u
        have a2 := H.card
        omega
      exact_mod_cast this
    have z : 0 ≤ (520 * W / n) / n := by positivity
    refine (mul_le_mul_of_nonneg_right c z).trans (le_of_eq ?_)
    rw [mul_div_cancel₀ _ hN0.ne']
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have S1 : S ≤ m * t := by
    rw [hS]; exact_mod_cast H.sum_fdS_le u
  have fvt : fv ≤ t := by rw [hfv]; exact_mod_cast H.fdS_le_t v
  have Ebound : |E| ≤ 530 * W / n := by
    have b1 : |(fu - m) * fv / j| ≤ (m * t) / j := by
      rw [abs_div, abs_of_pos hj0, abs_mul, abs_of_nonneg (fb0 v)]
      refine div_le_div_of_nonneg_right (mul_le_mul ?_ fvt (fb0 v) (by positivity)) hj0.le
      rw [abs_le]; constructor <;> linarith [cb0 u, cb u]
    have b2 : |S / j| ≤ (m * t) / j := by
      rw [abs_of_nonneg (div_nonneg S0 hj0.le)]
      exact div_le_div_of_nonneg_right S1 hj0.le
    have c : ((m : ℝ) * t) / j + (m * t) / j ≤ 10 * W / n := by
      rw [← add_div, div_le_div_iff₀ hj0 hN0]
      have q : (m : ℝ) * t + m * t ≤ 4 * W := by rw [hW]; nlinarith [mul_nonneg hm0 ht0]
      have := mul_le_mul_of_nonneg_right q hN0.le
      have := mul_le_mul_of_nonneg_left hjN W0
      nlinarith [mul_nonneg W0 hN0.le]
    have tri : |E| ≤ |(fu - m) * fv / j| + |S / j| + |∑ b ∈ nC G A ρ u, η b| := by
      rw [hE]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have e : 530 * W / n = 10 * W / n + 520 * W / n := by ring
    rw [e]; linarith
  have c := H.coarse hm' hu hv
  rw [← hj, ← hp] at c
  have c' : |j * p - 1| ≤ 4 / 100 := by
    refine c.trans ?_
    rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  obtain ⟨X1, X2⟩ := abs_le.1 c'
  have a4 : |a| ≤ 4 * m := by
    rw [ha, abs_le]; constructor <;> linarith [cb0 u, cb u, fb0 v, fb v]
  have E200 : |E| ≤ 200 * (m + 1) := by
    refine Ebound.trans ?_
    rw [div_le_iff₀ hN0, hW]
    have := mul_le_mul_of_nonneg_left htN (show (0 : ℝ) ≤ m + 1 by positivity)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m + 1 by positivity) hN0.le]
  have s1 := solve (X := j * p) rfl hj0 main (by linarith) (by linarith) a4 (le_min Ebound E200)
  set E0 := min (530 * W / n) (200 * ((m : ℝ) + 1)) with hE0
  have E00 : 0 ≤ E0 := le_min (by positivity) (by positivity)
  have l : E0 ≤ 530 * W / n := min_le_left _ _
  have r : E0 ≤ 200 * ((m : ℝ) + 1) := min_le_right _ _
  set B := ((m : ℝ) + 1) ^ 2 * ((t : ℝ) + 1) / (n : ℝ) ^ 2 with hB
  have B0 : 0 ≤ B := by positivity
  have first : 11 / 10 * (4 * (m : ℝ) + E0) * (4 * m) / j ^ 2 ≤ 940 * B := by
    rw [hB, mul_div_assoc', div_le_div_iff₀ (pow_pos hj0 2) (pow_pos hN0 2)]
    have n1 : 11 / 10 * (4 * (m : ℝ) + E0) * (4 * m) ≤ 900 * ((m : ℝ) + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_right r (show (0 : ℝ) ≤ 4 * m by positivity)
      nlinarith
    have n2 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * ((t : ℝ) + 1) := by
      nlinarith [mul_nonneg (sq_nonneg ((m : ℝ) + 1)) ht0]
    have n3 : 996 / 1000 * (n : ℝ) ^ 2 ≤ j ^ 2 := by
      have := mul_le_mul hjN hjN (by positivity) hj0.le
      nlinarith
    have Y : 0 ≤ ((m : ℝ) + 1) ^ 2 * ((t : ℝ) + 1) := by positivity
    have := mul_le_mul_of_nonneg_right (n1.trans (mul_le_mul_of_nonneg_left n2 (by norm_num))) (sq_nonneg (n : ℝ))
    have := mul_le_mul_of_nonneg_left n3 Y
    nlinarith [mul_nonneg Y (sq_nonneg (n : ℝ))]
  have second : 11 / 10 * E0 / j ≤ 600 * B := by
    have e : 600 * B = (600 * (((m : ℝ) + 1) ^ 2 * ((t : ℝ) + 1)) / n) / n := by
      rw [hB]; field_simp
    rw [e, div_le_div_iff₀ hj0 hN0]
    have h1 := mul_le_mul_of_nonneg_right l hN0.le
    rw [div_mul_cancel₀ _ hN0.ne'] at h1
    have h2 : W ≤ ((m : ℝ) + 1) ^ 2 * ((t : ℝ) + 1) := by
      rw [hW]
      have a : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
      exact mul_le_mul a (by linarith) ht0 (by positivity)
    set Y := ((m : ℝ) + 1) ^ 2 * ((t : ℝ) + 1) with hY
    have Y0 : 0 ≤ Y := by positivity
    have h3 := mul_le_mul_of_nonneg_left hjN (show 0 ≤ 600 * Y / n by positivity)
    have h4 : 600 * Y / n * (998 / 1000 * n) = 998 / 1000 * (600 * Y) := by field_simp
    nlinarith
  unfold dev
  rw [← hj, ← hp, ← hfu, ← hfv]
  have e : (m : ℝ) * (1 + 0) - fu - fv = a := by rw [ha]; ring
  rw [e]
  linarith

end Intercalates
