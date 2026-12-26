module

public import Schedules.Lemma2Base

/-!
# Lemma 2(b): the second order expansion under regularity
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {N t m : ℕ} {A : Finset V} {u v v' w x : V}

private theorem base_b (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hA : A.card + 2 * m = N)
    (hm : 5000 * m ≤ N) (hu : u ∈ A) (hv : v ∈ nbr G A u) : |dev G N t m ((t : ℝ) / N) A u v| ≤ 1 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hmN : 5000 * (m : ℝ) ≤ N := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := by linarith
  have hj0 : (0 : ℝ) < (N : ℝ) - 1 - t := by linarith
  have c := coarse h s hev hA hm hu hv
  have c' : |((N : ℝ) - 1 - t) * prE G A u v - 1| ≤ 1 / 2 := by
    refine c.trans ?_
    rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  have hq : (t : ℝ) / N ≤ 1 / 1000 := by rw [div_le_iff₀ hN0]; linarith
  have hq0 : (0 : ℝ) ≤ (t : ℝ) / N := by positivity
  have f1 : (fdeg G A u : ℝ) ≤ 2 * m := by exact_mod_cast fdeg_le h hA u
  have f2 : (fdeg G A v : ℝ) ≤ 2 * m := by exact_mod_cast fdeg_le h hA v
  have f10 : (0 : ℝ) ≤ fdeg G A u := Nat.cast_nonneg _
  have f20 : (0 : ℝ) ≤ fdeg G A v := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have a : |(2 * (m : ℝ) * (1 + (t : ℝ) / N) - fdeg G A u - fdeg G A v) / ((N : ℝ) - 1 - t)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hj0, div_le_div_iff₀ hj0 (by norm_num)]
    have : |2 * (m : ℝ) * (1 + (t : ℝ) / N) - fdeg G A u - fdeg G A v| ≤ 5 * m := by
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
private theorem step_b (h : IsHost G N t) (s : Sizes N t) (hev : Even N) {R θ : ℝ} (hR : Reg G N t R)
    (hR0 : 0 ≤ R) (hA : A.card + 2 * m = N) (hm : 5000 * (m + 1) ≤ N) (hθ0 : 0 ≤ θ)
    (hθ : ∀ A' : Finset V, A'.card + 2 * (m + 1) = N → ∀ a ∈ A', ∀ b ∈ nbr G A' a,
      |dev G N t (m + 1) ((t : ℝ) / N) A' a b| ≤ θ)
    (hu : u ∈ A) (hv : v ∈ nbr G A u) :
    |dev G N t m ((t : ℝ) / N) A u v| ≤
      1215 * (((m : ℝ) + 1) ^ 2 * (R + 1) / (N : ℝ) ^ 2) + θ / 370 := by
  obtain ⟨hvA, auv⟩ := mem_filter.1 hv
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hmN : 5000 * ((m : ℝ) + 1) ≤ N := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - t with hj
  have hj0 : 0 < j := by rw [hj]; linarith
  have hjN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have hjN' : j ≤ N := by rw [hj]; linarith
  set q := (t : ℝ) / N with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 1000 := by rw [hq, div_le_iff₀ hN0]; linarith
  set M := ((m : ℝ) + 1) ^ 2 * (R + 1) with hM
  have M0 : 0 ≤ M := by positivity
  have hm' : 5000 * m ≤ N := by omega
  have pex := host_nonempty h s hev hA hm'
  have fb : ∀ z, (fdeg G A z : ℝ) ≤ 2 * m := fun z => by exact_mod_cast fdeg_le h hA z
  have fb0 : ∀ z, (0 : ℝ) ≤ fdeg G A z := fun z => Nat.cast_nonneg _
  -- the ratio of two edges at `u`
  have ratio : ∀ b ∈ nbr G A u, ∃ η : ℝ, |η| ≤ (40 * M / N + 21 / 10 * t * θ) / N ∧
      prE G A u b = prE G A u v * (1 - ((fdeg G A b : ℝ) - fdeg G A v) / j - η) := by
    intro b hb
    obtain ⟨hbA, aub⟩ := mem_filter.1 hb
    by_cases hbv : b = v
    · refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
      rw [hbv, sub_self, zero_div, sub_zero, sub_zero, mul_one]
    have vb : v ≠ b := Ne.symm hbv
    set s1 := ∑ x ∈ diffN G A v b, prE G (A \ {u, v}) b x with hs1
    set s2 := ∑ x ∈ diffN G A b v, prE G (A \ {u, b}) v x with hs2
    have cardsub : ∀ a : V, a ∈ A → u ≠ a → (A \ {u, a}).card + 2 * (m + 1) = N := by
      intro a ha ua
      have := card_sdiff_pair hu ha ua
      omega
    have ident := prE_identity (G := G) hu hvA hbA auv aub vb
      (host_nonempty h s hev (cardsub v hvA auv.ne) hm) (host_nonempty h s hev (cardsub b hbA aub.ne) hm)
    rw [← hs1, ← hs2] at ident
    -- one of the two sums
    have data : ∀ a c : V, a ∈ nbr G A u → c ∈ nbr G A u → a ≠ c →
        ∃ E : ℝ, |E| ≤ t * θ ∧
          j * (∑ x ∈ diffN G A a c, prE G (A \ {u, a}) c x) =
            (diffN G A a c).card * (1 + ((2 * (m + 1) * (1 + q) - (if G.Adj a c then 0 else 1) - 1) -
              fdeg G A c) / j) -
            (∑ x ∈ diffN G A a c, ((fdeg G A x : ℝ) + if G.Adj x u then 0 else 1)) / j + E := by
      intro a c ha hc hac
      obtain ⟨haA, aua⟩ := mem_filter.1 ha
      obtain ⟨hcA, auc⟩ := mem_filter.1 hc
      refine ⟨∑ x ∈ diffN G A a c, dev G N t (m + 1) q (A \ {u, a}) c x, ?_, ?_⟩
      · have each : ∀ x ∈ diffN G A a c, |dev G N t (m + 1) q (A \ {u, a}) c x| ≤ θ := by
          intro x hx
          obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
          obtain ⟨hxA, cx⟩ := mem_filter.1 h1
          have xu : x ≠ u := fun e => h2 (e ▸ aua.symm)
          refine hθ _ (cardsub a haA aua.ne) c (mem_sdiff.2 ⟨hcA, by simp [auc.ne', Ne.symm hac]⟩) x
            (mem_filter.2 ⟨mem_sdiff.2 ⟨hxA, by simp [xu, h3]⟩, cx⟩)
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_diffN_le h a c) hθ0
      · have each : ∀ x ∈ diffN G A a c, j * prE G (A \ {u, a}) c x =
            (1 + ((2 * (m + 1) * (1 + q) - (if G.Adj a c then 0 else 1) - 1) - fdeg G A c) / j) -
              ((fdeg G A x : ℝ) + if G.Adj x u then 0 else 1) / j + dev G N t (m + 1) q (A \ {u, a}) c x := by
          intro x hx
          obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
          have e1 : (fdeg G (A \ {u, a}) c : ℝ) = fdeg G A c + (if G.Adj a c then 0 else 1) := by
            rw [fdeg_sdiff_pair hu haA aua.ne, if_pos auc.symm]
            by_cases q' : G.Adj a c
            · rw [if_pos q', if_pos q'.symm]; push_cast; ring
            · rw [if_neg q', if_neg (fun z => q' z.symm)]; push_cast; ring
          have e2 : (fdeg G (A \ {u, a}) x : ℝ) = fdeg G A x + (if G.Adj x u then 0 else 1) + 1 := by
            rw [fdeg_sdiff_pair hu haA aua.ne, if_neg (fun z : G.Adj x a => h2 z.symm)]
            split_ifs <;> push_cast <;> ring
          unfold dev
          rw [e1, e2, ← hj]
          push_cast
          ring
        rw [mul_sum, sum_congr rfl each, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_div]
    obtain ⟨E1, hE1, e1⟩ := data v b hv hb vb
    obtain ⟨E2, hE2, e2⟩ := data b v hb hv vb.symm
    rw [← hs1] at e1
    rw [← hs2] at e2
    have sym : (if G.Adj b v then 0 else 1 : ℝ) = if G.Adj v b then 0 else 1 :=
      if_congr ⟨fun z => z.symm, fun z => z.symm⟩ rfl rfl
    rw [sym] at e2
    have T1 := card_diffN h hA hvA hbA vb R (hR.two v b vb)
    have T2 := card_diffN h hA hbA hvA vb.symm R (hR.two b v vb.symm)
    have dT : ((diffN G A v b).card : ℝ) - (diffN G A b v).card = fdeg G A b - fdeg G A v := by
      rw [card_nbr_sub hvA hbA, card_nbr h hA hbA, card_nbr h hA hvA]; ring
    have S1 := sum_diffN_fdeg h hA hu hvA hbA auv aub vb hR
    have S2 := sum_diffN_fdeg h hA hu hbA hvA aub auv vb.symm hR
    have K : |2 * ((m : ℝ) + 1) * (1 + q) - (if G.Adj v b then 0 else 1) - 1| ≤ 5 * (m + 1) := by
      have a1 := mul_le_mul_of_nonneg_left hq1 (show (0 : ℝ) ≤ m + 1 by positivity)
      have a2 := mul_nonneg (show (0 : ℝ) ≤ m + 1 by positivity) hq0
      split_ifs <;> (rw [abs_le]; constructor <;> nlinarith)
    have D := ratio_alg (N := (N : ℝ)) (t := (t : ℝ)) (m := (m : ℝ)) (j := j)
      (s := s2) (s' := s1) (R := R) (θ := θ) hN ht0 htN hm0 hR0 hj T2 T1 dT (fb0 v) (fb v) (fb0 b) (fb b) K
      S2 S1 hE2 hE1 e2 e1
    rw [← hq] at D
    -- `s2` is close to `q`
    have s2close : |s2 - q| ≤ 4 * (((m : ℝ) + 1) * (R + 1)) / N ∧ s2 ≤ 1 / 100 := by
      have each : ∀ x ∈ diffN G A b v, |j * prE G (A \ {u, b}) v x - 1| ≤ 243 * (m + 1) / N := by
        intro x hx
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
        obtain ⟨hxA, vx⟩ := mem_filter.1 h1
        have xu : x ≠ u := fun e => h2 (e ▸ aub.symm)
        have c := coarse (m := m + 1) (A := A \ {u, b}) (u := v) (v := x) h s hev
          (cardsub b hbA aub.ne) hm (mem_sdiff.2 ⟨hvA, by simp [auv.ne', vb]⟩)
          (mem_filter.2 ⟨mem_sdiff.2 ⟨hxA, by simp [xu, h3]⟩, vx⟩)
        rw [← hj] at c
        refine c.trans (div_le_div_of_nonneg_right ?_ hN0.le)
        push_cast; linarith
      set T := ((diffN G A b v).card : ℝ) with hT
      have Tt : T ≤ t := by rw [hT]; exact_mod_cast card_diffN_le h b v
      have T0 : 0 ≤ T := by positivity
      have close : |j * s2 - T| ≤ T * (243 * (m + 1) / N) := by
        have e : j * s2 - T = ∑ x ∈ diffN G A b v, (j * prE G (A \ {u, b}) v x - 1) := by
          rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
        rw [e]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_))
        rw [nsmul_eq_mul]
      have w : 243 * ((m : ℝ) + 1) / N ≤ 5 / 100 := by
        rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
      have s2le : s2 ≤ 1 / 100 := by
        have a := (abs_le.1 close).2
        have b' := mul_le_mul_of_nonneg_left w T0
        have : j * s2 ≤ j * (1 / 100) := by linarith
        exact le_of_mul_le_mul_left this hj0
      refine ⟨?_, s2le⟩
      have Tq : |T - q * j| ≤ R + 2 * m + 2 := by
        have e : T - q * j = (T - ((t : ℝ) - (t : ℝ) ^ 2 / N)) + q := by
          rw [hq, hj]; field_simp; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hq0]; linarith [T2]
      have w2 : T * (243 * (m + 1) / N) ≤ 25 / 100 * (m + 1) := by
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
    have δs : |((fdeg G A b : ℝ) - fdeg G A v) * (s2 - q)| ≤ 8 * M / N := by
      have d : |(fdeg G A b : ℝ) - fdeg G A v| ≤ 2 * m := by
        rw [abs_le]; constructor <;> linarith [fb0 v, fb v, fb0 b, fb b]
      rw [abs_mul]
      refine (mul_le_mul d s2close.1 (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hN0.le
      rw [hM]
      have : 0 ≤ ((m : ℝ) + 1) * (R + 1) := by positivity
      nlinarith
    have eta := eta_bound (N := (N : ℝ)) (j := j) (s := s2) (s' := s1)
      (δ := (fdeg G A b : ℝ) - fdeg G A v) (q := q) (M := 40 * M / N + 21 / 10 * t * θ)
      hN hjN s2close.2 D δs (by
        have a1 : 0 ≤ M / N := by positivity
        have a2 : 0 ≤ (t : ℝ) * θ := mul_nonneg ht0 hθ0
        have e : (30 * M / N + 2 * t * θ + 8 * M / N) * (102 / 100) =
            3876 / 100 * (M / N) + 204 / 100 * (t * θ) := by ring
        have e' : 40 * M / N + 21 / 10 * t * θ = 40 * (M / N) + 21 / 10 * (t * θ) := by ring
        rw [e, e']; linarith)
    refine ⟨(s1 - s2) / (1 - s2) - ((fdeg G A b : ℝ) - fdeg G A v) / j, eta, ?_⟩
    have h1 : 0 < 1 - s2 := by linarith [s2close.2]
    have : prE G A u b = prE G A u v * (1 - s1) / (1 - s2) := by
      rw [eq_div_iff h1.ne', ident]
    rw [this]
    have := h1.ne'
    field_simp
    ring
  choose! η hη hrat using ratio
  have main := sum_ratios hu pex η hrat
  set p := prE G A u v with hp
  set fu := (fdeg G A u : ℝ) with hfu
  set fv := (fdeg G A v : ℝ) with hfv
  set a := 2 * (m : ℝ) * (1 + q) - fu - fv with ha
  set S := ∑ b ∈ nbr G A u, (fdeg G A b : ℝ) with hS
  have deg := card_nbr h hA hu
  rw [← hj, ← hfu] at deg
  set E := (fu - 2 * m) * fv / j - 2 * m * q / j - (S - 2 * m * ((t : ℝ) - (t : ℝ) ^ 2 / N)) / j -
    ∑ b ∈ nbr G A u, η b with hE
  have bracket : ((nbr G A u).card : ℝ) * (1 + fv / j) - S / j - ∑ b ∈ nbr G A u, η b = j - a + E := by
    have eτ : (t : ℝ) - (t : ℝ) ^ 2 / N = q * (j + 1) := by rw [hq, hj]; field_simp; ring
    rw [deg, hE, ha, eτ]
    have := hj0.ne'
    field_simp
    ring
  rw [bracket] at main
  have sumη : |∑ b ∈ nbr G A u, η b| ≤ 40 * M / N + 21 / 10 * t * θ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hη).trans ?_)
    rw [nsmul_eq_mul]
    have c : ((nbr G A u).card : ℝ) ≤ N := by
      have : (nbr G A u).card ≤ N := by
        have : (nbr G A u).card ≤ A.card := card_le_card (filter_subset _ _)
        omega
      exact_mod_cast this
    have z : 0 ≤ (40 * M / N + 21 / 10 * t * θ) / N := by positivity
    refine (mul_le_mul_of_nonneg_right c z).trans (le_of_eq ?_)
    rw [mul_div_cancel₀ _ hN0.ne']
  have S1 := abs_sum_fdeg_sub_le h hA hu hR
  rw [← hS] at S1
  have Ebound : |E| ≤ 51 * M / N + 22 / 10 * t * θ := by
    have b1 : |(fu - 2 * m) * fv / j| ≤ (2 * m * (2 * m)) / j := by
      rw [abs_div, abs_of_pos hj0, abs_mul, abs_of_nonneg (fb0 v)]
      refine div_le_div_of_nonneg_right (mul_le_mul ?_ (fb v) (fb0 v) (by positivity)) hj0.le
      rw [abs_le]; constructor <;> linarith [fb0 u, fb u]
    have b2 : |2 * (m : ℝ) * q / j| ≤ (2 * m) / j := by
      rw [abs_of_nonneg (by positivity)]
      refine div_le_div_of_nonneg_right ?_ hj0.le
      have := mul_le_mul_of_nonneg_left (hq1.trans (by norm_num : (1 : ℝ) / 1000 ≤ 1)) (show (0:ℝ) ≤ 2 * m by positivity)
      linarith
    have b3 : |(S - 2 * m * ((t : ℝ) - (t : ℝ) ^ 2 / N)) / j| ≤ (2 * m * (R + 2 * m + 1)) / j := by
      rw [abs_div, abs_of_pos hj0]
      exact div_le_div_of_nonneg_right S1 hj0.le
    have c : (2 * (m : ℝ) * (2 * m)) / j + (2 * m) / j + (2 * m * (R + 2 * m + 1)) / j ≤ 11 * M / N := by
      rw [← add_div, ← add_div, div_le_div_iff₀ hj0 hN0]
      have n : 2 * (m : ℝ) * (2 * m) + 2 * m + 2 * m * (R + 2 * m + 1) ≤ 10 * M := by
        rw [hM]; nlinarith [mul_nonneg hm0 hR0, mul_nonneg (mul_nonneg hm0 hm0) hR0]
      have := mul_le_mul_of_nonneg_right n hN0.le
      have := mul_le_mul_of_nonneg_left hjN M0
      nlinarith
    have tri : |E| ≤ |(fu - 2 * m) * fv / j| + |2 * (m : ℝ) * q / j| +
        |(S - 2 * m * ((t : ℝ) - (t : ℝ) ^ 2 / N)) / j| + |∑ b ∈ nbr G A u, η b| := by
      rw [hE]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    have z1 : 0 ≤ (t : ℝ) * θ := mul_nonneg ht0 hθ0
    have e : 51 * M / N = 11 * M / N + 40 * M / N := by ring
    have e2 : 22 / 10 * (t : ℝ) * θ = 22 / 10 * (t * θ) := by ring
    have e3 : 21 / 10 * (t : ℝ) * θ = 21 / 10 * (t * θ) := by ring
    rw [e, e2]; rw [e3] at sumη
    linarith
  -- the coarse bounds from lemma 1
  have c := coarse h s hev hA hm' hu hv
  rw [← hj, ← hp] at c
  have c' : |j * p - 1| ≤ 4 / 100 := by
    refine c.trans ?_
    rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  obtain ⟨X1, X2⟩ := abs_le.1 c'
  have a5 : |a| ≤ 5 * m := by
    have z1 := mul_le_mul_of_nonneg_left hq1 hm0
    have z2 := mul_nonneg hm0 hq0
    rw [ha, abs_le]; constructor <;> nlinarith [fb0 u, fb u, fb0 v, fb v]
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
    have h2 : |1 - j * p| ≤ 81 * (2 * m + 1) / N := by rw [abs_sub_comm]; exact c
    have h3 : j * |1 - j * p| ≤ 162 * (m + 1) := by
      refine (mul_le_mul hjN' h2 (abs_nonneg _) hN0.le).trans ?_
      rw [mul_div_cancel₀ _ hN0.ne']; linarith
    have h4 : j * p * |a| ≤ 52 / 10 * (m + 1) := by
      refine (mul_le_mul (show j * p ≤ 104 / 100 by linarith) a5 (abs_nonneg _) (by norm_num)).trans ?_
      linarith
    have h5 : 96 / 100 * |E| ≤ j * p * |E| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have fin := final_b (N := (N : ℝ)) (t := (t : ℝ)) (m := (m : ℝ)) (R := R) (θ := θ) (M := M) (j := j) (p := p)
    (a := a) (E := E) hN ht0 htN hm0 hR0 hθ0 hjN hj0 hM main (by linarith) (by linarith) a5 E200 Ebound
  have e : 1215 * (((m : ℝ) + 1) ^ 2 * (R + 1) / (N : ℝ) ^ 2) = 1215 * (M / (N : ℝ) ^ 2) := by rw [hM]
  unfold dev
  rw [← hj, ← hp, ← hfu, ← hfv, ← ha, e]
  exact fin

private theorem rec_b (h : IsHost G N t) (s : Sizes N t) (hev : Even N) {R : ℝ} (hR : Reg G N t R)
    (hR0 : 0 ≤ R) : ∀ (k m : ℕ), 5000 * (m + k) ≤ N → ∀ A : Finset V, A.card + 2 * m = N → ∀ u ∈ A,
      ∀ v ∈ nbr G A u, |dev G N t m ((t : ℝ) / N) A u v| ≤
        1500 * (((m : ℝ) + 1) ^ 2 * (R + 1) / (N : ℝ) ^ 2) + (1 / 100) ^ k := by
  intro k
  induction k with
  | zero =>
    intro m hm A hA u hu v hv
    have := base_b h s hev hA (by omega) hu hv
    have : (0 : ℝ) ≤ 1500 * (((m : ℝ) + 1) ^ 2 * (R + 1) / (N : ℝ) ^ 2) := by positivity
    rw [pow_zero]; linarith
  | succ k ih =>
    intro m hm A hA u hu v hv
    set θ := 1500 * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (R + 1) / (N : ℝ) ^ 2) + (1 / 100) ^ k with hθ
    have θ0 : 0 ≤ θ := by rw [hθ]; positivity
    have st := step_b h s hev hR hR0 hA (by omega) θ0
      (fun A' hA' a ha b hb => ih (m + 1) (by omega) A' hA' a ha b hb) hu hv
    refine st.trans ?_
    set B := ((m : ℝ) + 1) ^ 2 * (R + 1) / (N : ℝ) ^ 2 with hB
    have B0 : 0 ≤ B := by positivity
    have le4 : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (R + 1) / (N : ℝ) ^ 2 ≤ 4 * B := by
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

/-- `100^{-⌈log N⌉} ≤ 1 / N^2`, and this many steps are allowed. -/
theorem depth {N : ℕ} (hN : 10000000000 ≤ N) :
    10000 * ⌈Real.log N⌉₊ ≤ N ∧ ((1 : ℝ) / 100) ^ ⌈Real.log N⌉₊ ≤ 1 / (N : ℝ) ^ 2 := by
  have hNr : (10000000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set k := ⌈Real.log N⌉₊ with hk
  constructor
  · have l : Real.log N ≤ 2 * Real.sqrt N := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN0)
      rw [Real.log_sqrt hN0.le] at h
      linarith
    have sq : 100000 ≤ Real.sqrt N := by
      rw [show (100000 : ℝ) = Real.sqrt 10000000000 by
        rw [show (10000000000 : ℝ) = 100000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hNr
    have ss := Real.mul_self_sqrt hN0.le
    have c := Nat.ceil_lt_add_one (Real.log_nonneg (show (1 : ℝ) ≤ N by linarith))
    have : (10000 : ℝ) * k ≤ N := by
      rw [← hk] at c
      nlinarith
    exact_mod_cast this
  · rw [div_pow, one_pow]
    refine one_div_le_one_div_of_le (pow_pos hN0 2) ?_
    calc (N : ℝ) ^ 2 = Real.exp (Real.log N) ^ 2 := by rw [Real.exp_log hN0]
      _ ≤ Real.exp k ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (hk ▸ Nat.le_ceil _)) 2
      _ = (Real.exp 1 ^ 2) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ 100 ^ k := by
          refine pow_le_pow_left₀ (by positivity) ?_ k
          have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
          exact this.trans (by norm_num)

/-- **Lemma 2(b)**, one edge: under regularity, the edge probability to second order. -/
theorem abs_dev_le (h : IsHost G N t) (s : Sizes N t) (hev : Even N) {R : ℝ} (hR : Reg G N t R) (hR0 : 0 ≤ R)
    (hA : A.card + 2 * m = N) (hm : 10000 * m ≤ N) (hu : u ∈ A) (hv : v ∈ nbr G A u) :
    |dev G N t m ((t : ℝ) / N) A u v| ≤ 1501 * (((m : ℝ) + 1) ^ 2 * (R + 1) / (N : ℝ) ^ 2) := by
  obtain ⟨d1, d2⟩ := depth s.large
  have r := rec_b h s hev hR hR0 ⌈Real.log N⌉₊ m (by omega) A hA u hu v hv
  refine r.trans ?_
  have : (1 : ℝ) / (N : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * (R + 1) / (N : ℝ) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have a : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
    exact one_le_mul_of_one_le_of_one_le a (by linarith)
  linarith

end Schedules
