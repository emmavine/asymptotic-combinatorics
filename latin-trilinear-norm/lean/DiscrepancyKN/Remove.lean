module

public import DiscrepancyKN.Regular

/-!
# Lemma 3: removing a vertex, non bipartite case

`|B|` odd, `w, w'` in `B`: the mean number of `v ∈ Y` matched into `Z` in a perfect matching of `B - w` hardly depends
on `w`. Induction on `|B|`, by the partner of `w'`; no mirror version is needed.
-/

@[expose] public section


namespace DiscrepancyKN

open Finset Equiv Discrepancy

variable {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G] {A B : Finset (Fin N)} {d : ℕ}

noncomputable def gv (G : Fin N → Fin N → Prop) [DecidableRel G] (A Y Z : Finset (Fin N)) : ℝ :=
  av G A fun σ => cnt A Y Z σ

theorem gv_nonneg (A Y Z : Finset (Fin N)) : 0 ≤ gv G A Y Z :=
  div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem gv_le (A Y Z : Finset (Fin N)) : gv G A Y Z ≤ N := by
  unfold gv av
  rcases Nat.eq_zero_or_pos (pms G A).card with z | z
  · rw [z, Nat.cast_zero, div_zero]; exact Nat.cast_nonneg _
  rw [div_le_iff₀ (by exact_mod_cast z), mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun σ _ => by exact_mod_cast cnt_le A Y Z σ

/-- The two vertices of one edge. -/
theorem cnt_remove {a b : Fin N} (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) (Y Z : Finset (Fin N)) (σ : Perm (Fin N)) :
    cnt A Y Z σ = cnt ((A.erase a).erase b) Y Z σ + (if b ∈ Y ∧ σ b ∈ Z then 1 else 0) +
      (if a ∈ Y ∧ σ a ∈ Z then 1 else 0) := by
  rw [cnt_insert ha, cnt_insert (mem_erase.2 ⟨ab.symm, hb⟩)]

theorem ind_sum (s Y : Finset (Fin N)) : ∑ u ∈ s, (if u ∈ Y then (1 : ℝ) else 0) ≤ Y.card := by
  rw [sum_boole]
  exact_mod_cast card_le_card fun u hu => (mem_filter.1 hu).2

/-- The numerical part of the step. -/
theorem weights_bound (V Y Z : Finset (Fin N)) (p q g : Fin N → ℝ) (u0 w w' : Fin N) (e : ℝ) (hN : 1000 ≤ N)
    (e0 : 0 ≤ e) (u0Y : u0 ∉ Y) (u0Z : u0 ∉ Z)
    (pb : ∀ u ∈ V, 0 ≤ p u ∧ p u ≤ 4 / N) (qb : ∀ u ∈ V, 0 ≤ q u ∧ q u ≤ 4 / N)
    (sumS : ∑ u ∈ V, p u = 1) (sumT : ∑ u ∈ V, q u = 1) (D12 : ∑ u ∈ V, |p u - q u| ≤ 12 / 1000)
    (left : ∀ u ∈ V, |g u - g u0| ≤
      4 * ((Y.card : ℝ) / N * ((if u ∈ Z then 1 else 0) + (if u0 ∈ Z then 1 else 0)) +
        (Z.card : ℝ) / N * ((if u ∈ Y then 1 else 0) + (if u0 ∈ Y then 1 else 0))) +
        33 * (Y.card : ℝ) * Z.card / (N : ℝ) ^ 2 + e) :
    |(∑ u ∈ V, p u * (((if w' ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ w' ∈ Z then 1 else 0)) + g u)) -
        (∑ u ∈ V, q u * (((if w ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ w ∈ Z then 1 else 0)) + g u))| ≤
      4 * ((Y.card : ℝ) / N * ((if w ∈ Z then 1 else 0) + (if w' ∈ Z then 1 else 0)) +
        (Z.card : ℝ) / N * ((if w ∈ Y then 1 else 0) + (if w' ∈ Y then 1 else 0))) +
        33 * (Y.card : ℝ) * Z.card / (N : ℝ) ^ 2 + e / 2 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set y : ℝ := (Y.card : ℝ) with hy
  set z : ℝ := (Z.card : ℝ) with hz
  have y0 : 0 ≤ y := Nat.cast_nonneg _
  have z0 : 0 ≤ z := Nat.cast_nonneg _
  have part : ∀ (r : Fin N → ℝ) (C : Finset (Fin N)), (∀ u ∈ V, r u ≤ 4 / N) →
      ∑ u ∈ V, r u * (if u ∈ C then (1 : ℝ) else 0) ≤ 4 / N * C.card := by
    intro r C le
    have h : ∑ u ∈ V, r u * (if u ∈ C then (1 : ℝ) else 0) ≤ ∑ u ∈ V, 4 / (N : ℝ) * (if u ∈ C then 1 else 0) :=
      sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (le u hu) (by split_ifs <;> norm_num)
    rw [← mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ind_sum V C) (by positivity))
  have dle : ∀ u ∈ V, |p u - q u| ≤ 4 / N := by
    intro u hu
    have a := pb u hu
    have b := qb u hu
    exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  have first : ∀ (r : Fin N → ℝ), (∀ u ∈ V, 0 ≤ r u ∧ r u ≤ 4 / N) → ∀ x : Fin N,
      0 ≤ ∑ u ∈ V, r u * ((if x ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ x ∈ Z then 1 else 0)) ∧
      ∑ u ∈ V, r u * ((if x ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ x ∈ Z then 1 else 0)) ≤
        4 * (y / N * (if x ∈ Z then 1 else 0) + z / N * (if x ∈ Y then 1 else 0)) := by
    intro r rb x
    refine ⟨sum_nonneg fun u hu => mul_nonneg (rb u hu).1 (by split_ifs <;> norm_num), ?_⟩
    have e1 : ∑ u ∈ V, r u * ((if x ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ x ∈ Z then 1 else 0)) =
        (if x ∈ Y then (1 : ℝ) else 0) * (∑ u ∈ V, r u * (if u ∈ Z then 1 else 0)) +
          (if x ∈ Z then (1 : ℝ) else 0) * (∑ u ∈ V, r u * (if u ∈ Y then 1 else 0)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [ite_and, ite_and]
      split_ifs <;> ring
    rw [e1]
    have a := part r Z fun u hu => (rb u hu).2
    have b := part r Y fun u hu => (rb u hu).2
    rw [← hz] at a
    rw [← hy] at b
    have a' := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ if x ∈ Y then 1 else 0 by split_ifs <;> norm_num)
    have b' := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ if x ∈ Z then 1 else 0 by split_ifs <;> norm_num)
    refine (add_le_add a' b').trans (le_of_eq ?_)
    ring
  set t := y * z / (N : ℝ) ^ 2 with ht
  have t0 : 0 ≤ t := by positivity
  have e33 : 33 * y * z / (N : ℝ) ^ 2 = 33 * t := by rw [ht]; ring
  rw [e33]
  have diff : |∑ u ∈ V, (p u - q u) * g u| ≤ 33 * t + e / 2 := by
    have z' : ∑ u ∈ V, (p u - q u) * g u = ∑ u ∈ V, (p u - q u) * (g u - g u0) := by
      simp only [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, sumS, sumT, sub_self, zero_mul, sub_zero]
    rw [z']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ u ∈ V, |(p u - q u) * (g u - g u0)| ≤ ∑ u ∈ V,
        (4 * (y / N) * (|p u - q u| * (if u ∈ Z then 1 else 0)) +
          4 * (z / N) * (|p u - q u| * (if u ∈ Y then 1 else 0)) + (33 * t + e) * |p u - q u|) := by
      refine sum_le_sum fun u hu => ?_
      have l := left u hu
      rw [if_neg u0Y, if_neg u0Z, e33] at l
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left l (abs_nonneg _)).trans (le_of_eq ?_)
      ring
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h1
    have a := part (fun u => |p u - q u|) Z dle
    have b := part (fun u => |p u - q u|) Y dle
    rw [← hz] at a
    rw [← hy] at b
    have a' := mul_le_mul_of_nonneg_left a (show 0 ≤ 4 * (y / N) by positivity)
    have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ 4 * (z / N) by positivity)
    have c' := mul_le_mul_of_nonneg_left D12 (show 0 ≤ 33 * t + e by linarith)
    have e16 : 4 * (y / N) * (4 / N * z) = 16 * t := by rw [ht]; ring
    have e17 : 4 * (z / N) * (4 / N * y) = 16 * t := by rw [ht]; ring
    rw [e16] at a'
    rw [e17] at b'
    linarith
  have f1 := first p pb w'
  have f2 := first q qb w
  have split : (∑ u ∈ V, p u * (((if w' ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ w' ∈ Z then 1 else 0)) + g u)) -
        (∑ u ∈ V, q u * (((if w ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ w ∈ Z then 1 else 0)) + g u)) =
      ((∑ u ∈ V, p u * ((if w' ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ w' ∈ Z then 1 else 0))) -
        ∑ u ∈ V, q u * ((if w ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ w ∈ Z then 1 else 0))) +
        ∑ u ∈ V, (p u - q u) * g u := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  have sides : 4 * (y / N * ((if w ∈ Z then (1 : ℝ) else 0) + (if w' ∈ Z then 1 else 0)) +
      z / N * ((if w ∈ Y then 1 else 0) + (if w' ∈ Y then 1 else 0))) =
      4 * (y / N * (if w' ∈ Z then 1 else 0) + z / N * (if w' ∈ Y then 1 else 0)) +
      4 * (y / N * (if w ∈ Z then 1 else 0) + z / N * (if w ∈ Y then 1 else 0)) := by ring
  rw [split, sides, abs_le]
  have m' := abs_le.1 diff
  constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, m'.1, m'.2]

/-- The bound, at depth `k`. -/
def Bound (G : Fin N → Fin N → Prop) [DecidableRel G] (Y Z : Finset (Fin N)) (k : ℕ) : Prop :=
  ∀ B : Finset (Fin N), Odd B.card → N + 4 * k ≤ 2 * B.card → ∀ w ∈ B, ∀ w' ∈ B,
    |gv G (B.erase w) Y Z - gv G (B.erase w') Y Z| ≤
      4 * ((Y.card : ℝ) / N * ((if w ∈ Z then 1 else 0) + (if w' ∈ Z then 1 else 0)) +
        (Z.card : ℝ) / N * ((if w ∈ Y then 1 else 0) + (if w' ∈ Y then 1 else 0))) +
        33 * (Y.card : ℝ) * Z.card / (N : ℝ) ^ 2 + N * (1 / 2) ^ k

/-- One step: the decomposition of a matching of `B - w` by the partner of `w'`. -/
theorem decomp (D : Graph G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) {w w' : Fin N} {Y Z : Finset (Fin N)}
    (odd : Odd B.card) (size : N ≤ 2 * B.card) (hw : w ∈ B) (hw' : w' ∈ B) (ww : w ≠ w') :
    ∃ S : ℝ, 0 < S ∧
      S = (∑ u ∈ (B.erase w).erase w', if G w' u then ((pms G (((B.erase w).erase w').erase u)).card : ℝ) else 0) ∧
      (∀ u ∈ (B.erase w).erase w',
        (if G w' u then ((pms G (((B.erase w).erase w').erase u)).card : ℝ) else 0) / S =
          if G w' u then pe G (B.erase w) w' u else 0) ∧
      gv G (B.erase w) Y Z = ∑ u ∈ (B.erase w).erase w',
        (if G w' u then ((pms G (((B.erase w).erase w').erase u)).card : ℝ) else 0) / S *
          (((if w' ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ w' ∈ Z then 1 else 0)) +
            gv G (((B.erase w).erase w').erase u) Y Z) := by
  set A := B.erase w with hA
  set V := A.erase w' with hV
  have m1 : w' ∈ A := mem_erase.2 ⟨ww.symm, hw'⟩
  have cA : A.card + 1 = B.card := card_erase_add_one hw
  have evenA : Even A.card := by
    obtain ⟨p, hp⟩ := odd; exact ⟨p, by omega⟩
  have s3 : N ≤ 3 * A.card := by omega
  have T0 := pms_pos D evenA hN hd s3
  set T : ℝ := ((pms G A).card : ℝ) with hT
  have Wf : ∀ u ∈ V, G w' u → (pms G (V.erase u)).card = (fib G A w' u).card := by
    intro u hu g
    exact (card_remove m1 (mem_erase.1 hu).2 g D).symm
  have partners : A.filter (G w') = V.filter (G w') := by
    ext u
    have e : u ∈ V ↔ u ≠ w' ∧ u ∈ A := mem_erase
    rw [mem_filter, mem_filter, e]
    exact ⟨fun h => ⟨⟨fun q => D.loop w' (q ▸ h.2), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  have total : T = ∑ u ∈ V, if G w' u then ((fib G A w' u).card : ℝ) else 0 := by
    have := sum_partner (G := G) m1 (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [hT, this, partners, sum_filter]
  have S_eq : (∑ u ∈ V, if G w' u then ((pms G (V.erase u)).card : ℝ) else 0) = T := by
    rw [total]
    refine sum_congr rfl fun u hu => ?_
    split_ifs with g
    exacts [by rw [Wf u hu g], rfl]
  have each : ∀ u ∈ V, (if G w' u then ((pms G (V.erase u)).card : ℝ) else 0) / T =
      if G w' u then pe G A w' u else 0 := by
    intro u hu
    split_ifs with g
    · rw [Wf u hu g]; rfl
    · rw [zero_div]
  refine ⟨T, T0, S_eq.symm, each, ?_⟩
  have dec : ∑ σ ∈ pms G A, (cnt A Y Z σ : ℝ) = ∑ u ∈ V, if G w' u then
      ((pms G (V.erase u)).card : ℝ) *
        (((if w' ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ w' ∈ Z then 1 else 0)) + gv G (V.erase u) Y Z)
      else 0 := by
    rw [sum_partner m1, partners, sum_filter]
    refine sum_congr rfl fun u hu => ?_
    by_cases g : G w' u
    swap
    · rw [if_neg g, if_neg g]
    rw [if_pos g, if_pos g]
    have uw : u ≠ w' := (mem_erase.1 hu).1
    have uA : u ∈ A := (mem_erase.1 hu).2
    set c : ℝ := (if w' ∈ Y ∧ u ∈ Z then 1 else 0) + (if u ∈ Y ∧ w' ∈ Z then 1 else 0) with hc
    have e : ∀ σ ∈ fib G A w' u, (cnt A Y Z σ : ℝ) = (cnt (V.erase u) Y Z σ : ℝ) + c := by
      intro σ hσ
      obtain ⟨hσ, e1⟩ := mem_filter.1 hσ
      have e2 : σ u = w' := by rw [← e1, invol hσ]
      rw [cnt_remove m1 uA uw.symm, e1, e2, hc, hV]
      push_cast; ring
    have r := sum_remove m1 uA g D (fun σ => (cnt (V.erase u) Y Z σ : ℝ)) (fun σ τ h => by
      rw [cnt_congr _ _ _ h])
    have W0 : (0 : ℝ) < (pms G (V.erase u)).card := by
      have c2 := card_two m1 uA uw.symm
      refine pms_pos D ?_ hN hd ?_
      · obtain ⟨p, hp⟩ := evenA
        exact ⟨p - 1, by rw [hV]; omega⟩
      · rw [hV]; omega
    rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul, r, ← Wf u hu g, ← hV]
    unfold gv av
    rw [mul_add (_ : ℝ) c, mul_div_cancel₀ _ W0.ne', hc]
    ring
  have gdef : gv G A Y Z = (∑ σ ∈ pms G A, (cnt A Y Z σ : ℝ)) / T := rfl
  rw [gdef, dec, sum_div]
  refine sum_congr rfl fun u hu => ?_
  split_ifs <;> ring

theorem bound_succ (D : Graph G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) {Y Z : Finset (Fin N)}
    (hY : 8 * Y.card ≤ N) (hZ : 8 * Z.card ≤ N) {k : ℕ} (ih : Bound G Y Z k) : Bound G Y Z (k + 1) := by
  intro B odd size w hw w' hw'
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  by_cases ww : w = w'
  · subst ww
    rw [sub_self, abs_zero]
    have a : (0 : ℝ) ≤ (if w ∈ Z then (1 : ℝ) else 0) + (if w ∈ Z then 1 else 0) := by split_ifs <;> norm_num
    have b : (0 : ℝ) ≤ (if w ∈ Y then (1 : ℝ) else 0) + (if w ∈ Y then 1 else 0) := by split_ifs <;> norm_num
    positivity
  have s2 : N ≤ 2 * B.card := by omega
  obtain ⟨S, S0, hS, hp, g1⟩ := decomp (Y := Y) (Z := Z) D hN hd odd s2 hw hw' ww
  obtain ⟨T, T0, hT, hq, g2⟩ := decomp (Y := Y) (Z := Z) D hN hd odd s2 hw' hw (Ne.symm ww)
  have comm : (B.erase w').erase w = (B.erase w).erase w' := erase_right_comm
  rw [comm] at hT hq g2
  set V := (B.erase w).erase w' with hV
  have m1 : w' ∈ B.erase w := mem_erase.2 ⟨Ne.symm ww, hw'⟩
  have m2 : w ∈ B.erase w' := mem_erase.2 ⟨ww, hw⟩
  have cV : V.card + 2 = B.card := card_two hw hw' ww
  have c1 : (B.erase w).card + 1 = B.card := card_erase_add_one hw
  have c2 : (B.erase w').card + 1 = B.card := card_erase_add_one hw'
  have even1 : Even (B.erase w).card := by
    obtain ⟨p, hp⟩ := odd; exact ⟨p, by omega⟩
  have even2 : Even (B.erase w').card := by
    obtain ⟨p, hp⟩ := odd; exact ⟨p, by omega⟩
  have oddV : Odd V.card := by
    obtain ⟨p, hp⟩ := odd; exact ⟨p - 1, by omega⟩
  have pb : ∀ u ∈ V, 0 ≤ (if G w' u then ((pms G (V.erase u)).card : ℝ) else 0) / S ∧
      (if G w' u then ((pms G (V.erase u)).card : ℝ) else 0) / S ≤ 4 / N := by
    intro u hu
    refine ⟨div_nonneg (by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]) S0.le, ?_⟩
    rw [hp u hu]
    split_ifs with g
    swap
    · positivity
    exact pe_le D even1 hN hd (by omega) m1 (mem_erase.1 hu).2 g
  have qb : ∀ u ∈ V, 0 ≤ (if G w u then ((pms G (V.erase u)).card : ℝ) else 0) / T ∧
      (if G w u then ((pms G (V.erase u)).card : ℝ) else 0) / T ≤ 4 / N := by
    intro u hu
    refine ⟨div_nonneg (by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]) T0.le, ?_⟩
    rw [hq u hu]
    split_ifs with g
    swap
    · positivity
    have uB : u ∈ B.erase w' := by
      obtain ⟨u1, u2⟩ := mem_erase.1 hu
      exact mem_erase.2 ⟨u1, (mem_erase.1 u2).2⟩
    exact pe_le D even2 hN hd (by omega) m2 uB g
  have sumS : ∑ u ∈ V, (if G w' u then ((pms G (V.erase u)).card : ℝ) else 0) / S = 1 := by
    rw [← sum_div, ← hS, div_self S0.ne']
  have sumT : ∑ u ∈ V, (if G w u then ((pms G (V.erase u)).card : ℝ) else 0) / T = 1 := by
    rw [← sum_div, ← hT, div_self T0.ne']
  have D12 : ∑ u ∈ V, |(if G w' u then ((pms G (V.erase u)).card : ℝ) else 0) / S -
      (if G w u then ((pms G (V.erase u)).card : ℝ) else 0) / T| ≤ 12 / 1000 := by
    have r := sum_abs_sub_le V (fun u => ((pms G (V.erase u)).card : ℝ))
      (fun u => G w' u) (fun u => G w u) (fun _ _ => Nat.cast_nonneg _) hS hT S0 T0 (c := 4 / N) (d := d)
      (by positivity) (fun u hu => (pb u hu).2) (fun u hu => (qb u hu).2)
      ((card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, (mem_erase.1 (mem_filter.1 hu).1).1,
        (mem_filter.1 hu).2⟩).trans (D.deg w'))
      ((card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, (mem_erase.1 (mem_erase.1 (mem_filter.1 hu).1).2).1,
        (mem_filter.1 hu).2⟩).trans (D.deg w))
    refine r.trans ?_
    have h1 : (1000 : ℝ) * d ≤ N := by exact_mod_cast hd
    rw [show 3 * (4 / (N : ℝ) * d) = 12 * d / N by ring, div_le_div_iff₀ n0 (by norm_num)]
    linarith
  obtain ⟨u0, u0V, u0n⟩ : ∃ u0 ∈ V, u0 ∉ Y ∪ Z := not_subset.1 fun s => by
    have a := (card_le_card s).trans (card_union_le _ _)
    omega
  rw [mem_union, not_or] at u0n
  have left : ∀ u ∈ V, |gv G (V.erase u) Y Z - gv G (V.erase u0) Y Z| ≤
      4 * ((Y.card : ℝ) / N * ((if u ∈ Z then 1 else 0) + (if u0 ∈ Z then 1 else 0)) +
        (Z.card : ℝ) / N * ((if u ∈ Y then 1 else 0) + (if u0 ∈ Y then 1 else 0))) +
        33 * (Y.card : ℝ) * Z.card / (N : ℝ) ^ 2 + N * (1 / 2) ^ k :=
    fun u hu => ih V oddV (by omega) u hu u0 u0V
  have W := weights_bound V Y Z _ _ (fun u => gv G (V.erase u) Y Z) u0 w w' (N * (1 / 2) ^ k) hN (by positivity)
    u0n.1 u0n.2 pb qb sumS sumT D12 left
  have half : (N : ℝ) * (1 / 2) ^ (k + 1) = N * (1 / 2) ^ k / 2 := by rw [pow_succ]; ring
  rw [half, g1, g2]
  exact W

theorem bound_all (D : Graph G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) {Y Z : Finset (Fin N)}
    (hY : 8 * Y.card ≤ N) (hZ : 8 * Z.card ≤ N) : ∀ k, Bound G Y Z k := by
  intro k
  induction k with
  | zero =>
    intro B _ _ w _ w' _
    have a := gv_nonneg (G := G) (B.erase w) Y Z
    have b := gv_nonneg (G := G) (B.erase w') Y Z
    have c := gv_le (G := G) (B.erase w) Y Z
    have c' := gv_le (G := G) (B.erase w') Y Z
    have h1 : 0 ≤ 4 * ((Y.card : ℝ) / N * ((if w ∈ Z then 1 else 0) + (if w' ∈ Z then 1 else 0)) +
        (Z.card : ℝ) / N * ((if w ∈ Y then 1 else 0) + (if w' ∈ Y then 1 else 0))) +
        33 * (Y.card : ℝ) * Z.card / (N : ℝ) ^ 2 := by
      have x : (0 : ℝ) ≤ (if w ∈ Z then (1 : ℝ) else 0) + (if w' ∈ Z then 1 else 0) := by split_ifs <;> norm_num
      have y : (0 : ℝ) ≤ (if w ∈ Y then (1 : ℝ) else 0) + (if w' ∈ Y then 1 else 0) := by split_ifs <;> norm_num
      positivity
    rw [pow_zero, mul_one, abs_le]
    constructor <;> linarith
  | succ k ih => exact bound_succ D hN hd hY hZ ih

/-- **Lemma 3.** -/
theorem remove (D : Graph G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) {Y Z : Finset (Fin N)} (Y0 : Y.Nonempty)
    (Z0 : Z.Nonempty) (hY : 8 * Y.card ≤ N) (hZ : 8 * Z.card ≤ N) (odd : Odd B.card)
    (size : N + 4 * Nat.clog 2 (N ^ 3) ≤ 2 * B.card) {w w' : Fin N} (hw : w ∈ B) (hw' : w' ∈ B) :
    |gv G (B.erase w) Y Z - gv G (B.erase w') Y Z| ≤
      4 * ((Y.card : ℝ) / N * ((if w ∈ Z then 1 else 0) + (if w' ∈ Z then 1 else 0)) +
        (Z.card : ℝ) / N * ((if w ∈ Y then 1 else 0) + (if w' ∈ Y then 1 else 0))) +
        34 * (Y.card : ℝ) * Z.card / (N : ℝ) ^ 2 := by
  have r := bound_all D hN hd hY hZ (Nat.clog 2 (N ^ 3)) B odd size w hw w' hw'
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have small : (N : ℝ) * (1 / 2) ^ Nat.clog 2 (N ^ 3) ≤ (Y.card : ℝ) * Z.card / (N : ℝ) ^ 2 := by
    have p' : (N : ℝ) ^ 3 ≤ 2 ^ Nat.clog 2 (N ^ 3) := by exact_mod_cast Nat.le_pow_clog one_lt_two (N ^ 3)
    have one : (1 : ℝ) ≤ (Y.card : ℝ) * Z.card := by
      have a : (1 : ℝ) ≤ Y.card := by exact_mod_cast card_pos.2 Y0
      have b : (1 : ℝ) ≤ Z.card := by exact_mod_cast card_pos.2 Z0
      exact one_le_mul_of_one_le_of_one_le a b
    refine le_trans ?_ (div_le_div_of_nonneg_right one (sq_nonneg _))
    rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (pow_pos n0 2), one_mul, ← pow_succ']
    exact p'
  have e : 34 * (Y.card : ℝ) * Z.card / (N : ℝ) ^ 2 =
      33 * (Y.card : ℝ) * Z.card / (N : ℝ) ^ 2 + (Y.card : ℝ) * Z.card / (N : ℝ) ^ 2 := by ring
  rw [e]
  linarith

end DiscrepancyKN
