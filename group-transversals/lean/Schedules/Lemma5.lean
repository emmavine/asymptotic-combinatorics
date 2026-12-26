module

public import Schedules.Process

/-!
# Lemma 5: under `Q`, the double and triple codegrees stay close to their expected values
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter

variable {N : ℕ}

/-- A linear recursion with a small error, stopped at the first bad history: Azuma. -/
theorem stopped_azuma {N T : ℕ} (s : Sizes N T) (hev : Even N) (Z : List (Perm (Fin N)) → ℝ) (lam : ℕ → ℝ)
    (good : List (Perm (Fin N)) → Prop) (b e x C : ℝ) (hb : 0 < b) (he : 0 ≤ e) (hx : 0 ≤ x)
    (hlam : ∀ t < T, 0 ≤ lam t ∧ lam t ≤ 1 / 2) (hC : ∀ t ≤ T, ∏ r ∈ range t, (1 - lam r)⁻¹ ≤ C)
    (hC1 : ∀ t ≤ T, 1 ≤ ∏ r ∈ range t, (1 - lam r)⁻¹)
    (Z0 : Z [] = 0)
    (step : ∀ h, Sched h → h.length < T → ∀ a ∈ nextSet h, |Z (h ++ [a]) - Z h| ≤ b)
    (drift : ∀ h, Sched h → h.length < T → good h →
      |(qKern N).mean (fun a => Z (h ++ [a])) h - (1 - lam h.length) * Z h| ≤ e)
    (t : ℕ) (ht : t ≤ T) :
    (qKern N).pr t (fun h => (∀ r < t, good (h.take r)) ∧ x + C * t * e < |Z h|) ≤
      2 * Real.exp (-x ^ 2 / (2 * t * (2 * C * b) ^ 2)) := by
  classical
  set P : ℕ → ℝ := fun n => ∏ r ∈ range n, (1 - lam r)⁻¹ with hP
  have C1 : 1 ≤ C := (hC1 0 (Nat.zero_le _)).trans (hC 0 (Nat.zero_le _))
  set OK : List (Perm (Fin N)) → Prop := fun h => Sched h ∧ h.length < T ∧ good h with hOK
  set ξ : List (Perm (Fin N)) → Perm (Fin N) → ℝ := fun h a =>
    if OK h then P (h.length + 1) * (Z (h ++ [a]) - (qKern N).mean (fun a => Z (h ++ [a])) h) else 0 with hξ
  have sz : ∀ h : List (Perm (Fin N)), h.length < T → Sizes N h.length := fun h hh =>
    ⟨s.large, by have := s.small; omega⟩
  have mean0 : ∀ h, (qKern N).mean (ξ h) h = 0 := by
    intro h
    by_cases q : OK h
    · have e1 : ξ h = fun a => P (h.length + 1) * (Z (h ++ [a]) - (qKern N).mean (fun a => Z (h ++ [a])) h) := by
        funext a; simp only [hξ, if_pos q]
      rw [e1, Kern.mean_mul, Kern.mean_sub, Kern.mean_const, sub_self, mul_zero]
    · have e1 : ξ h = fun _ => 0 := by funext a; simp only [hξ, if_neg q]
      rw [e1, Kern.mean_const]
  have bound : ∀ h a, h.length < t → (qKern N).p h a ≠ 0 → |ξ h a| ≤ 2 * C * b := by
    intro h a _ hp
    by_cases q : OK h
    swap
    · simp only [hξ, if_neg q, abs_zero]; positivity
    obtain ⟨hs, hl, hg⟩ := q
    have ne := nextSet_nonempty hs (sz h hl) hev
    have ha := qKern_p_ne_zero ne hp
    simp only [hξ, if_pos (show OK h from ⟨hs, hl, hg⟩)]
    have near : |(qKern N).mean (fun a => Z (h ++ [a])) h - Z h| ≤ b := by
      have up : (qKern N).mean (fun a => Z (h ++ [a])) h ≤ (qKern N).mean (fun _ => Z h + b) h :=
        Kern.mean_mono _ fun a' hp' => by
          have := (abs_le.1 (step h hs hl a' (qKern_p_ne_zero ne hp'))).2; linarith
      have lo : (qKern N).mean (fun _ => Z h - b) h ≤ (qKern N).mean (fun a => Z (h ++ [a])) h :=
        Kern.mean_mono _ fun a' hp' => by
          have := (abs_le.1 (step h hs hl a' (qKern_p_ne_zero ne hp'))).1; linarith
      rw [Kern.mean_const] at up lo
      rw [abs_le]; constructor <;> linarith
    have d : |Z (h ++ [a]) - (qKern N).mean (fun a => Z (h ++ [a])) h| ≤ 2 * b := by
      have := abs_le.1 (step h hs hl a ha)
      have := abs_le.1 near
      rw [abs_le]; constructor <;> linarith
    have P1 := hC1 (h.length + 1) (by omega)
    have P2 := hC (h.length + 1) (by omega)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ P (h.length + 1) from le_trans zero_le_one P1)]
    refine (mul_le_mul P2 d (abs_nonneg _) (by linarith)).trans (le_of_eq (by ring))
  have az := azumaBound (Perm (Fin N)) (qKern N) t ξ (2 * C * b) x (by positivity) hx
    (fun h _ => mean0 h) bound
  refine le_trans ?_ az
  unfold Kern.pr
  refine E_mono_sched s hev t _ _ [] sched_nil (by simpa using ht) fun h hs hl => ?_
  simp only [List.length_nil, zero_add] at hl
  by_cases q : (∀ r < t, good (h.take r)) ∧ x + C * t * e < |Z h|
  swap
  · rw [if_neg q]; split_ifs <;> norm_num
  rw [if_pos q, if_pos]
  obtain ⟨g, big⟩ := q
  have rep : ∀ n ≤ t, |P n * Z (h.take n) - pathSum ξ (h.take n)| ≤ C * n * e := by
    intro n
    induction n with
    | zero =>
      intro _
      have e0 : pathSum ξ [] = 0 := by unfold pathSum; exact Fin.sum_univ_zero _
      simp [e0, Z0]
    | succ n ih =>
      intro hn
      have nl : n < h.length := by omega
      have len : (h.take n).length = n := by rw [List.length_take]; omega
      have snoc : h.take (n + 1) = h.take n ++ [h[n]] := (List.take_concat_get' h n nl).symm
      have ok : OK (h.take n) := ⟨sched_take hs n, by omega, g n (by omega)⟩
      have hn1 := hlam n (by omega)
      have Pn : P (n + 1) * (1 - lam n) = P n := by
        have : (1 - lam n) ≠ 0 := by linarith [hn1.2]
        simp only [hP, prod_range_succ]
        rw [mul_assoc, inv_mul_cancel₀ this, mul_one]
      have dr := drift (h.take n) ok.1 ok.2.1 ok.2.2
      rw [len] at dr
      have xi : ξ (h.take n) h[n] = P (n + 1) * (Z (h.take n ++ [h[n]]) -
          (qKern N).mean (fun a => Z (h.take n ++ [a])) (h.take n)) := by
        simp only [hξ, if_pos ok, len]
      have key : P (n + 1) * Z (h.take (n + 1)) - pathSum ξ (h.take (n + 1)) =
          (P n * Z (h.take n) - pathSum ξ (h.take n)) +
            P (n + 1) * ((qKern N).mean (fun a => Z (h.take n ++ [a])) (h.take n) - (1 - lam n) * Z (h.take n)) := by
        rw [snoc, pathSum_append, xi, ← Pn]; ring
      rw [key]
      refine (abs_add_le _ _).trans ?_
      have P2 := hC (n + 1) (by omega)
      have P1 := hC1 (n + 1) (by omega)
      have : |P (n + 1) * ((qKern N).mean (fun a => Z (h.take n ++ [a])) (h.take n) - (1 - lam n) * Z (h.take n))|
          ≤ C * e := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ P (n + 1) from le_trans zero_le_one P1)]
        exact mul_le_mul P2 dr (abs_nonneg _) (by linarith)
      have := ih (by omega)
      push_cast
      linarith
  have r := rep t le_rfl
  rw [List.take_of_length_le (by omega)] at r
  have P1 := hC1 t ht
  have z : |Z h| ≤ |P t * Z h| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ P t from le_trans zero_le_one P1)]
    exact le_mul_of_one_le_left (abs_nonneg _) P1
  have tri : |P t * Z h| ≤ |P t * Z h - pathSum ξ h| + |pathSum ξ h| := by
    have := abs_add_le (P t * Z h - pathSum ξ h) (pathSum ξ h)
    rwa [sub_add_cancel] at this
  linarith

/-! ## The codegrees -/

/-- Double codegree of `u, v` in the used graph. -/
def c2 (h : List (Perm (Fin N))) (u v : Fin N) : ℕ := (fN (hostGraph h) u ∩ fN (hostGraph h) v).card

def c3 (h : List (Perm (Fin N))) (u v w : Fin N) : ℕ :=
  (fN (hostGraph h) u ∩ fN (hostGraph h) v ∩ fN (hostGraph h) w).card

theorem c2_snoc {h : List (Perm (Fin N))} {a : Perm (Fin N)} (hh : Sched h) (ha : a ∈ nextSet h)
    {u v : Fin N} (huv : u ≠ v) :
    (c2 (h ++ [a]) u v : ℝ) = c2 h u v + (if a u ∈ fN (hostGraph h) v then 1 else 0) +
      (if a v ∈ fN (hostGraph h) u then 1 else 0) := by
  unfold c2
  rw [fN_snoc hh ha, fN_snoc hh ha]
  have nu := next_notMem_fN ha u
  have nv := next_notMem_fN ha v
  have ne : a u ≠ a v := fun q => huv (a.injective q)
  set Fu := fN (hostGraph h) u
  set Fv := fN (hostGraph h) v
  have e : insert (a u) Fu ∩ insert (a v) Fv = (Fu ∩ Fv) ∪
      (if a u ∈ Fv then {a u} else ∅) ∪ (if a v ∈ Fu then {a v} else ∅) := by
    ext w
    simp only [mem_inter, mem_insert, mem_union]
    constructor
    · rintro ⟨q1 | q1, q2 | q2⟩
      · exact absurd (q1.symm.trans q2) ne
      · subst q1
        exact Or.inl (Or.inr (by rw [if_pos q2]; exact mem_singleton_self _))
      · subst q2
        exact Or.inr (by rw [if_pos q1]; exact mem_singleton_self _)
      · exact Or.inl (Or.inl ⟨q1, q2⟩)
    · rintro ((⟨q1, q2⟩ | q) | q)
      · exact ⟨Or.inr q1, Or.inr q2⟩
      · split_ifs at q with q'
        · rw [mem_singleton] at q; subst q; exact ⟨Or.inl rfl, Or.inr q'⟩
        · exact absurd q (notMem_empty _)
      · split_ifs at q with q'
        · rw [mem_singleton] at q; subst q; exact ⟨Or.inr q', Or.inl rfl⟩
        · exact absurd q (notMem_empty _)
  have d1 : Disjoint (Fu ∩ Fv) (if a u ∈ Fv then {a u} else ∅) := by
    split_ifs
    · exact disjoint_singleton_right.2 fun q => nu (mem_inter.1 q).1
    · exact disjoint_empty_right _
  have d2 : Disjoint ((Fu ∩ Fv) ∪ (if a u ∈ Fv then {a u} else ∅)) (if a v ∈ Fu then {a v} else ∅) := by
    split_ifs with q1 q2 q2
    all_goals first
      | exact disjoint_empty_right _
      | refine disjoint_singleton_right.2 fun q => ?_
    · rcases mem_union.1 q with q | q
      · exact nv (mem_inter.1 q).2
      · exact ne (mem_singleton.1 q).symm
    · rcases mem_union.1 q with q | q
      · exact nv (mem_inter.1 q).2
      · exact absurd q (notMem_empty _)
  rw [e, card_union_of_disjoint d2, card_union_of_disjoint d1]
  push_cast
  split_ifs <;> simp

theorem c3_snoc {h : List (Perm (Fin N))} {a : Perm (Fin N)} (hh : Sched h) (ha : a ∈ nextSet h)
    {u v w : Fin N} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (c3 (h ++ [a]) u v w : ℝ) = c3 h u v w +
      (if a u ∈ fN (hostGraph h) v ∩ fN (hostGraph h) w then 1 else 0) +
      (if a v ∈ fN (hostGraph h) u ∩ fN (hostGraph h) w then 1 else 0) +
      (if a w ∈ fN (hostGraph h) u ∩ fN (hostGraph h) v then 1 else 0) := by
  unfold c3
  rw [fN_snoc hh ha, fN_snoc hh ha, fN_snoc hh ha]
  have nu := next_notMem_fN ha u
  have nv := next_notMem_fN ha v
  have nw := next_notMem_fN ha w
  have n1 : a u ≠ a v := fun q => huv (a.injective q)
  have n2 : a u ≠ a w := fun q => huw (a.injective q)
  have n3 : a v ≠ a w := fun q => hvw (a.injective q)
  set Fu := fN (hostGraph h) u
  set Fv := fN (hostGraph h) v
  set Fw := fN (hostGraph h) w
  have e : insert (a u) Fu ∩ insert (a v) Fv ∩ insert (a w) Fw =
      (insert (a u) (insert (a v) (insert (a w) (Fu ∩ Fv ∩ Fw)))).filter fun x =>
        (x = a u → a u ∈ Fv ∩ Fw) ∧ (x = a v → a v ∈ Fu ∩ Fw) ∧ (x = a w → a w ∈ Fu ∩ Fv) := by
    ext x
    simp only [mem_inter, mem_insert, mem_filter]
    by_cases x1 : x = a u
    · subst x1
      simp only [true_or, true_and, forall_const, n1, n2, IsEmpty.forall_iff, and_true, false_or, nu]
    by_cases x2 : x = a v
    · subst x2
      simp only [n1.symm, n3, false_or, true_or, true_and, forall_const, IsEmpty.forall_iff, and_true, nv,
        and_false, false_and, or_true, or_false]
    by_cases x3 : x = a w
    · subst x3
      simp only [n2.symm, n3.symm, false_or, true_or, true_and, forall_const, IsEmpty.forall_iff, and_true, nw,
        and_false, false_and, or_true, or_false]
    · simp only [x1, x2, x3, false_or, IsEmpty.forall_iff, and_true]
  have count : ∀ x y z : Fin N, x ≠ y → x ≠ z → y ≠ z → ∀ (B : Finset (Fin N)) (p q r : Prop) [Decidable p]
      [Decidable q] [Decidable r], x ∉ B → y ∉ B → z ∉ B →
      (((insert x (insert y (insert z B))).filter fun t => (t = x → p) ∧ (t = y → q) ∧ (t = z → r)).card : ℝ) =
        B.card + (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) := by
    intro x y z xy xz yz B p q r _ _ _ xB yB zB
    have hB : (B.filter fun t => (t = x → p) ∧ (t = y → q) ∧ (t = z → r)) = B :=
      filter_true_of_mem fun t ht => ⟨fun e => absurd (e ▸ ht) xB, fun e => absurd (e ▸ ht) yB,
        fun e => absurd (e ▸ ht) zB⟩
    have nx : x ∉ insert y (insert z B) := by simp [xy, xz, xB]
    have ny : y ∉ insert z B := by simp [yz, yB]
    rw [card_filter, sum_insert nx, sum_insert ny, sum_insert zB, ← card_filter, hB]
    simp only [xy, xz, yz, xy.symm, xz.symm, yz.symm, IsEmpty.forall_iff, forall_const, true_and, and_true]
    push_cast
    ring
  rw [e]
  exact count (a u) (a v) (a w) n1 n2 n3 (Fu ∩ Fv ∩ Fw) _ _ _
    (fun q => nu (mem_inter.1 (mem_inter.1 q).1).1) (fun q => nv (mem_inter.1 (mem_inter.1 q).1).2)
    (fun q => nw (mem_inter.1 q).2)

/-- Probability that the next partner of `u` lies in a set `S` of used neighbours: `(|S \ F(u) - u|) / j`. -/
theorem abs_mean_mem_sub_le {h : List (Perm (Fin N))} (hh : Sched h) (s : Sizes N h.length) (hev : Even N)
    (u : Fin N) (S : Finset (Fin N)) (hS : S.card ≤ h.length) :
    |(qKern N).mean (fun a => if a u ∈ S then (1 : ℝ) else 0) h -
      ((S \ insert u (fN (hostGraph h) u)).card : ℝ) / ((N : ℝ) - 1 - h.length)| ≤ 82 / (1000 * ((N : ℝ) - 1 - h.length)) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  set j := (N : ℝ) - 1 - h.length with hj
  have hj0 : 0 < j := by rw [hj]; linarith
  have ne := nextSet_nonempty hh s hev
  have eS : S ∩ nbr (hostGraph h) univ u = S \ insert u (fN (hostGraph h) u) := by
    ext w
    rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, nbr, Finset.mem_filter, mem_fN]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q1, q2⟩
      refine ⟨q1, ?_⟩
      rintro (q | q)
      · exact q2.ne' q
      · exact q.2 q2
    · rintro ⟨q1, q2⟩
      rw [not_or, not_and, not_not] at q2
      exact ⟨q1, q2.2 q2.1⟩
  rw [mean_mem ne, eS]
  set S' := S \ insert u (fN (hostGraph h) u) with hS'
  have each : ∀ w ∈ S', |prE (hostGraph h) univ u w - 1 / j| ≤ 81 / (N * j) := by
    intro w hw
    have wn : w ∈ nbr (hostGraph h) univ u := by rw [← eS] at hw; exact (mem_inter.1 hw).2
    have c := coarse (m := 0) (isHost_of_sched hh) s hev (A := univ) (u := u) (v := w) (by simp) (by simp)
      (mem_univ _) wn
    rw [← hj] at c
    simp only [Nat.cast_zero, mul_zero, zero_add, mul_one] at c
    have e : prE (hostGraph h) univ u w - 1 / j = (j * prE (hostGraph h) univ u w - 1) / j := by
      have := hj0.ne'
      field_simp
    rw [e, abs_div, abs_of_pos hj0, ← div_div]
    exact div_le_div_of_nonneg_right c hj0.le
  have e : ∑ w ∈ S', prE (hostGraph h) univ u w - (S'.card : ℝ) / j =
      ∑ w ∈ S', (prE (hostGraph h) univ u w - 1 / j) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one_div]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
  rw [nsmul_eq_mul]
  have c : (S'.card : ℝ) ≤ h.length := by exact_mod_cast (card_le_card sdiff_subset).trans hS
  have c' : (S'.card : ℝ) ≤ N / 1000 := by linarith
  refine (mul_le_mul_of_nonneg_right c' (by positivity)).trans ?_
  have : (N : ℝ) / 1000 * (81 / (N * j)) = 81 / (1000 * j) := by field_simp
  rw [this]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end Schedules
