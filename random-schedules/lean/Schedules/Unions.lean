module

public import Schedules.LotC

/-!
# Unions of rounds: the first moment under the sequential law

`outDeg S σ` is the number of vertices of `S` which `σ` sends outside `S`. Under `Q`, the probability that `r` given
rounds all have `outDeg S ≤ |S| / 1000`, for some set `S` with `r < |S| ≤ n`, tends to zero.
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter
open scoped Topology

/-! ## Binomial estimates -/

theorem pow_le_choose_mul : ∀ (h n : ℕ), h ≤ n → n ^ h ≤ n.choose h * h ^ h
  | 0, n, _ => by simp
  | h + 1, 0, c => by omega
  | h + 1, n + 1, c => by
    have ih := pow_le_choose_mul h n (by omega)
    have e : (n + 1) * n.choose h = (n + 1).choose (h + 1) * (h + 1) := Nat.add_one_mul_choose_eq _ _
    have m : (n + 1) * h ≤ n * (h + 1) := by nlinarith
    have p : (n + 1) ^ h * h ^ h ≤ n ^ h * (h + 1) ^ h := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left m h
    have q : (n + 1) ^ h ≤ n.choose h * (h + 1) ^ h := by
      rcases Nat.eq_zero_or_pos h with z | z
      · subst z; simp
      have pos : 0 < h ^ h := pow_pos z _
      refine Nat.le_of_mul_le_mul_right ?_ pos
      refine p.trans ((Nat.mul_le_mul_right _ ih).trans (le_of_eq (by ring)))
    calc (n + 1) ^ (h + 1) = (n + 1) * (n + 1) ^ h := by rw [pow_succ']
      _ ≤ (n + 1) * (n.choose h * (h + 1) ^ h) := Nat.mul_le_mul_left _ q
      _ = (n + 1).choose (h + 1) * (h + 1) ^ (h + 1) := by
          rw [← mul_assoc, e, pow_succ']; ring

theorem choose_le_mul_pow (n h0 : ℕ) (p : 0 < h0) :
    ∀ j, h0 ≤ j → (n.choose j : ℝ) ≤ n.choose h0 * ((n : ℝ) / h0) ^ (j - h0) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hr : (0 : ℝ) < h0 := by exact_mod_cast p
    have e : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    have le : (n.choose (j + 1) : ℝ) ≤ n.choose j * ((n : ℝ) / h0) := by
      have j1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_right ?_ j1
      rw [e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      have a : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
      have b : (h0 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hj.trans (Nat.le_succ j)
      exact mul_le_mul a b hr.le (Nat.cast_nonneg _)
    refine le.trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans (le_of_eq ?_))
    rw [show j + 1 - h0 = (j - h0) + 1 by omega, pow_succ, mul_assoc]

theorem choose_mono_half (n h0 : ℕ) : ∀ j, h0 ≤ j → 2 * j ≤ n → n.choose h0 ≤ n.choose j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    intro c
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Log-concavity: the product is largest when the two arguments are balanced. -/
theorem choose_mul_step {n i j : ℕ} (h : i + 1 < j) : n.choose i * n.choose j ≤ n.choose (i + 1) * n.choose (j - 1) := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have e1 : n.choose (i + 1) * (i + 1) = n.choose i * (n - i) := Nat.choose_succ_right_eq n i
  have e2 : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) := Nat.choose_succ_right_eq n j
  have m : (n - j) * (i + 1) ≤ (n - i) * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
  have pos : 0 < (i + 1) * (j + 1) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc n.choose i * n.choose (j + 1) * ((i + 1) * (j + 1))
      = n.choose i * (n.choose (j + 1) * (j + 1)) * (i + 1) := by ring
    _ = n.choose i * n.choose j * ((n - j) * (i + 1)) := by rw [e2]; ring
    _ ≤ n.choose i * n.choose j * ((n - i) * (j + 1)) := Nat.mul_le_mul_left _ m
    _ = (n.choose i * (n - i)) * n.choose j * (j + 1) := by ring
    _ = n.choose (i + 1) * n.choose j * ((i + 1) * (j + 1)) := by rw [← e1]; ring

theorem choose_mul_le_mid (n s : ℕ) : ∀ d i : ℕ, i ≤ s / 2 → s / 2 - i = d →
    n.choose i * n.choose (s - i) ≤ n.choose (s / 2) * n.choose (s - s / 2) := by
  intro d
  induction d with
  | zero =>
    intro i hi e
    rw [show i = s / 2 by omega]
  | succ d ih =>
    intro i hi e
    rcases Nat.lt_or_ge (i + 1) (s - i) with c | c
    · refine (choose_mul_step c).trans ?_
      rw [show s - i - 1 = s - (i + 1) by omega]
      exact ih (i + 1) (by omega) (by omega)
    · exfalso; omega

theorem choose_two_mul_le (n s : ℕ) : (2 * n).choose s ≤ (s + 1) * (n.choose (s / 2) * n.choose (s - s / 2)) := by
  rw [two_mul, Nat.add_choose_eq]
  refine (sum_le_card_nsmul _ _ (n.choose (s / 2) * n.choose (s - s / 2)) fun p hp => ?_).trans
    (le_of_eq (by rw [Finset.Nat.card_antidiagonal, smul_eq_mul]))
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rcases Nat.lt_or_ge (s / 2) p.1 with c | c
  · have := choose_mul_le_mid n s (s / 2 - p.2) p.2 (by omega) rfl
    rw [mul_comm, show p.1 = s - p.2 by omega]; exact this
  · have := choose_mul_le_mid n s (s / 2 - p.1) p.1 c rfl
    rwa [show p.2 = s - p.1 by omega]

/-! ## One round -/

variable {N : ℕ}

/-- The number of vertices of `S` which are matched outside `S`. -/
def outDeg (S : Finset (Fin N)) (σ : Perm (Fin N)) : ℕ := (S.filter fun x => σ x ∉ S).card

/-- The bound for one round. -/
noncomputable def qb (n s : ℕ) : ℝ :=
  ∑ k ∈ range (s / 1000 + 1), if Even (s - k) then
    (s.choose k : ℝ) * ((101 / 100) ^ ((s - k) / 2) / n.choose ((s - k) / 2)) else 0

theorem qb_nonneg (n s : ℕ) : 0 ≤ qb n s :=
  sum_nonneg fun k _ => by split_ifs <;> positivity

theorem mean_outDeg_le {n : ℕ} {h : List (Perm (Fin (2 * n)))} (hh : Sched h) (hn : 5000000000 ≤ n)
    (hl : 1000 * h.length ≤ 2 * n) (S : Finset (Fin (2 * n))) (hS : S.card ≤ n) :
    (qKern (2 * n)).mean (fun a => if outDeg S a ≤ S.card / 1000 then (1 : ℝ) else 0) h ≤ qb n S.card := by
  set s := S.card with hs
  have sz : Sizes (2 * n) h.length := ⟨by omega, hl⟩
  have hev : Even (2 * n) := even_two_mul n
  have ne := nextSet_nonempty hh sz hev
  rw [mean_qKern ne]
  have pos : (0 : ℝ) < (nextSet h).card := by exact_mod_cast card_pos.2 ne
  rw [div_le_iff₀ pos]
  have pt : ∀ a ∈ nextSet h, (if outDeg S a ≤ s / 1000 then (1 : ℝ) else 0) ≤
      ∑ k ∈ range (s / 1000 + 1), ∑ W ∈ S.powersetCard (s - k), if Stab W a then (1 : ℝ) else 0 := by
    intro a ha
    have nn : ∀ k ∈ range (s / 1000 + 1), (0 : ℝ) ≤ ∑ W ∈ S.powersetCard (s - k), if Stab W a then (1 : ℝ) else 0 :=
      fun k _ => sum_nonneg fun W _ => by split_ifs <;> norm_num
    split_ifs with c
    swap
    · exact sum_nonneg nn
    refine le_trans ?_ (single_le_sum nn (mem_range.2 (Nat.lt_succ_of_le c)))
    set W := S.filter fun x => a x ∈ S with hW
    have inv : ∀ x, a (a x) = x := (mem_pm.1 ha).1
    have st : Stab W a := by
      intro w hw
      obtain ⟨m1, m2⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨m2, by rw [inv]; exact m1⟩
    have wc : W ∈ S.powersetCard (s - outDeg S a) := by
      refine mem_powersetCard.2 ⟨filter_subset _ _, ?_⟩
      have := card_filter_add_card_filter_not (s := S) (fun x => a x ∈ S)
      unfold outDeg
      rw [hW]; omega
    refine le_trans (le_of_eq (if_pos st).symm) (single_le_sum (f := fun W => if Stab W a then (1 : ℝ) else 0)
      (fun W _ => by split_ifs <;> norm_num) wc)
  refine (sum_le_sum pt).trans ?_
  rw [sum_comm]
  unfold qb
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  have ks : k ≤ s := by
    have := mem_range.1 hk
    omega
  rw [sum_comm]
  have each : ∀ W ∈ S.powersetCard (s - k), ∑ a ∈ nextSet h, (if Stab W a then (1 : ℝ) else 0) ≤
      (if Even (s - k) then (101 / 100 : ℝ) ^ ((s - k) / 2) / (n.choose ((s - k) / 2) : ℝ) else 0) * ((nextSet h).card : ℝ) := by
    intro W hW
    have Wc := (mem_powersetCard.1 hW).2
    split_ifs with e
    swap
    · rw [zero_mul]
      refine le_of_eq (sum_eq_zero fun a ha => if_neg fun st => e ?_)
      have m : Sequential.IsMatching a := by
        obtain ⟨inv, -, adj⟩ := mem_pm.1 ha
        exact ⟨fun v => (adj v (mem_univ _)).ne', inv⟩
      rw [← Wc]
      exact even_card_of_stab m st
    obtain ⟨j, hj⟩ := e
    have jj : (s - k) / 2 = j := by omega
    have Wj : W.card = 2 * j := by omega
    have jn : 2 * j ≤ n := by omega
    have hS' : ∀ u : ℕ, n + 2 ≤ u → (u : ℝ) - 1 ≤ 101 / 100 * ((u - 2 - 2 * h.length : ℕ) : ℝ) := by
      intro u hu
      have h1 : (n + 2 : ℝ) ≤ u := by exact_mod_cast hu
      have h3 : (1000 * h.length : ℝ) ≤ 2 * n := by exact_mod_cast hl
      have h4 : (5000000000 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : ((u - 2 - 2 * h.length : ℕ) : ℝ) = u - 2 - 2 * h.length := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [h2]; linarith
    have m := mean_stab_le (n := n) (k := j) (d := h.length) (S₀ := n + 2) (c := 101 / 100) hh sz hev rfl le_rfl W Wj
      (by norm_num) hS' (by omega)
    rw [mean_qKern ne, div_le_iff₀ pos] at m
    refine m.trans (mul_le_mul_of_nonneg_right ?_ pos.le)
    have cp : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega)
    rw [jj, le_div_iff₀ cp, mul_assoc, mul_comm (rr n j)]
    exact mul_le_of_le_one_right (by positivity) (choose_rr_le_one n j (by omega))
  refine (sum_le_sum each).trans (le_of_eq ?_)
  rw [sum_const, card_powersetCard, nsmul_eq_mul, ← hs, Nat.choose_symm ks]
  split_ifs <;> ring

/-! ## Several given rounds -/

theorem E_prod_le {N T : ℕ} (sz : Sizes N T) (hev : Even N) (I : Finset ℕ) (P : Perm (Fin N) → Prop) [DecidablePred P]
    {q : ℝ} (q0 : 0 ≤ q) (H : ∀ h : List (Perm (Fin N)), Sched h → h.length < T →
      (qKern N).mean (fun a => if P a then (1 : ℝ) else 0) h ≤ q) :
    ∀ n ≤ T, (qKern N).E n (fun h => ∏ t ∈ range h.length, if t ∈ I then (if P (h.getD t 1) then (1 : ℝ) else 0) else 1) []
      ≤ q ^ ((range n).filter (· ∈ I)).card := by
  set f : List (Perm (Fin N)) → ℝ := fun h =>
    ∏ t ∈ range h.length, if t ∈ I then (if P (h.getD t 1) then (1 : ℝ) else 0) else 1 with hf
  have f0 : ∀ h, 0 ≤ f h := fun h => prod_nonneg fun t _ => by split_ifs <;> norm_num
  have step : ∀ (h : List (Perm (Fin N))) a, f (h ++ [a]) =
      f h * (if h.length ∈ I then (if P a then (1 : ℝ) else 0) else 1) := by
    intro h a
    rw [hf]
    dsimp only
    rw [List.length_append, List.length_singleton, prod_range_succ]
    congr 1
    · refine prod_congr rfl fun t ht => ?_
      have tl := mem_range.1 ht
      rw [List.getD_append _ _ _ _ tl]
    · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
  intro n
  induction n with
  | zero => intro _; simp [Kern.E_zero, hf]
  | succ n ih =>
    intro hn
    rw [Kern.E_succ_real]
    set c : ℝ := if n ∈ I then q else 1 with hc
    have c0 : 0 ≤ c := by rw [hc]; split_ifs <;> linarith
    calc _ ≤ (qKern N).E n (fun h => c * f h) [] := by
          refine E_mono_sched sz hev n _ _ [] sched_nil (by simp; omega) fun h hh hl => ?_
          have len : h.length = n := by simpa using hl
          have e : (fun a => f (h ++ [a])) = fun a => f h * (if n ∈ I then (if P a then (1 : ℝ) else 0) else 1) := by
            funext a; rw [step, len]
          rw [e, Kern.mean_mul, mul_comm c]
          refine mul_le_mul_of_nonneg_left ?_ (f0 h)
          rw [hc]
          split_ifs with m
          · exact H h hh (by omega)
          · rw [Kern.mean_const]
      _ ≤ c * q ^ ((range n).filter (· ∈ I)).card := by
          rw [Kern.E_mul]
          exact mul_le_mul_of_nonneg_left (ih (by omega)) c0
      _ = q ^ ((range (n + 1)).filter (· ∈ I)).card := by
          rw [range_add_one, filter_insert, hc]
          split_ifs with m
          · rw [card_insert_of_notMem (by simp), pow_succ']
          · rw [one_mul]

/-! ## The union bound -/

/-- Some set `S` of `r < |S| ≤ n` vertices is left by few edges in `r` of the rounds. -/
def UBad (r n : ℕ) (h : List (Perm (Fin (2 * n)))) : Prop :=
  ∃ s ∈ Icc (r + 1) n, ∃ S ∈ (univ : Finset (Fin (2 * n))).powersetCard s, ∃ I ∈ (range h.length).powersetCard r,
    ∀ t ∈ I, outDeg S (h.getD t 1) ≤ s / 1000

/-- The bound for one size. -/
noncomputable def term (r n s : ℕ) : ℝ := ((2 * n).choose s : ℝ) * (2 * n : ℕ) ^ r * qb n s ^ r

open scoped Classical in
theorem Q_UBad_le {r n T : ℕ} (hn : 5000000000 ≤ n) (hT : 1000 * T ≤ 2 * n) :
    (qKern (2 * n)).E T (fun h => if h.length = T ∧ UBad r n h then (1 : ℝ) else 0) [] ≤
      ∑ s ∈ Icc (r + 1) n, term r n s := by
  have sz : Sizes (2 * n) T := ⟨by omega, hT⟩
  have hev : Even (2 * n) := even_two_mul n
  set g : Finset (Fin (2 * n)) → ℕ → Finset ℕ → List (Perm (Fin (2 * n))) → ℝ := fun S s I h =>
    ∏ t ∈ range h.length, if t ∈ I then (if outDeg S (h.getD t 1) ≤ s / 1000 then (1 : ℝ) else 0) else 1 with hg
  have g0 : ∀ S s I h, 0 ≤ g S s I h := fun S s I h => prod_nonneg fun t _ => by split_ifs <;> norm_num
  calc _ ≤ (qKern (2 * n)).E T (fun h => ∑ s ∈ Icc (r + 1) n, ∑ S ∈ (univ : Finset (Fin (2 * n))).powersetCard s,
        ∑ I ∈ (range T).powersetCard r, g S s I h) [] := by
        refine Kern.E_mono _ fun h _ => ?_
        split_ifs with c
        swap
        · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => g0 _ _ _ _
        obtain ⟨len, s, hs, S, hS, I, hI, H⟩ := c
        rw [len] at hI
        have one : g S s I h = 1 := by
          refine prod_eq_one fun t _ => ?_
          split_ifs with m q
          · rfl
          · exact absurd (H t m) q
          · rfl
        have a := single_le_sum (f := fun I => g S s I h) (fun I _ => g0 _ _ _ _) hI
        have b := single_le_sum (f := fun S => ∑ I ∈ (range T).powersetCard r, g S s I h)
          (fun S _ => sum_nonneg fun _ _ => g0 _ _ _ _) hS
        have d := single_le_sum (f := fun s => ∑ S ∈ (univ : Finset (Fin (2 * n))).powersetCard s,
          ∑ I ∈ (range T).powersetCard r, g S s I h)
          (fun s _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => g0 _ _ _ _) hs
        rw [one] at a
        exact a.trans (b.trans d)
    _ = ∑ s ∈ Icc (r + 1) n, ∑ S ∈ (univ : Finset (Fin (2 * n))).powersetCard s,
        ∑ I ∈ (range T).powersetCard r, (qKern (2 * n)).E T (g S s I) [] := by simp only [Kern.E_sum]
    _ ≤ _ := by
        refine sum_le_sum fun s hs => ?_
        have sn := (mem_Icc.1 hs).2
        have q0 := qb_nonneg n s
        have each : ∀ S ∈ (univ : Finset (Fin (2 * n))).powersetCard s, ∀ I ∈ (range T).powersetCard r,
            (qKern (2 * n)).E T (g S s I) [] ≤ qb n s ^ r := by
          intro S hS I hI
          have Sc := (mem_powersetCard.1 hS).2
          obtain ⟨Is, Ic⟩ := mem_powersetCard.1 hI
          have := E_prod_le sz hev I (fun a => outDeg S a ≤ s / 1000) q0 (fun h hh hl => by
            have m := mean_outDeg_le hh hn (by omega) S (by omega)
            rwa [Sc] at m) T le_rfl
          have c : ((range T).filter (· ∈ I)).card = r := by
            rw [filter_mem_eq_inter, inter_eq_right.2 Is, Ic]
          rwa [c] at this
        refine (sum_le_sum fun S hS => sum_le_sum fun I hI => each S hS I hI).trans ?_
        simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul]
        unfold term
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg q0 _)) (Nat.cast_nonneg _)
        exact_mod_cast (Nat.choose_le_pow T r).trans (Nat.pow_le_pow_left (by omega) r)

end Schedules
