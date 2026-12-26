module

public import Schedules.Moments2
public import Schedules.Process

/-!
# Lemma 6: under `Q`, a bounded compatible family of coloured edges appears with probability `N ^ (-r) (1 + O(1 / N))`
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {N : ℕ}

/-- A coloured edge: (round, edge). -/
abbrev Cons (N : ℕ) := ℕ × (Fin N × Fin N)

def Holds (c : Cons N) (h : List (Perm (Fin N))) : Prop := (h.getD c.1 1) c.2.1 = c.2.2

instance (c : Cons N) (h : List (Perm (Fin N))) : Decidable (Holds c h) := by unfold Holds; infer_instance

/-- Edges are ordered pairs; two different constraints use different edges, and disjoint edges in the same round. -/
def Compat (H : Finset (Cons N)) : Prop :=
  (∀ c ∈ H, c.2.1 < c.2.2) ∧ ∀ c ∈ H, ∀ c' ∈ H, c ≠ c' → c.2 ≠ c'.2 ∧ (c.1 = c'.1 → Apart2 c.2 c'.2)

instance (H : Finset (Cons N)) : Decidable (Compat H) := by unfold Compat; infer_instance

/-- Probability of the family `H` within the first `T` rounds. -/
noncomputable def prH (T : ℕ) (H : Finset (Cons N)) : ℝ := (qKern N).pr T (fun h => ∀ c ∈ H, Holds c h)

theorem E_congr_sched {T : ℕ} (s : Sizes N T) (hev : Even N) {f g : List (Perm (Fin N)) → ℝ} :
    ∀ (n : ℕ) (h : List (Perm (Fin N))), Sched h → h.length + n ≤ T →
      (∀ l : List (Perm (Fin N)), l.length = n → Sched (h ++ l) → f (h ++ l) = g (h ++ l)) →
      (qKern N).E n f h = (qKern N).E n g h := by
  intro n
  induction n with
  | zero =>
    intro h hh _ H
    have := H [] rfl (by simpa using hh)
    simp only [List.append_nil] at this
    exact (Kern.E_zero (F := ℝ) (qKern N) f h).trans (this.trans (Kern.E_zero (F := ℝ) (qKern N) g h).symm)
  | succ n ih =>
    intro h hh hl H
    show ∑ a, (qKern N).p h a • (qKern N).E n f (h ++ [a]) = ∑ a, (qKern N).p h a • (qKern N).E n g (h ++ [a])
    refine sum_congr rfl fun a _ => ?_
    by_cases pa : (qKern N).p h a = 0
    · rw [pa, zero_smul, zero_smul]
    have sz : Sizes N h.length := ⟨s.large, by have := s.small; omega⟩
    have ha := qKern_p_ne_zero (nextSet_nonempty hh sz hev) pa
    congr 1
    refine ih (h ++ [a]) (sched_snoc hh ha) (by simp; omega) fun l hl' sl => ?_
    have := H (a :: l) (by simp [hl']) (by simpa using sl)
    simpa using this

theorem E_mono_sched' {T : ℕ} (s : Sizes N T) (hev : Even N) {f g : List (Perm (Fin N)) → ℝ}
    (H : ∀ h : List (Perm (Fin N)), h.length = T → Sched h → f h ≤ g h) : (qKern N).E T f [] ≤ (qKern N).E T g [] := by
  classical
  have e1 : (qKern N).E T f [] = (qKern N).E T (fun h => if Sched h then f h else 0) [] :=
    E_congr_sched s hev T [] sched_nil (by simp) fun l _ sl => (if_pos sl).symm
  have e2 : (qKern N).E T g [] = (qKern N).E T (fun h => if Sched h then g h else 0) [] :=
    E_congr_sched s hev T [] sched_nil (by simp) fun l _ sl => (if_pos sl).symm
  rw [e1, e2]
  refine (qKern N).E_mono fun h hl => ?_
  split_ifs with q
  · exact H h (by simpa using hl) q
  · exact le_rfl

/-! ## One step -/

/-- Bounds on the matching probabilities in a host. -/
theorem PrS_bounds {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {t : ℕ} (h : IsHost G N t) (s : Sizes N t)
    (hev : Even N) {S : Finset (Fin N × Fin N)} (hS : S ⊆ edges G) (h8 : S.card ≤ 8) :
    0 ≤ PrS G S ∧ PrS G S ≤ 2 / ((N : ℝ) - 1 - t) ^ S.card ∧
      (Matched S → |((N : ℝ) - 1 - t) ^ S.card * PrS G S - 1| ≤ 3300 / N) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have nn : 0 ≤ PrS G S := ex_nonneg fun σ => by split_ifs <;> norm_num
  have main : Matched S → |j ^ S.card * PrS G S - 1| ≤ 3300 / N := by
    intro m
    have a := (abs_PrS_sub_le h s hev hS m h8).1
    rw [← hj] at a
    have c : |coef G 0 S / j| ≤ 260 / N := by
      rw [abs_div, abs_of_pos j0, div_le_div_iff₀ j0 hN0]
      have := mul_le_mul_of_nonneg_right (abs_coef_le (G := G) (q := 0) le_rfl zero_le_one h8) hN0.le
      linarith
    have d : 3000000 * (((t : ℝ) + 1) / (N : ℝ) ^ 2) ≤ 3004 / N := by
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hN0 2) hN0]
      have := mul_le_mul_of_nonneg_right (show 3000000 * ((t : ℝ) + 1) ≤ 3004 * N by linarith) hN0.le
      nlinarith
    have e : j ^ S.card * PrS G S - 1 = (j ^ S.card * PrS G S - 1 - coef G 0 S / j) + coef G 0 S / j := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (a.trans d) c).trans ?_)
    have z : (0 : ℝ) ≤ 36 / N := by positivity
    have e2 : (3300 : ℝ) / N = 3004 / N + 260 / N + 36 / N := by ring
    linarith
  refine ⟨nn, ?_, main⟩
  by_cases m : Matched S
  · have a := (abs_le.1 (main m)).2
    have : (3300 : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
    rw [le_div_iff₀ (pow_pos j0 _), mul_comm]
    linarith
  · rw [PrS_of_not_matched hS m]
    exact div_nonneg (by norm_num) (pow_pos j0 _).le

theorem bonferroni (R : Finset (Fin N × Fin N)) (P : Fin N × Fin N → Prop) [DecidablePred P] :
    1 - ∑ e ∈ R, (if P e then (1 : ℝ) else 0) ≤ (if ∀ e ∈ R, ¬P e then 1 else 0) ∧
      (if ∀ e ∈ R, ¬P e then (1 : ℝ) else 0) ≤ 1 - ∑ e ∈ R, (if P e then (1 : ℝ) else 0) +
        ∑ e ∈ R, ∑ e' ∈ R.erase e, (if P e ∧ P e' then (1 : ℝ) else 0) := by
  set n := (R.filter P).card with hn
  have s1 : ∑ e ∈ R, (if P e then (1 : ℝ) else 0) = n := by rw [sum_boole]
  have s2 : ∑ e ∈ R, ∑ e' ∈ R.erase e, (if P e ∧ P e' then (1 : ℝ) else 0) = n * ((n : ℝ) - 1) := by
    have : ∀ e ∈ R, ∑ e' ∈ R.erase e, (if P e ∧ P e' then (1 : ℝ) else 0) =
        (if P e then (1 : ℝ) else 0) * ((n : ℝ) - 1) := by
      intro e he
      by_cases pe : P e
      · simp only [pe, true_and, if_true, one_mul]
        rw [sum_boole, filter_erase]
        have m : e ∈ R.filter P := mem_filter.2 ⟨he, pe⟩
        rw [card_erase_of_mem m, ← hn, Nat.cast_sub (hn ▸ card_pos.2 ⟨e, m⟩)]
        simp
      · simp [pe]
    rw [sum_congr rfl this, ← sum_mul, s1]
  have all : (∀ e ∈ R, ¬P e) ↔ n = 0 := by
    rw [hn, card_eq_zero, filter_eq_empty_iff]
  rw [s1, s2]
  by_cases q : n = 0
  · rw [if_pos (all.2 q), q]; norm_num
  · rw [if_neg (mt all.1 q)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 q
    exact ⟨by linarith, by nlinarith [sq_nonneg ((n : ℝ) - 1)]⟩

/-- Probability that the next matching contains `K` and avoids `R`. -/
theorem one_step {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {t : ℕ} (h : IsHost G N t) (s : Sizes N t)
    (hev : Even N) {K R : Finset (Fin N × Fin N)} (hK : K ⊆ edges G) (hR : R ⊆ edges G) (mK : Matched K)
    (dis : Disjoint K R) (k4 : K.card ≤ 4) (r12 : R.card ≤ 12) :
    let j := (N : ℝ) - 1 - t
    let P := ex G (fun σ => if (∀ e ∈ K, σ e.1 = e.2) ∧ (∀ e ∈ R, σ e.1 ≠ e.2) then 1 else 0)
    let η : ℝ := if K = ∅ then 1000000 / (N : ℝ) ^ 2 else 1000000 / (N : ℝ)
    (1 - η) * ((1 - 1 / j) ^ R.card / j ^ K.card) ≤ P ∧ P ≤ (1 + η) * ((1 - 1 / j) ^ R.card / j ^ K.card) := by
  intro j P η
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have jdef : j = (N : ℝ) - 1 - t := rfl
  have j0 : 0 < j := by rw [jdef]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [jdef]; linarith
  set p := 1 / j with hp
  have p0 : 0 ≤ p := by positivity
  have pN : p ≤ 101 / 100 / N := by rw [hp, div_le_div_iff₀ j0 hN0]; linarith
  have p1 : p ≤ 1 / 1000000 := by
    refine pN.trans ?_
    rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  set m := R.card with hm
  have mr : (m : ℝ) ≤ 12 := by exact_mod_cast r12
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set X : Perm (Fin N) → ℝ := fun σ => if ∀ e ∈ K, σ e.1 = e.2 then 1 else 0 with hX
  -- the three sums
  have hPrS : PrS G K = ex G X := by
    unfold PrS; congr 1
  have ins : ∀ (e : Fin N × Fin N) (σ : Perm (Fin N)), X σ * (if σ e.1 = e.2 then (1 : ℝ) else 0) =
      if ∀ x ∈ insert e K, σ x.1 = x.2 then 1 else 0 := by
    intro e σ
    simp only [hX, forall_mem_insert]
    by_cases a : σ e.1 = e.2 <;> by_cases b : ∀ e ∈ K, σ e.1 = e.2 <;> simp [a, b]
  have lower : PrS G K - ∑ e ∈ R, PrS G (insert e K) ≤ P := by
    have e1 : PrS G K - ∑ e ∈ R, PrS G (insert e K) =
        ex G (fun σ => X σ * (1 - ∑ e ∈ R, (if σ e.1 = e.2 then (1 : ℝ) else 0))) := by
      have : ∀ σ : Perm (Fin N), X σ * (1 - ∑ e ∈ R, (if σ e.1 = e.2 then (1 : ℝ) else 0)) =
          X σ + (-1) * ∑ e ∈ R, (if ∀ x ∈ insert e K, σ x.1 = x.2 then (1 : ℝ) else 0) := by
        intro σ
        rw [mul_sub, mul_one, mul_sum]
        simp only [ins]; ring
      rw [ex_congr (fun σ _ => this σ), ex_add, ex_const_mul, ex_sum, hPrS]
      unfold PrS; ring
    rw [e1]
    refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (Nat.cast_nonneg _)
    have b := (bonferroni R (fun e => σ e.1 = e.2)).1
    simp only [hX]
    by_cases q : ∀ e ∈ K, σ e.1 = e.2
    · rw [if_pos q, one_mul]
      refine b.trans (le_of_eq (if_congr ?_ rfl rfl))
      exact ⟨fun a => ⟨q, a⟩, fun a => a.2⟩
    · rw [if_neg q, zero_mul]; split_ifs <;> norm_num
  have upper : P ≤ PrS G K - ∑ e ∈ R, PrS G (insert e K) +
      ∑ e ∈ R, ∑ e' ∈ R.erase e, PrS G (insert e (insert e' K)) := by
    have ins2 : ∀ (e e' : Fin N × Fin N) (σ : Perm (Fin N)),
        X σ * (if σ e.1 = e.2 ∧ σ e'.1 = e'.2 then (1 : ℝ) else 0) =
        if ∀ x ∈ insert e (insert e' K), σ x.1 = x.2 then 1 else 0 := by
      intro e e' σ
      simp only [hX, forall_mem_insert]
      by_cases a : σ e.1 = e.2 <;> by_cases a' : σ e'.1 = e'.2 <;>
        by_cases b : ∀ e ∈ K, σ e.1 = e.2 <;> simp [a, a', b]
    have e1 : PrS G K - ∑ e ∈ R, PrS G (insert e K) + ∑ e ∈ R, ∑ e' ∈ R.erase e, PrS G (insert e (insert e' K)) =
        ex G (fun σ => X σ * (1 - ∑ e ∈ R, (if σ e.1 = e.2 then (1 : ℝ) else 0) +
          ∑ e ∈ R, ∑ e' ∈ R.erase e, (if σ e.1 = e.2 ∧ σ e'.1 = e'.2 then (1 : ℝ) else 0))) := by
      have : ∀ σ : Perm (Fin N), X σ * (1 - ∑ e ∈ R, (if σ e.1 = e.2 then (1 : ℝ) else 0) +
          ∑ e ∈ R, ∑ e' ∈ R.erase e, (if σ e.1 = e.2 ∧ σ e'.1 = e'.2 then (1 : ℝ) else 0)) =
          X σ + (-1) * ∑ e ∈ R, (if ∀ x ∈ insert e K, σ x.1 = x.2 then (1 : ℝ) else 0) +
          ∑ e ∈ R, ∑ e' ∈ R.erase e, (if ∀ x ∈ insert e (insert e' K), σ x.1 = x.2 then (1 : ℝ) else 0) := by
        intro σ
        rw [mul_add, mul_sub, mul_one, mul_sum, mul_sum]
        simp only [mul_sum, ins, ins2, sum_neg_distrib, neg_one_mul]; ring
      rw [ex_congr (fun σ _ => this σ), ex_add, ex_add, ex_const_mul, ex_sum, ex_sum, hPrS]
      simp only [ex_sum]
      unfold PrS; ring
    rw [e1]
    refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (Nat.cast_nonneg _)
    have b := (bonferroni R (fun e => σ e.1 = e.2)).2
    simp only [hX]
    by_cases q : ∀ e ∈ K, σ e.1 = e.2
    · rw [if_pos q, one_mul]
      refine le_trans (le_of_eq (if_congr ?_ rfl rfl)) b
      exact ⟨fun a => a.2, fun a => ⟨q, a⟩⟩
    · rw [if_neg q, zero_mul, if_neg fun a => q a.1]
  -- sizes of the families
  have sub1 : ∀ e ∈ R, insert e K ⊆ edges G ∧ (insert e K).card = K.card + 1 := by
    intro e he
    refine ⟨insert_subset (hR he) hK, card_insert_of_notMem fun a => disjoint_left.1 dis a he⟩
  have kpos : 0 ≤ j ^ K.card := by positivity
  -- powers of `1 - p`
  have bern : 1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
    have := one_add_mul_le_pow (a := -p) (by linarith) m
    rw [← sub_eq_add_neg] at this
    linarith
  have pow_up : (1 - p) ^ m ≤ 1 - (m : ℝ) * p + (m : ℝ) ^ 2 * p ^ 2 := by
    have key : ∀ n : ℕ, (1 - p) ^ n ≤ 1 - (n : ℝ) * p + (n : ℝ) ^ 2 * p ^ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        refine (mul_le_mul_of_nonneg_right ih (by linarith)).trans ?_
        push_cast
        have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have : 0 ≤ (n : ℝ) ^ 2 * p ^ 3 := by positivity
        nlinarith [mul_nonneg (add_nonneg n0 zero_le_one) (sq_nonneg p)]
    exact key m
  have pow1 : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have mp : (m : ℝ) * p ≤ 1 / 80000 := by
    have := mul_le_mul mr p1 p0 (by norm_num : (0 : ℝ) ≤ 12)
    linarith
  by_cases k0 : K = ∅
  · have eη : η = 1000000 / (N : ℝ) ^ 2 := if_pos k0
    have e0 : PrS G K = 1 := by
      rw [k0]
      unfold PrS
      have ne : (pm G univ).Nonempty := host_nonempty (m := 0) h s hev (by simp [h.card]) (by simp)
      refine Eq.trans (ex_congr fun σ _ => if_pos (by simp)) (ex_const ne 1)
    have one : ∀ e ∈ R, |PrS G (insert e K) - p| ≤ 3334 / (N : ℝ) ^ 2 := by
      intro e he
      rw [k0]
      have c1 : ({e} : Finset (Fin N × Fin N)).card = 1 := card_singleton _
      have mm : Matched ({e} : Finset (Fin N × Fin N)) := by
        intro a ha b hb ne
        rw [mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) ne
      have a := (PrS_bounds h s hev (singleton_subset_iff.2 (hR he)) (by rw [c1]; norm_num)).2.2 mm
      rw [c1, pow_one, ← jdef] at a
      have e2 : PrS G {e} - p = p * (j * PrS G {e} - 1) := by
        rw [hp]; field_simp
      rw [insert_empty, e2, abs_mul, abs_of_nonneg p0]
      refine (mul_le_mul pN a (abs_nonneg _) (by positivity)).trans ?_
      have e3 : (101 / 100 / (N : ℝ)) * (3300 / N) = 3333 / (N : ℝ) ^ 2 := by field_simp; ring
      rw [e3]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have s1 : |∑ e ∈ R, PrS G (insert e K) - (m : ℝ) * p| ≤ 40008 / (N : ℝ) ^ 2 := by
      have e1 : ∑ e ∈ R, PrS G (insert e K) - (m : ℝ) * p = ∑ e ∈ R, (PrS G (insert e K) - p) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      rw [e1]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ one).trans ?_)
      rw [nsmul_eq_mul, ← hm]
      refine (mul_le_mul_of_nonneg_right mr (by positivity)).trans (le_of_eq (by ring))
    have two : ∀ e ∈ R, ∑ e' ∈ R.erase e, PrS G (insert e (insert e' K)) ≤ 25 / (N : ℝ) ^ 2 := by
      intro e he
      have each : ∀ e' ∈ R.erase e, PrS G (insert e (insert e' K)) ≤ 2 * p ^ 2 := by
        intro e' he'
        obtain ⟨ne, he''⟩ := mem_erase.1 he'
        have c2 : (insert e (insert e' K)).card = 2 := by
          rw [k0, insert_empty]; exact card_pair (Ne.symm ne)
        have sub : insert e (insert e' K) ⊆ edges G := insert_subset (hR he) (insert_subset (hR he'') hK)
        refine (PrS_bounds h s hev sub (by rw [c2]; norm_num)).2.1.trans (le_of_eq ?_)
        rw [c2, ← jdef, hp]; ring
      refine (sum_le_card_nsmul _ _ _ each).trans ?_
      rw [nsmul_eq_mul]
      have c : ((R.erase e).card : ℝ) ≤ 12 := by exact_mod_cast card_erase_le.trans r12
      refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
      have := pow_le_pow_left₀ p0 pN 2
      have e3 : (101 / 100 / (N : ℝ)) ^ 2 = (10201 / 10000) / (N : ℝ) ^ 2 := by field_simp; ring
      rw [e3] at this
      have e4 : (25 : ℝ) / (N : ℝ) ^ 2 = 12 * (2 * ((10201 / 10000) / (N : ℝ) ^ 2)) + (25 - 24 * (10201 / 10000)) / (N : ℝ) ^ 2 := by
        ring
      have z : (0 : ℝ) ≤ (25 - 24 * (10201 / 10000)) / (N : ℝ) ^ 2 := div_nonneg (by norm_num) (by positivity)
      rw [e4]; linarith
    have s2 : ∑ e ∈ R, ∑ e' ∈ R.erase e, PrS G (insert e (insert e' K)) ≤ 300 / (N : ℝ) ^ 2 := by
      refine (sum_le_card_nsmul _ _ _ two).trans ?_
      rw [nsmul_eq_mul, ← hm]
      exact (mul_le_mul_of_nonneg_right mr (by positivity)).trans (le_of_eq (by ring))
    have sq : (m : ℝ) ^ 2 * p ^ 2 ≤ 147 / (N : ℝ) ^ 2 := by
      have a := pow_le_pow_left₀ m0 mr 2
      have b := pow_le_pow_left₀ p0 pN 2
      refine (mul_le_mul a b (by positivity) (by positivity)).trans ?_
      have e3 : (12 : ℝ) ^ 2 * (101 / 100 / (N : ℝ)) ^ 2 = (146.8944) / (N : ℝ) ^ 2 := by field_simp; ring
      rw [e3]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have err : |P - (1 - p) ^ m| ≤ 41000 / (N : ℝ) ^ 2 := by
      have a := abs_le.1 s1
      have l := lower; have u := upper
      rw [e0] at l u
      have z : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 := by positivity
      have r1 : (40008 : ℝ) / (N : ℝ) ^ 2 = 40008 * (1 / (N : ℝ) ^ 2) := by ring
      have r2 : (300 : ℝ) / (N : ℝ) ^ 2 = 300 * (1 / (N : ℝ) ^ 2) := by ring
      have r3 : (147 : ℝ) / (N : ℝ) ^ 2 = 147 * (1 / (N : ℝ) ^ 2) := by ring
      have r4 : (41000 : ℝ) / (N : ℝ) ^ 2 = 41000 * (1 / (N : ℝ) ^ 2) := by ring
      rw [abs_le]; constructor <;> linarith [a.1, a.2]
    have half : 1 / 2 ≤ (1 - p) ^ m := by linarith
    have fin : |P - (1 - p) ^ m| ≤ η * (1 - p) ^ m := by
      refine err.trans ?_
      rw [eη]
      have := mul_le_mul_of_nonneg_left half (show (0 : ℝ) ≤ 1000000 / (N : ℝ) ^ 2 by positivity)
      refine le_trans ?_ this
      have e3 : (1000000 : ℝ) / (N : ℝ) ^ 2 * (1 / 2) = 500000 / (N : ℝ) ^ 2 := by ring
      rw [e3]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have a := abs_le.1 fin
    have c0 : K.card = 0 := by rw [k0]; rfl
    rw [c0, pow_zero, div_one]
    constructor <;> linarith [a.1, a.2]
  · have eη : η = 1000000 / (N : ℝ) := if_neg k0
    have cK : K.card ≤ 8 := k4.trans (by norm_num)
    have main := (PrS_bounds h s hev hK cK).2.2 mK
    rw [← jdef] at main
    have one : ∀ e ∈ R, j ^ K.card * PrS G (insert e K) ≤ 3 / N := by
      intro e he
      obtain ⟨sub, c⟩ := sub1 e he
      have a := (PrS_bounds h s hev sub (by omega)).2.1
      rw [c, ← jdef] at a
      refine (mul_le_mul_of_nonneg_left a kpos).trans ?_
      have e2 : j ^ K.card * (2 / j ^ (K.card + 1)) = 2 * p := by
        rw [hp, pow_succ]; field_simp
      rw [e2]
      refine (mul_le_mul_of_nonneg_left pN (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by norm_num) hN0.le
    have s1 : j ^ K.card * ∑ e ∈ R, PrS G (insert e K) ≤ 36 / N := by
      rw [mul_sum]
      refine (sum_le_card_nsmul _ _ _ one).trans ?_
      rw [nsmul_eq_mul, ← hm]
      exact (mul_le_mul_of_nonneg_right mr (by positivity)).trans (le_of_eq (by ring))
    have s10 : 0 ≤ ∑ e ∈ R, PrS G (insert e K) :=
      sum_nonneg fun e _ => ex_nonneg fun σ => by split_ifs <;> norm_num
    have up : P ≤ PrS G K := by
      rw [hPrS]
      refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (Nat.cast_nonneg _)
      simp only [hX]
      by_cases q : ∀ e ∈ K, σ e.1 = e.2
      · rw [if_pos q]; split_ifs <;> norm_num
      · rw [if_neg q, if_neg fun a => q a.1]
    have err : |j ^ K.card * P - 1| ≤ 3336 / N := by
      have a := abs_le.1 main
      have l := mul_le_mul_of_nonneg_left lower kpos
      rw [mul_sub] at l
      have u := mul_le_mul_of_nonneg_left up kpos
      have r : (3336 : ℝ) / N = 3300 / N + 36 / N := by ring
      have z : (0 : ℝ) ≤ 36 / N := by positivity
      rw [abs_le]; constructor <;> linarith [a.1, a.2]
    have err2 : |j ^ K.card * P - (1 - p) ^ m| ≤ 3400 / N := by
      have m12 : (m : ℝ) * p ≤ 13 / N := by
        refine (mul_le_mul mr pN p0 (by norm_num)).trans ?_
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by norm_num) hN0.le
      have a := abs_le.1 err
      have r : (3400 : ℝ) / N = 3336 / N + 13 / N + 51 / N := by ring
      have z : (0 : ℝ) ≤ 51 / N := by positivity
      have z' : (0 : ℝ) ≤ 13 / N := by positivity
      rw [abs_le]; constructor <;> linarith [a.1, a.2]
    have half : 1 / 2 ≤ (1 - p) ^ m := by linarith
    have fin : |j ^ K.card * P - (1 - p) ^ m| ≤ η * (1 - p) ^ m := by
      refine err2.trans ?_
      rw [eη]
      have := mul_le_mul_of_nonneg_left half (show (0 : ℝ) ≤ 1000000 / (N : ℝ) by positivity)
      refine le_trans ?_ this
      have e3 : (1000000 : ℝ) / (N : ℝ) * (1 / 2) = 500000 / (N : ℝ) := by ring
      rw [e3]
      exact div_le_div_of_nonneg_right (by norm_num) hN0.le
    have a := abs_le.1 fin
    have jk : 0 < j ^ K.card := pow_pos j0 _
    constructor
    · rw [mul_div_assoc', div_le_iff₀ jk, mul_comm P]; linarith [a.1]
    · rw [mul_div_assoc', le_div_iff₀ jk, mul_comm P]; linarith [a.2]

/-! ## The induction -/

/-- The ideal probability of the constraints of rounds `≥ s`. -/
noncomputable def ideal (H : Finset (Cons N)) (s : ℕ) : ℝ :=
  ∏ c ∈ H.filter (fun c => s ≤ c.1), (∏ i ∈ Ico s c.1, (1 - 1 / ((N : ℝ) - 1 - i))) / ((N : ℝ) - 1 - c.1)

theorem ideal_step (H : Finset (Cons N)) (s : ℕ) :
    ideal H s = ideal H (s + 1) * ((1 - 1 / ((N : ℝ) - 1 - s)) ^ (H.filter fun c => s < c.1).card /
      ((N : ℝ) - 1 - s) ^ (H.filter fun c => c.1 = s).card) := by
  unfold ideal
  have split : H.filter (fun c => s ≤ c.1) = H.filter (fun c => s + 1 ≤ c.1) ∪ H.filter (fun c => c.1 = s) := by
    rw [← filter_or]; exact filter_congr fun c _ => by omega
  have dis : Disjoint (H.filter fun c => s + 1 ≤ c.1) (H.filter fun c => c.1 = s) :=
    disjoint_filter.2 fun c _ a b => by omega
  have lt : H.filter (fun c => s < c.1) = H.filter (fun c => s + 1 ≤ c.1) := filter_congr fun c _ => by omega
  rw [split, prod_union dis, lt]
  have a : ∏ c ∈ H.filter (fun c => s + 1 ≤ c.1), (∏ i ∈ Ico s c.1, (1 - 1 / ((N : ℝ) - 1 - i))) /
      ((N : ℝ) - 1 - c.1) = (∏ c ∈ H.filter (fun c => s + 1 ≤ c.1), (∏ i ∈ Ico (s + 1) c.1,
        (1 - 1 / ((N : ℝ) - 1 - i))) / ((N : ℝ) - 1 - c.1)) *
        (1 - 1 / ((N : ℝ) - 1 - s)) ^ (H.filter fun c => s + 1 ≤ c.1).card := by
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun c hc => ?_
    have : s < c.1 := by have := (mem_filter.1 hc).2; omega
    rw [prod_eq_prod_Ico_succ_bot this]; ring
  have b : ∏ c ∈ H.filter (fun c => c.1 = s), (∏ i ∈ Ico s c.1, (1 - 1 / ((N : ℝ) - 1 - i))) /
      ((N : ℝ) - 1 - c.1) = 1 / ((N : ℝ) - 1 - s) ^ (H.filter fun c => c.1 = s).card := by
    rw [one_div, ← inv_pow, ← prod_const]
    refine prod_congr rfl fun c hc => ?_
    rw [(mem_filter.1 hc).2, Ico_self, prod_empty, one_div]
  rw [a, b]; ring

theorem ideal_zero {H : Finset (Cons N)} (hH : ∀ c ∈ H, c.1 + 1 < N) : ideal H 0 = 1 / ((N : ℝ) - 1) ^ H.card := by
  unfold ideal
  rw [filter_true_of_mem fun c _ => Nat.zero_le _, one_div, ← inv_pow, ← prod_const]
  refine prod_congr rfl fun c hc => ?_
  have tele : ∀ n : ℕ, n + 1 < N → ∏ i ∈ Ico 0 n, (1 - 1 / ((N : ℝ) - 1 - i)) = ((N : ℝ) - 1 - n) / ((N : ℝ) - 1) := by
    intro n
    induction n with
    | zero =>
      intro h
      have : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      rw [Ico_self, prod_empty, Nat.cast_zero, sub_zero, div_self]; linarith
    | succ n ih =>
      intro h
      have c : (n : ℝ) + 2 < N := by exact_mod_cast (show n + 2 < N by omega)
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      rw [prod_Ico_succ_top (Nat.zero_le _), ih (by omega)]
      have d1 : (N : ℝ) - 1 - n ≠ 0 := by linarith
      have d2 : (N : ℝ) - 1 ≠ 0 := by linarith
      push_cast
      field_simp
      ring
  rw [tele _ (hH c hc)]
  have c1 : (c.1 : ℝ) + 1 < N := by exact_mod_cast hH c hc
  have c0 : (0 : ℝ) ≤ c.1 := Nat.cast_nonneg _
  have d1 : (N : ℝ) - 1 - c.1 ≠ 0 := by linarith
  have d2 : (N : ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem ideal_nonneg {H : Finset (Cons N)} (hH : ∀ c ∈ H, c.1 + 2 < N) (s : ℕ) : 0 ≤ ideal H s := by
  refine prod_nonneg fun c hc => ?_
  have hc' := hH c (mem_filter.1 hc).1
  have c1 : (c.1 : ℝ) + 2 < N := by exact_mod_cast hc'
  refine div_nonneg (prod_nonneg fun i hi => ?_) (by linarith)
  have : i + 2 < N := by have := (mem_Ico.1 hi).2; omega
  have : (i : ℝ) + 2 < N := by exact_mod_cast this
  have d : (0 : ℝ) < (N : ℝ) - 1 - i := by linarith
  rw [sub_nonneg, div_le_one d]; linarith

theorem ex_mono {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {f g : Perm (Fin N) → ℝ}
    (h : ∀ σ ∈ pm G univ, f σ ≤ g σ) : ex G f ≤ ex G g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem getD_append_lt {α : Type*} (h l : List α) (d : α) {i : ℕ} (hi : i < h.length) :
    (h ++ l).getD i d = h.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem holds_next (c : Cons N) (h l : List (Perm (Fin N))) (a : Perm (Fin N)) (hc : c.1 = h.length) :
    Holds c (h ++ [a] ++ l) ↔ a c.2.1 = c.2.2 := by
  unfold Holds
  rw [getD_append_lt _ _ _ (by simp [hc])]
  simp [hc, List.getD_eq_getElem?_getD]

/-- **Lemma 6**, with explicit constant. -/
theorem abs_prH_sub_le {T : ℕ} (s : Sizes N T) (hev : Even N) {H : Finset (Cons N)} (hH : Compat H)
    (r12 : H.card ≤ 12) (per : ∀ i, (H.filter fun c => c.1 = i).card ≤ 4) (hT : ∀ c ∈ H, c.1 < T) :
    |(N : ℝ) ^ H.card * prH T H - 1| ≤ 100000000 / N := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (T : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  set η : ℕ → ℝ := fun i => if (H.filter fun c => c.1 = i) = ∅ then 1000000 / (N : ℝ) ^ 2 else 1000000 / (N : ℝ) with hη
  have η0 : ∀ i, 0 ≤ η i := fun i => by simp only [hη]; split_ifs <;> positivity
  have η1 : ∀ i, η i ≤ 1 / 2 := by
    intro i
    have a : (1000000 : ℝ) / N ≤ 1 / 2 := by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
    have b : (1000000 : ℝ) / (N : ℝ) ^ 2 ≤ 1000000 / N := by
      refine div_le_div_of_nonneg_left (by norm_num) hN0 ?_
      exact le_self_pow₀ (by linarith) two_ne_zero
    simp only [hη]; split_ifs <;> linarith
  have rounds : ∀ c ∈ H, c.1 + 2 < N := by
    intro c hc
    have := hT c hc
    have := s.small; have := s.large
    omega
  set f : List (Perm (Fin N)) → ℝ := fun h => if ∀ c ∈ H, Holds c h then 1 else 0 with hf
  have induct : ∀ (n : ℕ) (h : List (Perm (Fin N))), h.length + n = T → Sched h →
      (∀ c ∈ H, c.1 < h.length → Holds c h) → (∀ c ∈ H, h.length ≤ c.1 → (hostGraph h).Adj c.2.1 c.2.2) →
      (∏ i ∈ Ico h.length T, (1 - η i)) * ideal H h.length ≤ (qKern N).E n f h ∧
        (qKern N).E n f h ≤ (∏ i ∈ Ico h.length T, (1 + η i)) * ideal H h.length := by
    intro n
    induction n with
    | zero =>
      intro h hl _ past _
      have hl' : h.length = T := by omega
      have all : ∀ c ∈ H, Holds c h := fun c hc => past c hc (hl' ▸ hT c hc)
      have e : (qKern N).E 0 f h = 1 := by
        rw [Kern.E_zero (F := ℝ)]; exact if_pos all
      have i1 : ideal H h.length = 1 := by
        unfold ideal
        rw [filter_false_of_mem (fun c hc => by have := hT c hc; omega), prod_empty]
      rw [e, i1, hl', Ico_self]; simp
    | succ n ih =>
      intro h hl hh past future
      set k := h.length with hk
      have kT : k < T := by omega
      have sz : Sizes N k := ⟨s.large, by have := s.small; omega⟩
      have ne := nextSet_nonempty hh sz hev
      have host : IsHost (hostGraph h) N k := isHost_of_sched hh
      set FK := H.filter fun c => c.1 = k with hFK
      set FR := H.filter fun c => k < c.1 with hFR
      set K := FK.image Prod.snd with hK
      set R := FR.image Prod.snd with hR
      have injK : Set.InjOn Prod.snd (FK : Set (Cons N)) := fun a ha b hb q => by
        by_contra ne
        exact (hH.2 a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 ne).1 q
      have injR : Set.InjOn Prod.snd (FR : Set (Cons N)) := fun a ha b hb q => by
        by_contra ne
        exact (hH.2 a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 ne).1 q
      have cK : K.card = FK.card := card_image_of_injOn injK
      have cR : R.card = FR.card := card_image_of_injOn injR
      have inE : ∀ c ∈ H, k ≤ c.1 → c.2 ∈ edges (hostGraph h) := fun c hc q =>
        mem_filter.2 ⟨mem_univ _, hH.1 c hc, future c hc q⟩
      have subK : K ⊆ edges (hostGraph h) := fun e he => by
        obtain ⟨c, hc, rfl⟩ := mem_image.1 he
        exact inE c (mem_filter.1 hc).1 (mem_filter.1 hc).2.ge
      have subR : R ⊆ edges (hostGraph h) := fun e he => by
        obtain ⟨c, hc, rfl⟩ := mem_image.1 he
        exact inE c (mem_filter.1 hc).1 (mem_filter.1 hc).2.le
      have mK : Matched K := by
        intro e he e' he' ne'
        obtain ⟨c, hc, rfl⟩ := mem_image.1 he
        obtain ⟨c', hc', rfl⟩ := mem_image.1 he'
        have q := mem_filter.1 hc
        have q' := mem_filter.1 hc'
        exact (hH.2 c q.1 c' q'.1 fun a => ne' (a ▸ rfl)).2 (q.2.trans q'.2.symm)
      have dis : Disjoint K R := by
        rw [disjoint_left]
        intro e he he'
        obtain ⟨c, hc, rfl⟩ := mem_image.1 he
        obtain ⟨c', hc', q⟩ := mem_image.1 he'
        have a := mem_filter.1 hc
        have b := mem_filter.1 hc'
        refine (hH.2 c' b.1 c a.1 fun x => ?_).1 q
        rw [x] at b; omega
      have os := one_step host sz hev subK subR mK dis (cK ▸ per k)
        (cR ▸ (card_filter_le _ _).trans r12)
      have ηk : (if K = ∅ then 1000000 / (N : ℝ) ^ 2 else 1000000 / (N : ℝ)) = η k := by
        simp only [hη, hK, image_eq_empty, hFK]
      simp only at os
      rw [ηk, cK, cR] at os
      set A : Perm (Fin N) → Prop := fun a => (∀ e ∈ K, a e.1 = e.2) ∧ (∀ e ∈ R, a e.1 ≠ e.2) with hA
      set V := ideal H (k + 1) with hV
      have V0 : 0 ≤ V := ideal_nonneg rounds _
      set lo := ∏ i ∈ Ico (k + 1) T, (1 - η i) with hlo
      set hi := ∏ i ∈ Ico (k + 1) T, (1 + η i) with hhi
      have lo0 : 0 ≤ lo := prod_nonneg fun i _ => by have := η1 i; linarith
      have hi0 : 0 ≤ hi := prod_nonneg fun i _ => by have := η0 i; linarith
      have step : ∀ a ∈ nextSet h, lo * V * (if A a then 1 else 0) ≤ (qKern N).E n f (h ++ [a]) ∧
          (qKern N).E n f (h ++ [a]) ≤ hi * V * (if A a then 1 else 0) := by
        intro a ha
        have sa := sched_snoc hh ha
        have len : (h ++ [a]).length = k + 1 := by simp [hk]
        by_cases q : A a
        swap
        · have z : (qKern N).E n f (h ++ [a]) = 0 := by
            refine (E_congr_sched s hev (g := fun _ => 0) n (h ++ [a]) sa (by rw [len]; omega)
              fun l hl' sl => ?_).trans ((qKern N).E_const n (0 : ℝ) _)
            refine if_neg fun all => q ⟨fun e he => ?_, fun e he bad => ?_⟩
            · obtain ⟨c, hc, rfl⟩ := mem_image.1 he
              have m := mem_filter.1 hc
              exact (holds_next c h l a m.2).1 (all c m.1)
            · obtain ⟨c, hc, rfl⟩ := mem_image.1 he
              have m := mem_filter.1 hc
              have hc1 := hT c m.1
              have h1 := all c m.1
              unfold Holds at h1
              have lt : c.1 < (h ++ [a] ++ l).length := by rw [List.length_append, len, hl']; omega
              have ltk : k < (h ++ [a] ++ l).length := lt_trans m.2 lt
              have d := (List.pairwise_iff_getElem.1 sl.2) k c.1 ltk lt m.2
              have ek : (h ++ [a] ++ l)[k] = a := by
                rw [List.getElem_append_left (by rw [len]; omega), List.getElem_append_right (by omega)]
                simp [hk]
              rw [List.getD_eq_getElem _ _ lt] at h1
              rw [ek] at d
              exact d c.2.1 (bad.trans h1.symm)
          rw [z, if_neg q, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
        rw [if_pos q, mul_one, mul_one]
        have := ih (h ++ [a]) (by rw [len]; omega) sa (fun c hc lt => ?_) (fun c hc le => ?_)
        · rwa [len] at this
        · rw [len] at lt
          rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt' | eq
          · have := past c hc lt'
            unfold Holds at this ⊢
            rwa [getD_append_lt _ _ _ lt']
          · have := (holds_next c h [] a eq).2 (q.1 c.2 (mem_image_of_mem _ (mem_filter.2 ⟨hc, eq⟩)))
            rwa [List.append_nil] at this
        · rw [len] at le
          have adj := future c hc (by omega)
          have na := q.2 c.2 (mem_image_of_mem _ (mem_filter.2 ⟨hc, by omega⟩))
          refine ⟨adj.1, fun σ hσ => ?_⟩
          rcases List.mem_append.1 hσ with m | m
          · exact adj.2 σ m
          · rw [List.mem_singleton] at m
            subst m
            refine ⟨na, fun bad => na ?_⟩
            have inv := (mem_pm.1 ha).1
            rw [← bad, inv]
      have Pe : (qKern N).E (n + 1) f h = ex (hostGraph h) (fun a => (qKern N).E n f (h ++ [a])) := by
        show (qKern N).mean (fun a => (qKern N).E n f (h ++ [a])) h = _
        rw [mean_qKern ne]; rfl
      have prA : ex (hostGraph h) (fun a => if A a then (1 : ℝ) else 0) =
          ex (hostGraph h) (fun σ => if (∀ e ∈ K, σ e.1 = e.2) ∧ (∀ e ∈ R, σ e.1 ≠ e.2) then 1 else 0) :=
        ex_congr fun σ _ => if_congr Iff.rfl rfl rfl
      rw [← prA] at os
      set PA := ex (hostGraph h) (fun a => if A a then (1 : ℝ) else 0) with hPA
      set F := (1 - 1 / ((N : ℝ) - 1 - k)) ^ FR.card / ((N : ℝ) - 1 - k) ^ FK.card with hF
      have PA0 : 0 ≤ PA := ex_nonneg fun a => by split_ifs <;> norm_num
      have low : lo * V * PA ≤ (qKern N).E (n + 1) f h := by
        rw [Pe, hPA, ← ex_const_mul]
        exact ex_mono fun a ha => (step a ha).1
      have up : (qKern N).E (n + 1) f h ≤ hi * V * PA := by
        rw [Pe, hPA, ← ex_const_mul]
        exact ex_mono fun a ha => (step a ha).2
      have id : ideal H k = V * F := ideal_step H k
      constructor
      · rw [prod_eq_prod_Ico_succ_bot kT, ← hlo, id]
        refine le_trans (le_of_eq (by ring)) (le_trans (mul_le_mul_of_nonneg_left os.1 (mul_nonneg lo0 V0)) low)
      · rw [prod_eq_prod_Ico_succ_bot kT, ← hhi, id]
        refine le_trans up (le_trans (mul_le_mul_of_nonneg_left os.2 (mul_nonneg hi0 V0)) (le_of_eq (by ring)))
  have base := induct T [] (by simp) sched_nil (fun c _ q => by simp at q) (fun c hc _ => by
    refine ⟨(hH.1 c hc).ne, fun σ hσ => by simp at hσ⟩)
  rw [List.length_nil] at base
  have pr : prH T H = (qKern N).E T f [] := by
    unfold prH Kern.pr
    congr 1
    funext h
    simp only [hf]
    split_ifs <;> rfl
  rw [← pr, ideal_zero fun c hc => by have := rounds c hc; omega] at base
  -- the sum of the errors
  have sumη : ∑ i ∈ Ico 0 T, η i ≤ 13000000 / N := by
    have each : ∀ i ∈ Ico 0 T, η i ≤ 1000000 / (N : ℝ) ^ 2 +
        ∑ c ∈ H, (if c.1 = i then 1000000 / (N : ℝ) else 0) := by
      intro i _
      have z : ∀ c ∈ H, (0 : ℝ) ≤ if c.1 = i then 1000000 / (N : ℝ) else 0 := fun c _ => by
        split_ifs <;> positivity
      simp only [hη]
      split_ifs with q
      · exact le_add_of_nonneg_right (sum_nonneg z)
      · obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.2 q
        have m := mem_filter.1 hc
        refine le_add_of_nonneg_of_le (by positivity) ?_
        exact le_trans (by rw [if_pos m.2]) (single_le_sum z m.1)
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, sum_comm]
    have one : ∀ c ∈ H, ∑ i ∈ Ico 0 T, (if c.1 = i then 1000000 / (N : ℝ) else 0) ≤ 1000000 / N := by
      intro c _
      rw [sum_ite_eq]
      split_ifs
      · exact le_rfl
      · positivity
    have second := sum_le_card_nsmul _ _ _ one
    rw [nsmul_eq_mul] at second
    have c12 : (H.card : ℝ) ≤ 12 := by exact_mod_cast r12
    have a : (T : ℝ) * (1000000 / (N : ℝ) ^ 2) ≤ 1000 / N := by
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hN0 2) hN0]
      have := mul_le_mul_of_nonneg_right htN (show (0 : ℝ) ≤ 1000 * N by positivity)
      nlinarith
    have b : (H.card : ℝ) * (1000000 / N) ≤ 12000000 / N := by
      refine (mul_le_mul_of_nonneg_right c12 (by positivity)).trans (le_of_eq (by ring))
    have z : (0 : ℝ) ≤ 999000 / N := by positivity
    have e : (13000000 : ℝ) / N = 1000 / N + 12000000 / N + 999000 / N := by ring
    linarith
  set S := ∑ i ∈ Ico 0 T, η i with hS
  have S0 : 0 ≤ S := sum_nonneg fun i _ => η0 i
  have Ssmall : S ≤ 1 / 500 := by
    refine sumη.trans ?_
    rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  have hiS : ∏ i ∈ Ico 0 T, (1 + η i) ≤ 1 + 2 * S := by
    have a : ∏ i ∈ Ico 0 T, (1 + η i) ≤ Real.exp S := by
      rw [hS, Real.exp_sum]
      exact prod_le_prod₀ (fun i _ => by have := η0 i; linarith) fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _
    refine a.trans ?_
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := S) (by rw [abs_of_nonneg S0]; linarith))).2
    rw [abs_of_nonneg S0] at this
    linarith
  have loS : 1 - S ≤ ∏ i ∈ Ico 0 T, (1 - η i) := by
    have key : ∀ I : Finset ℕ, 1 - ∑ i ∈ I, η i ≤ ∏ i ∈ I, (1 - η i) := by
      intro I
      induction I using Finset.induction with
      | empty => simp
      | insert i I hi ih =>
        rw [sum_insert hi, prod_insert hi]
        have a := η0 i
        have b : 0 ≤ 1 - η i := by have := η1 i; linarith
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih b)
        have : 0 ≤ η i * ∑ x ∈ I, η x := mul_nonneg a (sum_nonneg fun x _ => η0 x)
        nlinarith
    exact key _
  -- conclusion
  set r := H.card with hr
  have N1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  set ρ := ((N : ℝ) / ((N : ℝ) - 1)) ^ r with hρ
  have ρ1 : 1 ≤ ρ := one_le_pow₀ (by rw [one_le_div N1]; linarith)
  have ρup : ρ ≤ 1 + 26 / N := by
    have a : (N : ℝ) / ((N : ℝ) - 1) = 1 + 1 / ((N : ℝ) - 1) := by field_simp; ring
    have x0 : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1) := by positivity
    have b : ρ ≤ Real.exp (12 * (1 / ((N : ℝ) - 1))) := by
      rw [hρ, a]
      refine (pow_le_pow_right₀ (by linarith) r12).trans ?_
      rw [show (12 : ℝ) = (12 : ℕ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    have c : 12 * (1 / ((N : ℝ) - 1)) ≤ 13 / N := by
      rw [mul_one_div, div_le_div_iff₀ N1 hN0]; linarith
    have d : (13 : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
    have d0 : (0 : ℝ) ≤ 13 / N := by positivity
    have e := (abs_le.1 (Real.abs_exp_sub_one_le (x := 13 / (N : ℝ)) (by rw [abs_of_nonneg d0]; exact d))).2
    rw [abs_of_nonneg d0] at e
    refine b.trans ((Real.exp_le_exp.2 c).trans ?_)
    have : (26 : ℝ) / N = 2 * (13 / N) := by ring
    linarith
  have eq : (N : ℝ) ^ r * prH T H = ρ * (((N : ℝ) - 1) ^ r * prH T H) := by
    rw [hρ, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ N1.ne')]
  have sc : ∀ x : ℝ, ((N : ℝ) - 1) ^ r * (x * (1 / ((N : ℝ) - 1) ^ r)) = x := fun x => by
    have := pow_ne_zero r N1.ne'
    field_simp
  have pw : (0 : ℝ) ≤ ((N : ℝ) - 1) ^ r := (pow_pos N1 _).le
  have q1 := mul_le_mul_of_nonneg_left base.1 pw
  have q2 := mul_le_mul_of_nonneg_left base.2 pw
  rw [sc] at q1 q2
  set Q := ((N : ℝ) - 1) ^ r * prH T H with hQ
  have Qlo : 1 - S ≤ Q := loS.trans q1
  have Qhi : Q ≤ 1 + 2 * S := q2.trans hiS
  have Q0 : 0 ≤ Q := le_trans (by linarith) Qlo
  have up : ρ * Q ≤ (1 + 26 / N) * (1 + 2 * S) := mul_le_mul ρup Qhi Q0 (by positivity)
  have low : Q ≤ ρ * Q := le_mul_of_one_le_left Q0 ρ1
  have d26 : (26 : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
  have d0 : (0 : ℝ) ≤ 26 / N := by positivity
  have cross : 26 / (N : ℝ) * S ≤ 26 / N := mul_le_of_le_one_right d0 (by linarith)
  have e : (100000000 : ℝ) / N = 2 * (13000000 / N) + 3 * (26 / N) + (73999922) / N := by ring
  have z : (0 : ℝ) ≤ 73999922 / N := by positivity
  have z2 : (0 : ℝ) ≤ 13000000 / N := by positivity
  rw [eq, abs_le]
  constructor <;> linarith

theorem prH_of_not_compat {T : ℕ} (s : Sizes N T) (hev : Even N) {H H' : Finset (Cons N)} (hH : Compat H)
    (hH' : Compat H') (hT : ∀ c ∈ H ∪ H', c.1 < T) (bad : ¬Compat (H ∪ H')) : prH T (H ∪ H') = 0 := by
  classical
  unfold prH Kern.pr
  refine (E_congr_sched s hev (g := fun _ => 0) T [] sched_nil (by simp) fun l hl sl => ?_).trans
    ((qKern N).E_const T (0 : ℝ) _)
  refine if_neg fun all => bad ⟨fun c hc => ?_, fun c hc c' hc' ne => ?_⟩
  · rcases mem_union.1 hc with m | m
    exacts [hH.1 c m, hH'.1 c m]
  have lt : ∀ c ∈ H ∪ H', c.2.1 < c.2.2 := fun c hc => by
    rcases mem_union.1 hc with m | m
    exacts [hH.1 c m, hH'.1 c m]
  rw [List.nil_append] at all sl
  have len : ∀ c ∈ H ∪ H', c.1 < l.length := fun c hc => hl ▸ hT c hc
  have val : ∀ c (hc : c ∈ H ∪ H'), (l[c.1]'(len c hc)) c.2.1 = c.2.2 := fun c hc => by
    have := all c hc
    unfold Holds at this
    rwa [List.getD_eq_getElem _ _ (len c hc)] at this
  have inv : ∀ (i : ℕ) (hi : i < l.length) (x : Fin N), l[i] (l[i] x) = x := fun i hi x =>
    (sl.1 _ (List.getElem_mem hi)).2 x
  have same : c.1 = c'.1 → Apart2 c.2 c'.2 ∨ c.2 = c'.2 := by
    intro q
    have a := val c hc
    have b := val c' hc'
    have l1 := lt c hc
    have l2 := lt c' hc'
    have q' : l[c'.1]'(len c' hc') = l[c.1]'(len c hc) := by simp only [q]
    rw [q'] at b
    have a' : (l[c.1]'(len c hc)) c.2.2 = c.2.1 := by rw [← a, inv]
    have b' : (l[c.1]'(len c hc)) c'.2.2 = c'.2.1 := by rw [← b, inv]
    by_cases e1 : c.2.1 = c'.2.1
    · right; exact Prod.ext e1 (by rw [← a, ← b, e1])
    by_cases e2 : c.2.1 = c'.2.2
    · have : c.2.2 = c'.2.1 := by rw [← a, e2, b']
      rw [this, e2] at l1
      exact absurd l1 (lt_asymm l2)
    by_cases e3 : c.2.2 = c'.2.1
    · have : c.2.1 = c'.2.2 := by rw [← a', e3, b]
      exact absurd this e2
    by_cases e4 : c.2.2 = c'.2.2
    · have : c.2.1 = c'.2.1 := by rw [← a', e4, b']
      exact absurd this e1
    exact Or.inl ⟨e1, e2, e3, e4⟩
  have key : c.2 = c'.2 → c.1 = c'.1 := by
    intro q
    by_contra ne1
    have a := val c hc
    have b := val c' hc'
    rw [← q] at b
    have pw := List.pairwise_iff_getElem.1 sl.2
    rcases lt_or_gt_of_ne ne1 with o | o
    · exact pw _ _ (len c hc) (len c' hc') o c.2.1 (a.trans b.symm)
    · exact pw _ _ (len c' hc') (len c hc) o c.2.1 (b.trans a.symm)
  refine ⟨fun q => ne (Prod.ext (key q) q), fun q => (same q).resolve_right fun e => ne (Prod.ext q e)⟩

/-! ## First and second moments of a number of motifs -/

/-- Number of the families `H ι` present in the history. -/
def motif {ι : Type*} (I : Finset ι) (H : ι → Finset (Cons N)) (h : List (Perm (Fin N))) : ℕ :=
  (I.filter fun i => ∀ c ∈ H i, Holds c h).card

structure Motif {ι : Type*} (T r : ℕ) (I : Finset ι) (H : ι → Finset (Cons N)) : Prop where
  compat : ∀ i ∈ I, Compat (H i)
  card : ∀ i ∈ I, (H i).card = r
  per : ∀ i ∈ I, ∀ k, ((H i).filter fun c => c.1 = k).card ≤ 2
  rounds : ∀ i ∈ I, ∀ c ∈ H i, c.1 < T

theorem motif_eq {ι : Type*} (I : Finset ι) (H : ι → Finset (Cons N)) (h : List (Perm (Fin N))) :
    (motif I H h : ℝ) = ∑ i ∈ I, if ∀ c ∈ H i, Holds c h then 1 else 0 := by
  unfold motif; rw [sum_boole]

theorem E_motif {ι : Type*} (I : Finset ι) (H : ι → Finset (Cons N)) (T : ℕ) :
    (qKern N).E T (fun h => (motif I H h : ℝ)) [] = ∑ i ∈ I, prH T (H i) := by
  classical
  have : (fun h => (motif I H h : ℝ)) = fun h => ∑ i ∈ I, if ∀ c ∈ H i, Holds c h then (1 : ℝ) else 0 :=
    funext fun h => motif_eq I H h
  rw [this, (qKern N).E_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold prH Kern.pr
  congr 1
  funext h
  split_ifs <;> rfl

theorem abs_E_motif_sub_le {ι : Type*} {T r : ℕ} {I : Finset ι} {H : ι → Finset (Cons N)} (s : Sizes N T)
    (hev : Even N) (m : Motif T r I H) (r6 : r ≤ 6) :
    |(qKern N).E T (fun h => (motif I H h : ℝ)) [] - I.card / (N : ℝ) ^ r| ≤
      100000000 / N * (I.card / (N : ℝ) ^ r) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have hN0 : (0 : ℝ) < N := by linarith
  have pw : (0 : ℝ) < (N : ℝ) ^ r := pow_pos hN0 _
  have each : ∀ i ∈ I, |prH T (H i) - 1 / (N : ℝ) ^ r| ≤ 100000000 / N / (N : ℝ) ^ r := by
    intro i hi
    have a := abs_prH_sub_le s hev (m.compat i hi) (by rw [m.card i hi]; omega)
      (fun k => (m.per i hi k).trans (by norm_num)) (m.rounds i hi)
    rw [m.card i hi] at a
    have e : prH T (H i) - 1 / (N : ℝ) ^ r = ((N : ℝ) ^ r * prH T (H i) - 1) / (N : ℝ) ^ r := by
      field_simp
    rw [e, abs_div, abs_of_pos pw]
    exact div_le_div_of_nonneg_right a pw.le
  have e : (qKern N).E T (fun h => (motif I H h : ℝ)) [] - I.card / (N : ℝ) ^ r =
      ∑ i ∈ I, (prH T (H i) - 1 / (N : ℝ) ^ r) := by
    rw [E_motif, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one_div]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_))
  rw [nsmul_eq_mul]; ring

/-- The second moment about the expected value: `M` bounds the number of present motifs sharing a coloured edge
with a given present one. -/
theorem E_motif_sq_le {ι : Type*} {T r : ℕ} {I : Finset ι} {H : ι → Finset (Cons N)} (s : Sizes N T)
    (hev : Even N) (m : Motif T r I H) (r6 : r ≤ 6) {M : ℝ} (M0 : 0 ≤ M)
    (share : ∀ h : List (Perm (Fin N)), h.length = T → Sched h → ∀ i ∈ I, (∀ c ∈ H i, Holds c h) →
      ((I.filter fun i' => (∀ c ∈ H i', Holds c h) ∧ ¬Disjoint (H i) (H i')).card : ℝ) ≤ M) :
    (qKern N).E T (fun h => ((motif I H h : ℝ) - I.card / (N : ℝ) ^ r) ^ 2) [] ≤
      400000000 / N * (I.card / (N : ℝ) ^ r) ^ 2 + M * (2 * (I.card / (N : ℝ) ^ r)) := by
  classical
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have hN0 : (0 : ℝ) < N := by linarith
  have pw : (0 : ℝ) < (N : ℝ) ^ r := pow_pos hN0 _
  set μ := (I.card : ℝ) / (N : ℝ) ^ r with hμ
  have μ0 : 0 ≤ μ := by positivity
  set δ := (100000000 : ℝ) / N with hδ
  have δ0 : 0 ≤ δ := by positivity
  have δ1 : δ ≤ 1 := by rw [hδ, div_le_one hN0]; linarith
  have first := abs_E_motif_sub_le s hev m r6
  rw [← hμ, ← hδ] at first
  set Φ : List (Perm (Fin N)) → ℝ := fun h => (motif I H h : ℝ) with hΦ
  set far : List (Perm (Fin N)) → ℝ := fun h => ∑ i ∈ I, ∑ i' ∈ I,
    if Disjoint (H i) (H i') then (if ∀ c ∈ H i ∪ H i', Holds c h then (1 : ℝ) else 0) else 0 with hfar
  have split : (qKern N).E T (fun h => Φ h ^ 2) [] ≤ (qKern N).E T far [] + M * (qKern N).E T Φ [] := by
    rw [← (qKern N).E_mul, ← (qKern N).E_add]
    refine E_mono_sched' s hev fun h hl sh => ?_
    have sq : Φ h ^ 2 = ∑ i ∈ I, ∑ i' ∈ I, (if ∀ c ∈ H i, Holds c h then (1 : ℝ) else 0) *
        (if ∀ c ∈ H i', Holds c h then 1 else 0) := by
      simp only [hΦ, motif_eq]; rw [sq, sum_mul_sum]
    have mΦ : M * Φ h = ∑ i ∈ I, M * (if ∀ c ∈ H i, Holds c h then 1 else 0) := by
      simp only [hΦ, motif_eq]; rw [mul_sum]
    rw [sq, mΦ, hfar, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    by_cases pi : ∀ c ∈ H i, Holds c h
    swap
    · simp only [if_neg pi, zero_mul, sum_const_zero, mul_zero, add_zero]
      exact sum_nonneg fun i' _ => by split_ifs <;> norm_num
    simp only [if_pos pi, one_mul, mul_one]
    have each : ∀ i' ∈ I, (if ∀ c ∈ H i', Holds c h then (1 : ℝ) else 0) ≤
        (if Disjoint (H i) (H i') then (if ∀ c ∈ H i ∪ H i', Holds c h then 1 else 0) else 0) +
        (if (∀ c ∈ H i', Holds c h) ∧ ¬Disjoint (H i) (H i') then 1 else 0) := by
      intro i' _
      by_cases pi' : ∀ c ∈ H i', Holds c h
      · have u : ∀ c ∈ H i ∪ H i', Holds c h := fun c hc => (mem_union.1 hc).elim (pi c) (pi' c)
        by_cases d : Disjoint (H i) (H i')
        · rw [if_pos pi', if_pos d, if_pos u, if_neg fun q => q.2 d, add_zero]
        · rw [if_pos pi', if_neg d, if_pos ⟨pi', d⟩, zero_add]
      · rw [if_neg pi']
        exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, sum_boole]
    exact add_le_add le_rfl (share h hl sh i hi pi)
  have farbound : (qKern N).E T far [] ≤ (1 + δ) * μ ^ 2 := by
    have e : (qKern N).E T far [] = ∑ i ∈ I, ∑ i' ∈ I, if Disjoint (H i) (H i') then prH T (H i ∪ H i') else 0 := by
      rw [hfar, (qKern N).E_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [(qKern N).E_sum]
      refine sum_congr rfl fun i' _ => ?_
      split_ifs with d
      · unfold prH Kern.pr
        congr 1
        funext h
        split_ifs <;> rfl
      · exact (qKern N).E_const T (0 : ℝ) _
    rw [e]
    have each : ∀ i ∈ I, ∀ i' ∈ I, (if Disjoint (H i) (H i') then prH T (H i ∪ H i') else 0) ≤
        (1 + δ) / ((N : ℝ) ^ r) ^ 2 := by
      intro i hi i' hi'
      have z : (0 : ℝ) ≤ (1 + δ) / ((N : ℝ) ^ r) ^ 2 := div_nonneg (by linarith) (by positivity)
      split_ifs with d
      swap
      · exact z
      have rounds : ∀ c ∈ H i ∪ H i', c.1 < T := fun c hc =>
        (mem_union.1 hc).elim (m.rounds i hi c) (m.rounds i' hi' c)
      by_cases co : Compat (H i ∪ H i')
      swap
      · rw [prH_of_not_compat s hev (m.compat i hi) (m.compat i' hi') rounds co]; exact z
      have cu : (H i ∪ H i').card = r + r := by rw [card_union_of_disjoint d, m.card i hi, m.card i' hi']
      have a := (abs_le.1 (abs_prH_sub_le s hev co (by omega) (fun k => by
        rw [filter_union]
        refine (card_union_le _ _).trans ?_
        have := m.per i hi k; have := m.per i' hi' k; omega) rounds)).2
      rw [cu, ← hδ, show ((N : ℝ)) ^ (r + r) = ((N : ℝ) ^ r) ^ 2 by ring] at a
      rw [le_div_iff₀ (by positivity), mul_comm]; linarith
    refine (sum_le_card_nsmul _ _ (I.card * ((1 + δ) / ((N : ℝ) ^ r) ^ 2)) fun i hi => ?_).trans (le_of_eq ?_)
    · refine (sum_le_card_nsmul _ _ _ (each i hi)).trans (le_of_eq (by rw [nsmul_eq_mul]))
    · rw [nsmul_eq_mul, hμ]; field_simp
  have e1 : (qKern N).E T (fun h => (Φ h - μ) ^ 2) [] =
      (qKern N).E T (fun h => Φ h ^ 2) [] - 2 * μ * (qKern N).E T Φ [] + μ ^ 2 := by
    have : (fun h => (Φ h - μ) ^ 2) = fun h => (Φ h ^ 2 - 2 * μ * Φ h) + μ ^ 2 := funext fun h => by ring
    rw [this, (qKern N).E_add, (qKern N).E_sub, (qKern N).E_mul, (qKern N).E_const]
  rw [e1]
  have f := abs_le.1 first
  have Eup : (qKern N).E T Φ [] ≤ 2 * μ := by
    have := mul_le_of_le_one_left μ0 δ1
    linarith [f.2]
  have Elo : (1 - δ) * μ ≤ (qKern N).E T Φ [] := by linarith [f.1]
  have a := mul_le_mul_of_nonneg_left Elo (show 0 ≤ 2 * μ by linarith)
  have b := mul_le_mul_of_nonneg_left Eup M0
  have e4 : (400000000 : ℝ) / N * μ ^ 2 = 3 * (δ * μ ^ 2) + 100000000 / N * μ ^ 2 := by rw [hδ]; ring
  have z : 0 ≤ 100000000 / (N : ℝ) * μ ^ 2 := by positivity
  rw [e4]
  nlinarith

end Schedules
