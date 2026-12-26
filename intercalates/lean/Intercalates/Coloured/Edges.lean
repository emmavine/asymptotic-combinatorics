module

public import Intercalates.Moments.Main
public import Schedules.Tools

@[expose] public section

/-!
# Lemma 6: a bounded compatible family of coloured edges has probability `n^(-r) (1 + O(1/n))` (`StepColoured`)

The probability that the next row contains `K` and avoids `R` is `(1 - 1/j)^|R| / j^|K|` up to a factor `1 + O(1/n)`, and
`1 + O(1/n²)` when `K` is empty; the product of the main terms is exactly `n^(-r)`.
-/

namespace Intercalates.Coloured

open Finset Equiv
open Schedules (Kern bonferroni)
open Moments (Sz Exp PrS_of_not_matched abs_coef_le)

variable {n : ℕ}

/-- The constants: `Bc` for one host, `Ec` for one step. -/
def Bc (C : ℝ) : ℝ := C + 128

def Ec (C : ℝ) : ℝ := 48 * Bc C + 3456

/-! ## One step -/

/-- Bounds on the matching probabilities in a host. -/
theorem PrS_bounds {G : Fin n → Fin n → Prop} [DecidableRel G] {t : ℕ} (s : Sz n t) {C : ℝ} (hE : Exp G t C)
    (big : Bc C ≤ n) {S : Finset (Fin n × Fin n)} (hS : S ⊆ edges G) (h8 : S.card ≤ 8) :
    0 ≤ PrS G S ∧ PrS G S ≤ 2 / ((n : ℝ) - t) ^ S.card ∧
      (Matched S → |((n : ℝ) - t) ^ S.card * PrS G S - 1| ≤ Bc C / n) := by
  obtain ⟨hN, htN, hN0, j0, jN⟩ := s.facts
  have C0 := hE.pos
  set j := (n : ℝ) - t with hj
  have main : Matched S → |j ^ S.card * PrS G S - 1| ≤ Bc C / n := by
    intro m
    have a := hE.one S hS m h8
    rw [← hj] at a
    have c : |coef G 0 S / j| ≤ 128 / n := by
      rw [abs_div, abs_of_pos j0, div_le_div_iff₀ j0 hN0]
      have := mul_le_mul_of_nonneg_right (abs_coef_le (G := G) (q := 0) le_rfl zero_le_one h8) hN0.le
      linarith
    have d : C * (((t : ℝ) + 1) / (n : ℝ) ^ 2) ≤ C / n := by
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hN0 2) hN0, sq]
      have := mul_le_mul_of_nonneg_left (show (t : ℝ) + 1 ≤ n by linarith) C0
      nlinarith
    have e : j ^ S.card * PrS G S - 1 = (j ^ S.card * PrS G S - 1 - coef G 0 S / j) + coef G 0 S / j := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (a.trans d) c).trans (le_of_eq ?_))
    unfold Bc; ring
  refine ⟨PrS_nonneg S, ?_, main⟩
  by_cases m : Matched S
  · have a := (abs_le.1 (main m)).2
    have : Bc C / (n : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact big
    rw [le_div_iff₀ (pow_pos j0 _), mul_comm]
    linarith
  · rw [PrS_of_not_matched m]
    exact div_nonneg (by norm_num) (pow_pos j0 _).le

/-- Probability that the next row contains `K` and avoids `R`. -/
theorem one_step {G : Fin n → Fin n → Prop} [DecidableRel G] {t : ℕ} (s : Sz n t) (ne : (matchings G).Nonempty)
    {C : ℝ} (hE : Exp G t C) (big : Bc C ≤ n)
    {K R : Finset (Fin n × Fin n)} (hK : K ⊆ edges G) (hR : R ⊆ edges G) (mK : Matched K)
    (dis : Disjoint K R) (k4 : K.card ≤ 4) (r12 : R.card ≤ 12) :
    let j := (n : ℝ) - t
    let P := ex G (fun σ => if (∀ e ∈ K, σ e.1 = e.2) ∧ (∀ e ∈ R, σ e.1 ≠ e.2) then 1 else 0)
    let η : ℝ := if K = ∅ then Ec C / (n : ℝ) ^ 2 else Ec C / (n : ℝ)
    (1 - η) * ((1 - 1 / j) ^ R.card / j ^ K.card) ≤ P ∧ P ≤ (1 + η) * ((1 - 1 / j) ^ R.card / j ^ K.card) := by
  intro j P η
  obtain ⟨hN, htN, hN0, j0', jN'⟩ := s.facts
  have B0 : 0 ≤ Bc C := by have := hE.pos; unfold Bc; linarith
  have jdef : j = (n : ℝ) - t := rfl
  have j0 : 0 < j := j0'
  have jN : 998 / 1000 * (n : ℝ) ≤ j := jN'
  set p := 1 / j with hp
  have p0 : 0 ≤ p := by positivity
  have pN : p ≤ 2 / n := by rw [hp, div_le_div_iff₀ j0 hN0]; linarith
  have p1 : p ≤ 1 / 500 := by
    refine pN.trans ?_
    rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  set m := R.card with hm
  have mr : (m : ℝ) ≤ 12 := by exact_mod_cast r12
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set X : Perm (Fin n) → ℝ := fun σ => if ∀ e ∈ K, σ e.1 = e.2 then 1 else 0 with hX
  have hPrS : PrS G K = ex G X := by unfold PrS; congr 1
  have ins : ∀ (e : Fin n × Fin n) (σ : Perm (Fin n)), X σ * (if σ e.1 = e.2 then (1 : ℝ) else 0) =
      if ∀ x ∈ insert e K, σ x.1 = x.2 then 1 else 0 := by
    intro e σ
    simp only [hX, forall_mem_insert]
    by_cases a : σ e.1 = e.2 <;> by_cases b : ∀ e ∈ K, σ e.1 = e.2 <;> simp [a, b]
  have lower : PrS G K - ∑ e ∈ R, PrS G (insert e K) ≤ P := by
    have e1 : PrS G K - ∑ e ∈ R, PrS G (insert e K) =
        ex G (fun σ => X σ * (1 - ∑ e ∈ R, (if σ e.1 = e.2 then (1 : ℝ) else 0))) := by
      have : ∀ σ : Perm (Fin n), X σ * (1 - ∑ e ∈ R, (if σ e.1 = e.2 then (1 : ℝ) else 0)) =
          X σ + (-1) * ∑ e ∈ R, (if ∀ x ∈ insert e K, σ x.1 = x.2 then (1 : ℝ) else 0) := by
        intro σ
        rw [mul_sub, mul_one, mul_sum]
        simp only [ins]; ring
      rw [ex_congr (fun σ _ => this σ), ex_add, ex_const_mul, ex_sum, hPrS]
      unfold PrS; ring
    rw [e1]
    refine ex_mono fun σ _ => ?_
    have b := (bonferroni R (fun e => σ e.1 = e.2)).1
    simp only [hX]
    by_cases q : ∀ e ∈ K, σ e.1 = e.2
    · rw [if_pos q, one_mul]
      refine b.trans (le_of_eq (if_congr ?_ rfl rfl))
      exact ⟨fun a => ⟨q, a⟩, fun a => a.2⟩
    · rw [if_neg q, zero_mul]; split_ifs <;> norm_num
  have upper : P ≤ PrS G K - ∑ e ∈ R, PrS G (insert e K) +
      ∑ e ∈ R, ∑ e' ∈ R.erase e, PrS G (insert e (insert e' K)) := by
    have ins2 : ∀ (e e' : Fin n × Fin n) (σ : Perm (Fin n)),
        X σ * (if σ e.1 = e.2 ∧ σ e'.1 = e'.2 then (1 : ℝ) else 0) =
        if ∀ x ∈ insert e (insert e' K), σ x.1 = x.2 then 1 else 0 := by
      intro e e' σ
      simp only [hX, forall_mem_insert]
      by_cases a : σ e.1 = e.2 <;> by_cases a' : σ e'.1 = e'.2 <;>
        by_cases b : ∀ e ∈ K, σ e.1 = e.2 <;> simp [a, a', b]
    have e1 : PrS G K - ∑ e ∈ R, PrS G (insert e K) + ∑ e ∈ R, ∑ e' ∈ R.erase e, PrS G (insert e (insert e' K)) =
        ex G (fun σ => X σ * (1 - ∑ e ∈ R, (if σ e.1 = e.2 then (1 : ℝ) else 0) +
          ∑ e ∈ R, ∑ e' ∈ R.erase e, (if σ e.1 = e.2 ∧ σ e'.1 = e'.2 then (1 : ℝ) else 0))) := by
      have : ∀ σ : Perm (Fin n), X σ * (1 - ∑ e ∈ R, (if σ e.1 = e.2 then (1 : ℝ) else 0) +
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
    refine ex_mono fun σ _ => ?_
    have b := (bonferroni R (fun e => σ e.1 = e.2)).2
    simp only [hX]
    by_cases q : ∀ e ∈ K, σ e.1 = e.2
    · rw [if_pos q, one_mul]
      refine le_trans (le_of_eq (if_congr ?_ rfl rfl)) b
      exact ⟨fun a => a.2, fun a => ⟨q, a⟩⟩
    · rw [if_neg q, zero_mul, if_neg fun a => q a.1]
  have sub1 : ∀ e ∈ R, insert e K ⊆ edges G ∧ (insert e K).card = K.card + 1 := by
    intro e he
    exact ⟨insert_subset (hR he) hK, card_insert_of_notMem fun a => disjoint_left.1 dis a he⟩
  have kpos : 0 ≤ j ^ K.card := by positivity
  -- powers of `1 - p`
  have bern : 1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
    have := one_add_mul_le_pow (a := -p) (by linarith) m
    rw [← sub_eq_add_neg] at this
    linarith
  have pow_up : (1 - p) ^ m ≤ 1 - (m : ℝ) * p + (m : ℝ) ^ 2 * p ^ 2 := by
    have key : ∀ k : ℕ, (1 - p) ^ k ≤ 1 - (k : ℝ) * p + (k : ℝ) ^ 2 * p ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        refine (mul_le_mul_of_nonneg_right ih (by linarith)).trans ?_
        push_cast
        have n0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have : 0 ≤ (k : ℝ) ^ 2 * p ^ 3 := by positivity
        nlinarith [mul_nonneg (add_nonneg n0 zero_le_one) (sq_nonneg p)]
    exact key m
  have pow1 : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have mp : (m : ℝ) * p ≤ 24 / n := by
    refine (mul_le_mul mr pN p0 (by norm_num)).trans (le_of_eq (by ring))
  have mp' : (m : ℝ) * p ≤ 1 / 4 := by
    have := mul_le_mul mr p1 p0 (by norm_num : (0 : ℝ) ≤ 12)
    linarith
  have half : 1 / 2 ≤ (1 - p) ^ m := by linarith
  have p2 : p ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
    refine (pow_le_pow_left₀ p0 pN 2).trans (le_of_eq ?_)
    rw [div_pow]; norm_num
  by_cases k0 : K = ∅
  · have eη : η = Ec C / (n : ℝ) ^ 2 := if_pos k0
    set z := 1 / (n : ℝ) ^ 2 with hz
    have z0 : 0 ≤ z := by positivity
    have e0 : PrS G K = 1 := by
      rw [k0]
      unfold PrS
      exact Eq.trans (ex_congr fun σ _ => if_pos (by simp)) (ex_const ne 1)
    have one : ∀ e ∈ R, |PrS G (insert e K) - p| ≤ 2 * Bc C * z := by
      intro e he
      rw [k0]
      have c1 : ({e} : Finset (Fin n × Fin n)).card = 1 := card_singleton _
      have mm : Matched ({e} : Finset (Fin n × Fin n)) := by
        intro a ha b hb ne
        rw [mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) ne
      have a := (PrS_bounds s hE big (singleton_subset_iff.2 (hR he)) (by rw [c1]; norm_num)).2.2 mm
      rw [c1, pow_one, ← jdef] at a
      have e2 : PrS G {e} - p = p * (j * PrS G {e} - 1) := by rw [hp]; field_simp
      rw [insert_empty, e2, abs_mul, abs_of_nonneg p0]
      refine (mul_le_mul pN a (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [hz]; field_simp
    have s1 : |∑ e ∈ R, PrS G (insert e K) - (m : ℝ) * p| ≤ 24 * Bc C * z := by
      have e1 : ∑ e ∈ R, PrS G (insert e K) - (m : ℝ) * p = ∑ e ∈ R, (PrS G (insert e K) - p) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      rw [e1]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ one).trans ?_)
      rw [nsmul_eq_mul, ← hm]
      exact (mul_le_mul_of_nonneg_right mr (by positivity)).trans (le_of_eq (by ring))
    have s2 : ∑ e ∈ R, ∑ e' ∈ R.erase e, PrS G (insert e (insert e' K)) ≤ 1152 * z := by
      have two : ∀ e ∈ R, ∑ e' ∈ R.erase e, PrS G (insert e (insert e' K)) ≤ 96 * z := by
        intro e he
        have each : ∀ e' ∈ R.erase e, PrS G (insert e (insert e' K)) ≤ 2 * p ^ 2 := by
          intro e' he'
          obtain ⟨ne, he''⟩ := mem_erase.1 he'
          have c2 : (insert e (insert e' K)).card = 2 := by
            rw [k0, insert_empty]; exact card_pair (Ne.symm ne)
          have sub : insert e (insert e' K) ⊆ edges G := insert_subset (hR he) (insert_subset (hR he'') hK)
          refine (PrS_bounds s hE big sub (by rw [c2]; norm_num)).2.1.trans (le_of_eq ?_)
          rw [c2, ← jdef, hp]; ring
        refine (sum_le_card_nsmul _ _ _ each).trans ?_
        rw [nsmul_eq_mul]
        have c : ((R.erase e).card : ℝ) ≤ 12 := by exact_mod_cast card_erase_le.trans r12
        refine (mul_le_mul c (mul_le_mul_of_nonneg_left p2 zero_le_two) (by positivity) (by norm_num)).trans
          (le_of_eq ?_)
        rw [hz]; ring
      refine (sum_le_card_nsmul _ _ _ two).trans ?_
      rw [nsmul_eq_mul, ← hm]
      exact (mul_le_mul_of_nonneg_right mr (by positivity)).trans (le_of_eq (by ring))
    have sq : (m : ℝ) ^ 2 * p ^ 2 ≤ 576 * z := by
      refine (mul_le_mul (pow_le_pow_left₀ m0 mr 2) p2 (by positivity) (by positivity)).trans (le_of_eq ?_)
      rw [hz]; ring
    have err : |P - (1 - p) ^ m| ≤ (24 * Bc C + 1728) * z := by
      have a := abs_le.1 s1
      have l := lower; have u := upper
      rw [e0] at l u
      have bz : 0 ≤ Bc C * z := mul_nonneg B0 z0
      rw [abs_le]; constructor <;> linarith [a.1, a.2]
    have fin : |P - (1 - p) ^ m| ≤ η * (1 - p) ^ m := by
      refine err.trans ?_
      have E0 : 0 ≤ Ec C := by unfold Ec; linarith
      rw [eη]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left half (by positivity))
      rw [hz]; unfold Ec; ring
    have a := abs_le.1 fin
    have c0 : K.card = 0 := by rw [k0]; rfl
    rw [c0, pow_zero, div_one]
    constructor <;> linarith [a.1, a.2]
  · have eη : η = Ec C / (n : ℝ) := if_neg k0
    have cK : K.card ≤ 8 := k4.trans (by norm_num)
    set z := 1 / (n : ℝ) with hz
    have z0 : 0 ≤ z := by positivity
    have main := (PrS_bounds s hE big hK cK).2.2 mK
    rw [← jdef] at main
    have e5 : Bc C / (n : ℝ) = Bc C * z := by rw [hz]; ring
    rw [e5] at main
    have one : ∀ e ∈ R, j ^ K.card * PrS G (insert e K) ≤ 4 * z := by
      intro e he
      obtain ⟨sub, c⟩ := sub1 e he
      have a := (PrS_bounds s hE big sub (by omega)).2.1
      rw [c, ← jdef] at a
      refine (mul_le_mul_of_nonneg_left a kpos).trans ?_
      have e2 : j ^ K.card * (2 / j ^ (K.card + 1)) = 2 * p := by rw [hp, pow_succ]; field_simp
      rw [e2]
      refine (mul_le_mul_of_nonneg_left pN zero_le_two).trans (le_of_eq ?_)
      rw [hz]; ring
    have s1 : j ^ K.card * ∑ e ∈ R, PrS G (insert e K) ≤ 48 * z := by
      rw [mul_sum]
      refine (sum_le_card_nsmul _ _ _ one).trans ?_
      rw [nsmul_eq_mul, ← hm]
      exact (mul_le_mul_of_nonneg_right mr (by positivity)).trans (le_of_eq (by ring))
    have up : P ≤ PrS G K := by
      rw [hPrS]
      refine ex_mono fun σ _ => ?_
      simp only [hX]
      by_cases q : ∀ e ∈ K, σ e.1 = e.2
      · rw [if_pos q]; split_ifs <;> norm_num
      · rw [if_neg q, if_neg fun a => q a.1]
    have mz : (m : ℝ) * p ≤ 24 * z := mp.trans (le_of_eq (by rw [hz]; ring))
    have mp0 : 0 ≤ (m : ℝ) * p := mul_nonneg m0 p0
    have err2 : |j ^ K.card * P - (1 - p) ^ m| ≤ (Bc C + 72) * z := by
      have a := abs_le.1 main
      have l := mul_le_mul_of_nonneg_left lower kpos
      rw [mul_sub] at l
      have u := mul_le_mul_of_nonneg_left up kpos
      rw [abs_le]; constructor <;> linarith [a.1, a.2]
    have fin : |j ^ K.card * P - (1 - p) ^ m| ≤ η * (1 - p) ^ m := by
      refine err2.trans ?_
      have E0 : 0 ≤ Ec C := by unfold Ec; linarith
      rw [eη]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left half (by positivity))
      have e6 : Ec C / (n : ℝ) * (1 / 2) = (24 * Bc C + 1728) * z := by rw [hz]; unfold Ec; ring
      rw [e6]
      exact mul_le_mul_of_nonneg_right (by linarith) z0
    have a := abs_le.1 fin
    have jk : 0 < j ^ K.card := pow_pos j0 _
    constructor
    · rw [mul_div_assoc', div_le_iff₀ jk, mul_comm P]; linarith [a.1]
    · rw [mul_div_assoc', le_div_iff₀ jk, mul_comm P]; linarith [a.2]

/-! ## The ideal probabilities -/

/-- The ideal probability of the constraints of rows `≥ s`. -/
noncomputable def ideal (H : Finset (Cons n)) (s : ℕ) : ℝ :=
  ∏ c ∈ H.filter (fun c => s ≤ c.1), (∏ i ∈ Ico s c.1, (1 - 1 / ((n : ℝ) - i))) / ((n : ℝ) - c.1)

theorem ideal_step (H : Finset (Cons n)) (s : ℕ) :
    ideal H s = ideal H (s + 1) * ((1 - 1 / ((n : ℝ) - s)) ^ (H.filter fun c => s < c.1).card /
      ((n : ℝ) - s) ^ (H.filter fun c => c.1 = s).card) := by
  unfold ideal
  have split : H.filter (fun c => s ≤ c.1) = H.filter (fun c => s + 1 ≤ c.1) ∪ H.filter (fun c => c.1 = s) := by
    rw [← filter_or]; exact filter_congr fun c _ => by omega
  have dis : Disjoint (H.filter fun c => s + 1 ≤ c.1) (H.filter fun c => c.1 = s) :=
    disjoint_filter.2 fun c _ a b => by omega
  have lt : H.filter (fun c => s < c.1) = H.filter (fun c => s + 1 ≤ c.1) := filter_congr fun c _ => by omega
  rw [split, prod_union dis, lt]
  have a : ∏ c ∈ H.filter (fun c => s + 1 ≤ c.1), (∏ i ∈ Ico s c.1, (1 - 1 / ((n : ℝ) - i))) / ((n : ℝ) - c.1) =
      (∏ c ∈ H.filter (fun c => s + 1 ≤ c.1), (∏ i ∈ Ico (s + 1) c.1, (1 - 1 / ((n : ℝ) - i))) / ((n : ℝ) - c.1)) *
        (1 - 1 / ((n : ℝ) - s)) ^ (H.filter fun c => s + 1 ≤ c.1).card := by
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun c hc => ?_
    have : s < c.1 := by have := (mem_filter.1 hc).2; omega
    rw [prod_eq_prod_Ico_succ_bot this]; ring
  have b : ∏ c ∈ H.filter (fun c => c.1 = s), (∏ i ∈ Ico s c.1, (1 - 1 / ((n : ℝ) - i))) / ((n : ℝ) - c.1) =
      1 / ((n : ℝ) - s) ^ (H.filter fun c => c.1 = s).card := by
    rw [one_div, ← inv_pow, ← prod_const]
    refine prod_congr rfl fun c hc => ?_
    rw [(mem_filter.1 hc).2, Ico_self, prod_empty, one_div]
  rw [a, b]; ring

theorem ideal_zero {H : Finset (Cons n)} (hH : ∀ c ∈ H, c.1 < n) : ideal H 0 = 1 / (n : ℝ) ^ H.card := by
  unfold ideal
  rw [filter_true_of_mem fun c _ => Nat.zero_le _, one_div, ← inv_pow, ← prod_const]
  refine prod_congr rfl fun c hc => ?_
  have tele : ∀ m : ℕ, m < n → ∏ i ∈ Ico 0 m, (1 - 1 / ((n : ℝ) - i)) = ((n : ℝ) - m) / n := by
    intro m
    induction m with
    | zero =>
      intro h
      have : (0 : ℝ) < n := by exact_mod_cast h
      rw [Ico_self, prod_empty, Nat.cast_zero, sub_zero, div_self this.ne']
    | succ m ih =>
      intro h
      have c : (m : ℝ) + 1 < n := by exact_mod_cast h
      have n0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      rw [prod_Ico_succ_top (Nat.zero_le _), ih (by omega)]
      have d1 : (n : ℝ) - m ≠ 0 := by linarith
      have d2 : (n : ℝ) ≠ 0 := by linarith
      push_cast
      field_simp
      ring
  rw [tele _ (hH c hc)]
  have c1 : (c.1 : ℝ) < n := by exact_mod_cast hH c hc
  have c0 : (0 : ℝ) ≤ c.1 := Nat.cast_nonneg _
  have d1 : (n : ℝ) - c.1 ≠ 0 := by linarith
  have d2 : (n : ℝ) ≠ 0 := by linarith
  field_simp

theorem ideal_nonneg {H : Finset (Cons n)} (hH : ∀ c ∈ H, c.1 < n) (s : ℕ) : 0 ≤ ideal H s := by
  refine prod_nonneg fun c hc => ?_
  have hc' := hH c (mem_filter.1 hc).1
  have c1 : (c.1 : ℝ) < n := by exact_mod_cast hc'
  refine div_nonneg (prod_nonneg fun i hi => ?_) (by linarith)
  have : i + 1 < n := by have := (mem_Ico.1 hi).2; omega
  have : (i : ℝ) + 1 < n := by exact_mod_cast this
  have d : (0 : ℝ) < (n : ℝ) - i := by linarith
  rw [sub_nonneg, div_le_one d]; linarith

/-! ## The induction -/

/-- What is used about `n` and the number `T` of rows. -/
structure Ok (n T : ℕ) (C : ℝ) : Prop where
  small : 1000 * T ≤ n
  pos : 0 ≤ C
  big : 26 * Ec C ≤ n
  exp : ∀ h : List (Perm (Fin n)), Rect h → h.length ≤ T → Exp (hostG h) h.length C

theorem Ok.facts {T : ℕ} {C : ℝ} (w : Ok n T C) : 3456 ≤ Ec C ∧ (1000 : ℝ) ≤ n ∧ Bc C ≤ n ∧ (0 : ℝ) < n ∧ 1000 ≤ n := by
  have := w.pos
  have := w.big
  have e : 3456 ≤ Ec C := by unfold Ec Bc; linarith
  have h1 : (1000 : ℝ) ≤ n := by linarith
  refine ⟨e, h1, ?_, by linarith, by exact_mod_cast h1⟩
  unfold Ec at this e
  have : 0 ≤ Bc C := by unfold Bc; linarith
  linarith

theorem holds_next (c : Cons n) (h l : List (Perm (Fin n))) (a : Perm (Fin n)) (hc : c.1 = h.length) :
    Holds c (h ++ [a] ++ l) ↔ a c.2.1 = c.2.2 := by
  unfold Holds
  rw [row_append l (by simp [hc]), hc, row_last]

/-- **Lemma 6**, with explicit constant. -/
theorem abs_prH_sub_le {T : ℕ} {C : ℝ} (w : Ok n T C) {H : Finset (Cons n)} (hH : Compat H)
    (r12 : H.card ≤ 12) (per : ∀ i, (H.filter fun c => c.1 = i).card ≤ 4) (hT : ∀ c ∈ H, c.1 < T) :
    |(n : ℝ) ^ H.card * (qKern n).pr T (fun h => ∀ c ∈ H, Holds c h) - 1| ≤ 26 * Ec C / n := by
  classical
  obtain ⟨E1, hN, hB, hN0, large⟩ := w.facts
  have htN : 1000 * (T : ℝ) ≤ n := by exact_mod_cast w.small
  have big := w.big
  have small := w.small
  set E := Ec C with hEdef
  have E0 : 0 ≤ E := by linarith
  set η : ℕ → ℝ := fun i => if (H.filter fun c => c.1 = i) = ∅ then E / (n : ℝ) ^ 2 else E / (n : ℝ) with hη
  have η0 : ∀ i, 0 ≤ η i := fun i => by simp only [hη]; split_ifs <;> positivity
  have η1 : ∀ i, η i ≤ 1 / 2 := by
    intro i
    have a : E / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
    have b : E / (n : ℝ) ^ 2 ≤ E / n := div_le_div_of_nonneg_left E0 hN0 (le_self_pow₀ (by linarith) two_ne_zero)
    simp only [hη]; split_ifs <;> linarith
  have rounds : ∀ c ∈ H, c.1 < n := fun c hc => by have := hT c hc; omega
  set f : List (Perm (Fin n)) → ℝ := fun h => if ∀ c ∈ H, Holds c h then 1 else 0 with hf
  have induct : ∀ (m : ℕ) (h : List (Perm (Fin n))), h.length + m = T → Rect h →
      (∀ c ∈ H, c.1 < h.length → Holds c h) → (∀ c ∈ H, h.length ≤ c.1 → hostG h c.2.1 c.2.2) →
      (∏ i ∈ Ico h.length T, (1 - η i)) * ideal H h.length ≤ (qKern n).E m f h ∧
        (qKern n).E m f h ≤ (∏ i ∈ Ico h.length T, (1 + η i)) * ideal H h.length := by
    intro m
    induction m with
    | zero =>
      intro h hl _ past _
      have hl' : h.length = T := by omega
      have all : ∀ c ∈ H, Holds c h := fun c hc => past c hc (hl' ▸ hT c hc)
      have e : (qKern n).E 0 f h = 1 := by rw [Kern.E_zero (F := ℝ)]; exact if_pos all
      have i1 : ideal H h.length = 1 := by
        unfold ideal
        rw [filter_false_of_mem (fun c hc => by have := hT c hc; omega), prod_empty]
      rw [e, i1, hl', Ico_self]; simp
    | succ m ih =>
      intro h hl hh past future
      set k := h.length with hk
      have kT : k < T := by omega
      have sz : Sz n k := ⟨large, by omega⟩
      have ne := nextSet_nonempty hh (by omega)
      set FK := H.filter fun c => c.1 = k with hFK
      set FR := H.filter fun c => k < c.1 with hFR
      set K := FK.image Prod.snd with hK
      set R := FR.image Prod.snd with hR
      have injH : ∀ a ∈ H, ∀ b ∈ H, a.2 = b.2 → a = b := fun a ha b hb q => by
        by_contra ne
        obtain ⟨c1, c2⟩ := hH a ha b hb ne
        by_cases r : a.1 = b.1
        · exact (c1 r).1 (by rw [q])
        · exact c2 r q
      have cK : K.card = FK.card := card_image_of_injOn fun a ha b hb q =>
        injH a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 q
      have cR : R.card = FR.card := card_image_of_injOn fun a ha b hb q =>
        injH a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 q
      have inE : ∀ c ∈ H, k ≤ c.1 → c.2 ∈ edges (hostG h) := fun c hc q => mem_edges.2 (future c hc q)
      have subK : K ⊆ edges (hostG h) := fun e he => by
        obtain ⟨c, hc, rfl⟩ := mem_image.1 he
        exact inE c (mem_filter.1 hc).1 (mem_filter.1 hc).2.ge
      have subR : R ⊆ edges (hostG h) := fun e he => by
        obtain ⟨c, hc, rfl⟩ := mem_image.1 he
        exact inE c (mem_filter.1 hc).1 (mem_filter.1 hc).2.le
      have mK : Matched K := by
        intro e he e' he' ne'
        obtain ⟨c, hc, rfl⟩ := mem_image.1 he
        obtain ⟨c', hc', rfl⟩ := mem_image.1 he'
        have q := mem_filter.1 hc
        have q' := mem_filter.1 hc'
        exact (hH c q.1 c' q'.1 fun a => ne' (a ▸ rfl)).1 (q.2.trans q'.2.symm)
      have dis : Disjoint K R := by
        rw [disjoint_left]
        intro e he he'
        obtain ⟨c, hc, rfl⟩ := mem_image.1 he
        obtain ⟨c', hc', q⟩ := mem_image.1 he'
        have a := mem_filter.1 hc
        have b := mem_filter.1 hc'
        have := injH c' b.1 c a.1 q
        rw [this] at b; omega
      have os := one_step sz ne (w.exp h hh (by omega)) hB subK subR mK dis (cK ▸ per k)
        (cR ▸ (card_filter_le _ _).trans r12)
      have ηk : (if K = ∅ then E / (n : ℝ) ^ 2 else E / (n : ℝ)) = η k := by
        simp only [hη, hK, image_eq_empty, hFK]
      simp only at os
      rw [← hEdef, ηk, cK, cR] at os
      set A : Perm (Fin n) → Prop := fun a => (∀ e ∈ K, a e.1 = e.2) ∧ (∀ e ∈ R, a e.1 ≠ e.2) with hA
      set V := ideal H (k + 1) with hV
      have V0 : 0 ≤ V := ideal_nonneg rounds _
      set lo := ∏ i ∈ Ico (k + 1) T, (1 - η i) with hlo
      set hi := ∏ i ∈ Ico (k + 1) T, (1 + η i) with hhi
      have lo0 : 0 ≤ lo := prod_nonneg fun i _ => by have := η1 i; linarith
      have hi0 : 0 ≤ hi := prod_nonneg fun i _ => by have := η0 i; linarith
      have step : ∀ a ∈ nextSet h, lo * V * (if A a then 1 else 0) ≤ (qKern n).E m f (h ++ [a]) ∧
          (qKern n).E m f (h ++ [a]) ≤ hi * V * (if A a then 1 else 0) := by
        intro a ha
        have sa := rect_snoc hh ha
        have len : (h ++ [a]).length = k + 1 := by simp [hk]
        by_cases q : A a
        swap
        · have z : (qKern n).E m f (h ++ [a]) = 0 := by
            refine (E_congr_rect (T := T) (by omega) (g := fun _ => (0 : ℝ)) m (h ++ [a]) sa (by rw [len]; omega)
              fun l hl' sl => ?_).trans ((qKern n).E_const m (0 : ℝ) _)
            refine if_neg fun all => q ⟨fun e he => ?_, fun e he bad => ?_⟩
            · obtain ⟨c, hc, rfl⟩ := mem_image.1 he
              have m := mem_filter.1 hc
              exact (holds_next c h l a m.2).1 (all c m.1)
            · obtain ⟨c, hc, rfl⟩ := mem_image.1 he
              have m := mem_filter.1 hc
              have hc1 := hT c m.1
              have h1 : row (h ++ [a] ++ l) c.1 c.2.1 = c.2.2 := all c m.1
              have lt : c.1 < (h ++ [a] ++ l).length := by rw [List.length_append, len, hl']; omega
              have rk : row (h ++ [a] ++ l) k = a := by
                rw [row_append l (by rw [len]; omega), hk, row_last]
              exact row_ne sl (lt_trans m.2 lt) lt m.2.ne c.2.1 (by rw [rk, h1]; exact bad)
          rw [z, if_neg q, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
        rw [if_pos q, mul_one, mul_one]
        have := ih (h ++ [a]) (by rw [len]; omega) sa (fun c hc lt => ?_) (fun c hc le => ?_)
        · rwa [len] at this
        · rw [len] at lt
          rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt' | eq
          · have := past c hc lt'
            unfold Holds at this ⊢
            rwa [row_append _ lt']
          · have := (holds_next c h [] a eq).2 (q.1 c.2 (mem_image_of_mem _ (mem_filter.2 ⟨hc, eq⟩)))
            rwa [List.append_nil] at this
        · rw [len] at le
          exact (hostG_snoc h a _ _).2 ⟨future c hc (by omega),
            q.2 c.2 (mem_image_of_mem _ (mem_filter.2 ⟨hc, by omega⟩))⟩
      have Pe : (qKern n).E (m + 1) f h = ex (hostG h) (fun a => (qKern n).E m f (h ++ [a])) := by
        change (qKern n).mean (fun a => (qKern n).E m f (h ++ [a])) h = _
        rw [mean_ex ne]
      have prA : ex (hostG h) (fun a => if A a then (1 : ℝ) else 0) =
          ex (hostG h) (fun σ => if (∀ e ∈ K, σ e.1 = e.2) ∧ (∀ e ∈ R, σ e.1 ≠ e.2) then 1 else 0) :=
        ex_congr fun σ _ => if_congr Iff.rfl rfl rfl
      rw [← prA] at os
      set PA := ex (hostG h) (fun a => if A a then (1 : ℝ) else 0) with hPA
      set F := (1 - 1 / ((n : ℝ) - k)) ^ FR.card / ((n : ℝ) - k) ^ FK.card with hF
      have low : lo * V * PA ≤ (qKern n).E (m + 1) f h := by
        rw [Pe, hPA, ← ex_const_mul]
        exact ex_mono fun a ha => (step a ha).1
      have up : (qKern n).E (m + 1) f h ≤ hi * V * PA := by
        rw [Pe, hPA, ← ex_const_mul]
        exact ex_mono fun a ha => (step a ha).2
      have id : ideal H k = V * F := ideal_step H k
      constructor
      · rw [prod_eq_prod_Ico_succ_bot kT, ← hlo, id]
        refine le_trans (le_of_eq (by ring)) (le_trans (mul_le_mul_of_nonneg_left os.1 (mul_nonneg lo0 V0)) low)
      · rw [prod_eq_prod_Ico_succ_bot kT, ← hhi, id]
        refine le_trans up (le_trans (mul_le_mul_of_nonneg_left os.2 (mul_nonneg hi0 V0)) (le_of_eq (by ring)))
  have base := induct T [] (by simp) rect_nil (fun c _ q => by simp at q) (fun c hc _ => by
    intro σ hσ; simp at hσ)
  rw [List.length_nil] at base
  have pr : (qKern n).pr T (fun h => ∀ c ∈ H, Holds c h) = (qKern n).E T f [] := by
    unfold Kern.pr
    congr 1
    funext h
    simp only [hf]
    split_ifs <;> rfl
  rw [← pr, ideal_zero rounds] at base
  -- the sum of the errors
  have sumη : ∑ i ∈ Ico 0 T, η i ≤ 13 * E / n := by
    have each : ∀ i ∈ Ico 0 T, η i ≤ E / (n : ℝ) ^ 2 + ∑ c ∈ H, (if c.1 = i then E / (n : ℝ) else 0) := by
      intro i _
      have z : ∀ c ∈ H, (0 : ℝ) ≤ if c.1 = i then E / (n : ℝ) else 0 := fun c _ => by split_ifs <;> positivity
      simp only [hη]
      split_ifs with q
      · exact le_add_of_nonneg_right (sum_nonneg z)
      · obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.2 q
        have m := mem_filter.1 hc
        refine le_add_of_nonneg_of_le (by positivity) ?_
        exact le_trans (by rw [if_pos m.2]) (single_le_sum z m.1)
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, sum_comm]
    have one : ∀ c ∈ H, ∑ i ∈ Ico 0 T, (if c.1 = i then E / (n : ℝ) else 0) ≤ E / n := by
      intro c _
      rw [sum_ite_eq]
      split_ifs
      · exact le_rfl
      · positivity
    have second := sum_le_card_nsmul _ _ _ one
    rw [nsmul_eq_mul] at second
    have c12 : (H.card : ℝ) ≤ 12 := by exact_mod_cast r12
    have a : (T : ℝ) * (E / (n : ℝ) ^ 2) ≤ E / n := by
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hN0 2) hN0, sq]
      have := mul_le_mul_of_nonneg_right (show (T : ℝ) ≤ n by linarith) (mul_nonneg E0 hN0.le)
      nlinarith
    have b : (H.card : ℝ) * (E / n) ≤ 12 * (E / n) := mul_le_mul_of_nonneg_right c12 (by positivity)
    have e : 13 * E / (n : ℝ) = E / n + 12 * (E / n) := by ring
    linarith
  set S := ∑ i ∈ Ico 0 T, η i with hS
  have S0 : 0 ≤ S := sum_nonneg fun i _ => η0 i
  have Ssmall : S ≤ 1 := by
    refine sumη.trans ?_
    rw [div_le_one hN0]; linarith
  have hiS : ∏ i ∈ Ico 0 T, (1 + η i) ≤ 1 + 2 * S := by
    have a : ∏ i ∈ Ico 0 T, (1 + η i) ≤ Real.exp S := by
      rw [hS, Real.exp_sum]
      exact prod_le_prod₀ (fun i _ => by have := η0 i; linarith) fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _
    refine a.trans ?_
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := S) (by rw [abs_of_nonneg S0]; exact Ssmall))).2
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
  have pw : (0 : ℝ) < (n : ℝ) ^ H.card := pow_pos hN0 _
  have q1 := mul_le_mul_of_nonneg_left base.1 pw.le
  have q2 := mul_le_mul_of_nonneg_left base.2 pw.le
  have sc : ∀ x : ℝ, (n : ℝ) ^ H.card * (x * (1 / (n : ℝ) ^ H.card)) = x := fun x => by field_simp
  rw [sc] at q1 q2
  have e : 26 * E / (n : ℝ) = 2 * (13 * E / n) := by ring
  rw [e, abs_le]
  constructor <;> linarith

/-- Proof of `StepColoured`. -/
theorem stepColoured : StepColoured := by
  rintro ⟨C, n₀, hE⟩
  set C' := max C 0 with hC'
  obtain ⟨n₁, h1⟩ := exists_nat_ge (26 * Ec C')
  refine ⟨26 * Ec C', max n₀ n₁, fun n hn T hT H hH r12 per lt => ?_⟩
  have big : 26 * Ec C' ≤ n := h1.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  refine abs_prH_sub_le ⟨hT, le_max_right _ _, big, fun h hh hl => ?_⟩ hH r12 per lt
  have E := hE n ((le_max_left _ _).trans hn) (hostG h) h.length (isHost_of_rect hh) (by omega)
  refine ⟨le_max_right _ _, fun S hS m c => ?_, fun S hS m c R r1 r2 hR => ?_⟩
  · exact (E S hS m c).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact ((E S hS m c).2 R r1 r2 hR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (by linarith) (sq_nonneg _)))

end Intercalates.Coloured
