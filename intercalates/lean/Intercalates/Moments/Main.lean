module

public import Intercalates.Process
public import Schedules.Tools

@[expose] public section

/-!
# Lemmas 3 and 4 (`StepMoments`, `StepVariance`)

Centred moments of the edge indicators of a uniform perfect matching of the host, from the expansion of lemma 2, and
the variance of a linear statistic. An edge is a
pair `(column, symbol)`, so that two edges are disjoint as soon as two coordinates differ.
-/

namespace Intercalates.Moments

open Finset Equiv
open Schedules (alt_sum_zero)

variable {n t : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]

theorem apart_symm {e f : Fin n × Fin n} (h : Apart e f) : Apart f e := ⟨h.1.symm, h.2.symm⟩

/-! ## The coefficient as a sum over pairs -/

/-- The contribution of a pair of edges to the coefficient. -/
noncomputable def pairW (G : Fin n → Fin n → Prop) [DecidableRel G] (q : ℝ) (a b : Fin n × Fin n) : ℝ :=
  (1 + q) / 2 - if ¬G a.1 b.2 then 1 else 0

theorem coef_eq (q : ℝ) (S : Finset (Fin n × Fin n)) : coef G q S = ∑ a ∈ S, ∑ b ∈ S.erase a, pairW G q a b := by
  have e2 : (eF G S : ℝ) = ∑ a ∈ S, ∑ b ∈ S.erase a, if ¬G a.1 b.2 then (1 : ℝ) else 0 := by
    unfold eF
    rw [card_filter, Nat.cast_sum, sum_product]
    refine sum_congr rfl fun a ha => ?_
    rw [← add_sum_erase S _ ha]
    have : ¬((a, a) : (Fin n × Fin n) × Fin n × Fin n).1 ≠ (a, a).2 := fun h => h rfl
    rw [if_neg fun h => this h.1, Nat.cast_zero, zero_add]
    refine sum_congr rfl fun b hb => ?_
    have ne : a ≠ b := (mem_erase.1 hb).1.symm
    simp [ne]
  have c1 : ∑ a ∈ S, ∑ b ∈ S.erase a, (1 + q) / 2 = (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 * (1 + q) := by
    have : ∀ a ∈ S, ∑ b ∈ S.erase a, (1 + q) / 2 = ((S.card : ℝ) - 1) * ((1 + q) / 2) := by
      intro a ha
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem ha, Nat.cast_sub (card_pos.2 ⟨a, ha⟩), Nat.cast_one]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
  unfold coef pairW
  simp only [sum_sub_distrib]
  rw [c1, e2]

theorem abs_coef_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {S : Finset (Fin n × Fin n)} (h8 : S.card ≤ 8) :
    |coef G q S| ≤ 64 := by
  have each : ∀ a b : Fin n × Fin n, |pairW G q a b| ≤ 1 := by
    intro a b
    unfold pairW
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have inner : ∀ a ∈ S, |∑ b ∈ S.erase a, pairW G q a b| ≤ 8 := by
    intro a _
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun b _ => each a b).trans ?_)
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast (card_erase_le).trans h8
  rw [coef_eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 8 inner).trans ?_)
  rw [nsmul_eq_mul]
  have : (S.card : ℝ) ≤ 8 := by exact_mod_cast h8
  linarith

theorem PrS_of_not_matched {S : Finset (Fin n × Fin n)} (h : ¬Matched S) : PrS G S = 0 := by
  unfold PrS ex
  rw [sum_eq_zero, zero_div]
  intro σ _
  rw [if_neg]
  intro all
  refine h fun e he f hf ne => ?_
  have se := all e he
  have sf := all f hf
  exact ⟨fun q => ne (Prod.ext q (by rw [← se, ← sf, q])),
    fun q => ne (Prod.ext (σ.injective (by rw [se, sf, q])) q)⟩

/-! ## Alternating sums -/

theorem prod_me (j : ℝ) (H : Finset (Fin n × Fin n)) (σ : Perm (Fin n)) :
    ∏ e ∈ H, me j e σ = ∑ S ∈ H.powerset, (-(1 / j)) ^ (H \ S).card * if ∀ e ∈ S, σ e.1 = e.2 then 1 else 0 := by
  have e1 : ∀ e : Fin n × Fin n, me j e σ = (if σ e.1 = e.2 then (1 : ℝ) else 0) + -(1 / j) := fun e => by
    unfold me; ring
  simp only [e1, prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const, mul_comm, prod_boole]
  congr

theorem ex_prod_me (j : ℝ) (H : Finset (Fin n × Fin n)) :
    ex G (fun σ => ∏ e ∈ H, me j e σ) = ∑ S ∈ H.powerset, (-(1 / j)) ^ (H \ S).card * PrS G S := by
  unfold PrS ex
  simp only [prod_me]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, mul_div_assoc]

theorem matched_insert {H I S : Finset (Fin n × Fin n)} (hI : Isolated H I) {i : Fin n × Fin n} (hi : i ∈ I)
    (hS : S ⊆ H.erase i) : Matched (insert i S) ↔ Matched S := by
  constructor
  · exact fun h e he f hf ne => h e (mem_insert_of_mem he) f (mem_insert_of_mem hf) ne
  · intro h e he f hf ne
    rcases mem_insert.1 he with q | q
    · rcases mem_insert.1 hf with r | r
      · exact absurd (q.trans r.symm) ne
      · rw [q]
        exact hI.2 i hi f (mem_of_mem_erase (hS r)) (mem_erase.1 (hS r)).1
    · rcases mem_insert.1 hf with r | r
      · rw [r]
        exact apart_symm (hI.2 i hi e (mem_of_mem_erase (hS q)) (mem_erase.1 (hS q)).1)
      · exact h e q f r ne

theorem alt_matched {H I : Finset (Fin n × Fin n)} (hI : Isolated H I) (ne : I.Nonempty) :
    ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * (if Matched S then 1 else 0) = 0 := by
  obtain ⟨i, hi⟩ := ne
  exact alt_sum_zero (hI.1 hi) _ fun S hS => if_congr (matched_insert hI hi hS) rfl rfl

theorem alt_coef {H I : Finset (Fin n × Fin n)} (hI : Isolated H I) (h3 : 3 ≤ I.card) (q : ℝ) :
    ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * ((if Matched S then 1 else 0) * coef G q S) = 0 := by
  have e : ∀ S ∈ H.powerset, coef G q S =
      ∑ a ∈ H, ∑ b ∈ H.erase a, if a ∈ S ∧ b ∈ S then pairW G q a b else 0 := by
    intro S hS
    have sub := mem_powerset.1 hS
    rw [coef_eq, ← sum_subset sub (fun a _ na => sum_eq_zero fun b _ => if_neg fun q' => na q'.1)]
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_subset (erase_subset_erase a sub) (fun b hb nb => if_neg fun q' => nb
      (mem_erase.2 ⟨(mem_erase.1 hb).1, q'.2⟩))]
    exact sum_congr rfl fun b hb => (if_pos ⟨ha, mem_of_mem_erase hb⟩).symm
  have e' : ∀ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * ((if Matched S then 1 else 0) * coef G q S) =
      ∑ a ∈ H, ∑ b ∈ H.erase a, (-1 : ℝ) ^ (H \ S).card *
        ((if Matched S then 1 else 0) * if a ∈ S ∧ b ∈ S then pairW G q a b else 0) := by
    intro S hS
    rw [e S hS]
    simp only [mul_sum]
  rw [sum_congr rfl e', sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  have : (I \ {a, b}).Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff {a, b} I
    have : ({a, b} : Finset (Fin n × Fin n)).card ≤ 2 := card_le_two
    omega
  obtain ⟨i, hi⟩ := this
  obtain ⟨hiI, hiab⟩ := mem_sdiff.1 hi
  rw [mem_insert, mem_singleton, not_or] at hiab
  refine alt_sum_zero (hI.1 hiI) _ fun S hS => ?_
  have m1 : (a ∈ insert i S) ↔ a ∈ S := by rw [mem_insert]; exact or_iff_right (Ne.symm hiab.1)
  have m2 : (b ∈ insert i S) ↔ b ∈ S := by rw [mem_insert]; exact or_iff_right (Ne.symm hiab.2)
  rw [if_congr (matched_insert hI hiI hS) rfl rfl, if_congr (and_congr m1 m2) rfl rfl]

/-! ## Lemma 3, distinct edges -/

/-- The sizes. -/
structure Sz (n t : ℕ) : Prop where
  large : 1000 ≤ n
  small : 1000 * t ≤ n

theorem Sz.facts (s : Sz n t) : (1000 : ℝ) ≤ n ∧ 1000 * (t : ℝ) ≤ n ∧ (0 : ℝ) < n ∧ (0 : ℝ) < (n : ℝ) - t ∧
    998 / 1000 * (n : ℝ) ≤ (n : ℝ) - t := by
  have h1 : (1000 : ℝ) ≤ n := by exact_mod_cast s.large
  have h2 : 1000 * (t : ℝ) ≤ n := by exact_mod_cast s.small
  refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> linarith

/-- What lemma 2 gives for one host. -/
structure Exp (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  one : ∀ S ⊆ edges G, Matched S → S.card ≤ 8 →
    |((n : ℝ) - t) ^ S.card * PrS G S - 1 - coef G 0 S / ((n : ℝ) - t)| ≤ C * (((t : ℝ) + 1) / (n : ℝ) ^ 2)
  two : ∀ S ⊆ edges G, Matched S → S.card ≤ 8 → ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R →
    |((n : ℝ) - t) ^ S.card * PrS G S - 1 - coef G ((t : ℝ) / n) S / ((n : ℝ) - t)| ≤ C * (R / (n : ℝ) ^ 2)

theorem j_pow_le (s : Sz n t) {r : ℕ} (hr : r ≤ 8) : 1 / ((n : ℝ) - t) ^ r ≤ 2 / (n : ℝ) ^ r := by
  obtain ⟨-, -, hN0, j0, jN⟩ := s.facts
  rw [div_le_div_iff₀ (pow_pos j0 r) (pow_pos hN0 r), one_mul]
  have a := pow_le_pow_left₀ (by positivity) jN r
  rw [mul_pow] at a
  have b : (1 : ℝ) / 2 ≤ (998 / 1000) ^ r :=
    le_trans (by norm_num) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)
  have := mul_le_mul_of_nonneg_right b (pow_nonneg hN0.le r)
  linarith

/-- The reduction of the alternating sum to a bound on the terms. -/
theorem abs_alt_le {H : Finset (Fin n × Fin n)} (h8 : H.card ≤ 8) (f : Finset (Fin n × Fin n) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ S ⊆ H, |f S| ≤ B) :
    |∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * f S| ≤ 256 * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun S hS => ?_).trans ?_)
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hf S (mem_powerset.1 hS)
  · rw [nsmul_eq_mul, card_powerset]
    have : (2 : ℝ) ^ H.card ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) h8
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hB

/-- The constant of lemma 3 for distinct edges. -/
def K0 (C : ℝ) : ℝ := 512 * (128 + C)

theorem abs_ex_prod_me_le (s : Sz n t) {C : ℝ} (hE : Exp G t C) {H I : Finset (Fin n × Fin n)}
    (hH : H ⊆ edges G) (h8 : H.card ≤ 8) (hI : Isolated H I) :
    |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ)| ≤ K0 C / (n : ℝ) ^ H.card ∧
      (I.Nonempty → |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ)| ≤ K0 C / (n : ℝ) ^ (H.card + 1)) ∧
      (3 ≤ I.card → ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R →
        |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ)| ≤ K0 C * R / (n : ℝ) ^ (H.card + 2)) := by
  obtain ⟨hN, htN, hN0, j0, jN⟩ := s.facts
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have C0 := hE.pos
  set j := (n : ℝ) - t with hj
  have small : ∀ S ⊆ H, S.card ≤ 8 := fun S hS => (card_le_card hS).trans h8
  set g : Finset (Fin n × Fin n) → ℝ := fun S => j ^ S.card * PrS G S with hg
  have main : ex G (fun σ => ∏ e ∈ H, me j e σ) =
      (1 / j ^ H.card) * ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * g S := by
    rw [ex_prod_me, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have sub := mem_powerset.1 hS
    have c : (H \ S).card + S.card = H.card := card_sdiff_add_card_eq_card sub
    have jne := j0.ne'
    simp only [hg]
    rw [← c, pow_add, neg_pow (1 / j), div_pow, one_pow]
    field_simp
  have bnd : ∀ B : ℝ, 0 ≤ B → |∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * g S| ≤ B →
      |ex G (fun σ => ∏ e ∈ H, me j e σ)| ≤ 2 * B / (n : ℝ) ^ H.card := by
    intro B hB hs
    rw [main, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul (j_pow_le s h8) hs (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  -- the decomposition of each term
  have dec : ∀ (q : ℝ), ∀ S : Finset (Fin n × Fin n),
      g S = (if Matched S then 1 else 0) + (if Matched S then 1 else 0) * coef G q S / j +
      (if Matched S then j ^ S.card * PrS G S - 1 - coef G q S / j else 0) := by
    intro q S
    simp only [hg]
    by_cases m : Matched S
    · simp only [if_pos m]; ring
    · rw [PrS_of_not_matched m]; simp [if_neg m]
  have ca : ∀ S ⊆ H, |coef G 0 S / j| ≤ 128 / n := by
    intro S sub
    rw [abs_div, abs_of_pos j0, div_le_div_iff₀ j0 hN0]
    have := mul_le_mul_of_nonneg_right (abs_coef_le (G := G) (q := 0) le_rfl zero_le_one (small S sub)) hN0.le
    linarith
  have eps : ∀ S ⊆ H, |if Matched S then j ^ S.card * PrS G S - 1 - coef G 0 S / j else 0| ≤ C / n := by
    intro S sub
    split_ifs with m
    · refine (hE.one S (sub.trans hH) m (small S sub)).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hN0 2) hN0, sq]
      have := mul_le_mul_of_nonneg_left (show (t : ℝ) + 1 ≤ n by linarith) C0
      nlinarith
    · rw [abs_zero]; positivity
  refine ⟨?_, fun ne => ?_, fun h3 R hR1 hRN hR => ?_⟩
  · have each : ∀ S ⊆ H, |g S| ≤ 2 + C := by
      intro S sub
      rw [dec 0 S]
      have e1 := eps S sub
      have c1 := ca S sub
      have w1 : (128 : ℝ) / n ≤ 1 := by rw [div_le_one hN0]; linarith
      have w2 : C / n ≤ C := div_le_self C0 (by linarith)
      have i1 : |(if Matched S then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      have i2 : |(if Matched S then (1 : ℝ) else 0) * coef G 0 S / j| ≤ 1 := by
        split_ifs
        · rw [one_mul]; exact c1.trans w1
        · rw [zero_mul, zero_div, abs_zero]; norm_num
      refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add i1 i2))
        (e1.trans w2)) (by linarith))
    refine (bnd (256 * (2 + C)) (by positivity) (abs_alt_le h8 g (by positivity) each)).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold K0; linarith
  · have split : ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * g S =
        ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * ((if Matched S then 1 else 0) * coef G 0 S / j +
          (if Matched S then j ^ S.card * PrS G S - 1 - coef G 0 S / j else 0)) := by
      have z := alt_matched hI ne
      rw [← sub_eq_zero, ← sum_sub_distrib]
      refine Eq.trans (sum_congr rfl fun S _ => ?_) z
      rw [dec 0 S]; ring
    have each : ∀ S ⊆ H, |(if Matched S then 1 else 0) * coef G 0 S / j +
        (if Matched S then j ^ S.card * PrS G S - 1 - coef G 0 S / j else 0)| ≤ (128 + C) / n := by
      intro S sub
      rw [add_div]
      refine (abs_add_le _ _).trans (add_le_add ?_ (eps S sub))
      split_ifs
      · rw [one_mul]; exact ca S sub
      · rw [zero_mul, zero_div, abs_zero]; positivity
    have := bnd (256 * ((128 + C) / n)) (by positivity) (split ▸ abs_alt_le h8 _ (by positivity) each)
    refine this.trans (le_of_eq ?_)
    unfold K0
    rw [pow_succ]; field_simp; ring
  · set q := (t : ℝ) / n with hq
    have ne : I.Nonempty := card_pos.1 (by omega)
    have split : ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * g S =
        ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card *
          (if Matched S then j ^ S.card * PrS G S - 1 - coef G q S / j else 0) := by
      have z1 := alt_matched hI ne
      have z2 := alt_coef (G := G) hI h3 q
      have : ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * g S =
          (∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * (if Matched S then 1 else 0)) +
          (∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * ((if Matched S then 1 else 0) * coef G q S)) / j +
          ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card *
            (if Matched S then j ^ S.card * PrS G S - 1 - coef G q S / j else 0) := by
        rw [sum_div, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun S _ => ?_
        rw [dec q S]; ring
      rw [this, z1, z2, zero_div, add_zero, zero_add]
    have R0 : (0 : ℝ) ≤ R := by linarith
    have each : ∀ S ⊆ H, |if Matched S then j ^ S.card * PrS G S - 1 - coef G q S / j else 0| ≤
        C * (R / (n : ℝ) ^ 2) := by
      intro S sub
      split_ifs with m
      · exact hE.two S (sub.trans hH) m (small S sub) R hR1 hRN hR
      · rw [abs_zero]; positivity
    have := bnd (256 * (C * (R / (n : ℝ) ^ 2))) (by positivity) (split ▸ abs_alt_le h8 _ (by positivity) each)
    refine this.trans ?_
    have e : 2 * (256 * (C * (R / (n : ℝ) ^ 2))) / (n : ℝ) ^ H.card = 512 * C * R / (n : ℝ) ^ (H.card + 2) := by
      rw [pow_add]; field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ R0) (by positivity)
    unfold K0; linarith

/-! ## Multiplicities -/

/-- `x^k = a x + b` for a centred indicator `x`. -/
theorem me_pow (j : ℝ) (e : Fin n × Fin n) (σ : Perm (Fin n)) (k : ℕ) :
    me j e σ ^ k = ((1 - 1 / j) ^ k - (-(1 / j)) ^ k) * me j e σ +
      ((1 / j) * (1 - 1 / j) ^ k + (1 - 1 / j) * (-(1 / j)) ^ k) := by
  unfold me
  split_ifs
  · ring
  · rw [zero_sub]; ring

theorem abs_ex_prod_pow_le (s : Sz n t) {C : ℝ} (hE : Exp G t C) {H I : Finset (Fin n × Fin n)}
    (hH : H ⊆ edges G) (h8 : H.card ≤ 8) (hI : Isolated H I) (k : Fin n × Fin n → ℕ) (hk : ∀ e ∈ H, 1 ≤ k e)
    (hkI : ∀ e ∈ I, k e = 1) :
    |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ 500000000 * K0 C / (n : ℝ) ^ H.card ∧
      (I.Nonempty → |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤
        500000000 * K0 C / (n : ℝ) ^ (H.card + 1)) ∧
      (3 ≤ I.card → ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R →
        |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤
          500000000 * K0 C * R / (n : ℝ) ^ (H.card + 2)) := by
  obtain ⟨hN, htN, hN0, j0, jN⟩ := s.facts
  have K0' : 0 ≤ K0 C := by have := hE.pos; unfold K0; positivity
  set j := (n : ℝ) - t with hj
  set p := 1 / j with hp
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 / 2 := by rw [hp, div_le_div_iff₀ j0 (by norm_num)]; linarith
  have pN : p ≤ 3 / 2 / n := by rw [hp, div_le_div_iff₀ j0 hN0]; linarith
  set a : Fin n × Fin n → ℝ := fun e => (1 - p) ^ k e - (-p) ^ k e with ha
  set b : Fin n × Fin n → ℝ := fun e => p * (1 - p) ^ k e + (1 - p) * (-p) ^ k e with hb
  have q0 : 0 ≤ 1 - p := by linarith
  have q1 : 1 - p ≤ 1 := by linarith
  have pk : ∀ e ∈ H, p ^ k e ≤ p := fun e he => by
    have := pow_le_pow_of_le_one p0 (p1.trans (by norm_num)) (hk e he)
    rwa [pow_one] at this
  have abound : ∀ e ∈ H, |a e| ≤ 2 := by
    intro e he
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_pow, abs_neg, abs_of_nonneg q0, abs_of_nonneg p0]
    have := pow_le_one₀ (n := k e) q0 q1
    have := pk e he
    linarith
  have bbound : ∀ e ∈ H, |b e| ≤ 3 / n := by
    intro e he
    have h1 : |b e| ≤ p + p := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow, abs_of_nonneg q0, abs_of_nonneg p0]
        exact mul_le_of_le_one_right p0 (pow_le_one₀ q0 q1)
      · rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg q0, abs_of_nonneg p0]
        exact (mul_le_of_le_one_left (pow_nonneg p0 _) q1).trans (pk e he)
    have e2 : (3 : ℝ) / n = 3 / 2 / n + 3 / 2 / n := by ring
    rw [e2]; linarith
  have bzero : ∀ e ∈ I, b e = 0 := by
    intro e he
    simp only [hb, hkI e he, pow_one]; ring
  have expand : ex G (fun σ => ∏ e ∈ H, me j e σ ^ k e) =
      ∑ T ∈ H.powerset, (∏ e ∈ T, a e) * (∏ e ∈ H \ T, b e) * ex G (fun σ => ∏ e ∈ T, me j e σ) := by
    have e1 : ∀ σ : Perm (Fin n), ∏ e ∈ H, me j e σ ^ k e =
        ∑ T ∈ H.powerset, ((∏ e ∈ T, a e) * (∏ e ∈ H \ T, b e)) * ∏ e ∈ T, me j e σ := by
      intro σ
      have : ∀ e ∈ H, me j e σ ^ k e = a e * me j e σ + b e := fun e _ => me_pow j e σ (k e)
      rw [prod_congr rfl this, prod_add]
      refine sum_congr rfl fun T _ => ?_
      rw [prod_mul_distrib]; ring
    rw [ex_congr (fun σ _ => e1 σ), ex_sum]
    exact sum_congr rfl fun T _ => ex_const_mul _ _
  -- only the sets `T` containing `I` contribute
  have key : ∀ (β : ℕ) (K : ℝ), 0 ≤ K → (∀ T ⊆ H, I ⊆ T →
      |ex G (fun σ => ∏ e ∈ T, me j e σ)| ≤ K / (n : ℝ) ^ (T.card + β)) →
      |ex G (fun σ => ∏ e ∈ H, me j e σ ^ k e)| ≤ 500000000 * K / (n : ℝ) ^ (H.card + β) := by
    intro β K K0 hT
    have each : ∀ T ∈ H.powerset, |(∏ e ∈ T, a e) * (∏ e ∈ H \ T, b e) * ex G (fun σ => ∏ e ∈ T, me j e σ)| ≤
        1679616 * K / (n : ℝ) ^ (H.card + β) := by
      intro T hT'
      have sub := mem_powerset.1 hT'
      by_cases IT : I ⊆ T
      swap
      · obtain ⟨i, hi, ni⟩ := not_subset.1 IT
        rw [prod_eq_zero (mem_sdiff.2 ⟨hI.1 hi, ni⟩) (bzero i hi), mul_zero, zero_mul, abs_zero]
        positivity
      have c : (H \ T).card + T.card = H.card := card_sdiff_add_card_eq_card sub
      have A : |∏ e ∈ T, a e| ≤ 2 ^ T.card := by
        rw [abs_prod]
        exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e he => abound e (sub he)).trans (le_of_eq (prod_const 2))
      have B : |∏ e ∈ H \ T, b e| ≤ (3 / n) ^ (H \ T).card := by
        rw [abs_prod]
        exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e he => bbound e (mem_sdiff.1 he).1).trans
          (le_of_eq (prod_const _))
      rw [abs_mul, abs_mul]
      refine (mul_le_mul (mul_le_mul A B (abs_nonneg _) (by positivity)) (hT T sub IT) (abs_nonneg _)
        (by positivity)).trans ?_
      have e : (2 : ℝ) ^ T.card * (3 / n) ^ (H \ T).card * (K / (n : ℝ) ^ (T.card + β)) =
          (2 ^ T.card * 3 ^ (H \ T).card) * K / (n : ℝ) ^ (H.card + β) := by
        rw [← c, div_pow, show (H \ T).card + T.card + β = (H \ T).card + (T.card + β) by ring,
          pow_add (n : ℝ) (H \ T).card]
        field_simp
      rw [e]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ K0) (by positivity)
      have t1 : (2 : ℝ) ^ T.card ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) ((card_le_card sub).trans h8)
      have t2 : (3 : ℝ) ^ (H \ T).card ≤ 3 ^ 8 :=
        pow_le_pow_right₀ (by norm_num) ((card_le_card sdiff_subset).trans h8)
      exact (mul_le_mul t1 t2 (by positivity) (by positivity)).trans (by norm_num)
    rw [expand]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
    rw [nsmul_eq_mul, card_powerset]
    have c : ((2 ^ H.card : ℕ) : ℝ) ≤ 256 := by
      have : (2 : ℕ) ^ H.card ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h8
      exact_mod_cast this
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have iso : ∀ T ⊆ H, I ⊆ T → Isolated T I := fun T sub IT => ⟨IT, fun i hi e he ne => hI.2 i hi e (sub he) ne⟩
  have core := fun T (sub : T ⊆ H) (IT : I ⊆ T) =>
    abs_ex_prod_me_le s hE (sub.trans hH) ((card_le_card sub).trans h8) (iso T sub IT)
  refine ⟨?_, fun ne => ?_, fun h3 R hR1 hRN hR => ?_⟩
  · have := key 0 (K0 C) K0' fun T sub IT => by rw [add_zero]; exact (core T sub IT).1
    rwa [add_zero] at this
  · exact key 1 (K0 C) K0' fun T sub IT => (core T sub IT).2.1 ne
  · have := key 2 (K0 C * R) (mul_nonneg K0' (by linarith)) fun T sub IT => (core T sub IT).2.2 h3 R hR1 hRN hR
    rwa [← mul_assoc] at this

/-- **Lemma 3.** -/
theorem stepMoments : StepMoments := by
  rintro ⟨C, n₀, hE⟩
  refine ⟨500000000 * K0 (max C 0), max n₀ 1000, fun n hn G _ t host ht H hH h8 I hI k hk hkI => ?_⟩
  have s : Sz n t := ⟨(le_max_right _ _).trans hn, ht⟩
  have E := hE n ((le_max_left _ _).trans hn) G t host ht
  have R0 : (0 : ℝ) ≤ ((t : ℝ) + 1) / (n : ℝ) ^ 2 := by positivity
  refine abs_ex_prod_pow_le s (C := max C 0) ⟨le_max_right _ _, fun S hS m c => ?_, fun S hS m c R h1 h2 hR => ?_⟩
    hH h8 hI k hk hkI
  · exact (E S hS m c).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) R0)
  · exact ((E S hS m c).2 R h1 h2 hR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (by linarith) (sq_nonneg _)))

/-! ## Lemma 4 -/

/-- A linear statistic as a sum over the edges. -/
theorem linear_eq (w : Fin n × Fin n → ℝ) {σ : Perm (Fin n)} (hσ : σ ∈ matchings G) :
    ∑ x, w (x, σ x) = ∑ e ∈ edges G, w e * if σ e.1 = e.2 then 1 else 0 := by
  unfold edges
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (σ x)]
  · simp [mem_matchings.1 hσ x]
  · intro y _ hy
    simp [Ne.symm hy]
  · exact fun q => absurd (mem_univ _) q

theorem stepVariance : StepVariance := by
  rintro ⟨C, n₀, hM⟩
  refine ⟨4 * max C 0, max n₀ 1000, fun n hn G _ t host ht w c => ?_⟩
  have s : Sz n t := ⟨(le_max_right _ _).trans hn, ht⟩
  obtain ⟨hN, htN, hN0, j0, -⟩ := s.facts
  have ne : (matchings G).Nonempty := matchings_nonempty host (by have := s.large; omega)
  have mom := hM n ((le_max_left _ _).trans hn) G t host ht
  set K := max C 0 with hK
  have K0 : 0 ≤ K := le_max_right _ _
  have CK : C ≤ K := le_max_left _ _
  set j := (n : ℝ) - t with hj
  set X : Perm (Fin n) → ℝ := fun σ => ∑ x, w (x, σ x) with hX
  set v : Fin n × Fin n → ℝ := fun e => w e - c with hv
  set a := c * n + ∑ e ∈ edges G, v e * (1 / j) with ha
  have centred : ∀ σ ∈ matchings G,
      (X σ - a) ^ 2 = ∑ e ∈ edges G, ∑ f ∈ edges G, (v e * v f) * (me j e σ * me j f σ) := by
    intro σ hσ
    have : X σ - a = ∑ e ∈ edges G, v e * me j e σ := by
      have e1 : X σ = ∑ x, v (x, σ x) + c * n := by
        simp only [hX, hv, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have e2 : ∑ e ∈ edges G, v e * me j e σ =
          ∑ e ∈ edges G, v e * (if σ e.1 = e.2 then 1 else 0) - ∑ e ∈ edges G, v e * (1 / j) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun e _ => by unfold me; ring
      rw [e1, e2, linear_eq v hσ, ha]; ring
    rw [this, sq, sum_mul_sum]
    exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring
  have second : ex G (fun σ => (X σ - a) ^ 2) =
      ∑ e ∈ edges G, ∑ f ∈ edges G, (v e * v f) * ex G (fun σ => me j e σ * me j f σ) := by
    rw [ex_congr centred, ex_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [ex_sum]
    exact sum_congr rfl fun f _ => ex_const_mul _ _
  set M : Fin n × Fin n → Fin n × Fin n → ℝ := fun e f => |ex G (fun σ => me j e σ * me j f σ)| with hM'
  have Msymm : ∀ e f, M e f = M f e := fun e f => by
    simp only [hM']; congr 1; exact ex_congr fun σ _ => mul_comm _ _
  have diag : ∀ e ∈ edges G, M e e ≤ K / n := by
    intro e he
    have := (mom {e} (singleton_subset_iff.2 he) (by simp) ∅ ⟨empty_subset _, by simp⟩ (fun _ => 2)
      (fun _ _ => by norm_num) (by simp)).1
    simp only [prod_singleton, card_singleton, pow_one] at this
    simp only [hM', ← sq]
    exact this.trans (div_le_div_of_nonneg_right CK hN0.le)
  have pair : ∀ e ∈ edges G, ∀ f ∈ edges G, e ≠ f → M e f ≤ K / (n : ℝ) ^ 2 ∧ (Apart e f → M e f ≤ K / (n : ℝ) ^ 3) := by
    intro e he f hf ef
    have sub : {e, f} ⊆ edges G := insert_subset he (singleton_subset_iff.2 hf)
    have c2 : ({e, f} : Finset (Fin n × Fin n)).card = 2 := card_pair ef
    have pr : (fun σ => ∏ x ∈ ({e, f} : Finset (Fin n × Fin n)), me j x σ ^ (fun _ : Fin n × Fin n => 1) x) =
        fun σ => me j e σ * me j f σ := by
      funext σ; rw [prod_pair ef, pow_one, pow_one]
    constructor
    · have := (mom {e, f} sub (by omega) ∅ ⟨empty_subset _, by simp⟩ (fun _ => 1) (fun _ _ => le_rfl) (by simp)).1
      rw [pr, c2] at this
      exact this.trans (div_le_div_of_nonneg_right CK (by positivity))
    · intro ap
      have iso : Isolated ({e, f} : Finset (Fin n × Fin n)) {e, f} := by
        refine ⟨Subset.rfl, fun i hi x hx q => ?_⟩
        rcases mem_insert.1 hi with r | r
        · rcases mem_insert.1 hx with p | p
          · exact absurd (p.trans r.symm) q
          · rw [mem_singleton] at p; rw [r, p]; exact ap
        · rw [mem_singleton] at r
          rcases mem_insert.1 hx with p | p
          · rw [r, p]; exact apart_symm ap
          · rw [mem_singleton] at p; exact absurd (p.trans r.symm) q
      have := (mom {e, f} sub (by omega) {e, f} iso (fun _ => 1) (fun _ _ => le_rfl) fun _ _ => rfl).2.1
        ⟨e, mem_insert_self _ _⟩
      rw [pr, c2] at this
      exact this.trans (div_le_div_of_nonneg_right CK (by positivity))
  have rowb : ∀ e ∈ edges G, ∑ f ∈ edges G, M e f ≤ 4 * K / n := by
    intro e he
    have z1 : (0 : ℝ) ≤ K / (n : ℝ) ^ 3 := by positivity
    have z2 : (0 : ℝ) ≤ K / (n : ℝ) ^ 2 := by positivity
    have each : ∀ f ∈ edges G, M e f ≤ (if f = e then K / (n : ℝ) else 0) +
        (if ¬Apart e f then K / (n : ℝ) ^ 2 else 0) + K / (n : ℝ) ^ 3 := by
      intro f hf
      by_cases q : f = e
      · rw [if_pos q, q]
        have := diag e he
        have : (0 : ℝ) ≤ if ¬Apart e e then K / (n : ℝ) ^ 2 else 0 := by split_ifs <;> [rfl; exact z2]
        linarith
      rw [if_neg q]
      by_cases ap : Apart e f
      · rw [if_neg (not_not.2 ap)]
        have := (pair e he f hf (Ne.symm q)).2 ap
        linarith
      · rw [if_pos ap]
        have := (pair e he f hf (Ne.symm q)).1
        linarith
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' (edges G) e (fun _ => K / (n : ℝ)), if_pos he,
      ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have big : ((edges G).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (edges G).card ≤ n * n := (card_le_univ _).trans (by simp)
      rw [sq]; exact_mod_cast this
    have adj : (((edges G).filter fun f => ¬Apart e f).card : ℝ) ≤ 2 * n := by
      have sub : (edges G).filter (fun f => ¬Apart e f) ⊆ (({e.1} : Finset (Fin n)) ×ˢ univ) ∪ (univ ×ˢ {e.2}) := by
        intro f hf
        have q := (mem_filter.1 hf).2
        unfold Apart at q
        simp only [mem_union, mem_product, mem_singleton, mem_univ, and_true, true_and]
        by_contra c
        push Not at c
        exact q ⟨c.1.symm, c.2.symm⟩
      have := (card_le_card sub).trans (card_union_le _ _)
      rw [card_product, card_product, card_univ, Fintype.card_fin, card_singleton, card_singleton] at this
      have : ((edges G).filter fun f => ¬Apart e f).card ≤ 2 * n := by omega
      exact_mod_cast this
    have t1 : (((edges G).filter fun f => ¬Apart e f).card : ℝ) * (K / (n : ℝ) ^ 2) ≤ 2 * K / n := by
      refine (mul_le_mul_of_nonneg_right adj z2).trans (le_of_eq ?_)
      field_simp
    have t2 : ((edges G).card : ℝ) * (K / (n : ℝ) ^ 3) ≤ K / n := by
      refine (mul_le_mul_of_nonneg_right big z1).trans (le_of_eq ?_)
      field_simp
    have e2 : 4 * K / (n : ℝ) = K / n + 2 * K / n + K / n := by ring
    rw [e2]; linarith
  refine (ex_var_le ne X a).trans ?_
  rw [second]
  have bound : ∑ e ∈ edges G, ∑ f ∈ edges G, v e * v f * ex G (fun σ => me j e σ * me j f σ) ≤
      ∑ e ∈ edges G, ∑ f ∈ edges G, (v e ^ 2 * M e f / 2 + v f ^ 2 * M e f / 2) := by
    refine sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have q : |v e| * |v f| ≤ v e ^ 2 / 2 + v f ^ 2 / 2 := by
      have := sq_nonneg (|v e| - |v f|)
      rw [sub_sq, sq_abs, sq_abs] at this
      linarith
    have := mul_le_mul_of_nonneg_right q (show 0 ≤ M e f from abs_nonneg _)
    refine this.trans (le_of_eq (by ring))
  have swap : ∑ e ∈ edges G, ∑ f ∈ edges G, v f ^ 2 * M e f / 2 =
      ∑ e ∈ edges G, ∑ f ∈ edges G, v e ^ 2 * M e f / 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by rw [Msymm]
  refine bound.trans ?_
  simp only [sum_add_distrib]
  rw [swap, mul_sum]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have e1 : ∑ f ∈ edges G, (v e ^ 2 * M e f / 2 + v e ^ 2 * M e f / 2) = v e ^ 2 * ∑ f ∈ edges G, M e f := by
    rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
  rw [e1, mul_comm]
  exact mul_le_mul_of_nonneg_right (rowb e he) (sq_nonneg _)

end Intercalates.Moments
