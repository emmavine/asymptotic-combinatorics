module

public import Intercalates.Opposite.Increment
public import Intercalates.Opposite.Collisions

@[expose] public section

/-!
# One step of the recursion for `V^A` on a regular history (lemma 9)

`drift`: `E[V_{t+1} | h] = (1 - lam_t) V_t + d_t + ε`, `lam_t = 2/j - 1/j²`;
`var_step`: the conditional variance, from lemma 4, (7) and lemma 10.
-/

namespace Intercalates.Opposite

open Finset Equiv
open Intercalates Intercalates.Cov

variable {n : ℕ} {A : Finset ℕ} {h : List (Perm (Fin n))}

noncomputable def lamV (n t : ℕ) : ℝ := 2 / ((n : ℝ) - t) - 1 / ((n : ℝ) - t) ^ 2

/-- `n²t² - 2nt³ + 2nt² - nt`, the deterministic part of `2 |cc|`. -/
noncomputable def Wd (n t : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (t : ℝ) ^ 2 - 2 * n * (t : ℝ) ^ 3 + 2 * n * (t : ℝ) ^ 2 - n * t

noncomputable def dV (n : ℕ) (A : Finset ℕ) (k : ℕ → ℝ) (t : ℕ) : ℝ :=
  aA A t * ((t : ℝ) - 1) * n / ((n : ℝ) - t) + aA A t * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) / ((n : ℝ) - t) ^ 2 +
    if t ∈ A then (Wd n t + 4 * k t) / 2 * (1 - 1 / n) / ((n : ℝ) - t) ^ 2 else 0

/-- The probability of one edge under `Reg`. -/
theorem abs_edge_sub {C R : ℝ} {t : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    (exp : ∀ S ⊆ edges G, Matched S → S.card ≤ 8 →
      |((n : ℝ) - t) ^ S.card * PrS G S - 1 - coef G ((t : ℝ) / n) S / ((n : ℝ) - t)| ≤ C * (R / (n : ℝ) ^ 2))
    {e : Fin n × Fin n} (he : e ∈ edges G) : |((n : ℝ) - t) * PrS G {e} - 1| ≤ C * (R / (n : ℝ) ^ 2) := by
  have r := exp {e} (singleton_subset_iff.2 he) (fun a ha b hb ne => by
    rw [mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) ne) (by simp)
  have z : coef G ((t : ℝ) / n) {e} = 0 := by
    have : eF G {e} = 0 := by
      unfold eF
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro ⟨a, b⟩ hab ⟨ne, -⟩
      rw [mem_product, mem_singleton, mem_singleton] at hab
      exact ne (hab.1.trans hab.2.symm)
    unfold coef
    rw [this]; simp
  rw [z, card_singleton, pow_one, zero_div, sub_zero] at r
  exact r

set_option maxHeartbeats 800000 in
theorem drift {Ce Cr : ℝ} (Ce0 : 0 ≤ Ce) (Cr0 : 0 ≤ Cr) (b : Big n) (hl : h.length ≤ n / 1000) (g : Good n h)
    (exp : ∀ S ⊆ edges (hostG h), Matched S → S.card ≤ 8 →
      |((n : ℝ) - h.length) ^ S.card * PrS (hostG h) S - 1 -
        coef (hostG h) ((h.length : ℝ) / n) S / ((n : ℝ) - h.length)| ≤ Ce * (Rn n / (n : ℝ) ^ 2))
    (mr : |BA A h - (aA A h.length * ((n : ℝ) * ((n : ℝ) - 2 * h.length + 1) / 2) + VA A h) /
        ((n : ℝ) - h.length) ^ 2 * (1 - 1 / n)| ≤ Cr * (aA A h.length * ((h.length : ℝ) + 1) / (n : ℝ) ^ 2))
    (k : ℕ → ℝ) :
    |ex (hostG h) (fun a => VA A (h ++ [a])) - ((1 - lamV n h.length) * VA A h + dV n A k h.length)| ≤
      (6 * Ce + Cr + 4) * Rn n + 8 * |(squares (hostG h) : ℝ) - k h.length| / (n : ℝ) ^ 2 := by
  obtain ⟨hh, reg⟩ := g
  have host := isHost_of_rect hh
  have s := sizes_of b hl
  obtain ⟨j0, j1, j2⟩ := s.j
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  have ne : (matchings (hostG h)).Nonempty := b.next hh hl
  have ht : 1000 * h.length ≤ n := by omega
  have hn : 1000 ≤ n := by have := b.large; omega
  have nL := s.large
  have tn := s.small
  have n0 : (0 : ℝ) < n := by linarith
  have a0 : 0 ≤ aA A h.length := aA_nonneg _ _
  have at' : aA A h.length ≤ h.length := aA_le _ _
  have t0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  have coll3 := abs_ex_coll_sub (G := hostG h) hn ht Ce0 (by linarith : 0 ≤ Rn n) exp
  have id4 := two_card_cc host
  have sumc := sum_edges_cA (A := A) hh
  have cfgle := card_cfg_le (A := A) (h := h)
  have cfgeq := card_cfg (A := A) hh
  set V := VA A h with hV
  set t : ℝ := (h.length : ℝ) with htt
  set a := aA A h.length with ha
  set j := (n : ℝ) - t with hj
  have an : a ≤ n := by linarith
  have inv := inv_j_sq s (x := 1) zero_le_one
  rw [mul_one, ← htt, ← hj] at inv
  have ij0 : 0 ≤ 1 / j ^ 2 := by positivity
  have in1 : 0 ≤ 1 / (n : ℝ) := by positivity
  have in2 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one n0]; linarith
  -- the expectation of the increment
  have E : ex (hostG h) (fun a => VA A (h ++ [a])) = V + (∑ e ∈ edges (hostG h), (cA A h e : ℝ) * PrS (hostG h) {e}) +
      BA A h + if h.length ∈ A then ex (hostG h) (fun a => (coll (hostG h) a : ℝ)) else 0 := by
    rw [ex_congr (g := fun a => V + (∑ x, (cA A h (x, a x) : ℝ)) + YA A h a +
      if h.length ∈ A then (coll (hostG h) a : ℝ) else 0) fun a ha' => VA_snoc ha', ex_add, ex_add, ex_add, ex_const ne,
      ex_linear fun e => (cA A h e : ℝ)]
    congr 1
    split_ifs
    · rfl
    · exact ex_const ne 0
  -- first error
  have err1 : |(∑ e ∈ edges (hostG h), (cA A h e : ℝ) * PrS (hostG h) {e}) - (a * (t - 1) * n - 2 * V) / j| ≤
      2 * Ce * Rn n := by
    have e : (∑ e ∈ edges (hostG h), (cA A h e : ℝ) * PrS (hostG h) {e}) - (a * (t - 1) * n - 2 * V) / j =
        ∑ e ∈ edges (hostG h), (cA A h e : ℝ) * (PrS (hostG h) {e} - 1 / j) := by
      rw [← sumc, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by ring
    rw [e]
    have each : ∀ e ∈ edges (hostG h), |(cA A h e : ℝ) * (PrS (hostG h) {e} - 1 / j)| ≤
        n * (2 / n * (Ce * (Rn n / (n : ℝ) ^ 2))) := by
      intro e he
      have r := abs_edge_sub exp he
      rw [← htt, ← hj] at r
      have q : PrS (hostG h) {e} - 1 / j = 1 / j * (j * PrS (hostG h) {e} - 1) := by
        have := j0.ne'; field_simp
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), q, abs_mul, abs_of_nonneg (show 0 ≤ 1 / j by positivity)]
      have i1 : 1 / j ≤ 2 / n := by rw [div_le_div_iff₀ j0 n0]; linarith
      exact mul_le_mul ((cA_le e).trans an) (mul_le_mul i1 r (abs_nonneg _) (by positivity)) (by positivity) n0.le
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
    rw [nsmul_eq_mul]
    have c : ((edges (hostG h)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (edges (hostG h)).card ≤ n * n := (card_le_univ _).trans (by simp)
      rw [sq]; exact_mod_cast this
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
    field_simp
  -- second error
  have err2 : |BA A h - (a * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) + V) / j ^ 2| ≤ Cr + 4 := by
    rw [← cfgeq] at mr ⊢
    set c := ((cfg A h).card : ℝ) with hc
    have c0 : 0 ≤ c := Nat.cast_nonneg _
    have e : BA A h - c / j ^ 2 = (BA A h - c / j ^ 2 * (1 - 1 / n)) - c * (1 / j ^ 2) * (1 / n) := by ring
    have u : a * (t + 1) / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), sq]
      exact mul_le_mul an (by linarith) (by linarith) n0.le
    have w : c * (1 / j ^ 2) * (1 / n) ≤ 4 := by
      have h1 : c * (1 / j ^ 2) ≤ a * (n : ℝ) ^ 2 * (4 / (n : ℝ) ^ 2) := mul_le_mul cfgle inv ij0 (by positivity)
      have h2 : a * (n : ℝ) ^ 2 * (4 / (n : ℝ) ^ 2) = 4 * a := by field_simp
      rw [h2] at h1
      rw [mul_one_div, div_le_iff₀ n0]; linarith
    have w0 : 0 ≤ c * (1 / j ^ 2) * (1 / n) := by positivity
    rw [e]
    refine (abs_sub _ _).trans (add_le_add (mr.trans ?_) (by rw [abs_of_nonneg w0]; exact w))
    exact mul_le_of_le_one_right Cr0 u
  -- third error
  have err3 : |(if h.length ∈ A then ex (hostG h) (fun a => (coll (hostG h) a : ℝ)) else 0) -
      (if h.length ∈ A then (Wd n h.length + 4 * k h.length) / 2 * (1 - 1 / n) / j ^ 2 else 0)| ≤
      4 * Ce * Rn n + 8 * |(squares (hostG h) : ℝ) - k h.length| / (n : ℝ) ^ 2 := by
    split_ifs with q
    swap
    · rw [sub_zero, abs_zero]; positivity
    have cc' : ((cc (hostG h)).card : ℝ) = (Wd n h.length + 4 * squares (hostG h)) / 2 := by
      unfold Wd; rw [← htt]; linarith
    rw [cc'] at coll3
    set K := (squares (hostG h) : ℝ) with hK
    have e : ex (hostG h) (fun a => (coll (hostG h) a : ℝ)) - (Wd n h.length + 4 * k h.length) / 2 * (1 - 1 / n) / j ^ 2 =
        (ex (hostG h) (fun a => (coll (hostG h) a : ℝ)) - (Wd n h.length + 4 * K) / 2 * (1 - 1 / n) / j ^ 2) +
          2 * (K - k h.length) * (1 - 1 / n) * (1 / j ^ 2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add coll3 ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ij0, abs_of_nonneg (show 0 ≤ 1 - 1 / (n : ℝ) by linarith),
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    have h1 : 2 * |K - k h.length| * (1 - 1 / n) ≤ 2 * |K - k h.length| :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    refine (mul_le_mul h1 inv ij0 (by positivity)).trans (le_of_eq (by ring))
  have split : ex (hostG h) (fun a => VA A (h ++ [a])) - ((1 - lamV n h.length) * V + dV n A k h.length) =
      ((∑ e ∈ edges (hostG h), (cA A h e : ℝ) * PrS (hostG h) {e}) - (a * (t - 1) * n - 2 * V) / j) +
      (BA A h - (a * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) + V) / j ^ 2) +
      ((if h.length ∈ A then ex (hostG h) (fun a => (coll (hostG h) a : ℝ)) else 0) -
      (if h.length ∈ A then (Wd n h.length + 4 * k h.length) / 2 * (1 - 1 / n) / j ^ 2 else 0)) := by
    rw [E]
    unfold lamV dV
    rw [← htt, ← hj, ← ha]
    ring
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add err1 err2)) err3).trans ?_)
  have : Cr + 4 ≤ (Cr + 4) * Rn n := le_mul_of_one_le_right (by linarith) R1
  linarith

theorem sq_add_three (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

/-- The conditional variance of the increment. -/
theorem var_step {C4 C7 C10 : ℝ} (C70 : 0 ≤ C7) (C100 : 0 ≤ C10) (b : Big n) (hl : h.length ≤ n / 1000) (g : Good n h)
    (vb : ∀ (w : Fin n × Fin n → ℝ) (c : ℝ),
      ex (hostG h) (fun σ => ((∑ x, w (x, σ x)) - ex (hostG h) (fun σ => ∑ x, w (x, σ x))) ^ 2) ≤
        C4 / n * ∑ e ∈ edges (hostG h), (w e - c) ^ 2)
    (any : ex (hostG h) (fun σ => (YA A h σ - BA A h) ^ 2) ≤ C7 * n)
    (cv : ex (hostG h) (fun σ => ((coll (hostG h) σ : ℝ) - ex (hostG h) (fun σ => (coll (hostG h) σ : ℝ))) ^ 2) ≤
      C10 * ((n : ℝ) ^ 2 * Rn n)) :
    ex (hostG h) (fun a => (VA A (h ++ [a]) - ex (hostG h) (fun c => VA A (h ++ [c]))) ^ 2) ≤
      3 * (C4 / n * (∑ e ∈ edges (hostG h), ((cA A h e : ℝ) - aA A h.length * ((h.length : ℝ) / n)) ^ 2) + C7 * n +
        C10 * ((n : ℝ) ^ 2 * Rn n)) := by
  have ne : (matchings (hostG h)).Nonempty := b.next g.1 hl
  have R0 : 0 ≤ Rn n := by have := (Rn_bounds b).1; linarith
  set f1 : Perm (Fin n) → ℝ := fun a => ∑ x, (cA A h (x, a x) : ℝ) with hf1
  set f3 : Perm (Fin n) → ℝ := fun a => if h.length ∈ A then (coll (hostG h) a : ℝ) else 0 with hf3
  have v3 : ex (hostG h) (fun a => (f3 a - ex (hostG h) f3) ^ 2) ≤ C10 * ((n : ℝ) ^ 2 * Rn n) := by
    by_cases q : h.length ∈ A
    · have e : f3 = fun a => (coll (hostG h) a : ℝ) := by funext a; exact if_pos q
      rw [e]; exact cv
    · have e : f3 = fun _ => 0 := by funext a; exact if_neg q
      have z : (0 : ℝ) ≤ C10 * ((n : ℝ) ^ 2 * Rn n) := by positivity
      rw [e, ex_const ne]
      refine le_trans (le_of_eq ?_) z
      simp [ex]
  have v1 := vb (fun e => (cA A h e : ℝ)) (aA A h.length * ((h.length : ℝ) / n))
  have m : ex (hostG h) (fun c => VA A (h ++ [c])) = VA A h + ex (hostG h) f1 + BA A h + ex (hostG h) f3 := by
    rw [ex_congr (g := fun a => VA A h + f1 a + YA A h a + f3 a) fun a ha => VA_snoc ha, ex_add, ex_add, ex_add,
      ex_const ne]
    rfl
  have pt : ∀ a ∈ matchings (hostG h), (VA A (h ++ [a]) - ex (hostG h) (fun c => VA A (h ++ [c]))) ^ 2 ≤
      3 * ((f1 a - ex (hostG h) f1) ^ 2 + (YA A h a - BA A h) ^ 2 + (f3 a - ex (hostG h) f3) ^ 2) := by
    intro a ha
    have e : VA A (h ++ [a]) = VA A h + f1 a + YA A h a + f3 a := VA_snoc ha
    rw [m, e]
    have := sq_add_three (f1 a - ex (hostG h) f1) (YA A h a - BA A h) (f3 a - ex (hostG h) f3)
    refine le_trans (le_of_eq ?_) this
    ring
  refine (ex_mono pt).trans ?_
  rw [ex_const_mul, ex_add, ex_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add v1 any) v3) (by norm_num)

end Intercalates.Opposite
