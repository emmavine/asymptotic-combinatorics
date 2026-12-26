module

public import Variance.Mean.Main

@[expose] public section

/-!
# The conditional means and the backward recursion
-/

namespace Variance.Mean

open Finset Equiv Intercalates Intercalates.Squares
open Schedules (Kern)

variable {n : ℕ} {A : Finset ℕ} {h : List (Perm (Fin n))}

/-! ## The coefficients -/

noncomputable def jj (n t : ℕ) : ℝ := (n : ℝ) - t

/-- `ι`: is the new row in `A`? -/
def io (A : Finset ℕ) (t : ℕ) : ℝ := if t ∈ A then 1 else 0

noncomputable def bV (n t : ℕ) : ℝ := 1 - 2 / jj n t + (1 - 1 / n) / jj n t ^ 2

noncomputable def aK (n t : ℕ) : ℝ := 1 - 4 / jj n t + 2 / jj n t ^ 2

noncomputable def w0 (n t : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (t : ℝ) ^ 2 - 2 * n * (t : ℝ) ^ 3 + 2 * n * (t : ℝ) ^ 2 - n * t

noncomputable def dk (n t : ℕ) : ℝ :=
  ((n : ℝ) * (t : ℝ) ^ 3 - 2 * n * (t : ℝ) ^ 2 + n * t) / jj n t + w0 n t / (2 * jj n t ^ 2)

/-- The deterministic part of the numerator of `B_A`. -/
noncomputable def det1 (n : ℕ) (A : Finset ℕ) (t : ℕ) : ℝ := aA A t * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2)

noncomputable def dv (n : ℕ) (A : Finset ℕ) (t : ℕ) : ℝ :=
  aA A t * ((t : ℝ) - 1) * n / jj n t + det1 n A t / jj n t ^ 2 * (1 - 1 / n) +
    io A t * (w0 n t / (2 * jj n t ^ 2))

theorem jj_bounds (hn : 100000 ≤ n) {t : ℕ} (ht : 1000 * t ≤ n) :
    (100000 : ℝ) ≤ n ∧ 999 / 1000 * (n : ℝ) ≤ jj n t ∧ 0 < jj n t ∧ (t : ℝ) + 1 ≤ n := by
  have a : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have b : (1000 : ℝ) * t ≤ n := by exact_mod_cast ht
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  refine ⟨a, ?_, ?_, ?_⟩
  · unfold jj; linarith
  · unfold jj; linarith
  · linarith

/-! ## The means -/

/-- Three facts of `Intercalates/` for one history. -/
structure Ing (n : ℕ) (h : List (Perm (Fin n))) (Ce Cx Cm : ℝ) : Prop where
  Ce0 : 0 ≤ Ce
  Cx0 : 0 ≤ Cx
  Cm0 : 0 ≤ Cm
  edge : ∀ e ∈ edges (hostG h), |((n : ℝ) - h.length) * PrS (hostG h) {e} - 1| ≤ Ce / n
  exp : ∀ S ⊆ edges (hostG h), Matched S → S.card ≤ 8 →
    |((n : ℝ) - h.length) ^ S.card * PrS (hostG h) S - 1 - coef (hostG h) 0 S / ((n : ℝ) - h.length)| ≤
      Cx * (((h.length : ℝ) + 1) / (n : ℝ) ^ 2)
  row : ∀ A : Finset ℕ, |BA A h - (aA A h.length * ((n : ℝ) * ((n : ℝ) - 2 * h.length + 1) / 2) + VA A h) /
      ((n : ℝ) - h.length) ^ 2 * (1 - 1 / n)| ≤ Cm * (aA A h.length * ((h.length : ℝ) + 1) / (n : ℝ) ^ 2)

variable {Ce Cx Cm : ℝ}

theorem edges_card (G : Fin n → Fin n → Prop) [DecidableRel G] : ((edges G).card : ℝ) ≤ (n : ℝ) ^ 2 := by
  have : (edges G).card ≤ n * n := (card_le_univ _).trans (by simp)
  rw [sq]; exact_mod_cast this

theorem pair_close (I : Ing n h Ce Cx Cm) (hn : 100000 ≤ n) (hh : Rect h) (hl : 1000 * h.length ≤ n)
    {x : (Fin n × Fin n) × (Fin n × Fin n)} (hx : x ∈ quads (hostG h)) :
    |PrS (hostG h) {x.1, x.2} - 1 / jj n h.length ^ 2| ≤ (Cx + 2) / ((n : ℝ) * jj n h.length ^ 2) := by
  obtain ⟨nL, jL, j0, tn⟩ := jj_bounds hn hl
  have n0 : (0 : ℝ) < n := by linarith
  set j := jj n h.length with hj
  obtain ⟨g1, g2, -, -⟩ := mem_quads.1 hx
  have ap := quads_apart hx
  have ne : x.1 ≠ x.2 := fun q => ap.1 (by rw [q])
  have mat : Matched ({x.1, x.2} : Finset (Fin n × Fin n)) := by
    intro e he f hf ef
    rw [mem_insert, mem_singleton] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · exact absurd rfl ef
    · exact ap
    · exact ⟨ap.1.symm, ap.2.symm⟩
    · exact absurd rfl ef
  have sub : ({x.1, x.2} : Finset (Fin n × Fin n)) ⊆ edges (hostG h) :=
    insert_subset (mem_edges.2 g1) (singleton_subset_iff.2 (mem_edges.2 g2))
  have r := I.exp _ sub mat (by rw [card_pair ne]; norm_num)
  have c : |coef (hostG h) 0 ({x.1, x.2} : Finset (Fin n × Fin n))| ≤ 1 := by
    have e2 : eF (hostG h) ({x.1, x.2} : Finset (Fin n × Fin n)) ≤ 2 := by
      unfold eF
      refine (card_le_card (t := ({(x.1, x.2), (x.2, x.1)} : Finset _)) fun p hp => ?_).trans
        ((card_insert_le _ _).trans (by simp))
      obtain ⟨m, d, -⟩ := mem_filter.1 hp
      obtain ⟨m1, m2⟩ := mem_product.1 m
      rw [mem_insert, mem_singleton] at m1 m2
      rw [mem_insert, mem_singleton]
      rcases m1 with a | a <;> rcases m2 with b | b
      · exact absurd (a.trans b.symm) d
      · exact Or.inl (Prod.ext a b)
      · exact Or.inr (Prod.ext a b)
      · exact absurd (a.trans b.symm) d
    have e3 : (eF (hostG h) ({x.1, x.2} : Finset (Fin n × Fin n)) : ℝ) ≤ 2 := by exact_mod_cast e2
    have e4 : (0 : ℝ) ≤ eF (hostG h) ({x.1, x.2} : Finset (Fin n × Fin n)) := Nat.cast_nonneg _
    unfold coef
    rw [card_pair ne]
    exact abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [card_pair ne] at r
  have jr : (n : ℝ) - h.length = j := rfl
  rw [jr] at r
  have r1 : |j ^ 2 * PrS (hostG h) {x.1, x.2} - 1| ≤ (Cx + 2) / n := by
    have a : |coef (hostG h) 0 ({x.1, x.2} : Finset (Fin n × Fin n)) / j| ≤ 2 / n := by
      rw [abs_div, abs_of_pos j0, div_le_div_iff₀ j0 n0]
      have := mul_le_mul_of_nonneg_right c n0.le
      linarith
    have b : Cx * (((h.length : ℝ) + 1) / (n : ℝ) ^ 2) ≤ Cx / n := by
      have : ((h.length : ℝ) + 1) / (n : ℝ) ^ 2 ≤ 1 / n := by
        rw [div_le_div_iff₀ (by positivity) n0, one_mul, sq]
        exact mul_le_mul_of_nonneg_right tn n0.le
      have := mul_le_mul_of_nonneg_left this I.Cx0
      rwa [mul_one_div] at this
    have t := abs_add_le (j ^ 2 * PrS (hostG h) {x.1, x.2} - 1 - coef (hostG h) 0 ({x.1, x.2} : Finset _) / j)
      (coef (hostG h) 0 ({x.1, x.2} : Finset (Fin n × Fin n)) / j)
    rw [sub_add_cancel] at t
    refine t.trans ((add_le_add (r.trans b) a).trans (le_of_eq (by ring)))
  have e : PrS (hostG h) {x.1, x.2} - 1 / j ^ 2 = (j ^ 2 * PrS (hostG h) {x.1, x.2} - 1) / j ^ 2 := by
    have := j0.ne'
    field_simp
  rw [e, abs_div, abs_of_pos (pow_pos j0 2), ← div_div]
  exact div_le_div_of_nonneg_right r1 (by positivity)

theorem coll_mean (I : Ing n h Ce Cx Cm) (hn : 100000 ≤ n) (hh : Rect h) (hl : 1000 * h.length ≤ n) :
    |ex (hostG h) (fun σ => (coll (hostG h) σ : ℝ)) -
      (w0 n h.length + 4 * squares (hostG h)) / (2 * jj n h.length ^ 2)| ≤ 2 * (Cx + 2) * n := by
  obtain ⟨nL, jL, j0, tn⟩ := jj_bounds hn hl
  have n0 : (0 : ℝ) < n := by linarith
  set j := jj n h.length with hj
  have host := isHost_of_rect hh
  have W : ((quads (hostG h)).card : ℝ) = w0 n h.length + 4 * squares (hostG h) := by
    have q := card_quads host
    have f := four_squares host
    unfold w0; linarith
  have e : ex (hostG h) (fun σ => (coll (hostG h) σ : ℝ)) =
      (∑ x ∈ quads (hostG h), PrS (hostG h) {x.1, x.2}) / 2 := by
    have c : ex (hostG h) (fun σ => (coll (hostG h) σ : ℝ)) = ex (hostG h) (fun σ => (1 / 2) *
        ∑ x ∈ quads (hostG h), if ∀ e ∈ ({x.1, x.2} : Finset _), σ e.1 = e.2 then (1 : ℝ) else 0) := by
      refine ex_congr fun σ hσ => ?_
      have t := two_coll_quads (G := hostG h) hσ
      have p : ∑ x ∈ quads (hostG h), (if ∀ e ∈ ({x.1, x.2} : Finset _), σ e.1 = e.2 then (1 : ℝ) else 0) =
          ∑ x ∈ quads (hostG h), (if σ x.1.1 = x.1.2 then 1 else 0) * (if σ x.2.1 = x.2.2 then 1 else 0) := by
        refine sum_congr rfl fun x _ => ?_
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        rw [ite_and]
        split_ifs <;> simp
      rw [p, ← t]; ring
    rw [c, ex_const_mul, ex_sum]
    unfold PrS
    ring
  have d : ex (hostG h) (fun σ => (coll (hostG h) σ : ℝ)) - (w0 n h.length + 4 * squares (hostG h)) / (2 * j ^ 2) =
      (∑ x ∈ quads (hostG h), (PrS (hostG h) {x.1, x.2} - 1 / j ^ 2)) / 2 := by
    rw [e, sum_sub_distrib, sum_const, nsmul_eq_mul, W]
    ring
  rw [d, abs_div, abs_two]
  have s : |∑ x ∈ quads (hostG h), (PrS (hostG h) {x.1, x.2} - 1 / j ^ 2)| ≤
      (quads (hostG h)).card * ((Cx + 2) / ((n : ℝ) * j ^ 2)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => pair_close I hn hh hl hx).trans ?_)
    rw [sum_const, nsmul_eq_mul]
  have c : ((quads (hostG h)).card : ℝ) ≤ (n : ℝ) ^ 4 := by
    have : (quads (hostG h)).card ≤ n * n * (n * n) := (card_le_univ _).trans (by simp)
    rw [show (n : ℝ) ^ 4 = n * n * (n * n) by ring]; exact_mod_cast this
  have Cx2 : 0 ≤ Cx + 2 := by have := I.Cx0; linarith
  have b : (n : ℝ) ^ 4 * ((Cx + 2) / ((n : ℝ) * j ^ 2)) ≤ 4 * (Cx + 2) * n := by
    have a : (n : ℝ) ^ 2 ≤ 4 * j ^ 2 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ n / 2 by positivity) (show (n : ℝ) / 2 ≤ j by linarith) 2
      linarith
    rw [mul_div_assoc', div_le_iff₀ (mul_pos n0 (pow_pos j0 2))]
    have := mul_le_mul_of_nonneg_left a (mul_nonneg Cx2 (pow_nonneg n0.le 2))
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have := s.trans ((mul_le_mul_of_nonneg_right c (div_nonneg Cx2 (by positivity))).trans b)
  linarith

theorem means (I : Ing n h Ce Cx Cm) (hn : 100000 ≤ n) (hh : Rect h) (hl : 1000 * h.length ≤ n) (A : Finset ℕ) :
    |ex (hostG h) (XK h) - ((aK n h.length - 1) * squares (hostG h) + dk n h.length)| ≤
        (2 * Ce + 2 * Cx + 4) * (n : ℝ) ^ 2 ∧
    |ex (hostG h) (XV A h) - ((bV n h.length - 1) * VA A h + io A h.length * (2 / jj n h.length ^ 2) *
        squares (hostG h) + dv n A h.length)| ≤ (Ce + Cm + 2 * Cx + 4) * n := by
  obtain ⟨nL, jL, j0, tn⟩ := jj_bounds hn hl
  have n0 : (0 : ℝ) < n := by linarith
  have host := isHost_of_rect hh
  have C := coll_mean I hn hh hl
  have jr : (n : ℝ) - h.length = jj n h.length := rfl
  set j := jj n h.length with hj
  set t := h.length with ht
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have Ce0 := I.Ce0
  have Cx0 := I.Cx0
  have Cm0 := I.Cm0
  have nj : (n : ℝ) ≤ 2 * j := by linarith
  have nn : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have tt : (1000 : ℝ) * t ≤ n := by exact_mod_cast hl
  constructor
  · have P := abs_ex_Pst_sub host n0 (E := Ce / n) I.edge (by positivity) (jr.symm ▸ j0)
    rw [jr] at P
    have P' : |ex (hostG h) (Pst (hostG h)) - (n * (t : ℝ) ^ 3 - tr4 (hostG h)) / j| ≤ 2 * Ce * (n : ℝ) ^ 2 := by
      refine P.trans ?_
      have e : Ce / n * (n * (t : ℝ) ^ 3) / j = Ce * (t : ℝ) ^ 3 / j := by
        have := n0.ne'
        field_simp
      rw [e, div_le_iff₀ j0]
      have a : (t : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 * (2 * j) := by
        rw [pow_succ (t : ℝ) 2]
        exact mul_le_mul (pow_le_pow_left₀ t0 (by linarith) 2) (by linarith) t0 (by positivity)
      have := mul_le_mul_of_nonneg_left a Ce0
      linarith
    have f := four_squares host
    have id : ex (hostG h) (XK h) - ((aK n t - 1) * squares (hostG h) + dk n t) =
        (ex (hostG h) (Pst (hostG h)) - (n * (t : ℝ) ^ 3 - tr4 (hostG h)) / j) +
        (ex (hostG h) (fun σ => (coll (hostG h) σ : ℝ)) - (w0 n t + 4 * squares (hostG h)) / (2 * j ^ 2)) := by
      have tr : tr4 (hostG h) = 4 * (squares (hostG h) : ℝ) + 2 * n * (t : ℝ) ^ 2 - n * t := by linarith
      have x : ex (hostG h) (XK h) =
          ex (hostG h) (Pst (hostG h)) + ex (hostG h) (fun σ => (coll (hostG h) σ : ℝ)) := ex_add _ _
      rw [x, tr]
      unfold aK dk
      rw [← hj]
      have := j0.ne'
      field_simp
      ring
    rw [id]
    refine (abs_add_le _ _).trans ((add_le_add P' C).trans ?_)
    have := mul_le_mul_of_nonneg_left nn (show (0 : ℝ) ≤ 2 * (Cx + 2) by linarith)
    linarith
  · have a0 : 0 ≤ aA A t := aA_nonneg _ _
    have at_ : aA A t ≤ t := aA_le A t
    -- the entries of `c_A`
    have Q : |ex (hostG h) (fun σ => ∑ c, (cA A h (c, σ c) : ℝ)) -
        (aA A t * ((t : ℝ) - 1) * n - 2 * VA A h) / j| ≤ Ce * n := by
      have e : ex (hostG h) (fun σ => ∑ c, (cA A h (c, σ c) : ℝ)) =
          ∑ e ∈ edges (hostG h), (cA A h e : ℝ) * PrS (hostG h) {e} := ex_linear fun e => (cA A h e : ℝ)
      have s := Opposite.sum_edges_cA (A := A) hh
      rw [← ht] at s
      have d : ex (hostG h) (fun σ => ∑ c, (cA A h (c, σ c) : ℝ)) -
          (aA A t * ((t : ℝ) - 1) * n - 2 * VA A h) / j =
          (∑ e ∈ edges (hostG h), (cA A h e : ℝ) * (j * PrS (hostG h) {e} - 1)) / j := by
        rw [e, ← s, sum_div, sum_div, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        have := j0.ne'
        field_simp
      rw [d, abs_div, abs_of_pos j0, div_le_iff₀ j0]
      have each : ∀ e ∈ edges (hostG h), |(cA A h e : ℝ) * (j * PrS (hostG h) {e} - 1)| ≤ (t : ℝ) * (Ce / n) := by
        intro x hx
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have ee := I.edge x hx
        rw [jr] at ee
        exact mul_le_mul ((Cov.cA_le x).trans at_) ee (abs_nonneg _) t0
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (edges_card (hostG h)) (by positivity)).trans ?_
      have e2 : (n : ℝ) ^ 2 * ((t : ℝ) * (Ce / n)) = Ce * n * t := by
        have := n0.ne'
        field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have B : |ex (hostG h) (YA A h) - (det1 n A t + VA A h) / j ^ 2 * (1 - 1 / n)| ≤ Cm := by
      have r := I.row A
      rw [← ht, jr] at r
      have e : ex (hostG h) (YA A h) = BA A h := rfl
      rw [e]
      unfold det1
      refine r.trans ?_
      have : aA A t * ((t : ℝ) + 1) / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity), sq]
        exact mul_le_mul (by linarith) tn (by linarith) n0.le
      exact mul_le_of_le_one_right Cm0 this
    have io0 : 0 ≤ io A t := by unfold io; split_ifs <;> norm_num
    have io1 : io A t ≤ 1 := by unfold io; split_ifs <;> norm_num
    have id : ex (hostG h) (XV A h) - ((bV n t - 1) * VA A h + io A t * (2 / j ^ 2) * squares (hostG h) + dv n A t) =
        (ex (hostG h) (fun σ => ∑ c, (cA A h (c, σ c) : ℝ)) - (aA A t * ((t : ℝ) - 1) * n - 2 * VA A h) / j) +
        (ex (hostG h) (YA A h) - (det1 n A t + VA A h) / j ^ 2 * (1 - 1 / n)) +
        io A t * (ex (hostG h) (fun σ => (coll (hostG h) σ : ℝ)) -
          (w0 n t + 4 * squares (hostG h)) / (2 * j ^ 2)) := by
      have x : ex (hostG h) (XV A h) = ex (hostG h) (fun σ => ∑ c, (cA A h (c, σ c) : ℝ)) + ex (hostG h) (YA A h) +
          io A t * ex (hostG h) (fun σ => (coll (hostG h) σ : ℝ)) := by
        rw [← ex_const_mul, ← ex_add, ← ex_add]
        rfl
      rw [x]
      unfold bV dv
      rw [← hj]
      have := j0.ne'
      field_simp
      ring
    rw [id]
    have C' : |io A t * (ex (hostG h) (fun σ => (coll (hostG h) σ : ℝ)) -
        (w0 n t + 4 * squares (hostG h)) / (2 * j ^ 2))| ≤ 2 * (Cx + 2) * n := by
      rw [abs_mul, abs_of_nonneg io0]
      exact (mul_le_of_le_one_left (abs_nonneg _) io1).trans C
    have one : Cm ≤ Cm * n := le_mul_of_one_le_right Cm0 (by linarith)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add Q B)) C').trans ?_)
    linarith

/-! ## The backward recursion -/

noncomputable def kap (n : ℕ) (S : Finset ℕ) (t : ℕ) : ℝ := if t ∈ S then (1 - 1 / n) / jj n t ^ 2 else 0

/-- The coefficients of `V_A` and of `K`, `k` steps before the end `T`. -/
noncomputable def coefs (n : ℕ) (A S : Finset ℕ) (T : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
    (kap n S (T - (k + 1)) + (coefs n A S T k).1 * bV n (T - (k + 1)),
      (coefs n A S T k).1 * io A (T - (k + 1)) * (2 / jj n (T - (k + 1)) ^ 2) +
        (coefs n A S T k).2 * aK n (T - (k + 1)))

theorem unit (hn : 100000 ≤ n) {t : ℕ} (ht : 1000 * t ≤ n) :
    0 ≤ bV n t ∧ bV n t ≤ 1 ∧ 0 ≤ aK n t ∧ aK n t ≤ 1 ∧ 2 / jj n t ^ 2 ≤ 3 / (n : ℝ) ^ 2 ∧
      0 ≤ (1 - 1 / (n : ℝ)) / jj n t ^ 2 ∧ (1 - 1 / (n : ℝ)) / jj n t ^ 2 ≤ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨nL, jL, j0, tn⟩ := jj_bounds hn ht
  have n0 : (0 : ℝ) < n := by linarith
  set j := jj n t with hj
  have j100 : 100 ≤ j := by linarith
  have u0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one n0]; linarith
    linarith
  have u1 : 1 - 1 / (n : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have j2 : 100 * j ≤ j ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right j100 j0.le
  have j2n : (999 / 1000 * (n : ℝ)) ^ 2 ≤ j ^ 2 := pow_le_pow_left₀ (by positivity) jL 2
  have j2p : 0 < j ^ 2 := pow_pos j0 2
  have a : (1 - 1 / (n : ℝ)) / j ^ 2 ≤ 1 / j := by
    rw [div_le_div_iff₀ j2p j0]
    have := mul_le_mul_of_nonneg_right u1 j0.le
    nlinarith
  have b : 2 / j ^ 2 ≤ 1 / j := by
    rw [div_le_div_iff₀ j2p j0]; linarith
  have c : 4 / j ≤ 1 := by rw [div_le_one j0]; linarith
  have d : 1 / j ≤ 2 / j := div_le_div_of_nonneg_right (by norm_num) j0.le
  have e : 2 / j ≤ 4 / j := div_le_div_of_nonneg_right (by norm_num) j0.le
  have f : 0 ≤ (1 - 1 / (n : ℝ)) / j ^ 2 := div_nonneg u0 j2p.le
  have g : 0 ≤ 2 / j ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, f, ?_⟩
  · unfold bV; rw [← hj]; linarith
  · unfold bV; rw [← hj]; linarith
  · unfold aK; rw [← hj]; linarith
  · unfold aK; rw [← hj]; linarith
  · rw [div_le_div_iff₀ j2p (pow_pos n0 2)]
    nlinarith
  · rw [div_le_div_iff₀ j2p (pow_pos n0 2)]
    have := mul_le_mul_of_nonneg_right u1 (sq_nonneg (n : ℝ))
    nlinarith

theorem coefs_bounds (hn : 100000 ≤ n) (A S : Finset ℕ) {T : ℕ} (hT : 1000 * T ≤ n) : ∀ k ≤ T,
    0 ≤ (coefs n A S T k).1 ∧ (coefs n A S T k).1 ≤ 2 * k / (n : ℝ) ^ 2 ∧
      0 ≤ (coefs n A S T k).2 ∧ (coefs n A S T k).2 ≤ 6 * (k : ℝ) ^ 2 / (n : ℝ) ^ 4 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  intro k
  induction k with
  | zero => intro _; simp [coefs]
  | succ k ih =>
    intro hk
    obtain ⟨a0, a1, b0, b1⟩ := ih (by omega)
    obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := unit (n := n) hn (t := T - (k + 1)) (by omega)
    have io0 : 0 ≤ io A (T - (k + 1)) := by unfold io; split_ifs <;> norm_num
    have io1 : io A (T - (k + 1)) ≤ 1 := by unfold io; split_ifs <;> norm_num
    have k0 : 0 ≤ kap n S (T - (k + 1)) := by unfold kap; split_ifs <;> [exact u6; exact le_rfl]
    have k1 : kap n S (T - (k + 1)) ≤ 2 / (n : ℝ) ^ 2 := by
      unfold kap; split_ifs <;> [exact u7; positivity]
    have w0' : 0 ≤ 2 / jj n (T - (k + 1)) ^ 2 := by positivity
    simp only [coefs]
    refine ⟨add_nonneg k0 (mul_nonneg a0 u1), ?_, add_nonneg (mul_nonneg (mul_nonneg a0 io0) w0') (mul_nonneg b0 u3), ?_⟩
    · have h1 := mul_le_of_le_one_right a0 u2
      have e : 2 * ((k + 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 = 2 / (n : ℝ) ^ 2 + 2 * k / (n : ℝ) ^ 2 := by
        push_cast; ring
      rw [e]
      exact add_le_add k1 (h1.trans a1)
    · have h1 : (coefs n A S T k).1 * io A (T - (k + 1)) * (2 / jj n (T - (k + 1)) ^ 2) ≤
          2 * k / (n : ℝ) ^ 2 * (3 / (n : ℝ) ^ 2) :=
        mul_le_mul ((mul_le_of_le_one_right a0 io1).trans a1) u5 w0' (by positivity)
      have h2 := (mul_le_of_le_one_right b0 u4).trans b1
      have e : 2 * (k : ℝ) / (n : ℝ) ^ 2 * (3 / (n : ℝ) ^ 2) = 6 * k / (n : ℝ) ^ 4 := by ring
      have e2 : 6 * ((k + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 4 =
          6 * k / (n : ℝ) ^ 4 + 6 * (k : ℝ) ^ 2 / (n : ℝ) ^ 4 + (6 * k + 6) / (n : ℝ) ^ 4 := by
        push_cast; ring
      have p : (0 : ℝ) ≤ (6 * k + 6) / (n : ℝ) ^ 4 := by positivity
      rw [e2]
      linarith

/-- The deterministic drift. -/
noncomputable def del (n : ℕ) (A S : Finset ℕ) (T t : ℕ) : ℝ :=
  kap n S t * det1 n A t + (coefs n A S T (T - (t + 1))).1 * dv n A t + (coefs n A S T (T - (t + 1))).2 * dk n t

noncomputable def Phi (A S : Finset ℕ) (T : ℕ) (h : List (Perm (Fin n))) : ℝ :=
  sumB A S h + (coefs n A S T (T - h.length)).1 * VA A h +
    (coefs n A S T (T - h.length)).2 * squares (hostG h) - ∑ s ∈ range h.length, del n A S T s

theorem sumB_snoc (A S : Finset ℕ) (h : List (Perm (Fin n))) (x : Perm (Fin n)) :
    sumB A S (h ++ [x]) = sumB A S h + if h.length ∈ S then BA A h else 0 := by
  unfold sumB
  rw [List.length_append, List.length_singleton, sum_filter, sum_filter, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    rw [List.take_append_of_le_length (mem_range.1 ht).le]
  · rw [List.take_left]

theorem step (I : Ing n h Ce Cx Cm) {C : ℝ} (C0 : 0 ≤ C) (row : Row (hostG h) C) (hn : 100000 ≤ n)
    (A S : Finset ℕ) {T : ℕ} (hT : 1000 * T ≤ n) (hh : Rect h) (hl : h.length < T) (lam : ℝ) :
    ex (hostG h) (fun x => Real.exp (lam * Phi A S T (h ++ [x]))) ≤
      Real.exp (lam * Phi A S T h) *
        Real.exp (160000 * C * n * lam ^ 2 + |lam| * (Cm + (Ce + Cm + 2 * Cx + 4) + (2 * Ce + 2 * Cx + 4))) := by
  have hl' : 1000 * h.length ≤ n := by omega
  obtain ⟨nL, jL, j0, tn⟩ := jj_bounds hn hl'
  have n0 : (0 : ℝ) < n := by linarith
  have ne : (matchings (hostG h)).Nonempty := matchings_nonempty (isHost_of_rect hh) (by omega)
  set t := h.length with ht
  set k := T - (t + 1) with hk
  have Tk : T - t = k + 1 := by omega
  have tk : T - (k + 1) = t := by omega
  set α := (coefs n A S T k).1 with hα
  set β := (coefs n A S T k).2 with hβ
  obtain ⟨a0, a1, b0, b1⟩ := coefs_bounds hn A S hT k (by omega)
  rw [← hα] at a0 a1
  rw [← hβ] at b0 b1
  have kn : (1000 : ℝ) * k ≤ n := by exact_mod_cast (show 1000 * k ≤ n by omega)
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have αn : α ≤ 1 / n := by
    refine a1.trans ?_
    rw [div_le_div_iff₀ (pow_pos n0 2) n0, one_mul, sq]
    exact mul_le_mul_of_nonneg_right (by linarith) n0.le
  have βn : β ≤ 1 / (n : ℝ) ^ 2 := by
    refine b1.trans ?_
    rw [div_le_div_iff₀ (pow_pos n0 4) (pow_pos n0 2), one_mul]
    have a : 6 * (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have q := pow_le_pow_left₀ (mul_nonneg (by norm_num) k0) kn 2
      nlinarith
    have := mul_le_mul_of_nonneg_right a (sq_nonneg (n : ℝ))
    refine this.trans (le_of_eq (by ring))
  obtain ⟨mk, mv⟩ := means I hn hh hl' A
  rw [← ht] at mk mv
  set r := BA A h - (det1 n A t + VA A h) / jj n t ^ 2 * (1 - 1 / n) with hr
  have rb : |r| ≤ Cm := by
    have q := I.row A
    rw [← ht] at q
    have jr : (n : ℝ) - t = jj n t := rfl
    rw [jr] at q
    unfold det1 at hr
    rw [hr]
    refine q.trans ?_
    have : aA A t * ((t : ℝ) + 1) / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), sq]
      have := aA_le A t
      exact mul_le_mul (by linarith) tn (by positivity) n0.le
    exact mul_le_of_le_one_right I.Cm0 this
  set ek := ex (hostG h) (XK h) - ((aK n t - 1) * squares (hostG h) + dk n t) with hek
  set ev := ex (hostG h) (XV A h) - ((bV n t - 1) * VA A h + io A t * (2 / jj n t ^ 2) * squares (hostG h) +
    dv n A t) with hev
  set E0 := (if t ∈ S then r else 0) + α * ev + β * ek with hE0
  have E0b : |E0| ≤ Cm + (Ce + Cm + 2 * Cx + 4) + (2 * Ce + 2 * Cx + 4) := by
    have x : |if t ∈ S then r else 0| ≤ Cm := by
      split_ifs
      exacts [rb, by rw [abs_zero]; exact I.Cm0]
    have y : |α * ev| ≤ Ce + Cm + 2 * Cx + 4 := by
      rw [abs_mul, abs_of_nonneg a0]
      refine (mul_le_mul αn mv (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      have := n0.ne'
      field_simp
    have z : |β * ek| ≤ 2 * Ce + 2 * Cx + 4 := by
      rw [abs_mul, abs_of_nonneg b0]
      refine (mul_le_mul βn mk (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      have := n0.ne'
      field_simp
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add x y)) z)
  -- the increment
  have inc : ∀ x ∈ matchings (hostG h), Phi A S T (h ++ [x]) = Phi A S T h + E0 +
      (α * (XV A h x - ex (hostG h) (XV A h)) + β * (XK h x - ex (hostG h) (XK h))) := by
    intro x hx
    have v := Opposite.VA_snoc (A := A) (h := h) (a := x) hx
    have q := squares_snoc hh (a := x) hx
    have v' : VA A (h ++ [x]) = VA A h + XV A h x := by
      rw [v]; unfold XV
      split_ifs <;> ring
    have q' : (squares (hostG (h ++ [x])) : ℝ) = squares (hostG h) + XK h x := q
    unfold Phi
    rw [sumB_snoc, v', q', List.length_append, List.length_singleton, ← ht, sum_range_succ, Tk, ← hk]
    have c1 : (coefs n A S T (k + 1)).1 = kap n S t + α * bV n t := by
      simp only [coefs, tk, hα]
    have c2 : (coefs n A S T (k + 1)).2 = α * io A t * (2 / jj n t ^ 2) + β * aK n t := by
      simp only [coefs, tk, hα, hβ]
    rw [c1, c2, ← hα, ← hβ]
    have d : del n A S T t = kap n S t * det1 n A t + α * dv n A t + β * dk n t := by
      unfold del; rw [← hk, ← hα, ← hβ]
    have B : (if t ∈ S then BA A h else 0) = kap n S t * (det1 n A t + VA A h) + (if t ∈ S then r else 0) := by
      unfold kap
      split_ifs
      · rw [hr]; ring
      · ring
    rw [d, B, hE0, hek, hev]
    ring
  -- the noise
  obtain ⟨sk, sv⟩ := noises (A := A) C0 row (by omega) hh hl'
  have s1 := sg_smul α sv
  have s2 := sg_smul β sk
  have w1 : α ^ 2 * (40000 * (C * (n : ℝ) ^ 3)) ≤ 40000 * (C * n) := by
    have a : α ^ 2 * (n : ℝ) ^ 3 ≤ n := by
      have h1 := pow_le_pow_left₀ a0 αn 2
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
      have := n0.ne'
      field_simp
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ 40000 * C by linarith)
    linarith
  have w2 : β ^ 2 * (10000 * (C * (n : ℝ) ^ 5)) ≤ 40000 * (C * n) := by
    have a : β ^ 2 * (n : ℝ) ^ 5 ≤ n := by
      have h1 := pow_le_pow_left₀ b0 βn 2
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
      have := n0.ne'
      field_simp
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ 10000 * C by linarith)
    have p : 0 ≤ C * (n : ℝ) := mul_nonneg C0 n0.le
    linarith
  have s := sg_add (sg_mono s1 w1) (sg_mono s2 w2)
  have noise := s lam
  have mean : ex (hostG h) (fun σ => α * XV A h σ + β * XK h σ) =
      α * ex (hostG h) (XV A h) + β * ex (hostG h) (XK h) := by
    rw [ex_add, ex_const_mul, ex_const_mul]
  have e : ex (hostG h) (fun x => Real.exp (lam * Phi A S T (h ++ [x]))) =
      Real.exp (lam * Phi A S T h) * Real.exp (lam * E0) * ex (hostG h) (fun σ => Real.exp (lam *
        ((α * XV A h σ + β * XK h σ) - ex (hostG h) (fun σ => α * XV A h σ + β * XK h σ)))) := by
    rw [← ex_const_mul]
    refine ex_congr fun x hx => ?_
    rw [inc x hx, mean, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left noise (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have le : lam * E0 ≤ |lam| * (Cm + (Ce + Cm + 2 * Cx + 4) + (2 * Ce + 2 * Cx + 4)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left E0b (abs_nonneg _)
  have e3 : 4 * (40000 * (C * (n : ℝ))) * lam ^ 2 = 160000 * C * n * lam ^ 2 := by ring
  linarith

theorem stepMean : StepMean := by
  rintro ⟨C₀, n₁, row⟩
  obtain ⟨Ce₀, n₂, edge⟩ := edgeProbability
  obtain ⟨Cx₀, n₃, exp⟩ := expansion
  obtain ⟨Cm₀, n₄, meanRow⟩ := Opposite.stepMeanRow expansion
  set C := max C₀ 0 with hC
  set Ce := max Ce₀ 0 with hCe
  set Cx := max Cx₀ 0 with hCx
  set Cm := max Cm₀ 0 with hCm
  have C0 : 0 ≤ C := le_max_right _ _
  have Ce0 : 0 ≤ Ce := le_max_right _ _
  have Cx0 : 0 ≤ Cx := le_max_right _ _
  have Cm0 : 0 ≤ Cm := le_max_right _ _
  set E1 := Cm + (Ce + Cm + 2 * Cx + 4) + (2 * Ce + 2 * Cx + 4) with hE1
  have E10 : 0 ≤ E1 := by rw [hE1]; linarith
  refine ⟨160000 * C + E1, max (max (max n₁ n₂) (max n₃ n₄)) 100000, fun n hn A S T hT => ?_⟩
  have h1 : n₁ ≤ n := le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hn
  have h2 : n₂ ≤ n := le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hn
  have h3 : n₃ ≤ n := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hn
  have h4 : n₄ ≤ n := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hn
  have h5 : 100000 ≤ n := le_trans (le_max_right _ _) hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨∑ s ∈ range T, del n A S T s, fun lam => ?_⟩
  have ing : ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n →
      Ing n h Ce Cx Cm ∧ Row (hostG h) C := by
    intro h hh hl
    have host := isHost_of_rect hh
    refine ⟨⟨Ce0, Cx0, Cm0, fun e he => ?_, fun S' hS m c => ?_, fun A' => ?_⟩, fun D hD φ L L0 lip lam' => ?_⟩
    · exact (edge n h2 (hostG h) h.length host hl e he).trans (div_le_div_of_nonneg_right (le_max_left _ _) n0.le)
    · exact ((exp n h3 (hostG h) h.length host hl S' hS m c).1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (meanRow n h4 A' h hh hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (div_nonneg (mul_nonneg (aA_nonneg _ _) (by positivity)) (by positivity)))
    · refine (row n h1 (hostG h) h.length host hl D hD φ L L0 lip lam').trans (Real.exp_le_exp.2 ?_)
      have e : C₀ * (lam' ^ 2 * (L ^ 2 * n)) ≤ C * (lam' ^ 2 * (L ^ 2 * n)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      exact e.trans (le_of_eq (by ring))
  set V := 160000 * C * n * lam ^ 2 + |lam| * E1 with hV
  have induct : ∀ k ≤ T, (qKern n).E k (fun h => Real.exp (lam * Phi A S T h)) [] ≤ Real.exp (k * V) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Schedules.Kern.E_zero]
      have z : Phi (n := n) A S T [] = 0 := by
        have v : VA (n := n) A [] = 0 := by
          unfold VA At
          simp
        have q : squares (hostG ([] : List (Perm (Fin n)))) = 0 := by
          unfold squares
          rw [card_eq_zero, filter_eq_empty_iff]
          intro x _ q
          exact q.2.2.1 (fun σ hσ => absurd hσ (List.not_mem_nil))
        unfold Phi sumB
        simp [v, q]
      rw [z]; simp
    | succ k ih =>
      intro hk
      have IH := ih (by omega)
      have st : (qKern n).E (k + 1) (fun h => Real.exp (lam * Phi A S T h)) [] ≤
          (qKern n).E k (fun h => Real.exp V * Real.exp (lam * Phi A S T h)) [] := by
        rw [Schedules.Kern.E_succ']
        refine E_mono_rect (T := k) (by omega) fun h len rect => ?_
        have hl : 1000 * h.length ≤ n := by omega
        have ne : (nextSet h).Nonempty := matchings_nonempty (isHost_of_rect rect) (by omega)
        have m : ∑ a, (qKern n).p h a • Real.exp (lam * Phi A S T (h ++ [a])) =
            (qKern n).mean (fun a => Real.exp (lam * Phi A S T (h ++ [a]))) h := rfl
        rw [m, mean_ex ne]
        obtain ⟨I, R⟩ := ing h rect hl
        have s := step I C0 R h5 A S hT rect (len.symm ▸ (show k < T by omega)) lam
        rw [mul_comm (Real.exp V)]
        exact s
      refine st.trans ?_
      rw [Schedules.Kern.E_mul]
      refine (mul_le_mul_of_nonneg_left IH (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]
      congr 1; push_cast; ring
  have fin := induct T le_rfl
  have eq : (qKern n).E T (fun h => Real.exp (lam * (sumB A S h - ∑ s ∈ range T, del n A S T s))) [] =
      (qKern n).E T (fun h => Real.exp (lam * Phi A S T h)) [] := by
    refine E_congr_rect (n := n) (show 2 * T ≤ n by omega) T [] rect_nil (by simp) fun l len _ => ?_
    have e : ([] ++ l : List (Perm (Fin n))).length = T := by simpa using len
    have z : coefs n A S T (T - ([] ++ l : List (Perm (Fin n))).length) = (0, 0) := by rw [e, Nat.sub_self]; rfl
    congr 2
    unfold Phi
    rw [z, e]
    ring
  rw [eq]
  refine fin.trans (Real.exp_le_exp.2 ?_)
  have Tn : (T : ℝ) ≤ n := by exact_mod_cast (show T ≤ n by omega)
  have V0 : 0 ≤ V := by
    have := abs_nonneg lam
    rw [hV]; positivity
  refine (mul_le_mul_of_nonneg_right Tn V0).trans ?_
  have p : 0 ≤ E1 * (lam ^ 2 * (n : ℝ) ^ 2) := mul_nonneg E10 (by positivity)
  have q : 0 ≤ 160000 * C * (|lam| * n) := mul_nonneg (by linarith) (by positivity)
  rw [hV]
  nlinarith

end Variance.Mean
