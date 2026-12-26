module

public import Intercalates.Squares.Collision
public import Intercalates.Opposite.Collisions

@[expose] public section

/-!
# Lemma 8: concentration of the number of 4-cycles of `F_t` (`StepSquares`)

`K' = K + P + V*`; under `Reg`, `E P = (n t³ - tr4) / j + O(n R)` and `E V* = |cc| (1 - 1/n) / j² + O(R)`, both affine in
`K`; the variances are `O(n³ R²)`. Lemma 7 (`recursion`) concludes.
-/

namespace Intercalates.Squares

open Finset Equiv
open Schedules (Kern)

variable {n t : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]

/-- The mean of the number of paths closed by the new row. -/
theorem abs_ex_Pst_sub (h : IsHost G n t) (n0 : (0 : ℝ) < n) {E : ℝ}
    (ep : ∀ e ∈ edges G, |((n : ℝ) - t) * PrS G {e} - 1| ≤ E) (E0 : 0 ≤ E) (j0 : 0 < (n : ℝ) - t) :
    |ex G (Pst G) - (n * (t : ℝ) ^ 3 - tr4 G) / ((n : ℝ) - t)| ≤ E * (n * (t : ℝ) ^ 3) / ((n : ℝ) - t) := by
  set j := (n : ℝ) - t with hj
  have e : ex G (Pst G) = ∑ e ∈ edges G, p3 G e.1 e.2 * PrS G {e} := ex_linear fun e => p3 G e.1 e.2
  have tr0 : 0 ≤ tr4 G := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have d : ex G (Pst G) - (n * (t : ℝ) ^ 3 - tr4 G) / j = (∑ e ∈ edges G, p3 G e.1 e.2 * (j * PrS G {e} - 1)) / j := by
    rw [e, ← sum_p3 h, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    field_simp
  rw [d, abs_div, abs_of_pos j0]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) j0.le
  have each : ∀ e ∈ edges G, |p3 G e.1 e.2 * (j * PrS G {e} - 1)| ≤ E * p3 G e.1 e.2 := by
    intro x hx
    rw [abs_mul, abs_of_nonneg (p3_nonneg _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (ep x hx) (p3_nonneg _ _)
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum, sum_p3 h]
  exact mul_le_mul_of_nonneg_left (by linarith) E0

theorem coll_le (σ : Perm (Fin n)) : (coll G σ : ℝ) ≤ (n : ℝ) ^ 2 := by
  have : coll G σ ≤ n * n := (card_le_univ _).trans (by simp)
  rw [sq]; exact_mod_cast this

/-- The coefficients of the recursion. -/
noncomputable def lam8 (n k : ℕ) : ℝ := 4 / ((n : ℝ) - k) - 2 * (1 - 1 / n) / ((n : ℝ) - k) ^ 2

noncomputable def d8 (n k : ℕ) : ℝ := (n * k * ((k : ℝ) - 1) ^ 2) / ((n : ℝ) - k) +
  ((n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * n * (k : ℝ) ^ 3 + 2 * n * (k : ℝ) ^ 2 - n * k) * (1 - 1 / n) / (2 * ((n : ℝ) - k) ^ 2)

/-- Lemmas 2 and 4 for one `n`, with nonnegative constants. -/
structure Ing (n : ℕ) (C Cv : ℝ) : Prop where
  C0 : 0 ≤ C
  Cv0 : 0 ≤ Cv
  exp : ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ), IsHost G n t → 1000 * t ≤ n →
    ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R → ∀ S ⊆ edges G, Matched S → S.card ≤ 8 →
      |((n : ℝ) - t) ^ S.card * PrS G S - 1 - coef G ((t : ℝ) / n) S / ((n : ℝ) - t)| ≤ C * (R / (n : ℝ) ^ 2)
  var : ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ), IsHost G n t → 1000 * t ≤ n →
    ∀ (w : Fin n × Fin n → ℝ) (c : ℝ),
      ex G (fun σ => ((∑ x, w (x, σ x)) - ex G (fun σ => ∑ x, w (x, σ x))) ^ 2) ≤ Cv / n * ∑ e ∈ edges G, (w e - c) ^ 2

theorem edge_prob {C Cv : ℝ} (g : Ing n C Cv) (h : IsHost G n t) (ht : 1000 * t ≤ n) {R : ℝ} (R1 : 1 ≤ R) (RN : R ≤ n)
    (hR : Reg G n t R) (e : Fin n × Fin n) (he : e ∈ edges G) :
    |((n : ℝ) - t) * PrS G {e} - 1| ≤ C * (R / (n : ℝ) ^ 2) := by
  have r := g.exp G t h ht R R1 RN hR {e} (singleton_subset_iff.2 he) (fun a ha b hb ne => by
    rw [mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) ne) (by simp)
  have c : coef G ((t : ℝ) / n) {e} = 0 := by unfold coef eF; simp
  rwa [c, zero_div, sub_zero, card_singleton, pow_one] at r

section Step

variable {C Cv : ℝ} {h : List (Perm (Fin n))}

/-- The sizes. -/
theorem facts (b : Big n) {k : ℕ} (hk : k < n / 1000) :
    (10000000000 : ℝ) ≤ n ∧ 1000 * (k : ℝ) ≤ n ∧ 999 / 1000 * (n : ℝ) ≤ (n : ℝ) - k ∧ (0 : ℝ) < (n : ℝ) - k := by
  have hN : (10000000000 : ℝ) ≤ n := by exact_mod_cast b.large
  have : 1000 * (k : ℝ) ≤ n := by exact_mod_cast (show 1000 * k ≤ n by omega)
  refine ⟨hN, this, ?_, ?_⟩ <;> linarith

theorem mean_step (b : Big n) (hl : h.length < n / 1000) (hh : Rect h) :
    ex (hostG h) (fun a => (squares (hostG (h ++ [a])) : ℝ)) =
      squares (hostG h) + (ex (hostG h) (Pst (hostG h)) + ex (hostG h) (fun a => (coll (hostG h) a : ℝ))) := by
  have ne := b.next hh hl.le
  rw [ex_congr (g := fun a => (squares (hostG h) : ℝ) + (Pst (hostG h) a + coll (hostG h) a))
    fun a ha => squares_snoc hh ha, ex_add, ex_const ne, ex_add]

theorem drift8 (g : Ing n C Cv) (b : Big n) (hl : h.length < n / 1000) (gd : Good n h) :
    |ex (hostG h) (fun a => (squares (hostG (h ++ [a])) : ℝ)) -
      ((1 - lam8 n h.length) * squares (hostG h) + d8 n h.length)| ≤ 5 * C * (n * Rn n) := by
  obtain ⟨hN, kN, jN, j0⟩ := facts b hl
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  have C0 := g.C0
  set R := Rn n with hR
  have R0 : 0 ≤ R := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have host := isHost_of_rect gd.1
  have ht : 1000 * h.length ≤ n := by omega
  have reg := gd.2
  rw [← hR] at reg
  have E0 : 0 ≤ C * (R / (n : ℝ) ^ 2) := by positivity
  have P := abs_ex_Pst_sub host n0 (edge_prob g host ht R1 RN reg) E0 j0
  have V := abs_ex_coll_sub (G := hostG h) (by have := b.large; omega) ht C0 R0 (g.exp _ _ host ht R R1 RN reg)
  have W := two_card_cc host
  have F := four_squares host
  rw [mean_step b hl gd.1]
  set k := (h.length : ℝ) with hk
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  set j := (n : ℝ) - k with hj
  set K := (squares (hostG h) : ℝ) with hK
  set EP := ex (hostG h) (Pst (hostG h)) with hEP
  set EV := ex (hostG h) (fun a => (coll (hostG h) a : ℝ)) with hEV
  have key : K + (EP + EV) - ((1 - lam8 n h.length) * K + d8 n h.length) =
      (EP - (n * k ^ 3 - tr4 (hostG h)) / j) + (EV - (cc (hostG h)).card * (1 - 1 / n) / j ^ 2) := by
    have c : ((cc (hostG h)).card : ℝ) = ((n : ℝ) ^ 2 * k ^ 2 - 2 * n * k ^ 3 + 2 * n * k ^ 2 - n * k + 4 * K) / 2 := by
      linarith
    have T : tr4 (hostG h) = 4 * K + 2 * n * k ^ 2 - n * k := by linarith
    unfold lam8 d8
    rw [← hk, ← hj, c, T]
    field_simp
    ring
  rw [key]
  have P' : C * (R / (n : ℝ) ^ 2) * (n * k ^ 3) / j ≤ C * (n * R) := by
    rw [div_le_iff₀ j0]
    have k2 : k ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ k0 (by linarith) 2
    have kj : k ≤ j := by linarith
    have m := mul_le_mul k2 kj k0 (sq_nonneg _)
    have m' := mul_le_mul_of_nonneg_left m (show 0 ≤ C * R / n by positivity)
    refine le_trans (le_of_eq ?_) (m'.trans (le_of_eq ?_))
    · field_simp
    · field_simp
  have R' : 4 * C * R ≤ 4 * C * (n * R) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left R0 (by linarith)) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (P.trans P') (V.trans R')).trans (le_of_eq (by ring)))

theorem var8 (g : Ing n C Cv) (b : Big n) (hl : h.length < n / 1000) (gd : Good n h) :
    ex (hostG h) (fun a => ((squares (hostG (h ++ [a])) : ℝ) -
      ex (hostG h) (fun c => (squares (hostG (h ++ [c])) : ℝ))) ^ 2) ≤ (2 * Cv + 2) * ((n : ℝ) ^ 3 * Rn n ^ 2) := by
  obtain ⟨hN, kN, jN, j0⟩ := facts b hl
  obtain ⟨R1, RN, NR⟩ := Rn_bounds b
  set R := Rn n with hR
  have R0 : 0 ≤ R := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have host := isHost_of_rect gd.1
  have ht : 1000 * h.length ≤ n := by omega
  have reg := gd.2
  rw [← hR] at reg
  have ne := b.next gd.1 hl.le
  have VP := var_Pst (by linarith) host reg R0 g.Cv0 (g.var _ _ host ht)
  have VV : ex (hostG h) (fun a => ((coll (hostG h) a : ℝ) - ex (hostG h) (fun a => (coll (hostG h) a : ℝ))) ^ 2) ≤
      (n : ℝ) ^ 4 := by
    refine (ex_var_le ne (fun a => (coll (hostG h) a : ℝ)) 0).trans (ex_le_of_le ne fun a _ => ?_)
    rw [sub_zero]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (coll_le a) 2).trans (le_of_eq (by ring))
  rw [mean_step b hl gd.1]
  set EP := ex (hostG h) (Pst (hostG h)) with hEP
  set EV := ex (hostG h) (fun a => (coll (hostG h) a : ℝ)) with hEV
  have split : ∀ a ∈ matchings (hostG h), ((squares (hostG (h ++ [a])) : ℝ) - (squares (hostG h) + (EP + EV))) ^ 2 ≤
      2 * (Pst (hostG h) a - EP) ^ 2 + 2 * ((coll (hostG h) a : ℝ) - EV) ^ 2 := by
    intro a ha
    rw [squares_snoc gd.1 ha]
    nlinarith [sq_nonneg ((Pst (hostG h) a - EP) - ((coll (hostG h) a : ℝ) - EV))]
  refine (ex_mono split).trans ?_
  rw [ex_add, ex_const_mul, ex_const_mul]
  have a1 : Cv * (n * ((h.length : ℝ) * R) ^ 2) ≤ Cv * ((n : ℝ) ^ 3 * R ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ g.Cv0
    have k2 : (h.length : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
    have m := mul_le_mul_of_nonneg_left k2 (show 0 ≤ (n : ℝ) * R ^ 2 by positivity)
    refine le_trans (le_of_eq (by ring)) (m.trans (le_of_eq (by ring)))
  have a2 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 * R ^ 2 := by
    rw [show (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * n by ring]
    exact mul_le_mul_of_nonneg_left NR (by positivity)
  linarith

theorem lam8_bounds (b : Big n) {k : ℕ} (hk : k < n / 1000) : 0 ≤ lam8 n k ∧ lam8 n k ≤ 5 / n := by
  obtain ⟨hN, kN, jN, j0⟩ := facts b hk
  have n0 : (0 : ℝ) < n := by linarith
  unfold lam8
  set j := (n : ℝ) - k with hj
  have u0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have u1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one n0]; linarith
  have a : 4 / j ≤ 5 / n := by rw [div_le_div_iff₀ j0 n0]; linarith
  have c : 2 * (1 - 1 / (n : ℝ)) / j ^ 2 ≤ 4 / j := by
    rw [div_le_div_iff₀ (pow_pos j0 2) j0, sq]
    have := mul_le_mul_of_nonneg_right (show 2 * (1 - 1 / (n : ℝ)) ≤ 4 * j by linarith) j0.le
    linarith
  have c0 : 0 ≤ 2 * (1 - 1 / (n : ℝ)) / j ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  constructor <;> linarith

theorem abs_d8_le (b : Big n) {k : ℕ} (hk : k < n / 1000) : |d8 n k| ≤ (n : ℝ) ^ 4 := by
  obtain ⟨hN, kN, jN, j0⟩ := facts b hk
  have n0 : (0 : ℝ) < n := by linarith
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  unfold d8
  set j := (n : ℝ) - k with hj
  have j1 : 1 ≤ j := by linarith
  have u0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one n0]; linarith
    linarith
  have u1 : 1 - 1 / (n : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have nk : (n : ℝ) * k ≤ (n : ℝ) ^ 2 / 1000 := by
    have := mul_le_mul_of_nonneg_left kN n0.le
    rw [sq]; linarith
  have nk0 : 0 ≤ (n : ℝ) * k := by positivity
  have T1 : |(n * k * ((k : ℝ) - 1) ^ 2) / j| ≤ (n : ℝ) ^ 4 / 1000 := by
    have s : ((k : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by refine sq_le_sq' ?_ ?_ <;> linarith
    rw [abs_of_nonneg (by positivity)]
    refine (div_le_self (by positivity) j1).trans ((mul_le_mul nk s (sq_nonneg _) (by positivity)).trans
      (le_of_eq (by ring)))
  have T2 : |((n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * n * (k : ℝ) ^ 3 + 2 * n * (k : ℝ) ^ 2 - n * k) * (1 - 1 / n) / (2 * j ^ 2)| ≤
      (n : ℝ) ^ 4 / 1000 := by
    have e : (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * n * (k : ℝ) ^ 3 + 2 * n * (k : ℝ) ^ 2 - n * k =
        n * k * (n * k - 2 * (k : ℝ) ^ 2 + 2 * k - 1) := by ring
    have k2 : (k : ℝ) ^ 2 ≤ n * k := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) k0
    have n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left n0.le (by linarith)
    have s : |n * k - 2 * (k : ℝ) ^ 2 + 2 * k - 1| ≤ (n : ℝ) ^ 2 := by
      have := sq_nonneg (k : ℝ)
      rw [abs_le]; constructor <;> linarith
    have d1 : 1 ≤ 2 * j ^ 2 := by have := one_le_pow₀ j1 (n := 2); linarith
    rw [e, abs_div, abs_of_pos (show 0 < 2 * j ^ 2 by linarith), abs_mul, abs_of_nonneg u0, abs_mul,
      abs_of_nonneg nk0]
    refine (div_le_self (by positivity) d1).trans ((mul_le_of_le_one_right (by positivity) u1).trans ?_)
    exact (mul_le_mul nk s (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have z : 0 ≤ (n : ℝ) ^ 4 := by positivity
  refine (abs_add_le _ _).trans ((add_le_add T1 T2).trans ?_)
  linarith

theorem squares_le (G : Fin n → Fin n → Prop) [DecidableRel G] : (squares G : ℝ) ≤ (n : ℝ) ^ 4 := by
  have : squares G ≤ n * n * (n * n) := (card_le_univ _).trans (by simp)
  rw [show (n : ℝ) ^ 4 = n * n * (n * n) by ring]; exact_mod_cast this

end Step

/-- Proof of `StepSquares`. -/
theorem stepSquares : StepSquares := by
  rintro ⟨C, n₀, exp⟩ ⟨Cv, n₁, var⟩ reg
  obtain ⟨n₂, big⟩ := bigOf reg
  set K := max C 0 with hK
  set Kv := max Cv 0 with hKv
  refine ⟨10 * K + 2 * (2 * Kv + 2) + 1, max (max n₀ n₁) n₂, fun n hn => ?_⟩
  have b : Big n := big n ((le_max_right _ _).trans hn)
  have g : Ing n K Kv := by
    refine ⟨le_max_right _ _, le_max_right _ _, fun G _ t host ht R R1 RN hR S hS m c => ?_, fun G _ t host ht w c => ?_⟩
    · exact ((exp n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) G t host ht S hS m c).2 R R1 RN hR).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (by linarith) (sq_nonneg _)))
    · exact (var n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) G t host ht w c).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
          (sum_nonneg fun _ _ => sq_nonneg _))
  have K0 := g.C0
  have Kv0 := g.Cv0
  have hN : (10000000000 : ℝ) ≤ n := by exact_mod_cast b.large
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨R1, RN, NR⟩ := Rn_bounds b
  set R := Rn n with hR
  have R0 : 0 ≤ R := by linarith
  set D := 2 * Kv + 2 with hD
  have D1 : 1 ≤ D := by linarith
  have main := recursion b (fun h => (squares (hostG h) : ℝ)) (lam8 n) (d8 n) (fun _ => 5 * K * (n * R))
    (fun _ => D * ((n : ℝ) ^ 3 * R ^ 2)) (5 * K * (n * R)) (D * ((n : ℝ) ^ 3 * R ^ 2)) (fun k hk => lam8_bounds b hk)
    (fun k hk => abs_d8_le b hk)
    (fun h _ _ => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact squares_le _)
    (fun _ => by positivity) (fun _ => by positivity) (fun k _ => le_of_eq ((qKern n).E_const k _ _))
    (fun h hl gd => drift8 g b hl gd) (fun k _ => le_of_eq ((qKern n).E_const k _ _)) (fun h hl gd => var8 g b hl gd)
  refine ⟨zrec (squares (hostG ([] : List (Perm (Fin n)))) : ℝ) (lam8 n) (d8 n), fun t ht => ?_⟩
  refine (main t ht).trans ?_
  have tN : (t : ℝ) ≤ n := by exact_mod_cast (show t ≤ n by omega)
  have a1 : (t : ℝ) * (5 * K * (n * R)) ≤ 5 * K * ((n : ℝ) ^ 2 * R) := by
    refine (mul_le_mul_of_nonneg_right tN (by positivity)).trans (le_of_eq (by ring))
  have a2 : Real.sqrt (t * (D * ((n : ℝ) ^ 3 * R ^ 2))) ≤ D * ((n : ℝ) ^ 2 * R) := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (mul_le_mul_of_nonneg_right tN (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_right D1 (show 0 ≤ D * ((n : ℝ) ^ 4 * R ^ 2) by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have a3 : 1 ≤ (n : ℝ) ^ 2 * R := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    exact this.trans (le_mul_of_one_le_right (sq_nonneg _) R1)
  have e : (10 * K + 2 * D + 1) * ((n : ℝ) ^ 2 * R) =
      2 * (5 * K * ((n : ℝ) ^ 2 * R) + D * ((n : ℝ) ^ 2 * R)) + (n : ℝ) ^ 2 * R := by ring
  rw [e]
  linarith

end Intercalates.Squares
