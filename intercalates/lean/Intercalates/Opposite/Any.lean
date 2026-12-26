module

public import Intercalates.Cov.Step

@[expose] public section

/-!
# Two estimates valid for every history

* `stepMeanRow` (equation (6)): the conditional mean `B^A_t`, from the first part of `Expansion`;
* `stepVarianceAny` (equation (7)): `Var (Y^A_{t+1} | h) = O(n)`. Without regularity, the third bound of `MomentBound`
  is replaced by the second one, that is `R = n`; the counting is that of `Cov` (`off_row`, `diag_term`, `var_La`).
-/

namespace Intercalates.Opposite

open Finset Equiv
open Intercalates Intercalates.Cov

variable {n : ℕ} {A : Finset ℕ} {h : List (Perm (Fin n))}

theorem stepMeanRow : StepMeanRow := by
  rintro ⟨C₀, n₀, exp⟩
  set C := max C₀ 0 with hC
  have C0 : 0 ≤ C := le_max_right _ _
  refine ⟨4 * (C + 2), max n₀ 10000000000, fun n hn A h hh ht => ?_⟩
  have host := isHost_of_rect hh
  set t := h.length with htt
  have s : Sizes n t := ⟨by exact_mod_cast (le_trans (le_max_right _ _) hn), by exact_mod_cast ht⟩
  obtain ⟨j0, j1, j2⟩ := s.j
  have n0 : (0 : ℝ) < n := by have := s.large; linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  set j := (n : ℝ) - t with hj
  set a := aA A t with ha
  have a0 : 0 ≤ a := aA_nonneg _ _
  have u0 : 0 ≤ ((t : ℝ) + 1) / (n : ℝ) ^ 2 := by positivity
  -- one configuration
  have each : ∀ α ∈ cfg A h, |PrS (hostG h) {e1 h α, e2 h α} - 1 / j ^ 2 * (1 - 1 / n)| ≤
      4 / (n : ℝ) ^ 2 * ((C + 2) * (((t : ℝ) + 1) / (n : ℝ) ^ 2)) := by
    intro α hα
    have ap := apart_e12 hα
    have ne : e1 h α ≠ e2 h α := fun x => ap.1 (by rw [x])
    have r := (exp n (le_trans (le_max_left _ _) hn) (hostG h) t host ht {e1 h α, e2 h α}
      (insert_subset (e1_mem hα) (singleton_subset_iff.2 (e2_mem hα))) (matched_cfg hα)
      (by rw [card_pair ne]; norm_num)).1
    rw [card_pair ne, coef_cfg 0 hα, ← hj] at r
    have r' : |j ^ 2 * PrS (hostG h) {e1 h α, e2 h α} - 1 - (0 - 1) / j| ≤ C * (((t : ℝ) + 1) / (n : ℝ) ^ 2) :=
      r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) u0)
    have d : |1 / (n : ℝ) - 1 / j| ≤ 2 * (((t : ℝ) + 1) / (n : ℝ) ^ 2) := by
      have e : 1 / (n : ℝ) - 1 / j = -(t / (n * j)) := by
        have := j0.ne'
        field_simp
        rw [hj]; ring
      rw [e, abs_neg, abs_of_nonneg (by positivity), mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left j1 (show (0 : ℝ) ≤ 2 * (t + 1) * n by positivity)
      nlinarith [mul_nonneg t0 (sq_nonneg (n : ℝ)), sq_nonneg (n : ℝ)]
    have key : PrS (hostG h) {e1 h α, e2 h α} - 1 / j ^ 2 * (1 - 1 / n) =
        1 / j ^ 2 * ((j ^ 2 * PrS (hostG h) {e1 h α, e2 h α} - 1 - (0 - 1) / j) + (1 / (n : ℝ) - 1 / j)) := by
      have := j0.ne'
      field_simp
      ring
    have q := inv_j_sq s (x := 1) zero_le_one
    rw [mul_one, ← hj] at q
    rw [key, abs_mul, abs_of_nonneg (show 0 ≤ 1 / j ^ 2 by positivity)]
    refine mul_le_mul q ?_ (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add r' d).trans (le_of_eq (by ring)))
  have sum : BA A h - (a * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) + VA A h) / j ^ 2 * (1 - 1 / n) =
      ∑ α ∈ cfg A h, (PrS (hostG h) {e1 h α, e2 h α} - 1 / j ^ 2 * (1 - 1 / n)) := by
    rw [sum_sub_distrib, ← BA_eq, sum_const, nsmul_eq_mul, card_cfg hh]
    ring
  rw [sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
  rw [nsmul_eq_mul]
  have c := card_cfg_le (A := A) (h := h)
  refine (mul_le_mul_of_nonneg_right c (mul_nonneg (by positivity) (mul_nonneg (by linarith) u0))).trans (le_of_eq ?_)
  rw [← htt, ← ha]
  field_simp

/-- `MomentBound` in list form for every history, with `R = n`. -/
theorem lists_any {Cm : ℝ}
    (mom : ∀ H ⊆ edges (hostG h), H.card ≤ 8 → ∀ I, Isolated H I → ∀ k : Fin n × Fin n → ℕ, (∀ e ∈ H, 1 ≤ k e) →
      (∀ e ∈ I, k e = 1) →
      |ex (hostG h) (fun σ => ∏ e ∈ H, me ((n : ℝ) - h.length) e σ ^ k e)| ≤ Cm / (n : ℝ) ^ H.card ∧
      (I.Nonempty → |ex (hostG h) (fun σ => ∏ e ∈ H, me ((n : ℝ) - h.length) e σ ^ k e)| ≤
        Cm / (n : ℝ) ^ (H.card + 1)) ∧
      (3 ≤ I.card → ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg (hostG h) n h.length R →
        |ex (hostG h) (fun σ => ∏ e ∈ H, me ((n : ℝ) - h.length) e σ ^ k e)| ≤ Cm * R / (n : ℝ) ^ (H.card + 2)))
    (n0 : (0 : ℝ) < n) : Lists h ((n : ℝ) - h.length) Cm n := by
  intro L hL ll I hI one
  obtain ⟨r1, r2, -⟩ := abs_ex_list mom L hL ll I hI one
  refine ⟨r1, r2, fun h3 => (r2 (card_pos.1 (by omega))).trans (le_of_eq ?_)⟩
  rw [show L.toFinset.card + 2 = (L.toFinset.card + 1) + 1 from rfl, pow_succ (n : ℝ) (L.toFinset.card + 1)]
  field_simp

set_option maxHeartbeats 1600000 in
theorem stepVarianceAny : StepVarianceAny := by
  rintro ⟨Cm₀, n₁, mom⟩ ⟨C4₀, n₂, var⟩
  set Cm := max Cm₀ 0 with hCm
  set C4 := max C4₀ 0 with hC4
  have Cm0 : 0 ≤ Cm := le_max_right _ _
  have C40 : 0 ≤ C4 := le_max_right _ _
  refine ⟨8 * C4 + 2 * (44 * Cm + 20), max (max n₁ n₂) 10000000000, fun n hn A h hh ht => ?_⟩
  have host := isHost_of_rect hh
  have s : Sizes n h.length := ⟨by exact_mod_cast (le_trans (le_max_right _ _) hn), by exact_mod_cast ht⟩
  obtain ⟨j0, j1, j2⟩ := s.j
  have nL := s.large
  have n0 : (0 : ℝ) < n := by linarith
  have tln : h.length ≤ n := by omega
  have t0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  have ne : (matchings (hostG h)).Nonempty := matchings_nonempty host (by
    have : 10000000000 ≤ n := le_trans (le_max_right _ _) hn
    omega)
  set a := aA A h.length with ha
  have a0 : 0 ≤ a := aA_nonneg _ _
  have an : a ≤ n := aA_le_n tln
  set c := ((cfg A h).card : ℝ) with hc
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have cle : c ≤ a * (n : ℝ) ^ 2 := card_cfg_le
  have cn : c ≤ (n : ℝ) ^ 3 := by
    refine cle.trans ?_
    rw [pow_succ (n : ℝ) 2, mul_comm ((n : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_right an (sq_nonneg _)
  -- `MomentBound` with a nonnegative constant
  have mom' := fun (H : Finset (Fin n × Fin n)) (sub : H ⊆ edges (hostG h)) (h8 : H.card ≤ 8) (I : Finset (Fin n × Fin n))
      (hI : Isolated H I) (k : Fin n × Fin n → ℕ) (hk : ∀ e ∈ H, 1 ≤ k e) (hkI : ∀ e ∈ I, k e = 1) =>
    mom n (by omega) (hostG h) h.length host ht H sub h8 I hI k hk hkI
  have lists : Lists h ((n : ℝ) - h.length) Cm n := by
    refine lists_any (fun H sub h8 I hI k hk hkI => ?_) n0
    obtain ⟨r1, r2, r3⟩ := mom' H sub h8 I hI k hk hkI
    have w : ∀ m : ℕ, Cm₀ / (n : ℝ) ^ m ≤ Cm / (n : ℝ) ^ m := fun m =>
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    refine ⟨r1.trans (w _), fun q => (r2 q).trans (w _), fun q R R1 RN rg => (r3 q R R1 RN rg).trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity)
  set j := (n : ℝ) - h.length with hj
  -- the linear part
  have hL := var_La (C := C4) (A := A) (h := h) (fun w c => (var n (by omega) (hostG h) h.length host ht w c).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) n0.le)
      (sum_nonneg fun _ _ => sq_nonneg _))) ne j 0
  have L4 : ex (hostG h) (fun σ => (La A h j σ - ex (hostG h) (La A h j)) ^ 2) ≤ 4 * C4 * n := by
    refine hL.trans ?_
    have S : ∑ e ∈ edges (hostG h), ((cA A h e : ℝ) - aA A h.length * 0) ^ 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
      refine (sum_le_card_nsmul _ _ ((n : ℝ) ^ 2) fun e _ => ?_).trans ?_
      · rw [mul_zero, sub_zero]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((cA_le e).trans an) 2
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : (edges (hostG h)).card ≤ n * n := (card_le_univ _).trans (by simp)
        rw [sq]; exact_mod_cast this
    have q := (div_le_div_of_nonneg_right S (sq_nonneg j)).trans (inv_j_sq s (x := (n : ℝ) ^ 2 * (n : ℝ) ^ 2) (by positivity))
    refine (mul_le_mul_of_nonneg_left q (div_nonneg C40 n0.le)).trans (le_of_eq ?_)
    field_simp
  -- the quadratic part
  have single : ∀ e ∈ edges (hostG h), |ex (hostG h) (me j e)| ≤ Cm / (n : ℝ) ^ 2 := by
    intro e he
    have r := (lists [e] (by simpa using he) (by simp) {e} ⟨by simp, fun i hi x hx ne => by
      rw [mem_singleton] at hi; simp at hx; exact absurd (hx.trans hi.symm) ne⟩ (by simp)).2.1
      (singleton_nonempty _)
    simpa using r
  have pair : ∀ α ∈ cfg A h, |ex (hostG h) (fun σ => me j (e1 h α) σ * me j (e2 h α) σ)| ≤ Cm / (n : ℝ) ^ 3 := by
    intro α hα
    have ap := apart_e12 hα
    have ne : e1 h α ≠ e2 h α := fun x => ap.1 (by rw [x])
    have iso : Isolated [e1 h α, e2 h α].toFinset [e1 h α, e2 h α].toFinset := by
      refine ⟨Subset.rfl, fun x hx y hy nxy => ?_⟩
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [absurd rfl nxy, ap, ⟨ap.1.symm, ap.2.symm⟩, absurd rfl nxy]
    have r := (lists [e1 h α, e2 h α] (by simp [e1_mem hα, e2_mem hα]) (by simp) _ iso (fun x hx => by
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [List.count_cons, ne, ne.symm])).2.1
      ⟨e1 h α, by simp⟩
    have k : [e1 h α, e2 h α].toFinset.card = 2 := by
      rw [List.toFinset_card_of_nodup (by simpa using ne)]; rfl
    rw [k] at r
    simpa using r
  have Q2 : ex (hostG h) (fun σ => Qa A h j σ ^ 2) ≤ (44 * Cm + 20) * n := by
    have expand : ex (hostG h) (fun σ => Qa A h j σ ^ 2) = ∑ α ∈ cfg A h, ∑ β ∈ cfg A h, ex (hostG h) (fun σ =>
        me j (e1 h α) σ * me j (e2 h α) σ * (me j (e1 h β) σ * me j (e2 h β) σ)) := by
      have e : (fun σ => Qa A h j σ ^ 2) = fun σ => ∑ α ∈ cfg A h, ∑ β ∈ cfg A h,
          me j (e1 h α) σ * me j (e2 h α) σ * (me j (e1 h β) σ * me j (e2 h β) σ) := by
        funext σ; unfold Qa; rw [sq, sum_mul_sum]
      rw [e, ex_sum]
      exact sum_congr rfl fun α _ => ex_sum _ _
    have row : ∀ α ∈ cfg A h, ∑ β ∈ cfg A h, ex (hostG h) (fun σ =>
        me j (e1 h α) σ * me j (e2 h α) σ * (me j (e1 h β) σ * me j (e2 h β) σ)) ≤
        4 / (n : ℝ) ^ 2 + (5 * Cm + 16) / (n : ℝ) ^ 3 + (2 * a * (Cm / (n : ℝ) ^ 4) +
          c * (Cm * n / (n : ℝ) ^ 6) + 4 * (a * n) * (Cm / (n : ℝ) ^ 5) + 32 * n * (Cm / (n : ℝ) ^ 4)) := by
      intro α hα
      rw [← add_sum_erase _ _ hα]
      have d := (abs_le.1 (diag_term Cm0 nL j1 ne single hα (pair α hα))).2
      have o := (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans
        (off_row Cm0 n0.le hh tln lists a0 rfl hc.symm hα))
      have q := inv_j_sq s (x := 1) zero_le_one
      rw [mul_one, ← hj] at q
      linarith
    rw [expand]
    refine (sum_le_sum row).trans ?_
    rw [sum_const, nsmul_eq_mul, ← hc]
    -- the bracket is at most `(44 Cm + 20) / n^2`
    have z0 : 0 ≤ Cm / (n : ℝ) ^ 3 := by positivity
    have n1 : (1 : ℝ) ≤ n := by linarith
    have b1 : (5 * Cm + 16) / (n : ℝ) ^ 3 ≤ (5 * Cm + 16) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_right₀ n1 (by norm_num))
    have b2 : 2 * a * (Cm / (n : ℝ) ^ 4) ≤ 2 * Cm / (n : ℝ) ^ 3 := by
      have : 2 * a * (Cm / (n : ℝ) ^ 4) ≤ 2 * n * (Cm / (n : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine this.trans (le_of_eq ?_); field_simp
    have b3 : c * (Cm * n / (n : ℝ) ^ 6) ≤ Cm / (n : ℝ) ^ 2 := by
      refine (mul_le_mul_of_nonneg_right cn (by positivity)).trans (le_of_eq ?_); field_simp
    have b4 : 4 * (a * n) * (Cm / (n : ℝ) ^ 5) ≤ 4 * Cm / (n : ℝ) ^ 3 := by
      have : 4 * (a * n) * (Cm / (n : ℝ) ^ 5) ≤ 4 * (n * n) * (Cm / (n : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      refine this.trans (le_of_eq ?_); field_simp
    have b5 : 32 * n * (Cm / (n : ℝ) ^ 4) = 32 * Cm / (n : ℝ) ^ 3 := by field_simp
    have w : ∀ x : ℝ, 0 ≤ x → x / (n : ℝ) ^ 3 ≤ x / (n : ℝ) ^ 2 := fun x hx =>
      div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ n1 (by norm_num))
    have w2 := w (2 * Cm) (by linarith)
    have w4 := w (4 * Cm) (by linarith)
    have w5 := w (32 * Cm) (by linarith)
    have tot : 4 / (n : ℝ) ^ 2 + (5 * Cm + 16) / (n : ℝ) ^ 3 + (2 * a * (Cm / (n : ℝ) ^ 4) +
          c * (Cm * n / (n : ℝ) ^ 6) + 4 * (a * n) * (Cm / (n : ℝ) ^ 5) + 32 * n * (Cm / (n : ℝ) ^ 4)) ≤
        (44 * Cm + 20) / (n : ℝ) ^ 2 := by
      have e : (44 * Cm + 20) / (n : ℝ) ^ 2 = 4 / (n : ℝ) ^ 2 + (5 * Cm + 16) / (n : ℝ) ^ 2 + (2 * Cm / (n : ℝ) ^ 2 +
          Cm / (n : ℝ) ^ 2 + 4 * Cm / (n : ℝ) ^ 2 + 32 * Cm / (n : ℝ) ^ 2) := by ring
      rw [e, b5]
      linarith
    refine (mul_le_mul_of_nonneg_left tot c0).trans ((mul_le_mul_of_nonneg_right cn (by positivity)).trans
      (le_of_eq ?_))
    field_simp
  -- the sum
  have cQ : (0 : ℝ) ≤ 44 * Cm + 20 := by linarith
  have pt : ∀ σ ∈ matchings (hostG h), (YA A h σ - (c / j ^ 2 + ex (hostG h) (La A h j))) ^ 2 ≤
      2 * (La A h j σ - ex (hostG h) (La A h j)) ^ 2 + 2 * Qa A h j σ ^ 2 := by
    intro σ hσ
    rw [YA_decomp (j := j) hσ, ← hc]
    nlinarith [sq_nonneg ((La A h j σ - ex (hostG h) (La A h j)) - Qa A h j σ)]
  have v := ex_var_le ne (YA A h) (c / j ^ 2 + ex (hostG h) (La A h j))
  have goal := v.trans (ex_mono pt)
  rw [ex_add, ex_const_mul, ex_const_mul] at goal
  change ex (hostG h) (fun σ => (YA A h σ - ex (hostG h) (YA A h)) ^ 2) ≤ _
  refine goal.trans ?_
  have : (8 * C4 + 2 * (44 * Cm + 20)) * (n : ℝ) = 2 * (4 * C4 * n) + 2 * ((44 * Cm + 20) * n) := by ring
  rw [this]
  linarith

end Intercalates.Opposite
