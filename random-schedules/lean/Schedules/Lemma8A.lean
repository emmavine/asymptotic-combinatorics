module

public import Schedules.Rec

/-!
# Lemma 8, identities and the expectation of `U`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Matrix

variable {N t : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]

theorem fm_prod_nonneg {x y : Fin N} : 0 ≤ (fm G * fm G) x y := by
  rw [Matrix.mul_apply]; exact sum_nonneg fun a _ => mul_nonneg (fm_nonneg _ _) (fm_nonneg _ _)

theorem cod_eq (x y : Fin N) : (fm G * fm G) x y = ((fN G x ∩ fN G y).card : ℝ) := by
  rw [Matrix.mul_apply]
  have : ∀ a, fm G x a * fm G a y = if a ∈ fN G x ∩ fN G y then 1 else 0 := by
    intro a
    rw [fm_symm a y, fm_apply, fm_apply]
    simp only [mem_inter]
    by_cases p : a ∈ fN G x <;> by_cases q : a ∈ fN G y <;> simp [p, q]
  simp only [this]
  rw [sum_boole, filter_univ_mem]

theorem cod_le (h : IsHost G N t) (x y : Fin N) : (fm G * fm G) x y ≤ t := by
  rw [cod_eq]
  exact_mod_cast (card_le_card inter_subset_left).trans (card_fN h x).le

theorem abs_cod_sub {R : ℝ} (hR : Reg G N t R) {x y : Fin N} (xy : x ≠ y) :
    |(fm G * fm G) x y - (t : ℝ) ^ 2 / N| ≤ R := by
  rw [cod_eq]; exact hR.two x y xy

theorem cube_apply (x y : Fin N) : (fm G * fm G * fm G) x y = ∑ a, fm G x a * (fm G * fm G) a y := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]

theorem cube_nonneg (x y : Fin N) : 0 ≤ (fm G * fm G * fm G) x y := by
  rw [cube_apply]; exact sum_nonneg fun a _ => mul_nonneg (fm_nonneg _ _) fm_prod_nonneg

theorem cube_row (h : IsHost G N t) (x : Fin N) : ∑ y, (fm G * fm G * fm G) x y = (t : ℝ) ^ 3 := by
  have sq : ∀ a : Fin N, ∑ y, (fm G * fm G) a y = (t : ℝ) ^ 2 := by
    intro a
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, sum_fm h, ← sum_mul]
    ring
  simp only [cube_apply]
  rw [sum_comm]
  simp only [← mul_sum, sq, ← sum_mul, sum_fm h]
  ring

/-- `(A^3)(x,y)` for an edge of the host. -/
theorem abs_cube_sub {R : ℝ} (h : IsHost G N t) (hR : Reg G N t R) {x y : Fin N} (a : G.Adj x y) :
    |(fm G * fm G * fm G) x y - (t : ℝ) ^ 3 / N| ≤ t * R := by
  have e : (fm G * fm G * fm G) x y - (t : ℝ) ^ 3 / N = ∑ z, fm G x z * ((fm G * fm G) z y - (t : ℝ) ^ 2 / N) := by
    simp only [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, sum_fm h, cube_apply]
    ring
  have e2 : (t : ℝ) * R = ∑ z, fm G x z * R := by rw [← sum_mul, sum_fm h]
  rw [e, e2]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (fm_nonneg _ _)]
  by_cases q : z = y
  · have : fm G x z = 0 := by rw [fm_apply, if_neg]; exact fun m => (mem_fN.1 m).2 (q ▸ a.symm |>.symm)
    rw [this, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (abs_cod_sub hR q) (fm_nonneg _ _)

theorem abs_tr3_sub {R : ℝ} (h : IsHost G N t) (hR : Reg G N t R) (N0 : 0 < N) : |tr3 G - (t : ℝ) ^ 3| ≤ N * t * R := by
  have e : tr3 G = ∑ x, ∑ y, fm G x y * (fm G * fm G) y x := by
    unfold tr3 trace
    exact sum_congr rfl fun x _ => by rw [Matrix.diag_apply, cube_apply]
  have m : ∀ x : Fin N, (t : ℝ) ^ 3 / N = ∑ y, fm G x y * ((t : ℝ) ^ 2 / N) := by
    intro x; rw [← sum_mul, sum_fm h]; ring
  have t3 : (t : ℝ) ^ 3 = ∑ x : Fin N, ∑ y, fm G x y * ((t : ℝ) ^ 2 / N) := by
    simp only [← m]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (show (N : ℝ) ≠ 0 by exact_mod_cast N0.ne')]
  have e2 : (N : ℝ) * t * R = ∑ x : Fin N, ∑ y, fm G x y * R := by
    simp only [← sum_mul, sum_fm h]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e, t3, e2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (fm_nonneg _ _), fm_symm x y]
  by_cases q : y = x
  · rw [q, fm_diag, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (abs_cod_sub hR q) (fm_nonneg _ _)

theorem tr4_eq : tr4 G = ∑ x, ∑ y, (fm G * fm G) x y * (fm G * fm G) y x := by
  unfold tr4 trace
  exact sum_congr rfl fun x _ => by rw [Matrix.diag_apply, Matrix.mul_apply]

theorem tr4_nonneg : 0 ≤ tr4 G := by
  rw [tr4_eq]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg fm_prod_nonneg fm_prod_nonneg

theorem tr4_le (h : IsHost G N t) : tr4 G ≤ N * (t : ℝ) ^ 3 := by
  have e : tr4 G ≤ ∑ x : Fin N, ∑ y, (fm G * fm G) x y * t := by
    rw [tr4_eq]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (cod_le h y x) fm_prod_nonneg
  refine e.trans (le_of_eq ?_)
  have sq : ∀ a : Fin N, ∑ y, (fm G * fm G) a y = (t : ℝ) ^ 2 := by
    intro a
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, sum_fm h, ← sum_mul]
    ring
  simp only [← sum_mul, sq]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem abs_Kst_le (h : IsHost G N t) : |Kst G t| ≤ N * (t : ℝ) ^ 3 + 2 * N * (t : ℝ) ^ 2 := by
  unfold Kst
  have a := tr4_le h
  have b := tr4_nonneg (G := G)
  have c : (N : ℝ) * t ≤ 2 * N * (t : ℝ) ^ 2 := by
    have : t ≤ 2 * t ^ 2 := by
      have : t ≤ t ^ 2 := Nat.le_self_pow two_ne_zero t
      omega
    have : (t : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by exact_mod_cast this
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  have d : (0 : ℝ) ≤ N * t := by positivity
  have d2 : (0 : ℝ) ≤ N * (t : ℝ) ^ 3 := by positivity
  rw [abs_le]; constructor <;> linarith

/-- `Σ_{x,y} g(x,y) (A^3)(x,y)`. -/
theorem sum_gi_cube (h : IsHost G N t) :
    ∑ x, ∑ y, gi G x y * (fm G * fm G * fm G) x y = N * (t : ℝ) ^ 3 - tr3 G - tr4 G := by
  have g : ∀ x y : Fin N, gi G x y = 1 - (1 : Mat N) x y - fm G x y := by
    intro x y
    unfold gi
    rw [gm_eq, Matrix.sub_apply, Matrix.sub_apply]
    rfl
  have e : ∀ x y : Fin N, gi G x y * (fm G * fm G * fm G) x y = (fm G * fm G * fm G) x y -
      (1 : Mat N) x y * (fm G * fm G * fm G) x y - fm G x y * (fm G * fm G * fm G) x y := by
    intro x y; rw [g]; ring
  simp only [e, sum_sub_distrib]
  have a : ∑ x : Fin N, ∑ y, (fm G * fm G * fm G) x y = N * (t : ℝ) ^ 3 := by
    simp only [cube_row h]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have b : ∑ x : Fin N, ∑ y, (1 : Mat N) x y * (fm G * fm G * fm G) x y = tr3 G := by
    unfold tr3 trace
    refine sum_congr rfl fun x _ => ?_
    simp [Matrix.one_apply, Matrix.diag_apply]
  have c : ∑ x : Fin N, ∑ y, fm G x y * (fm G * fm G * fm G) x y = tr4 G := by
    have : tr4 G = trace (fm G * (fm G * fm G * fm G)) := by
      unfold tr4
      congr 1
      noncomm_ring
    rw [this]
    unfold trace
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun y _ => ?_
    have sym : (fm G * fm G * fm G) y x = (fm G * fm G * fm G) x y := by
      have T : (fm G : Mat N)ᵀ = fm G := by
        ext a b; exact fm_symm _ _
      have : (fm G * fm G * fm G)ᵀ = fm G * fm G * fm G := by
        rw [transpose_mul, transpose_mul, T, Matrix.mul_assoc]
      exact congrFun (congrFun this x) y
    rw [sym]
  rw [a, b, c]

/-! ## The expectation of `U` -/

theorem gi_symm (x y : Fin N) : gi G x y = gi G y x := by
  unfold gi; exact if_congr (G.adj_comm x y) rfl rfl

theorem Ust_le (h : IsHost G N t) (σ : Perm (Fin N)) : 0 ≤ Ust G σ ∧ Ust G σ ≤ N * t := by
  refine ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (fm_nonneg _ _) (fm_nonneg _ _), ?_⟩
  have e : ∀ x : Fin N, ∑ a, fm G x a * fm G (σ x) (σ a) ≤ t := by
    intro x
    rw [← sum_fm h x]
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (fm_nonneg _ _) (fm_le_one _ _)
  refine (sum_le_sum fun x _ => e x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The configurations `(x, a, y, b)`: `xa`, `yb` in `F` and `xy`, `ab` in the host. -/
noncomputable def chi (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x a y b : Fin N) : ℝ :=
  fm G x a * fm G y b * gi G x y * gi G a b

theorem sum_chi (h : IsHost G N t) :
    ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b =
      (t : ℝ) ^ 2 * N ^ 2 - 2 * t ^ 2 * (t + 1) * N + N * t + 2 * tr3 G + tr4 G := by
  rw [← trace_AGAG h]
  unfold trace
  refine sum_congr rfl fun x _ => ?_
  have g : ∀ u v : Fin N, (Jm - 1 - fm G : Mat N) u v = gi G u v := fun u v => (gm_eq u v).symm
  have e : ∀ b : Fin N, (fm G * (Jm - 1 - fm G : Mat N)) x b = ∑ a, fm G x a * gi G a b := fun b => by
    rw [Matrix.mul_apply]; exact sum_congr rfl fun a _ => by rw [g]
  have e' : ∀ b : Fin N, (fm G * (Jm - 1 - fm G : Mat N)) b x = ∑ y, fm G b y * gi G y x := fun b => by
    rw [Matrix.mul_apply]; exact sum_congr rfl fun a _ => by rw [g]
  have d : (fm G * (Jm - 1 - fm G : Mat N) * (fm G * (Jm - 1 - fm G : Mat N))).diag x =
      ∑ b, (∑ a, fm G x a * gi G a b) * (∑ y, fm G b y * gi G y x) := by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun b _ => by rw [e, e']
  rw [d]
  simp only [sum_mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
  unfold chi
  rw [fm_symm y b, gi_symm x y]
  ring

theorem sum_chi_fm (h : IsHost G N t) :
    ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b * fm G x b =
      ∑ x, ∑ b, fm G x b * ((t : ℝ) - 1 - (fm G * fm G) x b) ^ 2 := by
  have inner : ∀ x b : Fin N, fm G x b ≠ 0 → ∑ a, fm G x a * gi G a b = (t : ℝ) - 1 - (fm G * fm G) x b := by
    intro x b q
    have one : fm G x b = 1 := by
      rw [fm_apply] at q ⊢; split_ifs with m <;> [rfl; (rw [if_neg m] at q; exact absurd rfl q)]
    have e : ∀ a, fm G x a * gi G a b = fm G x a - fm G x a * (1 : Mat N) a b - fm G x a * fm G a b := by
      intro a
      have : gi G a b = 1 - (1 : Mat N) a b - fm G a b := by
        unfold gi; rw [gm_eq, Matrix.sub_apply, Matrix.sub_apply]; rfl
      rw [this]; ring
    have d : ∑ a, fm G x a * (1 : Mat N) a b = fm G x b := by
      rw [← Matrix.mul_apply, Matrix.mul_one]
    simp only [e, sum_sub_distrib]
    rw [sum_fm h, d, one, ← Matrix.mul_apply]
  have re : ∀ x : Fin N, ∑ a, ∑ y, ∑ b, chi G x a y b * fm G x b =
      ∑ b, fm G x b * ((∑ a, fm G x a * gi G a b) * (∑ y, fm G b y * gi G y x)) := by
    intro x
    conv_lhs => arg 2; ext a; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold chi
    rw [fm_symm y b, gi_symm x y]
    ring
  refine sum_congr rfl fun x _ => ?_
  rw [re]
  refine sum_congr rfl fun b _ => ?_
  by_cases q : fm G x b = 0
  · rw [q, zero_mul, zero_mul]
  have q' : fm G b x ≠ 0 := by rwa [fm_symm]
  have other : ∑ y, fm G b y * gi G y x = (t : ℝ) - 1 - (fm G * fm G) x b := by
    rw [inner b x q', cod_eq, cod_eq, inter_comm]
  rw [inner x b q, other, sq]

theorem sum_chi_swap (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b * fm G y a = ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b * fm G x b := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
  unfold chi
  rw [fm_symm x a, fm_symm y b, fm_symm y a, gi_symm x y, gi_symm a b]
  ring

/-- `E U`, up to `O(R)`. -/
theorem abs_ex_Ust_sub {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hR : Reg G N t R) (hR1 : 1 ≤ R)
    (hRN : R ≤ N) :
    |ex G (Ust G) - ((∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b) * (1 + 2 * ((t : ℝ) / N) / ((N : ℝ) - 1 - t)) /
          ((N : ℝ) - 1 - t) ^ 2 -
        2 * (∑ x, ∑ b, fm G x b * ((t : ℝ) - 1 - (fm G * fm G) x b) ^ 2) / ((N : ℝ) - 1 - t) ^ 3)| ≤ 7 * R := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) < N := by linarith
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  set q := (t : ℝ) / N with hq
  set E := 3000000 * ((R + 1) / (N : ℝ) ^ 2) with hE
  have E0 : 0 ≤ E := by have : 0 ≤ R := by linarith
                        positivity
  set p : Fin N → Fin N → Fin N → Fin N → ℝ := fun x a y b => ex G (fun σ => if σ x = y ∧ σ a = b then 1 else 0)
    with hp
  have mean : ex G (Ust G) = ∑ x, ∑ a, ∑ y, ∑ b, fm G x a * fm G y b * p x a y b := by
    have e : ∀ σ : Perm (Fin N), Ust G σ = ∑ x, ∑ a, ∑ y, ∑ b, fm G x a * fm G y b *
        (if σ x = y ∧ σ a = b then 1 else 0) := by
      intro σ
      refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
      have : ∀ y b : Fin N, fm G x a * fm G y b * (if σ x = y ∧ σ a = b then (1 : ℝ) else 0) =
          if σ x = y then (if σ a = b then fm G x a * fm G y b else 0) else 0 := by
        intro y b
        by_cases c : σ x = y <;> by_cases d : σ a = b <;> simp [c, d]
      simp only [this]
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, if_true]
      try rw [sum_comm]
      try simp only [sum_ite_eq, mem_univ, if_true]
    rw [ex_congr (fun σ _ => e σ)]
    simp only [ex_sum, ex_const_mul, hp]
  -- each configuration
  have each : ∀ x a y b : Fin N, |fm G x a * fm G y b * p x a y b -
      (chi G x a y b * (1 + 2 * q / j) / j ^ 2 - chi G x a y b * (fm G x b + fm G y a) / j ^ 3)| ≤
      fm G x a * fm G y b * (E / j ^ 2) := by
    intro x a y b
    have f0 : 0 ≤ fm G x a * fm G y b := mul_nonneg (fm_nonneg _ _) (fm_nonneg _ _)
    by_cases c : G.Adj x y ∧ G.Adj a b ∧ fm G x a ≠ 0 ∧ fm G y b ≠ 0
    swap
    · have z : chi G x a y b = 0 := by
        unfold chi gi
        by_cases c1 : G.Adj x y
        swap
        · simp [c1]
        by_cases c2 : G.Adj a b
        swap
        · simp [c2]
        by_cases c3 : fm G x a = 0
        · simp [c3]
        by_cases c4 : fm G y b = 0
        · simp [c4]
        exact absurd ⟨c1, c2, c3, c4⟩ c
      have z' : fm G x a * fm G y b * p x a y b = 0 := by
        by_cases c3 : fm G x a = 0
        · rw [c3, zero_mul, zero_mul]
        by_cases c4 : fm G y b = 0
        · rw [c4, mul_zero, zero_mul]
        have : p x a y b = 0 := by
          simp only [hp]
          unfold ex
          rw [sum_eq_zero, zero_div]
          intro σ hσ
          rw [if_neg]
          rintro ⟨e1, e2⟩
          have adj := (mem_pm.1 hσ).2.2
          exact c ⟨e1 ▸ adj x (mem_univ _), e2 ▸ adj a (mem_univ _), c3, c4⟩
        rw [this, mul_zero]
      rw [z, z', zero_mul, zero_div, zero_mul, zero_div, sub_zero, sub_zero, abs_zero]
      exact mul_nonneg f0 (div_nonneg E0 (sq_nonneg _))
    obtain ⟨c1, c2, c3, c4⟩ := c
    have one : ∀ u v : Fin N, fm G u v ≠ 0 → fm G u v = 1 ∧ ¬G.Adj u v ∧ u ≠ v := by
      intro u v q'
      rw [fm_apply] at q' ⊢
      split_ifs with m
      · have := mem_fN.1 m
        exact ⟨rfl, this.2, this.1.symm⟩
      · rw [if_neg m] at q'; exact absurd rfl q'
    obtain ⟨f1, n1, ne1⟩ := one x a c3
    obtain ⟨f2, n2, ne2⟩ := one y b c4
    have xb : x ≠ b := by
      rintro rfl
      exact n1 c2.symm
    have ya : y ≠ a := by
      rintro rfl
      exact n1 c1
    have r := abs_ex_two_sub h s hev hR (by linarith) hRN c1 c2 ne1 xb ya ne2
    rw [← hj, ← hE, ← hq] at r
    have cr : (cross G (x, y) (a, b) : ℝ) = 2 + fm G x b + fm G y a := by
      have e : ∀ u v : Fin N, u ≠ v → ((if G.Adj v u then 0 else 1 : ℕ) : ℝ) = fm G u v := by
        intro u v uv
        rw [fm_apply]
        by_cases a' : G.Adj v u
        · rw [if_pos a', if_neg fun m => (mem_fN.1 m).2 a'.symm, Nat.cast_zero]
        · rw [if_neg a', if_pos (mem_fN.2 ⟨uv.symm, fun w => a' w.symm⟩), Nat.cast_one]
      unfold cross
      simp only [Nat.cast_add]
      rw [e x a ne1, e x b xb, e y a ya, e y b ne2, f1, f2]; ring
    have chi1 : chi G x a y b = 1 := by
      unfold chi gi; rw [f1, f2, if_pos c1, if_pos c2]; ring
    have pv : p x a y b = ex G (fun σ => if σ x = y ∧ σ a = b then 1 else 0) := rfl
    rw [← pv, cr] at r
    rw [chi1, f1, f2]
    have e : (1 : ℝ) * 1 * p x a y b - (1 * (1 + 2 * q / j) / j ^ 2 - 1 * (fm G x b + fm G y a) / j ^ 3) =
        (j ^ 2 * p x a y b - 1 - (2 * (1 + q) - (2 + fm G x b + fm G y a)) / j) / j ^ 2 := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos (pow_pos j0 2), one_mul, one_mul]
    exact div_le_div_of_nonneg_right r (sq_nonneg _)
  have tot : ∑ x, ∑ a, ∑ y, ∑ b, fm G x a * fm G y b * (E / j ^ 2) = (N : ℝ) ^ 2 * t ^ 2 * (E / j ^ 2) := by
    have : ∑ x : Fin N, ∑ a : Fin N, ∑ y : Fin N, ∑ b : Fin N, fm G x a * fm G y b =
        ((N : ℝ) * t) * (N * t) := by
      have one : ∑ x : Fin N, ∑ a : Fin N, fm G x a = (N : ℝ) * t := by
        simp only [sum_fm h]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : ∀ x a : Fin N, ∑ y : Fin N, ∑ b : Fin N, fm G x a * fm G y b = fm G x a * ((N : ℝ) * t) := by
        intro x a
        simp only [← mul_sum]
        rw [← one]
      simp only [this, ← sum_mul, one]
    have pull : ∑ x : Fin N, ∑ a : Fin N, ∑ y : Fin N, ∑ b : Fin N, fm G x a * fm G y b * (E / j ^ 2) =
        (∑ x : Fin N, ∑ a : Fin N, ∑ y : Fin N, ∑ b : Fin N, fm G x a * fm G y b) * (E / j ^ 2) := by
      simp only [sum_mul]
    rw [pull, this]; ring
  set Q := ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b with hQ
  set W := ∑ x, ∑ b, fm G x b * ((t : ℝ) - 1 - (fm G * fm G) x b) ^ 2 with hW
  have main : ∑ x, ∑ a, ∑ y, ∑ b, (chi G x a y b * (1 + 2 * q / j) / j ^ 2 -
      chi G x a y b * (fm G x b + fm G y a) / j ^ 3) = Q * (1 + 2 * q / j) / j ^ 2 - 2 * W / j ^ 3 := by
    have W2 : ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b * (fm G x b + fm G y a) = 2 * W := by
      simp only [mul_add, sum_add_distrib]
      rw [sum_chi_swap, sum_chi_fm h, ← hW]; ring
    rw [← W2, hQ]
    simp only [sum_sub_distrib, sum_mul, sum_div]
  have diff : |ex G (Ust G) - (Q * (1 + 2 * q / j) / j ^ 2 - 2 * W / j ^ 3)| ≤
      (N : ℝ) ^ 2 * t ^ 2 * (E / j ^ 2) := by
    rw [mean, ← main, ← tot]
    simp only [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    exact each x a y b
  refine diff.trans ?_
  have e : (N : ℝ) ^ 2 * t ^ 2 * (E / j ^ 2) = 3000000 * (R + 1) * (t / j) ^ 2 := by
    rw [hE]; field_simp
  rw [e]
  have tj : (t : ℝ) / j ≤ 1002 / 1000000 := by
    rw [div_le_div_iff₀ j0 (by norm_num)]; linarith
  have tj2 := pow_le_pow_left₀ (div_nonneg t0 j0.le) tj 2
  have R0 : (0 : ℝ) ≤ 3000000 * (R + 1) := by linarith
  refine (mul_le_mul_of_nonneg_left tj2 R0).trans ?_
  norm_num
  linarith

end Schedules
