module

public import Schedules.Pattern
public import Schedules.Lemma9

/-!
# Lemma 11 (a): concentration and value of the conditional mean `B^A`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Matrix

variable {N t : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]

/-! ## One matching -/

/-- `Σ_{x,w} f(x,w) f(x,τw) f(τx,w)`. -/
noncomputable def Tst (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (τ : Perm (Fin N)) : ℝ :=
  ∑ x, ∑ w, fm G x w * fm G x (τ w) * fm G (τ x) w

theorem sum_cY_f {τ : Perm (Fin N)} (u : Used G τ) (h : IsHost G N t) :
    ∑ x, ∑ y, cY G τ x y * fm G x (τ y) =
      (N : ℝ) * ((t : ℝ) - 1) - 2 * (∑ w, (fm G * fm G) w (τ w)) + Tst G τ := by
  have ftau : ∀ x, fm G x (τ x) = 1 := fun x => by
    rw [fm_apply, if_pos (mem_fN.2 ⟨u.ne x, u.nadj x⟩)]
  have g : ∀ a b : Fin N, gi G a b = 1 - (1 : Mat N) a b - fm G a b := by
    intro a b; unfold gi; rw [gm_eq, Matrix.sub_apply, Matrix.sub_apply]; rfl
  have re : ∑ x, ∑ y, cY G τ x y * fm G x (τ y) = ∑ x, ∑ w, gi G x (τ w) * gi G (τ x) w * fm G x w := by
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp τ (fun y => cY G τ x y * fm G x (τ y))]
    exact sum_congr rfl fun w _ => by unfold cY; rw [u.inv]
  have term : ∀ x w : Fin N, gi G x (τ w) * gi G (τ x) w * fm G x w =
      fm G x w - (1 : Mat N) (τ x) w - fm G x w * fm G x (τ w) - fm G x w * fm G (τ x) w +
        fm G x w * fm G x (τ w) * fm G (τ x) w := by
    intro x w
    have o : (1 : Mat N) x (τ w) = (1 : Mat N) (τ x) w := by
      simp only [Matrix.one_apply]
      refine if_congr ⟨fun q => ?_, fun q => ?_⟩ rfl rfl
      · rw [q, u.inv]
      · rw [← q, u.inv]
    rw [g, g, o]
    by_cases q : τ x = w
    · have a : fm G x w = 1 := q ▸ ftau x
      have b : fm G x (τ w) = 0 := by rw [← q, u.inv, fm_diag]
      have c : fm G (τ x) w = 0 := by rw [q, fm_diag]
      rw [a, b, c, q, Matrix.one_apply_eq]; ring
    · rw [Matrix.one_apply_ne q]; ring
  rw [re]
  simp only [term, sum_add_distrib, sum_sub_distrib]
  have r1 : ∑ x : Fin N, ∑ w, fm G x w = (N : ℝ) * t := by
    simp only [sum_fm h]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have r2 : ∑ x : Fin N, ∑ w : Fin N, (1 : Mat N) (τ x) w = N := by
    simp [Matrix.one_apply]
  have r3 : ∑ x : Fin N, ∑ w, fm G x w * fm G x (τ w) = ∑ w, (fm G * fm G) w (τ w) := by
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun x _ => by rw [fm_symm x w]
  have r4 : ∑ x : Fin N, ∑ w, fm G x w * fm G (τ x) w = ∑ w, (fm G * fm G) w (τ w) := by
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun w _ => by rw [fm_symm (τ x) w]
  rw [r1, r2, r3, r4]
  unfold Tst
  ring

/-- `E Y(τ, ·)` up to `O(R / N^2)`. -/
theorem mean_Y_fine {R : ℝ} {τ : Perm (Fin N)} (u : Used G τ) (h : IsHost G N t) (s : Sizes N t) (hev : Even N)
    (hR : Reg G N t R) (R1 : 1 ≤ R) (RN : R ≤ N) :
    |ex G (fun σ => (Yst τ σ : ℝ)) -
      (((N : ℝ) * (N - 2 * t) + (Ust G τ - N)) * (1 + 2 * ((t : ℝ) / N) / ((N : ℝ) - 1 - t)) /
          ((N : ℝ) - 1 - t) ^ 2 -
        2 * ((N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2 + Tst G τ) / ((N : ℝ) - 1 - t) ^ 3)| ≤
      8000000 * R / (N : ℝ) ^ 2 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have R0 : 0 ≤ R := by linarith
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  set q := (t : ℝ) / N with hq
  have E : ex G (fun σ => (Yst τ σ : ℝ)) =
      ∑ x, ∑ y, cY G τ x y * ex G (fun σ => if σ x = y ∧ σ (τ x) = τ y then 1 else 0) := by
    rw [ex_congr (g := fun σ => ∑ x, ∑ y, cY G τ x y * (if σ x = y ∧ σ (τ x) = τ y then 1 else 0))
      (fun σ hσ => by
        rw [Yst_eq u hσ]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [ite_and]
        split_ifs <;> ring), ex_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ex_sum]
    exact sum_congr rfl fun y _ => ex_const_mul _ _
  set M := ∑ x, ∑ y, (cY G τ x y * (1 + 2 * q / j) / j ^ 2 -
      (cY G τ x y * fm G x (τ y) + cY G τ x y * fm G y (τ x)) / j ^ 3) with hM
  have sym : ∑ x, ∑ y, cY G τ x y * fm G y (τ x) = ∑ x, ∑ y, cY G τ x y * fm G x (τ y) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have : cY G τ y x = cY G τ x y := by
      unfold cY gi
      exact congrArg₂ (· * ·) (if_congr (G.adj_comm y x) rfl rfl) (if_congr (G.adj_comm (τ y) (τ x)) rfl rfl)
    rw [this]
  have Sc : ∑ x, ∑ y, cY G τ x y = (N : ℝ) * (N - 2 * t) + (Ust G τ - N) := by
    rw [← sum_gg h u.inv]; rfl
  have Mv : M = ((N : ℝ) * (N - 2 * t) + (Ust G τ - N)) * (1 + 2 * q / j) / j ^ 2 -
      2 * (∑ x, ∑ y, cY G τ x y * fm G x (τ y)) / j ^ 3 := by
    rw [hM]
    simp only [sum_sub_distrib, ← sum_div, sum_add_distrib, ← sum_mul]
    rw [sym, Sc]; ring
  have each : ∀ x y : Fin N, |cY G τ x y * ex G (fun σ => if σ x = y ∧ σ (τ x) = τ y then 1 else 0) -
      (cY G τ x y * (1 + 2 * q / j) / j ^ 2 -
        (cY G τ x y * fm G x (τ y) + cY G τ x y * fm G y (τ x)) / j ^ 3)| ≤ 6000000 * R / ((N : ℝ) ^ 2 * j ^ 2) := by
    intro x y
    have pos : 0 ≤ 6000000 * R / ((N : ℝ) ^ 2 * j ^ 2) := div_nonneg (by linarith) (by positivity)
    rcases cY_cases (G := G) τ x y with c | ⟨c, a1, a2⟩
    · simpa only [c, zero_mul, zero_div, add_zero, sub_zero, abs_zero] using pos
    have xy : x ≠ τ y := fun e => u.nadj y (by rw [← e]; exact a1.symm)
    have yx : y ≠ τ x := fun e => u.nadj x (e ▸ a1)
    have r := abs_ex_two_sub h s hev hR R0 RN a1 a2 (u.ne x).symm xy yx (u.ne y).symm
    rw [← hj, ← hq] at r
    have cr : (cross G (x, y) (τ x, τ y) : ℝ) = 2 + fm G x (τ y) + fm G y (τ x) := by
      have v : ∀ a b : Fin N, a ≠ b → fm G a b = if G.Adj b a then 0 else 1 := by
        intro a b ne
        rw [fm_apply]
        by_cases q : G.Adj a b
        · rw [if_neg (fun m => (mem_fN.1 m).2 q), if_pos q.symm]
        · rw [if_pos (mem_fN.2 ⟨ne.symm, q⟩), if_neg (fun w => q w.symm)]
      have n1 : ¬G.Adj (τ x) x := fun w => u.nadj x w.symm
      have n2 : ¬G.Adj (τ y) y := fun w => u.nadj y w.symm
      unfold cross
      simp only []
      rw [if_neg n1, if_neg n2, v x (τ y) xy, v y (τ x) yx]
      push_cast
      ring
    rw [cr] at r
    set p := ex G (fun σ => if σ x = y ∧ σ (τ x) = τ y then 1 else 0)
    have e : cY G τ x y * p - (cY G τ x y * (1 + 2 * q / j) / j ^ 2 -
        (cY G τ x y * fm G x (τ y) + cY G τ x y * fm G y (τ x)) / j ^ 3) =
        (j ^ 2 * p - 1 - (2 * (1 + q) - (2 + fm G x (τ y) + fm G y (τ x))) / j) / j ^ 2 := by
      rw [c]; field_simp; ring
    rw [e, abs_div, abs_of_pos (pow_pos j0 2), ← div_div]
    refine div_le_div_of_nonneg_right (r.trans ?_) (pow_nonneg j0.le 2)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have main : |ex G (fun σ => (Yst τ σ : ℝ)) - M| ≤ 6100000 * R / (N : ℝ) ^ 2 := by
    rw [E, hM, ← sum_sub_distrib]
    have tot : ∑ x : Fin N, ∑ y : Fin N, 6000000 * R / ((N : ℝ) ^ 2 * j ^ 2) = 6000000 * R / j ^ 2 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    refine le_trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)) (le_trans tot.le ?_)
    · rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => each x y)
    · rw [div_le_div_iff₀ (pow_pos j0 2) (pow_pos hN0 2)]
      have b := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
      have m := mul_le_mul_of_nonneg_left b (show 0 ≤ 6100000 * R by linarith)
      have z : 0 ≤ R * (N : ℝ) ^ 2 := by positivity
      nlinarith
  have U2 := sum_cY_f u h
  have cod : |∑ w, (fm G * fm G) w (τ w) - (t : ℝ) ^ 2| ≤ N * R := by
    have e : (t : ℝ) ^ 2 = ∑ w : Fin N, (t : ℝ) ^ 2 / N := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    rw [e, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ R fun w _ => ?_).trans (le_of_eq ?_))
    · exact abs_cod_sub hR (u.ne w).symm
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  have second : |M - (((N : ℝ) * (N - 2 * t) + (Ust G τ - N)) * (1 + 2 * q / j) / j ^ 2 -
      2 * ((N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2 + Tst G τ) / j ^ 3)| ≤ 100 * R / (N : ℝ) ^ 2 := by
    have e : M - (((N : ℝ) * (N - 2 * t) + (Ust G τ - N)) * (1 + 2 * q / j) / j ^ 2 -
        2 * ((N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2 + Tst G τ) / j ^ 3) =
        4 * (∑ w, (fm G * fm G) w (τ w) - (t : ℝ) ^ 2) / j ^ 3 := by
      rw [Mv, U2]; ring
    rw [e, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_pos (pow_pos j0 3),
      div_le_div_iff₀ (pow_pos j0 3) (pow_pos hN0 2)]
    have b := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 3
    have m := mul_le_mul_of_nonneg_left b (show 0 ≤ 100 * R by linarith)
    have m2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cod (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (N : ℝ))
    have z : 0 ≤ R * (N : ℝ) ^ 3 := by positivity
    nlinarith
  refine (abs_sub_le _ M _).trans ((add_le_add main second).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-! ## The two patterns -/

/-- Rounds `i, k, l, m`: `i ∈ A`, the others differ from `i`, `k ≠ l, m`. -/
def CT (A : Finset ℕ) (κ : Fin 4 → Fin t) : Prop :=
  (κ 0 : ℕ) ∈ A ∧ κ 1 ≠ κ 0 ∧ κ 2 ≠ κ 0 ∧ κ 3 ≠ κ 0 ∧ κ 1 ≠ κ 2 ∧ κ 1 ≠ κ 3

instance (A : Finset ℕ) : DecidablePred (CT (t := t) A) := fun κ => by unfold CT; infer_instance

/-- Vertices `x, w, z = σ_i x, y = σ_i w`; edges `xz, wy, xw, xy, zw`. -/
def ET : Fin 5 → Fin 4 × Fin 4 := ![(0, 2), (1, 3), (0, 1), (0, 3), (2, 1)]

def χT : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]

abbrev IT (N t : ℕ) (A : Finset ℕ) := patI N t 4 4 (CT (t := t) A)

theorem motif_T (A : Finset ℕ) : Motif t 5 (IT N t A) (patH (N := N) (t := t) ET χT) := by
  refine motif_pat (by norm_num) (by decide) (by decide) fun κ c e e' ne q => ?_
  obtain ⟨-, a, b, d, f, g⟩ := c
  fin_cases e <;> fin_cases e' <;> first
    | exact absurd rfl ne
    | decide
    | exact absurd q a
    | exact absurd q.symm a
    | exact absurd q b
    | exact absurd q.symm b
    | exact absurd q d
    | exact absurd q.symm d
    | exact absurd q f
    | exact absurd q.symm f
    | exact absurd q g
    | exact absurd q.symm g

/-- The sum over the four vertices of a pattern. -/
theorem sum_fin4 {α : Type*} [AddCommMonoid α] (f : Fin N → Fin N → Fin N → Fin N → α) :
    ∑ w : Fin 4 → Fin N, f (w 0) (w 1) (w 2) (w 3) = ∑ x, ∑ a, ∑ y, ∑ b, f x a y b := by
  rw [← (Fin.consEquiv fun _ : Fin 4 => Fin N).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 3 => Fin N).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 2 => Fin N).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 => Fin N).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_unique]
  rfl

theorem sum_range_A (A : Finset ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ (range t).filter (· ∈ A), f i = ∑ i : Fin t, if (i : ℕ) ∈ A then f i else 0 := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i ∈ A then f i else 0)]

theorem motif_T_eq {A : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) (hl : h.length = t) :
    (motif (IT N t A) (patH (N := N) (t := t) ET χT) h : ℝ) = ∑ i ∈ At A h, Tst (hostGraph h) (rnd h i) := by
  have ok : ∀ (κ : Fin 4 → Fin t) (v : Fin 4 → Fin N), (∀ e, rnd h (κ (χT e)) (v (ET e).1) = v (ET e).2) →
      ((CT A κ ∧ Function.Injective v) ↔ (κ 0 : ℕ) ∈ A) := by
    intro κ v q
    refine ⟨fun c => c.1.1, fun a => ?_⟩
    have q0 : rnd h (κ 0) (v 0) = v 2 := q 0
    have q1 : rnd h (κ 0) (v 1) = v 3 := q 1
    have q2 : rnd h (κ 1) (v 0) = v 1 := q 2
    have q3 : rnd h (κ 2) (v 0) = v 3 := q 3
    have q4 : rnd h (κ 3) (v 2) = v 1 := q 4
    have M : ∀ k : Fin t, Sequential.IsMatching (rnd h k) := fun k => rnd_matching hh (hl ▸ k.2)
    have v01 : v 0 ≠ v 1 := fun c => (M (κ 1)).1 (v 0) (q2.trans c.symm)
    have v02 : v 0 ≠ v 2 := fun c => (M (κ 0)).1 (v 0) (q0.trans c.symm)
    have v13 : v 1 ≠ v 3 := fun c => (M (κ 0)).1 (v 1) (q1.trans c.symm)
    have v03 : v 0 ≠ v 3 := fun c => (M (κ 2)).1 (v 0) (q3.trans c.symm)
    have v12 : v 1 ≠ v 2 := fun c => (M (κ 3)).1 (v 2) (q4.trans c)
    have v23 : v 2 ≠ v 3 := fun c => by
      have : v 0 = v 1 := (rnd h (κ 0)).injective (by rw [q0, q1, c])
      exact v01 this
    have inj : Function.Injective v := by
      intro a b e
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd e v01 | exact absurd e.symm v01
        | exact absurd e v02 | exact absurd e.symm v02
        | exact absurd e v03 | exact absurd e.symm v03
        | exact absurd e v12 | exact absurd e.symm v12
        | exact absurd e v13 | exact absurd e.symm v13
        | exact absurd e v23 | exact absurd e.symm v23
    refine ⟨⟨a, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩, inj⟩
    · rw [c, q0] at q2; exact v12 q2.symm
    · rw [c, q0] at q3; exact v23 q3
    · have r : rnd h (κ 0) (v 2) = v 0 := by rw [← q0]; exact (M (κ 0)).2 _
      rw [c, r] at q4; exact v01 q4
    · rw [c, q3] at q2; exact v13 q2.symm
    · have r : rnd h (κ 3) (v 1) = v 2 := by rw [← q4]; exact (M (κ 3)).2 _
      rw [← c] at r
      have s : rnd h (κ 1) (v 1) = v 0 := by rw [← q2]; exact (M (κ 1)).2 _
      exact v02 (s.symm.trans r)
  rw [motif_pat_eq (CT A) hh hl (fun κ _ => (κ 0 : ℕ) ∈ A) ok]
  have At_eq : At A h = (range t).filter (· ∈ A) := by rw [At, hl]
  rw [At_eq, sum_range_A A (fun i => Tst (hostGraph h) (rnd h i))]
  rw [← (Fin.consEquiv fun _ : Fin 4 => Fin t).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have c0 : ∀ κ' : Fin 3 → Fin t, (Fin.consEquiv fun _ : Fin 4 => Fin t) (i, κ') = Fin.cons i κ' := fun _ => rfl
  simp only [c0, Fin.cons_zero]
  split_ifs with a
  swap
  · simp
  simp only [one_mul]
  have prod : ∀ (κ' : Fin 3 → Fin t) (v : Fin 4 → Fin N),
      ∏ e, (if rnd h ((Fin.cons i κ' : Fin 4 → Fin t) (χT e)) (v (ET e).1) = v (ET e).2 then (1 : ℝ) else 0) =
      (if rnd h i (v 0) = v 2 then 1 else 0) * (if rnd h i (v 1) = v 3 then 1 else 0) *
        (if rnd h (κ' 0) (v 0) = v 1 then 1 else 0) * (if rnd h (κ' 1) (v 0) = v 3 then 1 else 0) *
        (if rnd h (κ' 2) (v 2) = v 1 then 1 else 0) := by
    intro κ' v
    rw [Fin.prod_univ_five]
    rfl
  simp only [prod]
  rw [sum_comm]
  rw [sum_fin4 (fun x w z y => ∑ κ' : Fin 3 → Fin t, (if rnd h i x = z then (1 : ℝ) else 0) *
    (if rnd h i w = y then 1 else 0) * (if rnd h (κ' 0) x = w then 1 else 0) *
    (if rnd h (κ' 1) x = y then 1 else 0) * (if rnd h (κ' 2) z = w then 1 else 0))]
  unfold Tst
  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  have inner : ∀ z y : Fin N, ∑ κ' : Fin 3 → Fin t, (if rnd h i x = z then (1 : ℝ) else 0) *
      (if rnd h i w = y then 1 else 0) * (if rnd h (κ' 0) x = w then 1 else 0) *
      (if rnd h (κ' 1) x = y then 1 else 0) * (if rnd h (κ' 2) z = w then 1 else 0) =
      (if rnd h i x = z then 1 else 0) * (if rnd h i w = y then 1 else 0) *
        (fm (hostGraph h) x w * fm (hostGraph h) x y * fm (hostGraph h) z w) := by
    intro z y
    rw [fm_round hh hl x w, fm_round hh hl x y, fm_round hh hl z w]
    rw [← (Fin.consEquiv fun _ : Fin 3 => Fin t).sum_comp, Fintype.sum_prod_type]
    rw [sum_mul_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin 2 => Fin t).sum_comp, Fintype.sum_prod_type]
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin 1 => Fin t).sum_comp, Fintype.sum_prod_type]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_unique]
    show (if rnd h i x = z then (1 : ℝ) else 0) * (if rnd h i w = y then 1 else 0) *
      (if rnd h k x = w then 1 else 0) * (if rnd h l x = y then 1 else 0) * (if rnd h m z = w then 1 else 0) = _
    ring
  simp only [inner]
  rw [sum_eq_single (rnd h i x), sum_eq_single (rnd h i w)]
  · simp
  · intro y _ q
    rw [if_neg (Ne.symm q)]; ring
  · simp
  · intro z _ q
    refine sum_eq_zero fun y _ => ?_
    rw [if_neg (Ne.symm q)]; ring
  · simp

/-- Rounds `i, k, l`: `i ∈ A`, `k, l ≠ i`. -/
def CV (A : Finset ℕ) (κ : Fin 3 → Fin t) : Prop := (κ 0 : ℕ) ∈ A ∧ κ 1 ≠ κ 0 ∧ κ 2 ≠ κ 0

instance (A : Finset ℕ) : DecidablePred (CV (t := t) A) := fun κ => by unfold CV; infer_instance

/-- Vertices `x, a, σ_i x, σ_i a`. -/
def EV : Fin 4 → Fin 4 × Fin 4 := ![(0, 2), (1, 3), (0, 1), (2, 3)]

def χV : Fin 4 → Fin 3 := ![0, 0, 1, 2]

abbrev IV (N t : ℕ) (A : Finset ℕ) := patI N t 4 3 (CV (t := t) A)

theorem motif_V (A : Finset ℕ) : Motif t 4 (IV N t A) (patH (N := N) (t := t) EV χV) := by
  refine motif_pat (by norm_num) (by decide) (by decide) fun κ c e e' ne q => ?_
  obtain ⟨-, a, b⟩ := c
  fin_cases e <;> fin_cases e' <;> first
    | exact absurd rfl ne
    | decide
    | exact absurd q a
    | exact absurd q.symm a
    | exact absurd q b
    | exact absurd q.symm b

theorem motif_V_eq {A : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) (hl : h.length = t) :
    (motif (IV N t A) (patH (N := N) (t := t) EV χV) h : ℝ) = Vst A h := by
  have ok : ∀ (κ : Fin 3 → Fin t) (v : Fin 4 → Fin N), (∀ e, rnd h (κ (χV e)) (v (EV e).1) = v (EV e).2) →
      ((CV A κ ∧ Function.Injective v) ↔ ((κ 0 : ℕ) ∈ A ∧ v 1 ≠ v 0 ∧ v 1 ≠ v 2)) := by
    intro κ v q
    have q0 : rnd h (κ 0) (v 0) = v 2 := q 0
    have q1 : rnd h (κ 0) (v 1) = v 3 := q 1
    have q2 : rnd h (κ 1) (v 0) = v 1 := q 2
    have q3 : rnd h (κ 2) (v 2) = v 3 := q 3
    have M : ∀ k : Fin t, Sequential.IsMatching (rnd h k) := fun k => rnd_matching hh (hl ▸ k.2)
    refine ⟨fun c => ⟨c.1.1, fun e => absurd (c.2 e) (by decide), fun e => absurd (c.2 e) (by decide)⟩, fun a => ?_⟩
    obtain ⟨a, n10, n12⟩ := a
    have v02 : v 0 ≠ v 2 := fun c => (M (κ 0)).1 (v 0) (q0.trans c.symm)
    have v13 : v 1 ≠ v 3 := fun c => (M (κ 0)).1 (v 1) (q1.trans c.symm)
    have v23 : v 2 ≠ v 3 := fun c => (M (κ 2)).1 (v 2) (q3.trans c.symm)
    have v01 : v 0 ≠ v 1 := n10.symm
    have v03 : v 0 ≠ v 3 := fun c => by
      have : rnd h (κ 0) (v 2) = v 0 := by rw [← q0]; exact (M (κ 0)).2 _
      exact n12 ((rnd h (κ 0)).injective (by rw [q1, ← c, this]))
    have v12 : v 1 ≠ v 2 := n12
    have inj : Function.Injective v := by
      intro a b e
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd e v01 | exact absurd e.symm v01
        | exact absurd e v02 | exact absurd e.symm v02
        | exact absurd e v03 | exact absurd e.symm v03
        | exact absurd e v12 | exact absurd e.symm v12
        | exact absurd e v13 | exact absurd e.symm v13
        | exact absurd e v23 | exact absurd e.symm v23
    refine ⟨⟨a, fun c => ?_, fun c => ?_⟩, inj⟩
    · rw [c, q0] at q2; exact v12 q2.symm
    · have r : rnd h (κ 0) (v 2) = v 0 := by rw [← q0]; exact (M (κ 0)).2 _
      rw [c, r] at q3; exact v03 q3
  rw [motif_pat_eq (CV A) hh hl (fun κ v => (κ 0 : ℕ) ∈ A ∧ v 1 ≠ v 0 ∧ v 1 ≠ v 2) ok]
  have At_eq : At A h = (range t).filter (· ∈ A) := by rw [At, hl]
  unfold Vst
  rw [At_eq, sum_range_A A (fun i => Ust (hostGraph h) (rnd h i) - N)]
  rw [← (Fin.consEquiv fun _ : Fin 3 => Fin t).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have c0 : ∀ κ' : Fin 2 → Fin t, (Fin.consEquiv fun _ : Fin 3 => Fin t) (i, κ') = Fin.cons i κ' := fun _ => rfl
  simp only [c0, Fin.cons_zero]
  split_ifs with a
  swap
  · refine sum_eq_zero fun κ' _ => sum_eq_zero fun v _ => ?_
    rw [if_neg (fun w => a w.1), zero_mul]
  have prod : ∀ (κ' : Fin 2 → Fin t) (v : Fin 4 → Fin N),
      (if (i : ℕ) ∈ A ∧ v 1 ≠ v 0 ∧ v 1 ≠ v 2 then (1 : ℝ) else 0) *
      ∏ e, (if rnd h ((Fin.cons i κ' : Fin 3 → Fin t) (χV e)) (v (EV e).1) = v (EV e).2 then (1 : ℝ) else 0) =
      (if v 1 ≠ v 0 ∧ v 1 ≠ v 2 then (1 : ℝ) else 0) *
      ((if rnd h i (v 0) = v 2 then 1 else 0) * (if rnd h i (v 1) = v 3 then 1 else 0) *
        (if rnd h (κ' 0) (v 0) = v 1 then 1 else 0) * (if rnd h (κ' 1) (v 2) = v 3 then 1 else 0)) := by
    intro κ' v
    rw [Fin.prod_univ_four, if_congr (and_iff_right a) rfl rfl]
    rfl
  simp only [prod]
  rw [sum_comm]
  rw [sum_fin4 (fun x y z w => ∑ κ' : Fin 2 → Fin t, (if y ≠ x ∧ y ≠ z then (1 : ℝ) else 0) *
    ((if rnd h i x = z then 1 else 0) * (if rnd h i y = w then 1 else 0) *
    (if rnd h (κ' 0) x = y then 1 else 0) * (if rnd h (κ' 1) z = w then 1 else 0)))]
  have inner : ∀ x y z w : Fin N, ∑ κ' : Fin 2 → Fin t, (if y ≠ x ∧ y ≠ z then (1 : ℝ) else 0) *
      ((if rnd h i x = z then 1 else 0) * (if rnd h i y = w then 1 else 0) *
      (if rnd h (κ' 0) x = y then 1 else 0) * (if rnd h (κ' 1) z = w then 1 else 0)) =
      (if y ≠ x ∧ y ≠ z then (1 : ℝ) else 0) * (if rnd h i x = z then 1 else 0) *
        (if rnd h i y = w then 1 else 0) * (fm (hostGraph h) x y * fm (hostGraph h) z w) := by
    intro x y z w
    rw [fm_round hh hl x y, fm_round hh hl z w]
    rw [← (Fin.consEquiv fun _ : Fin 2 => Fin t).sum_comp, Fintype.sum_prod_type]
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin 1 => Fin t).sum_comp, Fintype.sum_prod_type]
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_unique]
    show (if y ≠ x ∧ y ≠ z then (1 : ℝ) else 0) * ((if rnd h i x = z then 1 else 0) *
      (if rnd h i y = w then 1 else 0) * (if rnd h k x = y then 1 else 0) * (if rnd h l z = w then 1 else 0)) = _
    ring
  simp only [inner]
  have M : Sequential.IsMatching (rnd h i) := rnd_matching hh (show (i : ℕ) < h.length by rw [hl]; exact i.2)
  have collapse : ∀ x y : Fin N, ∑ z, ∑ w, (if y ≠ x ∧ y ≠ z then (1 : ℝ) else 0) *
      (if rnd h i x = z then 1 else 0) * (if rnd h i y = w then 1 else 0) *
      (fm (hostGraph h) x y * fm (hostGraph h) z w) =
      fm (hostGraph h) x y * fm (hostGraph h) (rnd h i x) (rnd h i y) -
        (if y = rnd h i x then 1 else 0) := by
    intro x y
    rw [sum_eq_single (rnd h i x), sum_eq_single (rnd h i y)]
    · rw [if_pos rfl, if_pos rfl, mul_one, mul_one]
      by_cases e : y = rnd h i x
      · rw [if_pos e, if_neg (fun w => w.2 e), zero_mul, e, M.2, rnd_fm hh (show (i : ℕ) < h.length by rw [hl]; exact i.2)]
        have := rnd_fm hh (show (i : ℕ) < h.length by rw [hl]; exact i.2) x
        rw [fm_symm, this]; ring
      · rw [if_neg e, sub_zero]
        by_cases d : y = x
        · rw [d, fm_diag]; ring
        · rw [if_pos ⟨d, e⟩, one_mul]
    · intro w _ q
      rw [if_neg (Ne.symm q)]; ring
    · simp
    · intro z _ q
      refine sum_eq_zero fun w _ => ?_
      rw [if_neg (Ne.symm q)]; ring
    · simp
  simp only [collapse, sum_sub_distrib]
  unfold Ust
  congr 1
  simp

end Schedules
