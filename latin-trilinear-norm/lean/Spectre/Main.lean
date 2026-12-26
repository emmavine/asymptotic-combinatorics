module

public import Spectre.Steps

/-!
# The theorem from its steps
-/

@[expose] public section


namespace Spectre

open Filter Finset Equiv Intercalates
open scoped Topology Classical

variable {n : ℕ}

/-! ## The three linear forms -/

theorem firstTri_x (h : List (Perm (Fin n))) (x y z : Fin n → ℝ) : firstTri h x y z =
    ∑ r : Fin n, (if r.val < n / 1000 then (∑ c, y c * z (row h r c) - (∑ c, y c) * (∑ s, z s) / n) else 0) * x r := by
  unfold firstTri
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

theorem firstTri_y (h : List (Perm (Fin n))) (x y z : Fin n → ℝ) : firstTri h x y z =
    ∑ c, (∑ r : Fin n, if r.val < n / 1000 then x r * (z (row h r c) - (∑ s, z s) / n) else 0) * y c := by
  unfold firstTri
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · have t : x r * ((∑ c, y c * ∑ s, z s) / n) = ∑ c, x r * ((∑ s, z s) / n) * y c := by
      rw [← mul_sum, ← sum_mul]; ring
    rw [mul_sub, mul_sum, t, ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by ring
  · simp

theorem firstTri_z (h : List (Perm (Fin n))) (x y z : Fin n → ℝ) : firstTri h x y z =
    ∑ s, (∑ r : Fin n, if r.val < n / 1000 then x r * (y ((row h r).symm s) - (∑ c, y c) / n) else 0) * z s := by
  unfold firstTri
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · have e : ∑ c, y c * z (row h r c) = ∑ s, y ((row h r).symm s) * z s := by
      rw [← Equiv.sum_comp (row h r) fun s => y ((row h r).symm s) * z s]
      exact sum_congr rfl fun c _ => by rw [symm_apply_apply]
    have t : x r * ((∑ c, y c * ∑ s, z s) / n) = ∑ s, x r * ((∑ c, y c) / n) * z s := by
      rw [← mul_sum, ← sum_mul]; ring
    rw [e, mul_sub, mul_sum, t, ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by ring
  · simp

/-! ## Light and heavy -/

/-- The light part of `x ⊗ y ⊗ z`. -/
noncomputable def lightF (x y z : Fin n → ℝ) (r : ℕ) (c s : Fin n) : ℝ :=
  if hr : r < n then (if |x ⟨r, hr⟩ * y c * z s| ≤ 16 / n then x ⟨r, hr⟩ * y c * z s else 0) else 0

theorem lightF_le (x y z : Fin n → ℝ) (r : ℕ) (c s : Fin n) : |lightF x y z r c s| ≤ 16 / n := by
  unfold lightF
  split_ifs with h1 h2
  · exact h2
  · rw [abs_zero]; positivity
  · rw [abs_zero]; positivity

theorem sum_rows (f : ℕ → ℝ) : ∑ r ∈ range (n / 1000), f r = ∑ r : Fin n, if r.val < n / 1000 then f r.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r < n / 1000 then f r else 0) n, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [mem_range, mem_filter]
  have := Nat.div_le_self n 1000
  omega

theorem sum_cube (x y z : Fin n → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1) (hy : ∑ i, y i ^ 2 ≤ 1) (hz : ∑ i, z i ^ 2 ≤ 1) :
    ∑ r, ∑ c, ∑ s, (x r * y c * z s) ^ 2 ≤ 1 := by
  have e : ∑ r, ∑ c, ∑ s, (x r * y c * z s) ^ 2 = (∑ i, x i ^ 2) * (∑ i, y i ^ 2) * (∑ i, z i ^ 2) := by
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  have a : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have b : 0 ≤ ∑ i, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [e]
  exact mul_le_one₀ (mul_le_one₀ hx a hy) b hz

theorem lightF_sq (x y z : Fin n → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1) (hy : ∑ i, y i ^ 2 ≤ 1) (hz : ∑ i, z i ^ 2 ≤ 1) :
    ∑ r ∈ range (n / 1000), ∑ c, ∑ s, lightF x y z r c s ^ 2 ≤ 1 := by
  refine le_trans ?_ (sum_cube x y z hx hy hz)
  rw [sum_rows fun r => ∑ c, ∑ s, lightF x y z r c s ^ 2]
  refine sum_le_sum fun r _ => ?_
  have nn : 0 ≤ ∑ c, ∑ s, (x r * y c * z s) ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  split_ifs
  · refine sum_le_sum fun c _ => sum_le_sum fun s _ => ?_
    unfold lightF
    rw [dif_pos r.isLt]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  · exact nn

/-- `Λ = (I) + (II) - (III)`. -/
theorem firstTri_le (hn : 0 < n) (h : List (Perm (Fin n))) (x y z : Fin n → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1)
    (hy : ∑ i, y i ^ 2 ≤ 1) (hz : ∑ i, z i ^ 2 ≤ 1) :
    |firstTri h x y z| ≤ |dev (lightF x y z) h| + heavySum h x y z + 1 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the heavy part of the product
  set H : Fin n → Fin n → Fin n → ℝ := fun r c s =>
    if |x r * y c * z s| ≤ 16 / n then 0 else x r * y c * z s with hH
  have sp : ∀ r c s, x r * y c * z s = lightF x y z r.val c s + H r c s := by
    intro r c s
    simp only [hH]
    unfold lightF
    rw [dif_pos r.isLt]
    split_ifs <;> simp
  have e : firstTri h x y z = dev (lightF x y z) h +
      (∑ r : Fin n, if r.val < n / 1000 then ∑ c, H r c (row h r c) else 0) -
      ∑ r : Fin n, if r.val < n / 1000 then (∑ c, ∑ s, H r c s) / n else 0 := by
    unfold firstTri dev
    rw [sum_rows fun r => along (lightF x y z r) (row h r) - (∑ c, ∑ s, lightF x y z r c s) / n, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    split_ifs
    · have a : x r * ∑ c, y c * z (row h r c) = ∑ c, lightF x y z r c (row h r c) + ∑ c, H r c (row h r c) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun c _ => by rw [← sp r c, mul_assoc]
      have b : x r * ((∑ c, y c) * ∑ s, z s) = ∑ c, ∑ s, lightF x y z r c s + ∑ c, ∑ s, H r c s := by
        rw [← sum_add_distrib, sum_mul, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [← sum_add_distrib, mul_sum, mul_sum]
        exact sum_congr rfl fun s _ => by rw [← sp r c s, mul_assoc]
      unfold along
      rw [mul_sub, a, ← mul_div_assoc, b]
      ring
    · simp
  have II : |∑ r : Fin n, if r.val < n / 1000 then ∑ c, H r c (row h r c) else 0| ≤ heavySum h x y z := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    split_ifs
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
      simp only [hH]
      by_cases t : |x r * y c * z (row h r c)| ≤ 16 / n
      · rw [if_pos t, if_neg (not_lt.2 t), abs_zero]
      · rw [if_neg t, if_pos (not_le.1 t)]
    · rw [abs_zero]
  have III : |∑ r : Fin n, if r.val < n / 1000 then (∑ c, ∑ s, H r c s) / n else 0| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun r _ => ?_) (sum_cube x y z hx hy hz))
    have nn : 0 ≤ ∑ c, ∑ s, (x r * y c * z s) ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    split_ifs
    · rw [abs_div, abs_of_pos n0, div_le_iff₀ n0, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
      simp only [hH]
      split_ifs with t
      · rw [abs_zero]; positivity
      · rw [not_le, div_lt_iff₀ n0] at t
        have a0 := abs_nonneg (x r * y c * z s)
        rw [← sq_abs (x r * y c * z s)]
        generalize |x r * y c * z s| = u at t a0 ⊢
        have := mul_nonneg a0 (show 0 ≤ u * n - 1 by linarith)
        linarith [show u * (u * n - 1) = u ^ 2 * n - u by ring]
    · rwa [abs_zero]
  rw [e]
  have t1 := abs_sub (dev (lightF x y z) h + ∑ r : Fin n, if r.val < n / 1000 then ∑ c, H r c (row h r c) else 0)
    (∑ r : Fin n, if r.val < n / 1000 then (∑ c, ∑ s, H r c s) / n else 0)
  have t2 := abs_add_le (dev (lightF x y z) h) (∑ r : Fin n, if r.val < n / 1000 then ∑ c, H r c (row h r c) else 0)
  linarith

/-! ## The assembly -/

theorem firstRows_of_steps (L : LightTail) (N : Net) (H : HeavyBound) : FirstRows := by
  obtain ⟨C₁, n₁, L⟩ := L 13
  obtain ⟨C₂, H⟩ := H
  set M := C₁ + C₂ + 1 with hM
  refine ⟨8 * M, ?_⟩
  have up := (((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-1)).le (by
    rw [Real.exp_lt_one_iff]; norm_num)).const_mul 2).add H)
  rw [mul_zero, zero_add] at up
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ up
  · have := Schedules.Kern.E_mono (K := qKern n) (n := n / 1000) (h := []) (f := fun _ => (0 : ℝ))
      (g := fun h => if ∃ x y z : Fin n → ℝ, 8 * M * (norm2 x * norm2 y * norm2 z) < |firstTri h x y z| then (1 : ℝ)
        else 0) fun _ _ => by split_ifs <;> norm_num
    rwa [Schedules.Kern.E_const] at this
  filter_upwards [eventually_ge_atTop (max n₁ 1)] with n hn
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : 0 < n := le_trans (le_max_right _ _) hn
  obtain ⟨S, cS, unit, net⟩ := N n hn0
  set heavyBad : List (Perm (Fin n)) → Prop := fun h => ∃ x y z : Fin n → ℝ, ∑ i, x i ^ 2 ≤ 1 ∧
    ∑ i, y i ^ 2 ≤ 1 ∧ ∑ i, z i ^ 2 ≤ 1 ∧ C₂ < heavySum h x y z with hB
  have pt : ∀ h : List (Perm (Fin n)), (if ∃ x y z : Fin n → ℝ, 8 * M * (norm2 x * norm2 y * norm2 z) <
      |firstTri h x y z| then (1 : ℝ) else 0) ≤
      (∑ p ∈ S ×ˢ S ×ˢ S, if C₁ < |dev (lightF p.1 p.2.1 p.2.2) h| then (1 : ℝ) else 0) +
        if heavyBad h then 1 else 0 := by
    intro h
    have nn : ∀ p ∈ S ×ˢ S ×ˢ S, (0 : ℝ) ≤ if C₁ < |dev (lightF p.1 p.2.1 p.2.2) h| then (1 : ℝ) else 0 :=
      fun p _ => by split_ifs <;> norm_num
    have s0 := sum_nonneg nn
    by_cases hb : heavyBad h
    · rw [if_pos hb]; split_ifs <;> linarith
    rw [if_neg hb, add_zero]
    by_cases lb : ∃ p ∈ S ×ˢ S ×ˢ S, C₁ < |dev (lightF p.1 p.2.1 p.2.2) h|
    · obtain ⟨p, hp, c⟩ := lb
      have := single_le_sum nn hp
      rw [if_pos c] at this
      split_ifs <;> linarith
    push Not at lb
    rw [if_neg]
    · exact s0
    rintro ⟨x, y, z, bad⟩
    have on_net : ∀ v ∈ S, ∀ w ∈ S, ∀ u ∈ S, |firstTri h v w u| ≤ M := by
      intro v hv w hw u hu
      have a := firstTri_le hn0 h v w u (unit v hv) (unit w hw) (unit u hu)
      have b := lb (v, w, u) (mem_product.2 ⟨hv, mem_product.2 ⟨hw, hu⟩⟩)
      have c : heavySum h v w u ≤ C₂ := by
        by_contra q
        exact hb ⟨v, w, u, unit v hv, unit w hw, unit u hu, not_le.1 q⟩
      rw [hM]; linarith
    have s1 : ∀ w ∈ S, ∀ u ∈ S, |firstTri h x w u| ≤ 2 * M * norm2 x := by
      intro w hw u hu
      rw [firstTri_x]
      exact net _ M (fun v hv => by rw [← firstTri_x]; exact on_net v hv w hw u hu) x
    have s2 : ∀ u ∈ S, |firstTri h x y u| ≤ 2 * (2 * M * norm2 x) * norm2 y := by
      intro u hu
      rw [firstTri_y]
      exact net _ _ (fun w hw => by rw [← firstTri_y]; exact s1 w hw u hu) y
    have s3 : |firstTri h x y z| ≤ 2 * (2 * (2 * M * norm2 x) * norm2 y) * norm2 z := by
      rw [firstTri_z]
      exact net _ _ (fun u hu => by rw [← firstTri_z]; exact s2 u hu) z
    refine absurd bad (not_lt.2 (s3.trans (le_of_eq ?_)))
    ring
  refine (Schedules.Kern.E_mono (K := qKern n) fun h _ => pt h).trans ?_
  rw [Schedules.Kern.E_add, Schedules.Kern.E_sum]
  refine add_le_add ?_ le_rfl
  have each : ∀ p ∈ S ×ˢ S ×ˢ S, (qKern n).E (n / 1000)
      (fun h => if C₁ < |dev (lightF p.1 p.2.1 p.2.2) h| then (1 : ℝ) else 0) [] ≤ 2 * Real.exp (-(13 * n)) := by
    intro p hp
    obtain ⟨a, b⟩ := mem_product.1 hp
    obtain ⟨b, c⟩ := mem_product.1 b
    exact L n hn1 _ (lightF_le _ _ _) (lightF_sq _ _ _ (unit _ a) (unit _ b) (unit _ c))
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul, card_product, card_product]
  have c48 : ((48 : ℝ)) ≤ Real.exp 4 := by
    have := Real.exp_one_gt_d9
    have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (48 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have cR : ((S.card : ℕ) : ℝ) ≤ Real.exp (4 * n) := by
    have a : ((S.card : ℕ) : ℝ) ≤ 48 ^ n := by exact_mod_cast cS
    refine a.trans ((pow_le_pow_left₀ (by norm_num) c48 n).trans (le_of_eq ?_))
    rw [← Real.exp_nat_mul]; congr 1; ring
  have c0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have cube : ((S.card * (S.card * S.card) : ℕ) : ℝ) ≤ Real.exp (12 * n) := by
    push_cast
    refine (mul_le_mul cR (mul_le_mul cR cR c0 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans
      (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine (mul_le_mul_of_nonneg_right cube (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
  congr 2; ring

/-- **The theorem from its steps.** -/
theorem trilinear_of_steps (B : Bernstein) (L : LightStep) (N : Net) (H : HeavyBound) (R : Transfer) :
    TheoremTrilinear :=
  R (firstRows_of_steps (L B) N H)

end Spectre
