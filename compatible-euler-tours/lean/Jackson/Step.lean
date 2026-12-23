module

public import Jackson.OneStep

/-! # One round of the random phase, as an invariant with a deterministic reply -/

@[expose] public section

namespace Jackson
open Finset Real Function Module Filter
open scoped InnerProductSpace

/-- The slowly growing parameter `n ≈ exp (√(log v))`. -/
lemma params {e : ℝ} (he : 0 < e) (p : ℕ → Prop) (hp : ∀ᶠ n in atTop, p n) : ∃ v₀ : ℕ, ∀ v : ℕ, v₀ ≤ v →
    ∃ n : ℕ, p n ∧ 1 ≤ log n ∧ log v ≤ 4 * log n ^ 2 ∧ log n ^ 2 ≤ log v ∧ (n : ℝ) ^ 40 ≤ (v : ℝ) ^ (e / 2) := by
  have t1 : Tendsto (fun v : ℕ => √(log v)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have t2 : Tendsto (fun v : ℕ => ⌊exp √(log v)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp t1)
  have ev := (t2.eventually hp).and ((t1.eventually (eventually_ge_atTop (max 4 (80 / e)))).and (eventually_ge_atTop 1))
  obtain ⟨v₀, h⟩ := eventually_atTop.1 ev
  refine ⟨v₀, fun v hv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h v hv
  set S := √(log v) with hS
  have S4 : 4 ≤ S := (le_max_left _ _).trans h2
  have S5 : 80 / e ≤ S := (le_max_right _ _).trans h2
  have v1 : (1:ℝ) ≤ v := by exact_mod_cast h3
  have v0 : (0:ℝ) < v := by linarith
  have S2 : S ^ 2 = log v := sq_sqrt (log_nonneg v1)
  set n := ⌊exp S⌋₊ with hn
  have e2 : 2 ≤ exp S := by linarith [add_one_le_exp S]
  have n1 : (n:ℝ) ≤ exp S := Nat.floor_le (exp_pos _).le
  have n2 : exp S / 2 ≤ n := by
    have := Nat.lt_floor_add_one (exp S)
    rw [← hn] at this; linarith
  have n0 : (0:ℝ) < n := by linarith
  have l1 : log n ≤ S := (log_le_log n0 n1).trans (le_of_eq (log_exp S))
  have l2 : S - 1 ≤ log n := by
    have := log_le_log (by positivity) n2
    rw [log_div (exp_pos _).ne' (by norm_num), log_exp] at this
    have h2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    linarith
  refine ⟨n, h1, by linarith, by rw [← S2]; nlinarith, by rw [← S2]; nlinarith, ?_⟩
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow v0, ← S2]
  have := (div_le_iff₀ he).1 S5
  push_cast; nlinarith

set_option maxHeartbeats 6400000 in
open Classical in
/-- **One round of the random phase**, as an invariant with a deterministic reply. `d` is the nominal degree. -/
theorem oneStep (b : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) : ∃ v₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (D : ℕ), IsKind K D → v₀ ≤ Fintype.card V →
    ∃ Pot : ℕ → SimpleGraph V → Prop,
      (∀ (H : SimpleGraph V) (d : ℕ), (∀ x y, H.Adj x y → K.Adj x y) → d ≤ D → (D : ℝ) - (Fintype.card V : ℝ) ^ (1 - e) ≤ d →
        (∀ x, ((univ.filter fun y => K.Adj x y ∧ ¬ H.Adj x y).card : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - e)) → Pot d H) ∧
      ∀ (H : SimpleGraph V) (d : ℕ) (F : V → V) (Z : SimpleGraph V) (l : ℝ), (∀ x y, H.Adj x y → K.Adj x y) → Pot d H →
        (Fintype.card V : ℝ) ^ e ≤ d → d ≤ D → l * (Fintype.card V : ℝ) ^ (e / 2) ≤ d → (∀ x, |(dg H x : ℝ) - d| ≤ l) →
        Involutive F → (∀ x, F x ≠ x → K.Adj x (F x)) →
        ((univ.filter fun x => F x = x).card : ℝ) ≤ l → DegLE b Z →
        ∃ P, Solves F P ∧ (∀ x, P x ≠ x → H.Adj x (P x) ∧ ¬ Z.Adj x (P x)) ∧ Pot (d - 1) (remove H P) := by
  obtain ⟨n₀, hlaw⟩ := kindLaw (ε₀ := e / 2) (by linarith)
  have ev : ∀ᶠ n : ℕ in atTop, (n₀ ≤ n ∧ (10 ^ 8 * (b + 1) ≤ n)) ∧ (300 * (2 + 8 * log n ^ 2) ≤ √√(n:ℝ) ∧ 1 ≤ e / 2 * log n ^ 2) := by
    have h1 : ∀ᶠ x : ℝ in atTop, 300 * (2 + 8 * log x ^ 2) ≤ √√x := by
      have a1 := (isLittleO_pow_log_id_atTop (n := 2)).bound (show (0:ℝ) < 1 / 100000 by norm_num)
      have a2 : Tendsto (fun x : ℝ => √√x) atTop atTop := tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
      filter_upwards [a2.eventually a1, a2.eventually_ge_atTop 1000000, eventually_gt_atTop 0] with x hx h2 h0
      have h3 : 0 ≤ √√x := sqrt_nonneg _
      simp only [norm_eq_abs, id, abs_of_nonneg h3, abs_of_nonneg (sq_nonneg (log √√x))] at hx
      rw [log_sqrt (sqrt_nonneg _), log_sqrt h0.le] at hx
      nlinarith
    have h2 : ∀ᶠ x : ℝ in atTop, 1 ≤ e / 2 * log x ^ 2 := by
      filter_upwards [tendsto_log_atTop.eventually_ge_atTop (1 + 2 / e)] with x hx
      have h3 : 0 < 2 / e := by positivity
      have h4 : 2 / e ≤ log x ^ 2 := by nlinarith
      have := (div_le_iff₀ he).1 h4; linarith
    exact ((eventually_ge_atTop _).and (eventually_ge_atTop _)).and
      ((tendsto_natCast_atTop_atTop.eventually h1).and (tendsto_natCast_atTop_atTop.eventually h2))
  obtain ⟨v₀, hv₀⟩ := params he _ ev
  refine ⟨max v₀ 2, fun V _ _ K D hK hv => ?_⟩
  obtain ⟨n, ⟨⟨hn0, hnb⟩, hθ1, hℓ⟩, l1, hu, hu', hW⟩ := hv₀ _ ((le_max_left _ _).trans hv)
  set v : ℝ := (Fintype.card V : ℝ) with hvd
  have v2 : (2:ℝ) ≤ v := by rw [hvd]; exact_mod_cast (le_max_right _ _).trans hv
  have v0 : 0 < v := by linarith
  set W := v ^ (e / 2) with hWd
  have W2 : v ^ e = W ^ 2 := by rw [hWd, ← rpow_natCast, ← rpow_mul v0.le]; congr 1; push_cast; ring
  have W3 : v ^ (1 - e) = v / W ^ 2 := by rw [← W2, rpow_sub v0, rpow_one]
  have W4 : W ^ 2 ≤ v := by rw [← W2]; exact (rpow_le_rpow_of_exponent_le (by linarith) he1.le).trans (le_of_eq (rpow_one v))
  rw [W2, W3]
  have nb : (10:ℝ) ^ 8 * (b + 1) ≤ n := by exact_mod_cast hnb
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have n8 : (10:ℝ) ^ 8 ≤ n := by nlinarith
  have n1 : (1:ℝ) ≤ n := by linarith
  have n0 : (0:ℝ) < n := by linarith
  have Wn : (n:ℝ) ^ 4 ≤ W := (pow_le_pow_right₀ n1 (by norm_num)).trans hW
  have Wn1 : (n:ℝ) ≤ W := (le_self_pow₀ n1 (by norm_num)).trans Wn
  have Wn2 : (n:ℝ) ^ 2 ≤ W := (pow_le_pow_right₀ n1 (by norm_num)).trans Wn
  have W0 : 0 < W := by linarith
  set s := √(n:ℝ) with hs
  have s2 : s ^ 2 = n := sq_sqrt n0.le
  have s4 : 10 ^ 4 ≤ s := le_sqrt_of_sq_le (by linarith)
  set θ := √s with hθ
  have θ2 : θ ^ 2 = s := sq_sqrt (by linarith)
  have θ100 : 100 ≤ θ := le_sqrt_of_sq_le (by linarith)
  have θs : θ ≤ s := by nlinarith
  have sn : s ≤ n := by nlinarith
  have hD1 : (D:ℝ) ≤ v := Nat.cast_le.2 hK.card_le
  have hD2 : v ≤ 2 * D := by rw [hvd]; exact_mod_cast hK.le_card
  have D0 : (0:ℝ) < D := by linarith
  have hD0 : 0 < D := by exact_mod_cast D0
  have hv0 : 0 < Fintype.card V := by omega
  refine ⟨PotOK K D θ, fun H d hH hdD hd hmiss => ?_, fun H d F Z l hH hP hd hdD hl hdeg hF bF hfree hZ => ?_⟩
  · -- the start
    set μ := v / W ^ 2 with hμ
    have μ1 : μ ≤ v / 10 ^ 8 := div_le_div_of_nonneg_left v0.le (by norm_num) (by nlinarith)
    have μ0 : 0 ≤ μ := by positivity
    have hdD' : (d:ℝ) ≤ D := by exact_mod_cast hdD
    have dD : (D:ℝ) / 2 ≤ d := by linarith
    have d0 : (0:ℝ) < d := by linarith
    have row : ∀ x, ∑ y, |dev K D θ d H x y| ≤ 1 := fun x => by
      have k1 : ∀ y, |dev K D θ d H x y| ≤ θ * ((1 / d - 1 / D) * adj K x y + 1 / D * (if K.Adj x y ∧ ¬ H.Adj x y then 1 else 0)) := fun y => by
        have i0 : 0 ≤ (1:ℝ) / d - 1 / D := sub_nonneg.2 (one_div_le_one_div_of_le d0 hdD')
        rw [dev, abs_mul, abs_of_pos (by linarith : 0 < θ)]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        by_cases h1 : K.Adj x y
        · by_cases h2 : H.Adj x y
          · simp only [adj, h1, h2, if_true, not_true_eq_false, and_false, if_false, mul_one, mul_zero, add_zero]
            rw [abs_of_nonneg i0]
          · simp only [adj, h1, h2, if_true, if_false, not_false_eq_true, and_self, mul_one, zero_div, zero_sub, abs_neg]
            rw [abs_of_nonneg (by positivity)]; linarith
        · have h2 : ¬ H.Adj x y := fun h => h1 (hH x y h)
          simp [adj, h1, h2]
      refine (sum_le_sum fun y _ => k1 y).trans ?_
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_adj, sum_boole]
      have g1 : (dg K x : ℝ) ≤ D := by unfold dg; exact_mod_cast hK.deg x
      have i0 : 0 ≤ (1:ℝ) / d - 1 / D := sub_nonneg.2 (one_div_le_one_div_of_le d0 hdD')
      have g2 : (1 / (d:ℝ) - 1 / D) * dg K x ≤ 2 * μ / D := by
        refine (mul_le_mul_of_nonneg_left g1 i0).trans ?_
        rw [show (1 / (d:ℝ) - 1 / D) * D = (D - d) / d by field_simp, div_le_div_iff₀ d0 D0]
        nlinarith
      have g3 : 1 / (D:ℝ) * ((univ.filter fun y => K.Adj x y ∧ ¬ H.Adj x y).card : ℝ) ≤ μ / D := by
        rw [one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_right (hmiss x) D0.le
      have g4 : μ / D ≤ 2 / W ^ 2 := by
        rw [hμ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg W]
      have g5 : 2 / W ^ 2 ≤ 2 / n ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have g6 : θ * (3 * (2 / (n:ℝ) ^ 2)) ≤ 1 := by
        rw [show θ * (3 * (2 / (n:ℝ) ^ 2)) = 6 * θ / n ^ 2 by ring, div_le_one (by positivity)]
        nlinarith
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) g6
      have : 2 * μ / D = 2 * (μ / D) := by ring
      linarith
    have p := pot2_le (op_symm (dev_symm K D θ d H)) (fun x => quad_row (dev_symm K D θ d H) row x)
    have fr : (finrank ℝ (EuclideanSpace ℝ V) : ℝ) = v := by simp [hvd]
    rw [fr] at p
    rw [PotOK, ← hvd]
    have e3 : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
    have p0 : 0 ≤ pot2 (op (dev K D θ d H)) (op_symm (dev_symm K D θ d H)) := add_nonneg (pot_nonneg _) (pot_nonneg _)
    have p' : pot2 (op (dev K D θ d H)) (op_symm (dev_symm K D θ d H)) ≤ 6 * v := by nlinarith
    calc _ ≤ v * (6 * v) := mul_le_mul (hdD'.trans hD1) p' p0 v0.le
      _ = _ := by ring
  · -- one round
    have hdD' : (d:ℝ) ≤ D := by exact_mod_cast hdD
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (d:ℝ) / W := ⟨_, rfl⟩
    have YW : Y * W = d := by rw [hY]; field_simp
    have WY : W ≤ Y := by rw [hY, le_div_iff₀ W0]; rw [← sq]; exact hd
    have Y0 : 0 < Y := by linarith
    have lY : l ≤ Y := by rw [hY, le_div_iff₀ W0]; exact hl
    have hdeg : ∀ x, |(dg H x : ℝ) - d| ≤ Y := fun x => (hdeg x).trans lY
    have hfree : ((univ.filter fun x => F x = x).card : ℝ) ≤ Y := hfree.trans lY
    have Y2v : 2 * Y ≤ v := by
      have : 2 * Y ≤ Y * W := by have := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ W by linarith) Y0.le; linarith
      linarith
    have dY : Y * n ^ 4 ≤ d := by rw [← YW]; exact mul_le_mul_of_nonneg_left Wn Y0.le
    have n16 : (n:ℝ) ^ 2 * 10 ^ 16 ≤ n ^ 4 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) n8 2) (sq_nonneg (n:ℝ))
      have e1 : (n:ℝ) ^ 2 * n ^ 2 = n ^ 4 := by ring
      have e2 : ((10:ℝ) ^ 8) ^ 2 = 10 ^ 16 := by norm_num
      rw [e1, e2] at h; exact h
    have n2 : (10:ℝ) ^ 8 * n ≤ n ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right n8 n0.le
    have d0 : (0:ℝ) < d := lt_of_lt_of_le (by positivity) dY
    have dn4 : (n:ℝ) ^ 4 ≤ d := le_trans (le_mul_of_one_le_left (pow_pos n0 4).le (by linarith)) dY
    have Yd : Y ≤ d := (le_mul_of_one_le_right Y0.le (one_le_pow₀ n1)).trans dY
    have n21 : (1:ℝ) ≤ (n:ℝ) ^ 2 := one_le_pow₀ n1
    have d1 : 1 ≤ d := by have : (0:ℕ) < d := by exact_mod_cast d0
                          omega
    have Wd : 100 * n * Y ≤ d := by
      refine le_trans ?_ dY; 
      have h : 100 * (n:ℝ) ≤ n ^ 4 := by linarith
      calc 100 * (n:ℝ) * Y ≤ n ^ 4 * Y := mul_le_mul_of_nonneg_right h Y0.le
        _ = _ := by ring
    have bW : (b:ℝ) + 1 ≤ Y := by linarith
    have dgle : ∀ x, (dg H x : ℝ) ≤ 2 * d := fun x => by
      have := (abs_le.1 (hdeg x)).2; linarith
    have usable : ∀ x, F x ≠ x → |((univ.filter fun y => Usable F H Z x y).card : ℝ) - d| ≤ d / (4 * n) := fun x hx => by
      have a1 : ((univ.filter fun y => Usable F H Z x y).card : ℝ) ≤ dg H x :=
        Nat.cast_le.2 (card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.2.2.1)
      have zc : ((univ.filter fun y => Z.Adj x y).card : ℝ) ≤ b := by
        have := hZ x
        have e1 : Z.neighborSet x = ((univ.filter fun y => Z.Adj x y : Finset V) : Set V) := by ext; simp
        rw [e1, Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      have a2 : (dg H x : ℝ) ≤ (univ.filter fun y => Usable F H Z x y).card + ((univ.filter fun x => F x = x).card + (1 + (univ.filter fun y => Z.Adj x y).card)) := by
        have : (univ.filter fun y => H.Adj x y) ⊆ (univ.filter fun y => Usable F H Z x y) ∪ ((univ.filter fun x => F x = x) ∪ ({F x} ∪ univ.filter fun y => Z.Adj x y)) := fun y hy => by
          have hy' : H.Adj x y := (mem_filter.1 hy).2
          rw [mem_union, mem_union, mem_union, mem_singleton]
          by_cases c1 : F y = y
          · exact Or.inr (Or.inl (mem_filter.2 ⟨mem_univ _, c1⟩))
          by_cases c2 : y = F x
          · exact Or.inr (Or.inr (Or.inl c2))
          by_cases c3 : Z.Adj x y
          · exact Or.inr (Or.inr (Or.inr (mem_filter.2 ⟨mem_univ _, c3⟩)))
          exact Or.inl (mem_filter.2 ⟨mem_univ _, hx, c1, hy', c2, c3⟩)
        have h2 := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
        rw [card_singleton] at h2
        unfold dg; exact_mod_cast h2
      have a3 : 3 * Y ≤ d / (4 * n) := by rw [le_div_iff₀ (by positivity)]; linarith [mul_pos n0 Y0]
      have := abs_le.1 (hdeg x)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have hlog : log (6 * v ^ 2) ≤ θ * (1 / 100) := by
      rw [log_mul (by norm_num) (by positivity), log_pow]
      have : log 6 ≤ 2 := by
        rw [log_le_iff_le_exp (by norm_num)]
        have := add_one_le_exp (1:ℝ)
        have e2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        have := exp_one_gt_d9
        rw [e2]; have h3 := mul_self_le_mul_self (show (0:ℝ) ≤ 2.7 by norm_num) (show (2.7:ℝ) ≤ exp 1 by linarith)
        norm_num at h3 ⊢; linarith
      push_cast; linarith
    obtain ⟨ν, νl, νm⟩ := hlaw n hn0 V K D F H Z d hK hF bF hH hu (by linarith) (by
        have h2 : log (W ^ 2) ≤ log d := log_le_log (by positivity) hd
        rw [← W2, log_rpow v0] at h2
        rw [log_div d0.ne' (by norm_num)]
        have := log_two_lt_d9
        have h3 := mul_le_mul_of_nonneg_left hu' he.le
        linarith) hdD' (by
        have h1 := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => F x = x)
        rw [card_univ] at h1
        have h2 : (2:ℝ) * (univ.filter fun x => F x = x).card ≤ v := by linarith
        have h3 : 2 * (univ.filter fun x => F x = x).card ≤ Fintype.card V := by rw [hvd] at h2; exact_mod_cast h2
        simp only [ne_eq]; omega) (by
        rw [le_div_iff₀ (by positivity)]
        have : 12 * log n ^ 2 ≤ n := by linarith
        have h5 : 3 * log v ≤ n := by linarith
        have h6 : 3 * log v * (1024 * (n:ℝ) ^ 2) ≤ n * (1024 * n ^ 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
        have h7 : (1024:ℝ) * n ^ 3 ≤ n ^ 4 := by
          calc (1024:ℝ) * n ^ 3 ≤ n * n ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = n ^ 4 := by ring
        have h8 : (n:ℝ) * (1024 * n ^ 2) = 1024 * n ^ 3 := by ring
        linarith) (Wn1.trans (by linarith)) usable
      (fun A B hAB => (edges_of_pot (ρ := 1 / 100) d1 (by linarith) hD0 hP hlog hv0 A B hAB).trans (le_of_eq (by ring)))
    set m : ℝ := (d:ℝ) - 1 with hm
    have mc : ((d - 1 : ℕ) : ℝ) = m := by rw [Nat.cast_sub d1]; simp [hm]
    have m0 : (n:ℝ) ^ 2 ≤ m := by linarith
    have m1 : 0 < m := by linarith
    let pm : (V → V) → V → V → ℝ := fun P x y => if P x = y ∧ P x ≠ x then 1 else 0
    let ker : (V → V) → V → V → ℝ := fun P x y => θ / m * (adj H x y / d - pm P x y)
    have pms : ∀ P, ν P ≠ 0 → ∀ x y, pm P x y = pm P y x := fun P hP x y => by
      have hi := (νl.supp P hP).1.inv
      have : (P x = y ∧ P x ≠ x) ↔ (P y = x ∧ P y ≠ y) := by
        constructor <;> rintro ⟨rfl, h⟩ <;> rw [hi] <;> exact ⟨rfl, h.symm⟩
      simp only [pm, this]
    have diff : ∀ P, ν P ≠ 0 → ∀ x y, dev K D θ ((d - 1 : ℕ) : ℝ) (remove H P) x y - dev K D θ d H x y = ker P x y := fun P hP x y => by
      obtain ⟨hs, hsH⟩ := νl.supp P hP
      have a : adj (remove H P) x y = adj H x y - pm P x y := by
        simp only [adj, pm, remove]
        by_cases h1 : P x = y
        · by_cases h2 : P x = x
          · have : ¬ H.Adj x y := by rw [← h1, h2]; exact H.loopless.irrefl x
            simp [this, h2]
          · have : H.Adj x y := by rw [← h1]; exact (hsH x h2).1
            simp [this, h1, h1 ▸ h2]
        · have h3 : P y ≠ x := fun h => h1 (by rw [← h, hs.inv])
          simp [h1, h3]
      rw [mc, dev, dev, a]
      simp only [ker]
      have : (d:ℝ) = m + 1 := by rw [hm]; ring
      rw [this]; field_simp; ring
    -- the two kernels of the mean
    let q : V → V → ℝ := fun x y => ∑ P, ν P * pm P x y
    have q_pr : ∀ x y, x ≠ y → q x y = pr ν x y := fun x y hxy => by
      simp only [q, pr, pm]
      refine sum_congr rfl fun P _ => ?_
      by_cases h : P x = y
      · have : P x ≠ x := by rw [h]; exact hxy.symm
        simp [h, h ▸ this]
      · simp [h]
    have q_zero : ∀ x y, (∀ P, ν P ≠ 0 → ¬ (P x = y ∧ P x ≠ x)) → q x y = 0 := fun x y h => by
      refine sum_eq_zero fun P _ => ?_
      by_cases hP : ν P = 0
      · simp [hP]
      · simp only [pm, if_neg (h P hP), mul_zero]
    have q_symm : ∀ x y, q x y = q y x := fun x y => sum_congr rfl fun P _ => by
      by_cases hP : ν P = 0
      · simp [hP]
      · rw [pms P hP]
    let k1 : V → V → ℝ := fun x y => if F x ≠ x ∧ F y ≠ y then adj H x y / d - q x y else 0
    let k2 : V → V → ℝ := fun x y => if F x ≠ x ∧ F y ≠ y then 0 else adj H x y / d
    have k1s : ∀ x y, k1 x y = k1 y x := fun x y => by simp only [k1, adj_symm H x y, q_symm x y, and_comm]
    have kk : ∀ x y, adj H x y / d - q x y = k1 x y + k2 x y := fun x y => by
      by_cases h : F x ≠ x ∧ F y ≠ y
      · simp only [k1, k2, if_pos h, add_zero]
      · simp only [k1, k2, if_neg h, zero_add]
        rw [q_zero, sub_zero]
        rintro P hP ⟨rfl, h2⟩
        have hs := (νl.supp P hP).1
        apply h
        refine ⟨fun h' => h2 ((hs.supp x).2 h'), fun h' => ?_⟩
        have := (hs.supp _).2 h'
        rw [hs.inv] at this; exact h2 this.symm
    have sd : 0 < s * d := mul_pos (by linarith) d0
    have k1b : ∀ x y, |k1 x y| ≤ 2 / (s * d) * adj H x y + 1 / d * (if y = F x ∨ Z.Adj x y then 1 else 0) := fun x y => by
      have a0 : 0 ≤ adj H x y := by unfold adj; split_ifs <;> norm_num
      have c0 : (0:ℝ) ≤ 1 / d * (if y = F x ∨ Z.Adj x y then 1 else 0) := mul_nonneg (by positivity) (by split_ifs <;> norm_num)
      have c1 : 0 ≤ 2 / (s * d) * adj H x y := mul_nonneg (by positivity) a0
      by_cases h : F x ≠ x ∧ F y ≠ y
      swap
      · simp only [k1, if_neg h, abs_zero]; linarith
      simp only [k1, if_pos h]
      by_cases hxy : H.Adj x y
      swap
      · rw [q_zero]
        · simp only [adj, if_neg hxy, zero_div, sub_zero, abs_zero, mul_zero, zero_add]; exact c0
        · rintro P hP ⟨rfl, h2⟩; exact hxy ((νl.supp P hP).2 x h2).1
      by_cases hb : y = F x ∨ Z.Adj x y
      · rw [q_zero]
        · simp only [if_pos hb]
          have : |adj H x y / d - 0| = 1 / d := by simp [adj, hxy]
          rw [this]; linarith
        · rintro P hP ⟨rfl, h2⟩
          obtain ⟨-, u2, u3⟩ := (νl.supp P hP).2 x h2
          rcases hb with hb | hb
          · exact u3 hb
          · exact u2 hb
      · push Not at hb
        have := νm x y ⟨h.1, h.2, hxy, hb.1, hb.2⟩
        rw [q_pr x y hxy.ne]
        simp only [adj, if_pos hxy, mul_one]
        rw [abs_sub_comm]
        linarith
    have fcard : ∀ x, ((univ.filter fun y => y = F x ∨ Z.Adj x y).card : ℝ) ≤ b + 1 := fun x => by
      have := hZ x
      have e1 : Z.neighborSet x = ((univ.filter fun y => Z.Adj x y : Finset V) : Set V) := by ext; simp
      rw [e1, Set.encard_coe_eq_coe_finsetCard] at this
      have h3 : (univ.filter fun y => Z.Adj x y).card ≤ b := by exact_mod_cast this
      have h4 : (univ.filter fun y => y = F x ∨ Z.Adj x y) ⊆ {F x} ∪ univ.filter fun y => Z.Adj x y := fun y hy => by
        simpa using hy
      have h5 := (card_le_card h4).trans (card_union_le _ _)
      rw [card_singleton] at h5
      exact_mod_cast (show _ ≤ b + 1 by omega)
    have r1 : ∀ x, ∑ y, |k1 x y| ≤ 4.5 / s := fun x => by
      refine (sum_le_sum fun y _ => k1b x y).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_adj, sum_boole]
      have h1 : 2 / (s * d) * dg H x ≤ 4 / s := by
        refine (mul_le_mul_of_nonneg_left (dgle x) (by positivity)).trans (le_of_eq (by field_simp; norm_num))
      have h2 : 1 / (d:ℝ) * (univ.filter fun y => y = F x ∨ Z.Adj x y).card ≤ 0.5 / s := by
        rw [one_div, inv_mul_eq_div, div_le_div_iff₀ d0 (by linarith)]
        have h3 : ((univ.filter fun y => y = F x ∨ Z.Adj x y).card : ℝ) * s ≤ (b + 1) * n :=
          mul_le_mul (fcard x) sn (by linarith) (by linarith)
        have h4 : ((b:ℝ) + 1) * n ≤ n * n := mul_le_mul_of_nonneg_right (by linarith) n0.le
        have h5 : (n:ℝ) * n = n ^ 2 := by ring
        linarith
      have : 4.5 / s = 4 / s + 0.5 / s := by rw [← add_div]; norm_num
      linarith
    have r2 : ∑ x, ∑ y, k2 x y ^ 2 ≤ (2 / n) ^ 2 := by
      have h1 : ∀ x y, k2 x y ^ 2 ≤ 1 / d ^ 2 * ((if F x = x then adj H x y else 0) + if F y = y then adj H x y else 0) := fun x y => by
        have a0 : adj H x y ^ 2 = adj H x y := by unfold adj; split_ifs <;> norm_num
        have a1 : 0 ≤ adj H x y := by unfold adj; split_ifs <;> norm_num
        by_cases h1 : F x = x
        · by_cases h2 : F y = y
          · simp only [k2, h1, h2, ne_eq, not_true_eq_false, false_and, if_false, if_true, div_pow, a0]
            rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          · simp only [k2, h1, h2, ne_eq, not_true_eq_false, false_and, if_false, if_true, div_pow, a0, add_zero]
            rw [div_eq_mul_one_div, mul_comm]
        · by_cases h2 : F y = y
          · simp only [k2, h1, h2, ne_eq, not_true_eq_false, and_false, if_false, if_true, div_pow, a0, zero_add]
            rw [div_eq_mul_one_div, mul_comm]
          · simp [k2, h1, h2]
      have h2 : ∑ x, (if F x = x then (dg H x : ℝ) else 0) ≤ Y * (2 * d) := by
        rw [← sum_filter]
        refine (sum_le_sum fun x _ => dgle x).trans ?_
        rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hfree (by linarith)
      have h3 : ∑ x, ∑ y, (if F x = x then adj H x y else 0) = ∑ x, (if F x = x then (dg H x : ℝ) else 0) :=
        sum_congr rfl fun x _ => by split_ifs; exacts [sum_adj H x, by simp]
      have h4 : ∑ x, ∑ y, (if F y = y then adj H x y else 0) = ∑ x, (if F x = x then (dg H x : ℝ) else 0) := by
        rw [sum_comm, ← h3]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_symm]
      refine (sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y).trans ?_
      simp only [← mul_sum, sum_add_distrib]
      rw [h3, h4]
      have h5 : 1 / (d:ℝ) ^ 2 * (Y * (2 * d) + Y * (2 * d)) ≤ (2 / n) ^ 2 := by
        rw [show 1 / (d:ℝ) ^ 2 * (Y * (2 * d) + Y * (2 * d)) = 4 * Y / d by field_simp; norm_num, div_pow,
          div_le_div_iff₀ d0 (by positivity)]
        have h6 : Y * (n:ℝ) ^ 2 ≤ Y * n ^ 4 := mul_le_mul_of_nonneg_left (by linarith) Y0.le
        linarith
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add h2 h2) (by positivity)) h5
    -- the averaging step
    set β := 3 * θ / m with hβ
    set ε := θ / m * (5 / s) with hε
    have θm : 0 < θ / m := by positivity
    have β0 : β ^ 2 * m ≤ 1 / 100 := by
      rw [hβ, div_pow, mul_pow, θ2]
      rw [show 3 ^ 2 * s / m ^ 2 * m = 9 * s / m by field_simp; norm_num, div_le_iff₀ m1]
      linarith
    have hm1 : 1 ≤ m := by linarith
    have β1 : β ^ 2 ≤ 1 / 100 := le_trans (le_mul_of_one_le_right (sq_nonneg β) hm1) β0
    obtain ⟨P, hνP, hstep⟩ := pot2_step (op_symm (dev_symm K D θ d H)) ν νl.nonneg νl.sum_one
      (fun P => op (dev K D θ ((d - 1 : ℕ) : ℝ) (remove H P))) (fun P => op_symm (dev_symm K D θ _ (remove H P)))
      (β := β) (ε := ε) (by linarith)
      (fun P hP x => by
        rw [op_sub]
        have : (fun i j => dev K D θ ((d - 1 : ℕ) : ℝ) (remove H P) i j - dev K D θ d H i j) = ker P := by
          ext i j; exact diff P hP i j
        rw [this]
        refine op_norm (fun i j => by simp only [ker, adj_symm H i j, pms P hP i j]) (fun i => ?_) x
        simp only [ker, abs_mul, abs_of_pos θm, ← mul_sum]
        rw [hβ, show 3 * θ / m = θ / m * 3 by ring]
        refine mul_le_mul_of_nonneg_left ?_ θm.le
        have h1 : ∀ j, |adj H i j / d - pm P i j| ≤ adj H i j / d + if P i = j then 1 else 0 := fun j => by
          have a1 : 0 ≤ adj H i j / d := div_nonneg (by unfold adj; split_ifs <;> norm_num) d0.le
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg a1]
          refine add_le_add le_rfl ?_
          simp only [pm]
          by_cases h : P i = j
          · by_cases h2 : P i = i <;> simp [h, h ▸ h2]
          · simp [h]
        refine (sum_le_sum fun j _ => h1 j).trans ?_
        rw [sum_add_distrib, ← sum_div, sum_adj, sum_ite_eq, if_pos (mem_univ _)]
        have := (div_le_iff₀ d0).2 (dgle i)
        linarith)
      (fun x => by
        have e1 : ∑ P, ν P * ⟪x, op (dev K D θ ((d - 1 : ℕ) : ℝ) (remove H P)) x - op (dev K D θ d H) x⟫_ℝ =
            θ / m * (⟪x, op k1 x⟫_ℝ + ⟪x, op k2 x⟫_ℝ) := by
          have e2 : ∀ P, ν P * ⟪x, op (dev K D θ ((d - 1 : ℕ) : ℝ) (remove H P)) x - op (dev K D θ d H) x⟫_ℝ =
              ∑ i, ∑ j, ν P * (θ / m * (adj H i j / d - pm P i j)) * (x i * x j) := fun P => by
            by_cases hP : ν P = 0
            · simp [hP]
            · rw [op_sub, op_inner, mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun j _ => ?_
              rw [diff P hP]; simp only [ker]; ring
          rw [sum_congr rfl fun P _ => e2 P]
          rw [sum_comm, op_inner, op_inner, ← sum_add_distrib, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm, ← sum_add_distrib, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          have h3 : ∑ P, ν P * (θ / m * (adj H i j / d - pm P i j)) = θ / m * (adj H i j / d - q i j) := by
            have h4 : ∀ P, ν P * (θ / m * (adj H i j / d - pm P i j)) = θ / m * (ν P * (adj H i j / d)) - θ / m * (ν P * pm P i j) := fun P => by ring
            rw [sum_congr rfl fun P _ => h4 P, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_mul, νl.sum_one, one_mul, mul_sub]
          rw [← add_mul, ← kk, ← sum_mul, h3]; ring
        rw [e1, abs_mul, abs_of_pos θm, hε, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ θm.le
        refine (abs_add_le _ _).trans ?_
        have a1 := quad_row k1s r1 x
        have a2 := quad_frob (by positivity) r2 x
        have a3 : 2 / (n:ℝ) ≤ 0.5 / s := by
          rw [div_le_div_iff₀ n0 (by linarith)]; rw [← s2]; have h3 := mul_le_mul_of_nonneg_right s4 (show 0 ≤ s by linarith); rw [sq]; linarith
        have a4 : 5 / s = 4.5 / s + 0.5 / s := by rw [← add_div]; norm_num
        rw [a4, add_mul]
        exact add_le_add a1 (a2.trans (mul_le_mul_of_nonneg_right a3 (sq_nonneg _))))
    refine ⟨P, (νl.supp P hνP).1, fun x hx => ⟨((νl.supp P hνP).2 x hx).1, ((νl.supp P hνP).2 x hx).2.1⟩, ?_⟩
    rw [PotOK]
    rw [PotOK] at hP
    set p1 := pot2 (op (dev K D θ ((d - 1 : ℕ) : ℝ) (remove H P))) (op_symm (dev_symm K D θ _ (remove H P)))
    set p2 := pot2 (op (dev K D θ d H)) (op_symm (dev_symm K D θ d H))
    have p10 : 0 ≤ p1 := add_nonneg (pot_nonneg _) (pot_nonneg _)
    have p20 : 0 ≤ p2 := add_nonneg (pot_nonneg _) (pot_nonneg _)
    have ε0 : ε * m ≤ 1 / 20 := by
      rw [hε, ← θ2, show θ / m * (5 / θ ^ 2) * m = 5 / θ by field_simp, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    rw [mc]
    refine le_trans ?_ hP
    have dm : (d:ℝ) = m + 1 := by rw [hm]; ring
    rw [dm]
    have t1 : (1 - β ^ 2) * (m * p1) ≤ (m + 3 / 8) * p2 := by
      calc (1 - β ^ 2) * (m * p1) = m * ((1 - β ^ 2) * p1) := by ring
        _ ≤ m * ((1 + β ^ 2 + ε) * p2) := mul_le_mul_of_nonneg_left hstep m1.le
        _ = (m + β ^ 2 * m + ε * m) * p2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) p20
    have t2 : m + 3 / 8 ≤ (1 - β ^ 2) * (m + 1) := by
      have h3 : (1 - β ^ 2) * (m + 1) = m + 1 - β ^ 2 * m - β ^ 2 := by ring
      linarith
    have t3 : (1 - β ^ 2) * (m * p1) ≤ (1 - β ^ 2) * ((m + 1) * p2) := by
      refine t1.trans ((mul_le_mul_of_nonneg_right t2 p20).trans (le_of_eq (by ring)))
    exact le_of_mul_le_mul_left t3 (by linarith)

end Jackson
