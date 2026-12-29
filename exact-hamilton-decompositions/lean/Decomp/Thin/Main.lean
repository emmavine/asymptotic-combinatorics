module

public import Decomp.Thin.Global
public import Decomp.Thin.Forms
public import Decomp.Thin.Result

@[expose] public section

/-!
# Simultaneous sparsification: choice of the constants and assembly

`sparsification : Sparsification`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Slicing Realization.Witness Decomp.Sector

noncomputable section

/-- The exponent of the smooth defect. -/
def expA (B D F : ℝ) : ℝ := B + D + F / 4

/-- The radius of the smoothing tests. -/
def rad (a B D F : ℝ) : ℕ := ⌈(2 * expA B D F + 3) / a⌉₊

/-- The longest walk which is tested. -/
def len (D : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (D + 2)⌉₊

/-- The exponent of the number of variables read by a test. -/
def expR (a B D F : ℝ) : ℝ := (F + 1) * (rad a B D F + 1) + D + 6

/-- The constant of the theorem. -/
def constK (a B D F : ℝ) : ℝ := 2 * (16 * (2 : ℝ) ^ (B / D) * (rad a B D F + 1))

/-- The numerical conditions, for large `n`. -/
structure Large (a B D F γ c ρ' L' : ℝ) (nn : ℕ → ℕ) (n : ℕ) : Prop where
  four : 4 ≤ n
  thr : nn ⌈(F + 1) * (rad a B D F : ℕ)⌉₊ ≤ n
  pw : 32 * (n : ℝ) ^ (γ / 3) ≤ (n : ℝ) ^ (γ / 2)
  absorb : 1 * (n : ℝ) ^ (F + 1) * Real.exp (-(n : ℝ) ^ (γ / 3)) ≤ (n : ℝ) ^ (-(0 : ℝ))
  risk1 : 4 * (n : ℝ) ^ (c + 2 * D + 6) * Real.exp (-(n : ℝ) ^ (γ / 3)) ≤ Real.exp (-(n : ℝ) ^ (γ / 4))
  risk2 : 4 * (n : ℝ) ^ (c + (F + 1) * (rad a B D F : ℕ)) * Real.exp (-(n : ℝ) ^ (2 : ℝ)) ≤ Real.exp (-(n : ℝ) ^ (1 : ℝ))
  half1 : 2 * (n : ℝ) ^ (1 : ℝ) * Real.exp (-(n : ℝ) ^ (γ / 3)) ≤ (n : ℝ) ^ (-(0 : ℝ))
  half2 : 2 * (n : ℝ) ^ (1 : ℝ) * Real.exp (-(n : ℝ) ^ (2 : ℝ)) ≤ (n : ℝ) ^ (-(0 : ℝ))
  cube : 8 * (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ)
  gam : 4 * (n : ℝ) ^ (F + 1) * Real.exp (-(n : ℝ) ^ ρ') ≤ (n : ℝ) ^ (-(0 : ℝ))
  long : 6 * (n : ℝ) ^ (0 : ℝ) * Real.exp (-(n : ℝ) ^ (D + 1)) ≤ (n : ℝ) ^ (-L')
  k1 : 4 * constK a B D F ≤ (n : ℝ) ^ (γ / 4)
  k2 : 160 ≤ (n : ℝ) ^ (γ / 8)
  k3 : 4 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2))
  k4 : 64 * (n : ℝ) ^ (-(γ / 8)) ≤ (n : ℝ) ^ (-(γ / 16))

lemma large_ev (a B D F γ c ρ' L' : ℝ) (ha : 0 < a) (hD : 0 < D) (hγ : 0 < γ) (hρ : 0 < ρ') (nn : ℕ → ℕ) :
    ∀ᶠ n in atTop, Large a B D F γ c ρ' L' nn n := by
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (nn ⌈(F + 1) * (rad a B D F : ℕ)⌉₊), ev_pow 32 (show γ / 3 < γ / 2 by linarith),
    ev_exp_pow 1 (F + 1) 0 (show 0 < γ / 3 by linarith), ev_exp_exp 4 (c + 2 * D + 6) (show 0 < γ / 3 by linarith) (show γ / 4 < γ / 3 by linarith),
    ev_exp_exp 4 (c + (F + 1) * (rad a B D F : ℕ)) (show (0 : ℝ) < 2 by norm_num) (show (1 : ℝ) < 2 by norm_num),
    ev_exp_pow 2 1 0 (show 0 < γ / 3 by linarith), ev_exp_pow 2 1 0 (show (0 : ℝ) < 2 by norm_num), ev_pow 8 (show (2 : ℝ) < 3 by norm_num),
    ev_exp_pow 4 (F + 1) 0 hρ, ev_exp_pow 6 0 L' (show 0 < D + 1 by linarith), ev_ge (4 * constK a B D F) (show 0 < γ / 4 by linarith),
    ev_ge 160 (show 0 < γ / 8 by linarith), ev_pow 4 (show -a < -(a / 2) by linarith), ev_pow 64 (show -(γ / 8) < -(γ / 16) by linarith)]
    with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

section

variable {E Q : Type} [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q] {cls : E → Q} {p : E → ℝ}
  {h0 : ∀ e, 0 ≤ p e} {h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1}
  {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {g : ℝ} {i : α × β → E}
  {a B D F γ c ρ' L' : ℝ} {nn : ℕ → ℕ} {n : ℕ}

/-- The three families of tests of a sector. -/
def fam (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1) (Y : α → β → ℝ) (g : ℝ) (i : α × β → E)
    (a B D F : ℝ) (n : ℕ) : Option Bool → Tests (choice cls p h0 h1)
  | none => walkTests h0 h1 Y g i 0 (g ^ (-(1 / 4) : ℝ))
  | some true => walkTests h0 h1 Y g i (rad a B D F) ((n : ℝ) ^ (-expA B D F))
  | some false => rectTests h0 h1 Y g i (g ^ (-(1 / 4) : ℝ)) (len D n)

lemma tau_sq (g0 : 0 < g) : (g ^ (-(1 / 4) : ℝ)) ^ 2 * g = g ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul g0.le]
  nth_rewrite 2 [← Real.rpow_one g]
  rw [← Real.rpow_add g0]; norm_num

lemma tau_low (N : Large a B D F γ c ρ' L' nn n) (hγ : 0 < γ) (hg : (n : ℝ) ^ γ ≤ g) :
    32 * (n : ℝ) ^ (γ / 3) ≤ (g ^ (-(1 / 4) : ℝ)) ^ 2 * g ∧ 1 ≤ (n : ℝ) ^ (γ / 3) := by
  have n1 : 1 ≤ n := le_trans (by norm_num) N.four
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have g0 : 0 < g := (rpow_pos n1 _).trans_le hg
  refine ⟨?_, Real.one_le_rpow r1 (by linarith)⟩
  rw [tau_sq g0]
  refine N.pw.trans ?_
  rw [show γ / 2 = γ * (1 / 2) by ring, Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow (rpow_pos n1 _).le hg (by norm_num)

lemma len_le (hD : 0 < D) (h4 : 4 ≤ n) : ((len D n : ℝ) + 1) ≤ (n : ℝ) ^ (D + 3) := by
  have r4 : (4 : ℝ) ≤ n := by exact_mod_cast h4
  have r0 : (0 : ℝ) < n := by linarith
  have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg r0.le (D + 2))
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (D + 2) := Real.one_le_rpow (by linarith) (by linarith)
  rw [show D + 3 = D + 2 + 1 by ring, Real.rpow_add r0 (D + 2), Real.rpow_one]
  unfold len
  nlinarith

/-- `d exp (- √g / 8 + small) ≤ exp (- √g / 16)`. -/
lemma step_exp (N : Large a B D F γ c ρ' L' nn n) (hF : 0 ≤ F) (hγ : 0 < γ) (hg : (n : ℝ) ^ γ ≤ g) {r : ℝ} (hr : r ≤ 1) :
    (degN F n : ℝ) * Real.exp (-((g ^ (-(1 / 4) : ℝ)) ^ 2 * g / 8) + r) ≤ Real.exp (-((g ^ (-(1 / 4) : ℝ)) ^ 2 * g / 16)) := by
  obtain ⟨t1, t2⟩ := tau_low N hγ hg
  set G := (g ^ (-(1 / 4) : ℝ)) ^ 2 * g
  have h := N.absorb
  rw [neg_zero, Real.rpow_zero, one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
  have hd : (degN F n : ℝ) ≤ Real.exp (G / 32) :=
    (degN_le hF (le_trans (by norm_num) N.four)).trans (h.trans (Real.exp_le_exp.2 (by linarith)))
  refine (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-- **The tests are admissible.** -/
theorem fam_poly (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) (hγ : 0 < γ) (hc : 0 ≤ c) (N : Large a B D F γ c ρ' L' nn n)
    (hY : IsSector a B D F nn n Y) (H : Emb p Y g i) (hg : (n : ℝ) ^ γ ≤ g)
    (hq : ∀ q, (#(univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q) : ℝ) ≤ (n : ℝ) ^ c) (k : Option Bool) :
    PolyTests (expR a B D F) (min (γ / 4) 1) n (fam h0 h1 Y g i a B D F n k) := by
  have n4 := N.four
  have n1 : 1 ≤ n := by omega
  have n2 : 2 ≤ n := by omega
  have r4 : (4 : ℝ) ≤ n := by exact_mod_cast n4
  have r1 : (1 : ℝ) ≤ n := by linarith
  have r0 : (0 : ℝ) < n := by linarith
  have pp := fun x : ℝ => rpow_pos n1 x
  have g1 : 1 ≤ g := (Real.one_le_rpow r1 hγ.le).trans hg
  have g0 : 0 < g := by linarith
  obtain ⟨t1, t2⟩ := tau_low N hγ hg
  set τ := g ^ (-(1 / 4) : ℝ) with hτ
  have τ0 : 0 < τ := Real.rpow_pos_of_pos g0 _
  have τ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos g1 (by norm_num)
  set d := degN F n with hd
  have d1 : 1 ≤ d := one_le_degN F n
  have d2 : (d : ℝ) ≤ (n : ℝ) ^ (F + 1) := degN_le hF n2
  have near' : ∀ u, #(near Y u) ≤ d := fun u => hY.near_card n1 u
  set j := rad a B D F with hj
  have two : ∀ x : ℝ, 2 * (n : ℝ) ^ x ≤ (n : ℝ) ^ (x + 1) := fun x => by
    rw [Real.rpow_add r0, Real.rpow_one, mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (pp x).le
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have c1 : Real.exp (-(n : ℝ) ^ (γ / 4)) ≤ Real.exp (-(n : ℝ) ^ min (γ / 4) 1) := Real.exp_le_exp.2 (neg_le_neg (rpow_mono n1 (min_le_left _ _)))
  have c2 : Real.exp (-(n : ℝ) ^ (1 : ℝ)) ≤ Real.exp (-(n : ℝ) ^ min (γ / 4) 1) := Real.exp_le_exp.2 (neg_le_neg (rpow_mono n1 (min_le_right _ _)))
  have half : ∀ {y : ℝ}, 0 < y → 2 * (n : ℝ) ^ (1 : ℝ) * Real.exp (-y) ≤ (n : ℝ) ^ (-(0 : ℝ)) → 2 * Real.exp (-y) ≤ 1 / 2 := by
    intro y _ h
    rw [neg_zero, Real.rpow_zero, Real.rpow_one] at h
    nlinarith [Real.exp_pos (-y)]
  rcases k with _ | _ | _
  · -- the degrees
    have e1 : ∀ u v, (Mw Y ^ 0) u v ≤ 1 := fun u v => by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    have pr : ∀ z, (choice cls p h0 h1).prob ((walkTests h0 h1 Y g i 0 τ).fails z) ≤ 2 * Real.exp (-(n : ℝ) ^ (γ / 3)) := fun z => by
      refine (walk_prob hY.bisto H e1 one_pos τ0.le τ1 z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two)
      rw [mul_one]; linarith
    refine ⟨fun z => ?_, fun z => (pr z).trans (half (pp _) N.half1), fun q => ?_⟩
    · have h := walk_card (cls := cls) (h0 := h0) (h1 := h1) (g := g) (i := i) hY.bisto near' 0 τ z
      have h' : (#((walkTests h0 h1 Y g i 0 τ).vars z) : ℝ) ≤ 2 * d := by exact_mod_cast h.trans (by simp)
      refine h'.trans ((mul_le_mul_of_nonneg_left d2 zero_le_two).trans ((two _).trans (rpow_mono n1 ?_)))
      unfold expR; nlinarith [mul_nonneg hF j0]
    · refine (walk_risk hY.bisto near' (by positivity) pr q (hq q)).trans (le_trans ?_ (N.risk1.trans c1))
      have : (n : ℝ) ^ c ≤ (n : ℝ) ^ (c + 2 * D + 6) := rpow_mono n1 (by linarith)
      rw [pow_zero, mul_one]
      calc (n : ℝ) ^ c * (2 * (2 * Real.exp (-(n : ℝ) ^ (γ / 3)))) = 4 * (n : ℝ) ^ c * Real.exp (-(n : ℝ) ^ (γ / 3)) := by ring
        _ ≤ _ := by gcongr
  · -- the rectangles
    set m := len D n with hm
    have m1 : (m : ℝ) + 1 ≤ (n : ℝ) ^ (D + 3) := len_le hD n4
    set θ := τ ^ 2 * g / 16 with hθ
    have θ1 : (n : ℝ) ^ (γ / 3) ≤ θ := by rw [hθ]; linarith
    have θ0 : 0 < θ := (pp _).trans_le θ1
    have st := step_exp (r := 0) N hF hγ hg zero_le_one
    rw [add_zero] at st
    refine ⟨fun w => ?_, fun w => ?_, fun q => ?_⟩
    · have h := rect_card (cls := cls) (i := i) hY.bisto near' w.2
      have h' : (#((rectTests h0 h1 Y g i τ m).vars w) : ℝ) ≤ 2 * ((w.1 : ℕ) * d) := by exact_mod_cast h
      have w1 : ((w.1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 w.1.2
      have h2 : ((w.1 : ℕ) : ℝ) * d ≤ (n : ℝ) ^ (D + 3) * (n : ℝ) ^ (F + 1) := mul_le_mul (by linarith) d2 (Nat.cast_nonneg _) (pp _).le
      rw [rpow_mul_rpow n1] at h2
      refine h'.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans ((two _).trans (rpow_mono n1 ?_)))
      unfold expR; nlinarith [mul_nonneg hF j0]
    · obtain ⟨⟨l, hl⟩, w⟩ := w
      rcases Nat.eq_zero_or_pos l with rfl | l0
      · refine le_trans ((choice cls p h0 h1).prob_mono (B := fun _ => False) fun ω hω => ?_) ((FinProd.prob_false _).trans_le (by norm_num))
        have h := hω.2
        have e : pl w = ∅ := by unfold pl; simp
        unfold badSet at h
        simp only at h
        rw [e] at h
        simp [rc] at h
      · classical
        have h := good_prob (cls := cls) (h0 := h0) (h1 := h1) hY.bisto H τ0.le τ1 w
        refine h.trans ?_
        split_ifs
        · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two) (half (pp (γ / 3)) N.half1)
          have : (1 : ℝ) ≤ l := by exact_mod_cast l0
          nlinarith
        · norm_num
    · classical
      refine (rect_risk hY.bisto H d1 near' τ0.le τ1 m q (hq q)).trans (le_trans ?_ (N.risk1.trans c1))
      have term : ∀ l ∈ range (m + 1), (l : ℝ) * d ^ l * (2 * Real.exp (-(τ ^ 2 * g / 8 * l))) ≤ 2 * (m + 1) * Real.exp (-(n : ℝ) ^ (γ / 3)) := by
        intro l hl
        have lm : (l : ℝ) ≤ m + 1 := by exact_mod_cast (mem_range.1 hl).le
        rcases Nat.eq_zero_or_pos l with rfl | l0
        · rw [Nat.cast_zero, zero_mul, zero_mul]; positivity
        have e1 : (d : ℝ) ^ l * Real.exp (-(τ ^ 2 * g / 8 * l)) ≤ Real.exp (-(n : ℝ) ^ (γ / 3)) := by
          have : Real.exp (-(τ ^ 2 * g / 8 * l)) = Real.exp (-(τ ^ 2 * g / 8)) ^ l := by rw [← Real.exp_nat_mul]; congr 1; ring
          rw [this, ← mul_pow]
          refine (pow_le_pow_left₀ (by positivity) st l).trans ?_
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : (1 : ℝ) ≤ l := by exact_mod_cast l0
          nlinarith
        calc _ = l * (2 * (d ^ l * Real.exp (-(τ ^ 2 * g / 8 * l)))) := by ring
          _ ≤ (m + 1) * (2 * Real.exp (-(n : ℝ) ^ (γ / 3))) := by gcongr
          _ = _ := by ring
      refine (mul_le_mul_of_nonneg_left (sum_le_sum term) (pp c).le).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      have e2 : (m + 1 : ℝ) * (m + 1) ≤ (n : ℝ) ^ (2 * D + 6) := by
        refine (mul_le_mul m1 m1 (by positivity) (pp _).le).trans (le_of_eq ?_)
        rw [rpow_mul_rpow n1]; congr 1; ring
      calc (n : ℝ) ^ c * ((m + 1) * (2 * (m + 1) * Real.exp (-(n : ℝ) ^ (γ / 3))))
          = 2 * ((n : ℝ) ^ c * ((m + 1) * (m + 1))) * Real.exp (-(n : ℝ) ^ (γ / 3)) := by ring
        _ ≤ 4 * ((n : ℝ) ^ c * (n : ℝ) ^ (2 * D + 6)) * Real.exp (-(n : ℝ) ^ (γ / 3)) := by gcongr; norm_num
        _ = _ := by rw [rpow_mul_rpow n1, ← add_assoc]
  · -- the smooth defect
    have aj : 2 * expA B D F + 3 ≤ a * j := by
      have := (div_le_iff₀ ha).1 (Nat.le_ceil ((2 * expA B D F + 3) / a)); rw [hj]; unfold rad; linarith
    have e1 : ∀ u v, (Mw Y ^ j) u v ≤ (n : ℝ) ^ (-(a * j)) := fun u v => by
      refine (hY.Mpow_le n2 hF j N.thr u v).trans (le_of_eq ?_)
      rw [rpow_pow]; congr 1; ring
    have s1 : (n : ℝ) ^ (-expA B D F) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by unfold expA; linarith)
    have pr : ∀ z, (choice cls p h0 h1).prob ((walkTests h0 h1 Y g i j ((n : ℝ) ^ (-expA B D F))).fails z) ≤ 2 * Real.exp (-(n : ℝ) ^ (2 : ℝ)) := fun z => by
      refine (walk_prob hY.bisto H e1 (pp _) (pp _).le s1 z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two)
      rw [le_div_iff₀ (mul_pos (by norm_num) (pp _)), ← Real.rpow_natCast, ← Real.rpow_mul r0.le]
      have h1 : (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(a * j)) ≤ (n : ℝ) ^ (-expA B D F * (2 : ℕ)) := by
        rw [rpow_mul_rpow n1]; refine rpow_mono n1 ?_; push_cast; linarith
      calc (n : ℝ) ^ (2 : ℝ) * (8 * (n : ℝ) ^ (-(a * j))) = 8 * (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(a * j)) := by ring
        _ ≤ (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(a * j)) := mul_le_mul_of_nonneg_right N.cube (pp _).le
        _ ≤ _ := h1.trans (le_mul_of_one_le_right (pp _).le g1)
    refine ⟨fun z => ?_, fun z => (pr z).trans (half (pp _) N.half2), fun q => ?_⟩
    · have h := walk_card (cls := cls) (h0 := h0) (h1 := h1) (g := g) (i := i) hY.bisto near' j ((n : ℝ) ^ (-expA B D F)) z
      rw [← pow_succ] at h
      have h' : (#((walkTests h0 h1 Y g i j ((n : ℝ) ^ (-expA B D F))).vars z) : ℝ) ≤ 2 * ((d ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h
      refine h'.trans ((mul_le_mul_of_nonneg_left (degN_pow_le hF n2 (j + 1)) zero_le_two).trans ((two _).trans (rpow_mono n1 ?_)))
      unfold expR; push_cast; linarith
    · refine (walk_risk hY.bisto near' (by positivity) pr q (hq q)).trans (le_trans ?_ (N.risk2.trans c2))
      have h2 : (d : ℝ) ^ j ≤ (n : ℝ) ^ ((F + 1) * j) := by have := degN_pow_le hF n2 j; push_cast at this; exact this
      calc (n : ℝ) ^ c * (2 * (d : ℝ) ^ j * (2 * Real.exp (-(n : ℝ) ^ (2 : ℝ)))) = 4 * ((n : ℝ) ^ c * (d : ℝ) ^ j) * Real.exp (-(n : ℝ) ^ (2 : ℝ)) := by ring
        _ ≤ 4 * ((n : ℝ) ^ c * (n : ℝ) ^ ((F + 1) * j)) * Real.exp (-(n : ℝ) ^ (2 : ℝ)) := by gcongr
        _ = _ := by rw [rpow_mul_rpow n1]

end

end

end Decomp.Thin
