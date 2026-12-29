module

public import Decomp.CountLarge.Stage

@[expose] public section

/-!
# The induction over the stages

`factor_le`: for a graph `L` of any degree `2 h` close to the host, the number of factorizations of `L` in oriented two-factors is at most
`exp (N w ^ (θ + 1) + η N h)` times the number of exact decompositions of `K ⊔ L`. The degree is divided by at least two at each stage, so the errors have a geometric
sum; the number of stages is at most `2 w` and is only used for the distance to the host.
-/

set_option linter.unusedSectionVars false

namespace Decomp.CountLarge

open Finset Filter Decomp Decomp.Count Decomp.Thin Decomp.Extract Decomp.Large

noncomputable section

lemma ev_exp {c : ℝ} (hc : 0 < c) : ∀ᶠ w : ℕ in atTop, (w : ℝ) ≤ c * Real.exp w := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_le_const hc] with w hw
  simp only [Function.comp, pow_one] at hw
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hw
  exact hw

/-- The number of vertices is exponential in the scale. -/
lemma exp_scale_le (V : Type) [Fintype V] (h : 0 < Fintype.card V) : Real.exp (scale V) ≤ 6 * Fintype.card V := by
  have p : (0 : ℝ) < 2 * Fintype.card V := by have : (0 : ℝ) < Fintype.card V := by exact_mod_cast h
                                              linarith
  have h1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast h
  have h2 : (scale V : ℝ) < Real.log (2 * Fintype.card V) + 1 := Nat.ceil_lt_add_one (Real.log_nonneg (by linarith))
  have h3 : Real.exp (scale V) ≤ Real.exp (Real.log (2 * Fintype.card V) + 1) := Real.exp_le_exp.2 h2.le
  rw [Real.exp_add, Real.exp_log p] at h3
  have h4 := Real.exp_one_lt_d9
  nlinarith

lemma card_le_exp_scale (V : Type) [Fintype V] : (Fintype.card V : ℝ) ≤ Real.exp (scale V) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with c | c
  · rw [c]; simp [Real.exp_nonneg]
  · have c0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast c
    have := (Real.log_le_iff_le_exp (by linarith : (0 : ℝ) < 2 * Fintype.card V)).1 (Nat.le_ceil _)
    exact le_trans (by linarith) this

/-- A power of a number at most `exp w`. -/
lemma pow_le_exp {x h w : ℕ} (hx : (x : ℝ) ≤ Real.exp w) : (x : ℝ) ^ h ≤ Real.exp (h * w) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hx h

/-- The bound for small degree. -/
lemma nFac_le_exp {V : Type} [Fintype V] [DecidableEq V] (L : SimpleGraph V) {h w : ℕ} (hN : (Fintype.card V : ℝ) ≤ Real.exp w) :
    (nFac (Fin h) L : ℝ) ≤ Real.exp (h * (Nat.card V * w)) := by
  have h1 : (nFac (Fin h) L : ℝ) ≤ ((Fintype.card V).factorial : ℝ) ^ h := by
    have := nFac_le_pow (ι := Fin h) L
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h2 : ((Fintype.card V).factorial : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by exact_mod_cast Nat.factorial_le_pow _
  refine h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (h2.trans (pow_le_exp hN)) h).trans (le_of_eq ?_))
  rw [← Real.exp_nat_mul, Nat.card_eq_fintype_card]

set_option maxHeartbeats 800000 in
/-- **The factorizations are not more numerous than the decompositions**, up to a small factor. -/
theorem factor_le (a : ℝ) (b : ℕ) (ha : 0 < a) (ha1 : a < 1) (hb : 1 ≤ b) : ∃ θ : ℕ, ∀ nn : ℕ → ℕ, ∀ η : ℝ, 0 < η → ∃ w₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (I J : Finset V), w₀ ≤ scale V → IsBigHost a b nn (scale V) G d I J → ∀ (K : SimpleGraph V) (k : ℕ) (L : SimpleGraph V) (h : ℕ), L ≤ G →
      (∀ x y, L.Adj x y → ¬ K.Adj x y) → IsRegular L (2 * h) → IsNear G d L (2 * h) (((scale V : ℝ) ^ (b + 2))⁻¹) → k + 2 * h ≤ Fintype.card V →
      (∀ (L' : SimpleGraph V) (h' : ℕ), L' ≤ L → IsRegular L' (2 * h') → h' ≤ scale V ^ θ → 0 < numDec (K ⊔ L') (k + 2 * h')) →
      (nFac (Fin h) L : ℝ) ≤ Real.exp (Nat.card V * (scale V : ℝ) ^ (θ + 1) + η * (Nat.card V * h)) * numDec (K ⊔ L) (k + 2 * h) := by
  set D₁ := 2 * b + 10 with hD₁
  refine ⟨2 * D₁, fun nn η hη => ?_⟩
  obtain ⟨w₁, hH⟩ := half_law (a / 2) (b + 1) (D₁ + 2) (by linarith) (by positivity) (by linarith [(Nat.cast_nonneg D₁ : (0 : ℝ) ≤ D₁)]) nn (η / 12) (by positivity)
  obtain ⟨w₂, h2⟩ := eventually_atTop.1 ((ev_const 2 (show 0 < a / 2 by linarith)).and (ev_exp (show 0 < η / 144 by positivity)))
  obtain ⟨d₀, hup⟩ := upSum_le (show 0 < η / 12 by positivity)
  obtain ⟨w₃, h3⟩ := card_large 3
  refine ⟨max (max w₁ w₂) (max 1000 (max d₀ w₃)), fun V _ _ G d I J hw hG K k L h hLG hKL hL hnear hsize hbase => ?_⟩
  set w := scale V with hwd
  have w3 : 1000 ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans hw)
  have wd : d₀ ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hw))
  have hV : 3 ≤ Fintype.card V := h3 V ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hw)))
  have w3' : (1000 : ℝ) ≤ w := by exact_mod_cast w3
  have w0 : (0 : ℝ) < w := by linarith
  have hw1 : w₁ ≤ w := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  obtain ⟨hw2, hwe⟩ := h2 w ((le_max_right _ _).trans ((le_max_left _ _).trans hw))
  have hN : (Fintype.card V : ℝ) ≤ Real.exp w := card_le_exp_scale V
  have hN6 : Real.exp w ≤ 6 * Fintype.card V := exp_scale_le V (by omega)
  set D := w ^ D₁ with hD
  have Dr : (D : ℝ) = (w : ℝ) ^ D₁ := by rw [hD]; push_cast; rfl
  have Dw : w ≤ D := by
    calc w = w ^ 1 := (pow_one w).symm
      _ ≤ w ^ D₁ := Nat.pow_le_pow_right (by omega) (by omega)
  have D2 : 2 ≤ D := by omega
  -- the error of one stage
  have sq : √(w / D : ℝ) ≤ ((w : ℝ) ^ (b + 4))⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [Dr, inv_pow, ← pow_mul, div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have p1 : (w : ℝ) ^ (b + 4) = (w : ℝ) ^ (b + 1) * w ^ 3 := by rw [← pow_add]
  have p2 : (w : ℝ) ^ (b + 2) = (w : ℝ) ^ (b + 1) * w := by rw [← pow_succ]
  set u := ((w : ℝ) ^ (b + 1))⁻¹ with hu
  have u0 : 0 < u := by positivity
  have sq' : √(w / D : ℝ) ≤ u * ((w : ℝ) ^ 3)⁻¹ := by rw [hu, ← mul_inv, ← p1]; exact sq
  have near' : ((w : ℝ) ^ (b + 2))⁻¹ = u * (w : ℝ)⁻¹ := by rw [p2, mul_inv]
  have sn := Real.sqrt_nonneg ((w : ℝ) / D)
  have wi : (w : ℝ)⁻¹ ≤ 1 / 1000 := by rw [one_div]; exact inv_anti₀ (by norm_num) w3'
  have total_err : (2 * w + 1 : ℝ) * (118 * √(w / D)) + ((w : ℝ) ^ (b + 2))⁻¹ ≤ u := by
    rw [near']
    have h3 : (2 * w + 1 : ℝ) * (118 * √(w / D)) ≤ u * (1 / 2) := by
      calc (2 * w + 1 : ℝ) * (118 * √(w / D)) ≤ (2 * w + 1 : ℝ) * (118 * (u * ((w : ℝ) ^ 3)⁻¹)) := by gcongr
        _ = u * ((2 * w + 1) * 118 * ((w : ℝ) ^ 3)⁻¹) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ u0.le
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          nlinarith [mul_pos w0 w0]
    nlinarith
  -- the law in a group
  have hP : ∀ (S : SimpleGraph V) (t : ℕ), S ≤ G → IsRegular S (2 * t) → D ≤ t → t < 2 * D → ∀ e : ℝ, 0 ≤ e → e ≤ u → IsNear G d S (2 * t) e →
      ∃ p, SeqLaw S (t / 2) (t - t / 2) (η / 12) p := by
    intro S t hS hSr t1 t2 e e0 e1 he
    have ht : 0 < 2 * t := by omega
    have d0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with c | c
      · exfalso
        obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
        have h4 : (S.neighborSet x).ncard ≤ (G.neighborSet x).ncard := Set.ncard_le_ncard (fun y hy => hS hy) (Set.toFinite _)
        rw [hSr x, hG.regular x] at h4
        omega
      · exact c
    refine hH V S t I J hw1 (host_of_near hG d0 hS hSr ht e0 he (by omega) hb e1 ha ha1 hw2 ?_) (by omega)
    have h5 : ((2 * t : ℕ) : ℝ) ≤ 4 * D := by exact_mod_cast (by omega : 2 * t ≤ 4 * D)
    refine h5.trans ?_
    rw [Dr, Real.rpow_add w0, Real.rpow_natCast, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_two]; nlinarith
  -- the numbers
  set N := Nat.card V with hNc
  have hNN : Fintype.card V = N := Nat.card_eq_fintype_card.symm
  rw [hNN] at hN hN6 hV
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have small : ∀ h : ℕ, 0 < h → 2 * (h * w) + Real.log 2 + Real.exp (-(2 * w)) * (h * (N * w)) ≤ η / 4 * (N * h) := by
    intro h h0
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast h0
    have a1 : (w : ℝ) ≤ η / 24 * N := by nlinarith
    have a2 : Real.log 2 ≤ w := by have := Real.log_two_lt_d9; linarith
    have a3 : Real.exp (-(2 * w)) * w ≤ η / 144 := by
      have e1 : Real.exp (-(2 * (w : ℝ))) ≤ Real.exp (-w) := Real.exp_le_exp.2 (by linarith)
      have e2 : Real.exp (-(w : ℝ)) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp (-(2 * w)) * w ≤ Real.exp (-w) * (η / 144 * Real.exp w) := mul_le_mul e1 hwe w0.le (Real.exp_pos _).le
        _ = η / 144 * (Real.exp (-(w : ℝ)) * Real.exp w) := by ring
        _ = _ := by rw [e2, mul_one]
    have nh : 0 ≤ (N : ℝ) * h := by positivity
    have b1 := mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℝ) ≤ h)
    have b2 : Real.log 2 ≤ h * (η / 24 * N) := (a2.trans a1).trans (le_mul_of_one_le_left (w0.le.trans a1) h1)
    have b3 := mul_le_mul_of_nonneg_left a3 nh
    nlinarith
  -- the induction
  have key : ∀ r ≤ 2 * w, ∀ (L : SimpleGraph V) (h : ℕ), L ≤ G → (∀ x y, L.Adj x y → ¬ K.Adj x y) → IsRegular L (2 * h) → h ≤ 2 ^ r →
      IsNear G d L (2 * h) (((w : ℝ) ^ (b + 2))⁻¹ + ((2 * w : ℕ) - r) * (118 * √(w / D))) → k + 2 * h ≤ N →
      (∀ (L' : SimpleGraph V) (h' : ℕ), L' ≤ L → IsRegular L' (2 * h') → h' ≤ w ^ (2 * D₁) → 0 < numDec (K ⊔ L') (k + 2 * h')) →
      (nFac (Fin h) L : ℝ) ≤ Real.exp (N * (w : ℝ) ^ (2 * D₁ + 1) + η * (N * h)) * numDec (K ⊔ L) (k + 2 * h) := by
    intro r
    have base : ∀ (L : SimpleGraph V) (h : ℕ), IsRegular L (2 * h) → h ≤ w ^ (2 * D₁) →
        (∀ (L' : SimpleGraph V) (h' : ℕ), L' ≤ L → IsRegular L' (2 * h') → h' ≤ w ^ (2 * D₁) → 0 < numDec (K ⊔ L') (k + 2 * h')) →
        (nFac (Fin h) L : ℝ) ≤ Real.exp (N * (w : ℝ) ^ (2 * D₁ + 1) + η * (N * h)) * numDec (K ⊔ L) (k + 2 * h) := by
      intro L h hL hh hb
      have h1 : (1 : ℝ) ≤ numDec (K ⊔ L) (k + 2 * h) := by exact_mod_cast hb L h le_rfl hL hh
      refine (nFac_le_exp L (w := w) (by rwa [hNN])).trans ((Real.exp_le_exp.2 ?_).trans (le_mul_of_one_le_right (Real.exp_pos _).le h1))
      have h2 : (h : ℝ) ≤ (w : ℝ) ^ (2 * D₁) := by exact_mod_cast hh
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ N * w)
      have h4 : 0 ≤ η * (N * h) := by positivity
      rw [pow_succ]
      linarith
    induction r with
    | zero =>
      intro _ L h _ _ hL hh _ _ hb
      exact base L h hL (hh.trans (Nat.one_le_pow _ _ (by omega))) hb
    | succ r ih =>
      intro hr L h hLG hKL hL hh hnear hsize hbase
      by_cases c : h ≤ w ^ (2 * D₁)
      · exact base L h hL c hbase
      have hDh : D ^ 2 ≤ h := by rw [hD, ← pow_mul, mul_comm D₁ 2]; omega
      have h0 : 0 < h := by nlinarith
      have r1 : (0 : ℝ) ≤ (2 * w : ℕ) - (r + 1 : ℕ) := sub_nonneg.2 (by exact_mod_cast hr)
      have r2 : ((2 * w : ℕ) - (r + 1 : ℕ) : ℝ) ≤ 2 * w := by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      set e := ((w : ℝ) ^ (b + 2))⁻¹ + ((2 * w : ℕ) - (r + 1 : ℕ)) * (118 * √(w / D)) with he
      have e0 : 0 ≤ e := by positivity
      have e1 : e + 70 * √(w / D) ≤ u := by
        refine le_trans ?_ total_err
        have := mul_le_mul_of_nonneg_right r2 (by positivity : 0 ≤ 118 * √((w : ℝ) / D))
        rw [he]; linarith
      have H : StageHyp G K L d k h D w e (η / 12) (Real.exp (N * (w : ℝ) ^ (2 * D₁ + 1) + η * (N * (h / 2)))) := by
        refine ⟨hV, by omega, by rwa [hNN], D2, hDh, hKL, by positivity, (Real.exp_pos _).le, fun S s s1 s2 s3 s4 s5 => ?_, fun s hs => hup _ (by omega), ?_⟩
        · exact hP S s (s1.trans hLG) s2 s3 s4 _ (by positivity) e1 s5
        · intro L' h' l1 l2 l3 l4
          refine (ih (by omega) L' h' (l1.trans hLG) (fun x y hh => hKL x y (l1 hh)) l2 (by rw [pow_succ] at hh; omega) (by
            intro f
            refine (l4 f).trans (le_of_eq ?_)
            rw [he]; push_cast; ring) (by omega) fun L'' h'' m1 => hbase L'' h'' (m1.trans l1)).trans ?_
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
          have : (h' : ℝ) ≤ h / 2 := by rw [le_div_iff₀ two_pos]; exact_mod_cast (by omega : h' * 2 ≤ h)
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ η * N)
          linarith
      refine (stage H hL hnear).trans ?_
      have x1 : (h : ℝ) ^ h ≤ Real.exp (h * w) := pow_le_exp (le_trans (by exact_mod_cast (by omega : h ≤ N)) hN)
      have x2 : (((k + 2 * h) ^ h : ℕ) : ℝ) ≤ Real.exp (h * w) := by
        rw [Nat.cast_pow]; exact pow_le_exp (le_trans (by exact_mod_cast hsize) hN)
      have n0 : (0 : ℝ) ≤ numDec (K ⊔ L) (k + 2 * h) := Nat.cast_nonneg _
      have E0 : 0 ≤ stageErr N h w (η / 12) := (Real.exp_pos _).le
      refine (mul_le_mul x1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right x2 n0) (Real.exp_pos _).le) E0) (by positivity)
        (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc (Real.exp _) (Real.exp _) (numDec (K ⊔ L) (k + 2 * h) : ℝ), ← Real.exp_add, stageErr, ← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) n0
      have := small h h0
      linarith
  refine key (2 * w) le_rfl L h hLG hKL hL ?_ ?_ (by omega) hbase
  · -- the degree is at most the number of vertices
    have h4 : (h : ℝ) ≤ (2 : ℝ) ^ (2 * w) := by
      have h5 : (h : ℝ) ≤ N := by exact_mod_cast (by omega : h ≤ N)
      refine h5.trans (hN.trans ?_)
      rw [pow_mul, ← mul_one (w : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by have := Real.exp_one_lt_d9; linarith) _
    exact_mod_cast h4
  · rw [sub_self, zero_mul, add_zero]; exact hnear

end

end Decomp.CountLarge
