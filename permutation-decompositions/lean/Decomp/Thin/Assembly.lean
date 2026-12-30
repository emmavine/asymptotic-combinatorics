module

public import Decomp.Thin.Main

@[expose] public section

/-!
# Simultaneous sparsification: assembly

* `sector_final`: for every final law whose outcomes pass the tests of a sector, `Sparse` holds except with small probability.
* `sparsification : Sparsification`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Slicing Realization.Witness Decomp.Sector

noncomputable section

lemma constK_pos (a B D F : ℝ) : 0 < constK a B D F := by
  unfold constK; have := Real.rpow_pos_of_pos two_pos (B / D); positivity

/-- **One sector after the tests.** -/
theorem sector_final (a B D F γ c e ρ' L' : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) (hγ : 0 < γ) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hρ : 0 < ρ') (hL' : 0 ≤ L') : ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (E Q : Type) [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q] (cls : E → Q) (p : E → ℝ) (h0 : ∀ e, 0 ≤ p e)
      (h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1) (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (Y : α → β → ℝ) (g : ℝ) (i : α × β → E), IsSector a B D F nn n Y → Emb p Y g i → (n : ℝ) ^ γ ≤ g → g ≤ (n : ℝ) ^ F →
      (∀ q, (#(univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q) : ℝ) ≤ (n : ℝ) ^ c) →
      ∀ J, PolyLaw e ρ' n (choice cls p h0 h1) J → (∀ k, Passes J (fam h0 h1 Y g i a B D F n k)) →
        finalProb J (fun ω => ¬ Sparse (constK a B D F) (min (a / 2) (γ / 16)) (B + 1) D (F + 1) nn n g Y (sel cls Y i ω)) ≤ 3 * (n : ℝ) ^ (-L') := by
  intro nn
  obtain ⟨n₀, hn₀⟩ := slow_good a B D F c e ρ' L' ha hB hD.le hF hc he hρ hL' nn
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (large_ev a B D F γ c ρ' L' ha hD hγ hρ nn)
  refine ⟨max n₀ n₁, fun n hn E Q _ _ _ _ cls p h0 h1 α β _ _ _ _ Y g i hY H hg hgF hq J hJ hP => ?_⟩
  have N := hn₁ n ((le_max_right _ _).trans hn)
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
  have Fs := hn₀ n ((le_max_left _ _).trans hn) E Q cls p h0 h1 α β Y g i hY H g1 hq J hJ
  obtain ⟨s, G, s0, hs, G0, hG, R⟩ := hJ
  have τ0 : 0 < g ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos g0 _
  have τ1 : g ^ (-(1 / 4) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos g1 (by norm_num)
  have near' : ∀ u, #(near Y u) ≤ degN F n := fun u => hY.near_card n1 u
  have small : 4 * G * (degN F n : ℝ) ≤ 1 := by
    have h := N.gam
    rw [neg_zero, Real.rpow_zero] at h
    refine le_trans ?_ h
    calc 4 * G * (degN F n : ℝ) ≤ 4 * Real.exp (-(n : ℝ) ^ ρ') * (n : ℝ) ^ (F + 1) := by
          gcongr; exact degN_le hF n2
      _ = _ := by ring
  have Fl := large_final (cls := cls) (h0 := h0) (h1 := h1) (g := g) (i := i) hY.bisto H (one_le_degN F n) near' τ0.le τ1 R G0 (len D n)
    (θ := (g ^ (-(1 / 4) : ℝ)) ^ 2 * g / 16) (by positivity) (step_exp N hF hγ hg small)
  have Fl' : (2 * (Fintype.card (α ⊕ β) : ℝ) + 1) * (2 * Fintype.card (α ⊕ β) * Real.exp (-((g ^ (-(1 / 4) : ℝ)) ^ 2 * g / 16 * len D n))) ≤ (n : ℝ) ^ (-L') := by
    have h := N.long
    rw [Real.rpow_zero, mul_one] at h
    refine le_trans ?_ h
    have θ1 : 1 ≤ (g ^ (-(1 / 4) : ℝ)) ^ 2 * g / 16 := by linarith
    have m1 : (n : ℝ) ^ (D + 2) ≤ len D n := Nat.le_ceil _
    have x1 : Real.exp (-((g ^ (-(1 / 4) : ℝ)) ^ 2 * g / 16 * len D n)) ≤ Real.exp (-(n : ℝ) ^ (D + 2)) :=
      Real.exp_le_exp.2 (neg_le_neg (m1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) θ1)))
    set Nn := Fintype.card (α ⊕ β)
    have x2 : (2 * (Nn : ℝ) + 1) * (2 * Nn) ≤ 6 * (Nn * Nn) := by
      rcases Nat.eq_zero_or_pos Nn with z | z
      · rw [z]; norm_num
      · have : (1 : ℝ) ≤ Nn := by exact_mod_cast z
        nlinarith
    have x3 : (Nn : ℝ) * Nn ≤ Real.exp ((n : ℝ) ^ D + (n : ℝ) ^ D) := by
      rw [Real.exp_add]; exact mul_le_mul hY.size hY.size (Nat.cast_nonneg _) (Real.exp_pos _).le
    have x4 : (n : ℝ) ^ D + (n : ℝ) ^ D + (n : ℝ) ^ (D + 1) ≤ (n : ℝ) ^ (D + 2) := by
      have a1 : 4 * (n : ℝ) ^ D ≤ (n : ℝ) ^ (D + 1) := by
        rw [Real.rpow_add r0, Real.rpow_one, mul_comm]; exact mul_le_mul_of_nonneg_left r4 (pp D).le
      have a2 : 4 * (n : ℝ) ^ (D + 1) ≤ (n : ℝ) ^ (D + 2) := by
        rw [show D + 2 = D + 1 + 1 by ring, Real.rpow_add r0 (D + 1), Real.rpow_one, mul_comm]; exact mul_le_mul_of_nonneg_left r4 (pp _).le
      linarith [pp (D + 1)]
    calc _ = (2 * (Nn : ℝ) + 1) * (2 * Nn) * Real.exp (-((g ^ (-(1 / 4) : ℝ)) ^ 2 * g / 16 * len D n)) := by ring
      _ ≤ 6 * Real.exp ((n : ℝ) ^ D + (n : ℝ) ^ D) * Real.exp (-(n : ℝ) ^ (D + 2)) :=
          mul_le_mul (x2.trans (mul_le_mul_of_nonneg_left x3 (by norm_num))) x1 (Real.exp_pos _).le (by positivity)
      _ = 6 * Real.exp ((n : ℝ) ^ D + (n : ℝ) ^ D + -(n : ℝ) ^ (D + 2)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  refine (finalProb_mono R.nonneg fun o ho bad => ?_).trans ((finalProb_or R.nonneg _ _).trans ((add_le_add Fs (Fl.trans Fl')).trans_eq (by ring)))
  by_contra con
  rw [not_or, not_not, not_not] at con
  obtain ⟨slow, long⟩ := con
  refine bad ?_
  have T1 := hP none o ho
  have T2 := hP (some true) o ho
  have T3 := hP (some false) o ho
  have deg : ∀ z, |dv (dev cls Y g i o.2.1) z| ≤ g ^ (-(1 / 4) : ℝ) := fun z => by
    have h := not_lt.1 (T1 z)
    rw [wc_sum, pow_zero, one_mulVec] at h; exact h
  have smooth : ∀ z, |((Mw Y ^ rad a B D F) *ᵥ dv (dev cls Y g i o.2.1)) z| ≤ (n : ℝ) ^ (-expA B D F) := fun z => by
    have h := not_lt.1 (T2 z)
    rw [wc_sum] at h; exact h
  have rect := rect_of_walks (Y := Y) (M := dev cls Y g i o.2.1) (fun x y h => dev_zero h) (τ := g ^ (-(1 / 4) : ℝ)) fun l w hw => by
    refine not_lt.1 fun c => ?_
    by_cases hl : len D n < l
    · exact long l w hl hw c
    · exact T3 ⟨⟨l, by omega⟩, w⟩ ⟨hw, c⟩
  have gg : ∀ x : ℝ, 0 ≤ x → g ^ (-x) ≤ (n : ℝ) ^ (-(γ * x)) := fun x hx => by
    rw [← mul_neg, Real.rpow_mul r0.le]
    exact Real.rpow_le_rpow_of_nonpos (pp γ) hg (by linarith)
  have inv : ∀ {x C : ℝ}, C ≤ (n : ℝ) ^ x → C * (n : ℝ) ^ (-x) ≤ 1 := fun {x C} h => by
    rw [Real.rpow_neg r0.le, ← div_eq_mul_inv, div_le_one (pp x)]; exact h
  refine sparse_of hB hD n2 hY g1 (fun x y h => h.1) (j := rad a B D F) (s := (n : ℝ) ^ (-expA B D F)) rfl (pp _).le ?_ deg smooth rect ?_ slow ?_ ?_ ?_
  · rw [rpow_mul_rpow n1]
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos g0 hgF (by norm_num))
    rw [← Real.rpow_mul r0.le]; congr 1; unfold expA; ring
  · rw [Real.rpow_neg r0.le, one_div]; exact inv_anti₀ g0 hgF
  · have h1 := inv N.k1
    have h2 := mul_le_mul_of_nonneg_left (gg (1 / 4) (by norm_num)) (constK_pos a B D F).le
    rw [show γ * (1 / 4) = γ / 4 by ring] at h2
    linarith
  · have h1 := inv N.k2
    have h2 := gg (1 / 8) (by norm_num)
    rw [show γ * (1 / 8) = γ / 8 by ring] at h2
    linarith
  · have h2 := gg (1 / 8) (by norm_num)
    rw [show γ * (1 / 8) = γ / 8 by ring] at h2
    have h3 : (n : ℝ) ^ (-(a / 2)) ≤ (n : ℝ) ^ (-min (a / 2) (γ / 16)) := rpow_mono n1 (neg_le_neg (min_le_left _ _))
    have h4 : (n : ℝ) ^ (-(γ / 16)) ≤ (n : ℝ) ^ (-min (a / 2) (γ / 16)) := rpow_mono n1 (neg_le_neg (min_le_right _ _))
    linarith [N.k3, N.k4]

set_option maxHeartbeats 1000000 in
/-- **Simultaneous sparsification.** -/
theorem sparsification : Sparsification := by
  intro a B D F ha hB hD hF
  refine ⟨constK a B D F, constK_pos a B D F, fun γ c hγ hc nn => ?_⟩
  set ρ := min (γ / 4) 1 with hρ
  have ρ0 : 0 < ρ := lt_min (by linarith) one_pos
  set e := max (expR a B D F) 0 + 1 with he
  have e0 : 0 ≤ e := by positivity
  obtain ⟨n₁, h₁⟩ := sector_final a B D F γ c e (ρ / 2) (c + 2) ha hB hD hF hγ hc e0 (by linarith) (by linarith) nn
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 (large_ev a B D F γ c (ρ / 2) (c + 2) ha hD hγ (by linarith) nn)
  obtain ⟨n₃, h₃⟩ := polyTests_sigma (expR a B D F) (c + 1) ρ0 (show ρ / 2 < ρ by linarith)
  obtain ⟨n₄, h₄⟩ := exists_final (expR a B D F) (show 0 < ρ / 2 by linarith)
  refine ⟨max (max n₁ n₂) (max n₃ n₄), fun n hn κ _ _ α β _ _ _ _ Y g Q _ _ cls hκ hY hg hgF hq h1' => ?_⟩
  have g1 := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have g2 := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have g3 := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have g4 := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have N := h₂ n g2
  have n4 := N.four
  have n1 : 1 ≤ n := by omega
  have r4 : (4 : ℝ) ≤ n := by exact_mod_cast n4
  have r0 : (0 : ℝ) < n := by linarith
  have gpos : ∀ k, 0 < g k := fun k => (rpow_pos n1 γ).trans_le (hg k)
  -- the random choice
  set E := Σ k, α k × β k with hE
  set cl : E → Q := fun e => cls e.1 e.2.1 e.2.2 with hcl
  set p : E → ℝ := fun e => g e.1 * Y e.1 e.2.1 e.2.2 with hp
  have h0 : ∀ e, 0 ≤ p e := fun e => mul_nonneg (gpos _).le ((hY e.1).bisto.nonneg _ _)
  have h1 : ∀ q, ∑ e, (if cl e = q then p e else 0) ≤ 1 := fun q => by
    refine le_trans (le_of_eq ?_) (h1' q)
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun k _ => Fintype.sum_prod_type _
  have emb : ∀ k, Emb p (Y k) (g k) (fun e : α k × β k => (⟨k, e⟩ : E)) := fun k => ⟨sigma_mk_injective (β := fun k => α k × β k) (i := k), fun x y => rfl, gpos k⟩
  -- the tests
  set Te : κ × Option Bool → Tests (choice cl p h0 h1) := fun kf => fam h0 h1 (Y kf.1) (g kf.1) (fun e : α kf.1 × β kf.1 => (⟨kf.1, e⟩ : E)) a B D F n kf.2 with hTe
  have hq' : ∀ k q, (#(univ.filter fun e : α k × β k => Y k e.1 e.2 ≠ 0 ∧ cl (⟨k, e⟩ : E) = q) : ℝ) ≤ (n : ℝ) ^ c := hq
  have fp : ∀ kf, PolyTests (expR a B D F) ρ n (Te kf) := fun kf => fam_poly ha hB hD hF hγ hc N (hY kf.1) (emb kf.1) (hg kf.1) (hq' kf.1) kf.2
  have poly : PolyTests (expR a B D F) (ρ / 2) n (Tests.sigma Te) := by
    refine h₃ n g3 _ (κ × Option Bool) Te ?_ fp
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]
    push_cast
    rw [Real.rpow_add r0, Real.rpow_one]
    exact mul_le_mul hκ (by linarith) (by norm_num) (rpow_pos n1 c).le
  obtain ⟨J, hJ, pass⟩ := h₄ n g4 _ (Tests.sigma Te) poly
  have pass' : ∀ k f, Passes J (fam h0 h1 (Y k) (g k) (fun e : α k × β k => (⟨k, e⟩ : E)) a B D F n f) := fun k f o ho t => pass o ho ⟨(k, f), t⟩
  have each := fun k => h₁ n g1 E Q cl p h0 h1 (α k) (β k) (Y k) (g k) (fun e : α k × β k => (⟨k, e⟩ : E)) (hY k) (emb k) (hg k) (hgF k) (hq' k) J hJ (pass' k)
  obtain ⟨s, G, s0, hs, G0, hG, R⟩ := hJ
  obtain ⟨o, -, ho⟩ := R.exists_outcome (fun ω => ∀ k, Sparse (constK a B D F) (min (a / 2) (γ / 16)) (B + 1) D (F + 1) nn n (g k) (Y k) (sel cl (Y k) (fun e : α k × β k => (⟨k, e⟩ : E)) ω)) (by
    have h : finalProb J (fun ω => ¬ ∀ k, Sparse (constK a B D F) (min (a / 2) (γ / 16)) (B + 1) D (F + 1) nn n (g k) (Y k) (sel cl (Y k) (fun e : α k × β k => (⟨k, e⟩ : E)) ω))
        ≤ ∑ _k : κ, 3 * (n : ℝ) ^ (-(c + 2)) :=
      (finalProb_mono R.nonneg fun _ _ h => not_forall.1 h).trans ((finalProb_exists R.nonneg _).trans (sum_le_sum fun k _ => each k))
    refine h.trans_lt ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    calc (Fintype.card κ : ℝ) * (3 * (n : ℝ) ^ (-(c + 2))) ≤ (n : ℝ) ^ c * (3 * (n : ℝ) ^ (-(c + 2))) :=
          mul_le_mul_of_nonneg_right hκ (mul_nonneg (by norm_num) (rpow_pos n1 _).le)
      _ = 3 * (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [mul_left_comm, rpow_mul_rpow n1]; congr 2; ring
      _ < 1 := by
          rw [Real.rpow_neg r0.le, ← div_eq_mul_inv, div_lt_one (rpow_pos n1 _)]
          have : (n : ℝ) ^ (2 : ℝ) = n * n := by rw [Real.rpow_two, sq]
          rw [this]; nlinarith)
  refine ⟨fun k => sel cl (Y k) (fun e : α k × β k => (⟨k, e⟩ : E)) o.2.1, fun k x y k' x' y' h h' hc => ?_, ho⟩
  have e1 := h.2
  have e2 := h'.2
  have e3 : cl ⟨k, (x, y)⟩ = cl ⟨k', (x', y')⟩ := hc
  rw [e3, e2] at e1
  exact (Option.some.inj e1).symm

end

end Decomp.Thin
