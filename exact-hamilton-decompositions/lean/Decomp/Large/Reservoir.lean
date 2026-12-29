module

public import Decomp.Large.StageThree
public import Decomp.Large.Exhaust

@[expose] public section

/-!
# The reservoir

`reservoir : Reservoir`. The number of copies at each vertex is `c = w ^ (θ + 2 b + 20)`; all other quantities are compared with `c` through the powers
of `y = 1 / w`. The graph `K` is the union of the completed copies, of a graph `S₀` close to the host and of a perfect matching if the degree is odd.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Sector Decomp.Thin Decomp.Extract Decomp.Commutator

/-- The sizes for `c = w ^ (θ + 2 b + 20)` and `d ≥ w ^ (θ + 4 b + 50)`. -/
lemma exists_sizes {κ θ b d w : ℕ} (hw : 1000 * (κ + 10) ≤ w) (hd : w ^ (θ + 4 * b + 50) ≤ d) :
    Sz κ θ (w ^ (θ + 2 * b + 20)) d (w : ℝ) (w : ℝ)⁻¹ ((w : ℝ)⁻¹ ^ b) := by
  have xκ : 1000 * ((κ : ℝ) + 10) ≤ w := by exact_mod_cast hw
  have κ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set x : ℝ := (w : ℝ) with hx
  have x0 : 0 < x := by linarith
  set y := x⁻¹ with hy
  have y0 : 0 < y := inv_pos.2 x0
  have xy : x * y = 1 := mul_inv_cancel₀ x0.ne'
  have κy' : 1000 * ((κ : ℝ) + 10) * y ≤ 1 := by rw [← xy]; exact mul_le_mul_of_nonneg_right xκ y0.le
  have κy0 : 0 ≤ κ * y := by positivity
  have xpow : ∀ k : ℕ, x ^ k * y ^ k = 1 := fun k => by rw [← mul_pow, xy, one_pow]
  have w0 : 0 < w := by omega
  have cr : ((w ^ (θ + 2 * b + 20) : ℕ) : ℝ) = x ^ (θ + 2 * b + 20) := by rw [Nat.cast_pow]
  refine ⟨x0, y0, xy, by linarith, by linarith, xκ, pow_pos y0 b, pow_le_one₀ y0.le (by linarith), ?_, one_le_pow₀ (by linarith), ?_, Nat.pow_pos w0, (Nat.pow_pos w0).trans_le hd⟩
  · rw [cr, pow_add, pow_add]
    calc x ^ θ * x ^ (2 * b) * x ^ 20 * (y ^ b) ^ 2 * y ^ 20 = x ^ θ * (x ^ (2 * b) * y ^ (2 * b)) * (x ^ 20 * y ^ 20) := by ring
      _ = _ := by rw [xpow, xpow]; ring
  · have h1 : x ^ (θ + 4 * b + 50) ≤ d := by rw [hx]; exact_mod_cast hd
    have h2 : x ^ (θ + 2 * b + 20) = x ^ (θ + 4 * b + 50) * (y ^ b) ^ 2 * y ^ 30 := by
      rw [show θ + 4 * b + 50 = (θ + 2 * b + 20) + 2 * b + 30 by ring, pow_add x _ 30, pow_add x _ (2 * b)]
      generalize x ^ (θ + 2 * b + 20) = z
      calc z = z * (x ^ (2 * b) * y ^ (2 * b)) * (x ^ 30 * y ^ 30) := by rw [xpow, xpow]; ring
        _ = _ := by ring
    rw [cr, h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)

set_option maxHeartbeats 1600000 in
/-- **The reservoir.** -/
theorem reservoir : Reservoir := by
  intro a b θ ha ha1 hb
  obtain ⟨κ, hκ, hκ'⟩ := exists_size Vertex
  set c₁ := θ + 2 * b + 20 with hc₁
  set A' : ℕ := c₁ + 1 + (2 * κ + 10) with hA'
  refine ⟨b + 20, θ + 4 * b + 50, a / 4, b + 2, (A' : ℕ), by linarith, by linarith, by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)],
    by exact_mod_cast (by omega : 1 ≤ A'), fun nn => ?_⟩
  obtain ⟨w₂, hw₂⟩ := Filter.eventually_atTop.1 (ev_const 24 (show 0 < a / 4 by linarith))
  refine ⟨nn, max w₂ (1000 * (κ + 10)), fun V _ _ G d I J hw hG hd ⟨ν, hν⟩ => ?_⟩
  set w := scale V with hwd
  have q24 := hw₂ w ((le_max_left _ _).trans hw)
  have H := exists_sizes (κ := κ) (θ := θ) (b := b) ((le_max_right _ _).trans hw) hd
  rw [← hc₁] at H
  set c := w ^ c₁ with hc
  set y := (w : ℝ)⁻¹ with hy
  set γ := y ^ b with hγ
  have x0 := H.x0
  have y0 := H.y0
  have γ0 := H.γ0
  have cr0 := H.cr0
  have ipow : ∀ k : ℕ, ((w : ℝ) ^ k)⁻¹ = y ^ k := fun k => by rw [hy, inv_pow]
  have w1 : 1 ≤ w := by have := (le_max_right _ _).trans hw; omega
  have ne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : scale V = 0 := by rw [scale, Fintype.card_eq_zero]; simp
    omega
  have hN2 : (2 * Fintype.card V : ℝ) ≤ Real.exp w := by
    have h0 : 0 < Fintype.card V := Fintype.card_pos
    have : (0 : ℝ) < 2 * Fintype.card V := by positivity
    exact (Real.log_le_iff_le_exp this).1 (Nat.le_ceil _)
  have hN : (Fintype.card V : ℝ) ≤ Real.exp w := by linarith [(Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V)]
  have gapG : HasBlockGap (walkMatrix G d) I J γ := by have := hG.gap; rwa [ipow] at this
  rw [ipow, pow_add] at hν
  -- the three stages
  have rbr : ((w ^ (c₁ - 2) : ℕ) : ℝ) = c * y ^ 2 := by
    rw [hc, Nat.cast_pow, Nat.cast_pow]
    conv_rhs => rw [show c₁ = c₁ - 2 + 2 by omega, pow_add]
    have h1 : (w : ℝ) ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, H.xy, one_pow]
    rw [mul_assoc, h1, mul_one]
  obtain ⟨Arr, side, Φ, K₁, kk, P, hF, k1, k2, k3, n0, kk1, kk2, k4⟩ := stage_one H hκ hκ' hN2 hG.shape hG.regular gapG hν rbr
  obtain ⟨M, S₀, e, t₀, h₂, hM, Mr, ee, hS₀, S₀r, t1, t2, t3, hle, hh₂, near0⟩ := stage_two H hN hG.shape hG.regular gapG k1 k2 kk2
  have S₀G : S₀ ≤ G := hS₀.trans sdiff_le
  have MG : M ≤ G := hM.trans sdiff_le
  have dKM : ∀ v z, K₁.Adj v z → ¬ M.Adj v z := fun v z h h' => (hM h').2 h
  have dKS : ∀ v z, K₁.Adj v z → ¬ S₀.Adj v z := fun v z h h' => (hS₀ h').2 (.inl h)
  have dMS : ∀ v z, M.Adj v z → ¬ S₀.Adj v z := fun v z h h' => (hS₀ h').2 (.inr h)
  have Kr := sup_regular (fun v z h h' => h.elim (fun h => dKM v z h h') fun h => dMS v z h' h : ∀ v z, (K₁ ⊔ S₀).Adj v z → ¬ M.Adj v z) (sup_regular dKS k2 S₀r) Mr
  have c1y : (1 : ℝ) ≤ c * y ^ 2 := by
    have h1 : (1 : ℝ) ≤ c * y ^ 19 := by linarith [H.xc, H.xκ, (Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one y0.le (by linarith [H.y1]) (by norm_num)) cr0.le)
  have y2 : y ^ 2 ≤ y / 10 := by nlinarith [H.y1]
  have er : (e : ℝ) ≤ c * y / 10 := by
    have h1 : (e : ℝ) ≤ 1 := by exact_mod_cast ee
    have := mul_le_mul_of_nonneg_left y2 cr0.le
    linarith
  have cy : 0 < c * y := by positivity
  obtain ⟨-, sK3, sK4⟩ := H.small (three_deg (m := e) H kk2 t2 (by linarith))
  have KG : K₁ ⊔ S₀ ⊔ M ≤ G := sup_le (sup_le k1 S₀G) MG
  have dk : d - (kk + 2 * t₀ + e) = 2 * (h₂ - t₀) := by omega
  refine ⟨K₁ ⊔ S₀ ⊔ M, kk + 2 * t₀ + e, h₂ - t₀, KG, Kr, by omega, fun f => ?_, fun L' u hL' hu hu2 => ?_⟩
  · have := near_remove KG hG.regular Kr sK3 f
    rw [dk] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    rw [← dk, ipow, pow_add]
    have : 0 < γ * y ^ 2 := by positivity
    linarith
  -- the union with a graph of small degree
  have ur : (u : ℝ) ≤ 2 * (w : ℝ) ^ θ := by exact_mod_cast hu2
  have mc : ((e + u : ℕ) : ℝ) ≤ c * y := by
    have h1 : (u : ℝ) ≤ c * y / 10 := by
      rw [← H.F1] at ur
      have h2 : (c : ℝ) * γ ^ 2 * y ^ 20 ≤ c * 1 * y ^ 20 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H.γ2.trans H.γ1) cr0.le) (H.ypos 20).le
      have h3 : (c : ℝ) * 1 * y ^ 20 = c * y * y ^ 19 := by ring
      have h4 := mul_le_mul_of_nonneg_left (H.yp 19 (by norm_num)) cy.le
      linarith
    push_cast; linarith
  have dKL : ∀ v z, (K₁ ⊔ S₀ ⊔ M).Adj v z → ¬ L'.Adj v z := fun v z h h' => (hL' h').2 h
  have Xr := sup_regular (fun v z h => dKL v z (.inr h)) Mr hu
  have dXS : ∀ v z, (M ⊔ L').Adj v z → ¬ S₀.Adj v z := fun v z h h' => h.elim (fun h => dMS v z h h') fun h => dKL v z (.inl (.inr h')) h
  have Dreg := sup_regular dKL Kr hu
  have gapK := three_gap (K₁ := K₁) (X := M ⊔ L') H hG.shape hG.regular gapG S₀G kk2 t1 t2 mc S₀r near0
  have D1 := three_deg H kk2 t2 mc
  rw [sup_assoc (K₁ ⊔ S₀) M L'] at Dreg ⊢
  rw [add_assoc (kk + 2 * t₀) e u] at Dreg ⊢
  set D := kk + 2 * t₀ + (e + u) with hD
  have hsub : K₁ ⊔ S₀ ⊔ (M ⊔ L') ≤ G := sup_le (sup_le k1 S₀G) (sup_le MG (hL'.trans sdiff_le))
  constructor
  · refine ⟨Dreg, hG.shape.mono hsub, ?_, fun E hE A hA B' hB' hAc hBc => ?_, ?_⟩
    · refine Graphs.blockGap_mono gapK (le_of_eq ?_)
      have : ((w : ℝ) ^ ((b : ℝ) + 2)) = (w : ℝ) ^ (b + 2) := by exact_mod_cast Real.rpow_natCast (w : ℝ) (b + 2)
      rw [Real.rpow_neg (Nat.cast_nonneg _), this, ipow, pow_add, mul_comm]
    · have hl := hG.dispersion E hE A hA B' hB' hAc hBc
      exact three_local H ha ha1 q24 n0 kk1 rbr t1 mc near0 Xr dKS dXS hl (k4 A hA B' hB' _ (Real.rpow_nonneg x0.le _) hl)
    · have h1 : (D : ℝ) ≤ (w : ℝ) ^ (c₁ + 1) := by
        have h2 : ((2 * κ + 8 : ℝ)) ≤ w := by linarith [H.xκ, (Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
        have h3 := mul_le_mul_of_nonneg_right h2 cr0.le
        have h4 : (w : ℝ) * c = (w : ℝ) ^ (c₁ + 1) := by rw [pow_succ (w : ℝ) c₁, mul_comm, hc, Nat.cast_pow]
        linarith
      refine h1.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast w1) (by exact_mod_cast (by omega : c₁ + 1 ≤ A'))
  · have ε1 : γ * y ^ 5 ≤ 1 / 10000 := by
      have := mul_le_mul_of_nonneg_right H.γ1 (H.ypos 5).le
      linarith [H.yp 5 (by norm_num)]
    refine ⟨_, copies_law P hν.injective hF (K := K₁ ⊔ S₀ ⊔ (M ⊔ L')) (fun j α hα => .inl (.inl (k3 j α hα))) (card_pos.2 (side_nonempty hG.shape hG.regular H.d0)) H.c0
      (by have := H.c0; omega) ?_ (by positivity) (by linarith) (by positivity) gapK ?_ ?_⟩
    · refine D1.trans (mul_le_mul_of_nonneg_right ?_ cr0.le)
      exact_mod_cast (by omega : 2 * κ + 8 ≤ A')
    · -- the pairs
      have yq : y ≤ (w : ℝ) ^ (-(a / 4)) := by
        rw [hy, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast w1) (by linarith)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right yq (by positivity : (0 : ℝ) ≤ c / 2))
      have h3 : γ * y ^ 20 ≤ 1 * y ^ 20 := mul_le_mul_of_nonneg_right H.γ1 (H.ypos 20).le
      have h4 := mul_le_mul_of_nonneg_right h3 cr0.le
      have h5 : 1 * y ^ 20 * c = c * y * y ^ 19 := by ring
      have h6 : (c : ℝ) * y ^ 19 = c * y * y ^ 18 := by ring
      have h10 := mul_le_mul_of_nonneg_left (H.yp 19 (by norm_num)) cy.le
      have h11 := mul_le_mul_of_nonneg_left (H.yp 18 (by norm_num)) cy.le
      have h12 := H.xc
      linarith
    · rw [Real.rpow_neg_one, ← hy, div_le_iff₀ (by positivity)]
      have h1 : 2 * (5 * (γ * y ^ 5)) = y * (y ^ 2 * γ) * (10 * y ^ 2) := by ring
      rw [h1]
      exact mul_le_of_le_one_right (by positivity) (by linarith [H.yp 2 (by norm_num)])

end Decomp.Large
