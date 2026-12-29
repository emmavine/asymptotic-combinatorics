module

public import Decomp.Large.StageTwo

@[expose] public section

/-!
# The reservoir, third stage

The union of the completed copies `K₁`, of the good graph `S₀` and of a graph `X` of small degree: gap (`three_gap`) and dispersion (`three_local`).
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Sector Decomp.Thin Decomp.Extract Decomp.Commutator

variable {V : Type} [Fintype V] [DecidableEq V] {κ θ c d w kk t₀ m : ℕ} {y γ : ℝ} {G K₁ S₀ X : SimpleGraph V} {I J : Finset V}

/-- The bounds for the total degree. -/
lemma three_deg (H : Sz κ θ c d w y γ) (kk2 : (kk : ℝ) ≤ 2 * (κ + 1) * c) (t2 : t₀ < 2 * c) (hm : (m : ℝ) ≤ c * y) :
    ((kk + 2 * t₀ + m : ℕ) : ℝ) ≤ (2 * κ + 8) * c := by
  have h1 : (t₀ : ℝ) ≤ 2 * c := by exact_mod_cast t2.le
  have h2 : (c : ℝ) * y ≤ c := mul_le_of_le_one_right H.cr0.le (by linarith [H.y1])
  push_cast; linarith

lemma three_gap (H : Sz κ θ c d w y γ) (hS : Shape G I J) (hr : IsRegular G d) (gapG : HasBlockGap (walkMatrix G d) I J γ) (hSG : S₀ ≤ G)
    (kk2 : (kk : ℝ) ≤ 2 * (κ + 1) * c) (t1 : c ≤ t₀) (t2 : t₀ < 2 * c) (hm : (m : ℝ) ≤ c * y) (S₀r : IsRegular S₀ (2 * t₀)) (near0 : IsNear G d S₀ (2 * t₀) (γ * y ^ 2 / 5)) :
    HasBlockGap (walkMatrix (K₁ ⊔ S₀ ⊔ X) (kk + 2 * t₀ + m)) I J (y ^ 2 * γ) := by
  have c0 := H.c0
  have y0 := H.y0
  have γ0 := H.γ0
  have t₀0 : 0 < 2 * t₀ := by omega
  have gap0 : HasBlockGap (walkMatrix S₀ (2 * t₀)) I J (γ / 2) :=
    Graphs.blockGap_mono (near_gap near0 hS hr H.d0 (hS.mono hSG) S₀r t₀0 gapG) (by
      have := mul_le_mul_of_nonneg_left (H.yp 2 (by norm_num)) γ0.le
      linarith)
  refine Graphs.blockGap_mono (union_gap (η := y) (le_sup_right.trans le_sup_left : S₀ ≤ K₁ ⊔ S₀ ⊔ X) (by omega) t₀0 ?_ (by positivity) gap0) ?_
  · have h1 := mul_le_mul_of_nonneg_left (three_deg H kk2 t2 hm) y0.le
    have h2 := mul_le_mul_of_nonneg_right H.κy H.cr0.le
    have h3 : (c : ℝ) ≤ t₀ := by exact_mod_cast t1
    have h4 : ((2 * t₀ : ℕ) : ℝ) = 2 * t₀ := by push_cast; ring
    rw [h4]
    have := H.cr0
    nlinarith
  · have : y ^ 2 ≤ y * (1 / 2) := by nlinarith [H.y1]
    have := mul_le_mul_of_nonneg_right this γ0.le
    linarith

lemma three_local {a n rb : ℝ} (H : Sz κ θ c d w y γ) (ha : 0 < a) (ha1 : a < 1) (q24 : 24 ≤ (w : ℝ) ^ (a / 4)) (n0 : 0 < n) (kk1 : n * c ≤ kk) (rbr : rb = c * y ^ 2)
    (t1 : c ≤ t₀) (hm : (m : ℝ) ≤ c * y) (near0 : IsNear G d S₀ (2 * t₀) (γ * y ^ 2 / 5)) (hX : IsRegular X m)
    (d1 : ∀ v z, K₁.Adj v z → ¬ S₀.Adj v z) (d2 : ∀ v z, X.Adj v z → ¬ S₀.Adj v z) {A B : Finset V} (hl : LocalNormLE (walkMatrix G d) A B ((w : ℝ) ^ (-a)))
    (hK : ∀ f g : V → ℝ, ∑ x ∈ A, ∑ y ∈ B, ones K₁.Adj x y * (|f x| * |g y|) ≤
      (2 * √(2 * (n * (2 * c * (w : ℝ) ^ (-a) + 2 * w)) * (2 * n * c)) + 2 * rb) * (∑ x ∈ A, f x ^ 2 + ∑ y ∈ B, g y ^ 2)) :
    LocalNormLE (walkMatrix (K₁ ⊔ S₀ ⊔ X) (kk + 2 * t₀ + m)) A B ((w : ℝ) ^ (-(a / 4))) := by
  have x0 := H.x0
  have y0 := H.y0
  have xy := H.xy
  have y1 := H.y1
  have γ0 := H.γ0
  have γ1 := H.γ1
  have cr0 := H.cr0
  have c0 := H.c0
  have xx : (1 : ℝ) ≤ w := by linarith [H.xκ, (Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
  set x : ℝ := (w : ℝ) with hx
  set q := x ^ (-(a / 4)) with hq
  have q0 : 0 < q := Real.rpow_pos_of_pos x0 _
  have q1 : q ≤ 1 / 24 := by rw [hq, Real.rpow_neg x0.le, one_div]; exact inv_anti₀ (by norm_num) q24
  have zq : x ^ (-a) = q ^ 4 := by rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul x0.le]; congr 1; push_cast; ring
  have yx : y = x⁻¹ := (eq_inv_of_mul_eq_one_right xy)
  have yz : y ≤ q ^ 4 := by
    rw [← zq, yx, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le xx (by linarith)
  have hz : 0 ≤ x ^ (-a) := Real.rpow_nonneg x0.le _
  set δ₀ := γ * y ^ 2 / 5 with hδ₀
  have y2 : y ^ 2 ≤ y := by nlinarith
  have δ0 : 0 ≤ δ₀ := by positivity
  have δ1 : δ₀ ≤ y := by
    have : γ * y ^ 2 ≤ 1 * y := mul_le_mul γ1 y2 (by positivity) zero_le_one
    linarith
  have hl0 := near_local near0 δ0 hz hl
  have t₀0 : 0 < 2 * t₀ := by omega
  have t1r : (c : ℝ) ≤ t₀ := by exact_mod_cast t1
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have kk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
  set D := kk + 2 * t₀ + m with hD
  have Dr : (D : ℝ) = kk + 2 * t₀ + m := by rw [hD]; push_cast; ring
  have Dc : (c : ℝ) ≤ D := by linarith
  have Dnc : n * c ≤ D := by linarith
  have Dpos : (0 : ℝ) < D := by linarith
  refine union_local d1 d2 (by omega) t₀0 (by omega) (add_nonneg hz δ0) q0.le hl0 hX hK ?_
  rw [zq]
  have h1 : √(2 * (n * (2 * c * q ^ 4 + 2 * x)) * (2 * n * c)) ≤ 4 * (n * c) * q ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : x ≤ c * q ^ 4 := H.xc.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one y0.le (by linarith) (by norm_num : 1 ≤ 19)).trans (by rw [pow_one]; exact yz)) cr0.le)
    have h3 : 2 * (n * (2 * c * q ^ 4 + 2 * x)) * (2 * n * c) ≤ 2 * (n * (2 * c * q ^ 4 + 2 * (c * q ^ 4))) * (2 * n * c) := by gcongr
    refine h3.trans (le_of_eq ?_); ring
  have h4 : (2 * √(2 * (n * (2 * c * q ^ 4 + 2 * x)) * (2 * n * c)) + 2 * rb) / D ≤ 8 * q ^ 2 + 2 * y ^ 2 := by
    rw [div_le_iff₀ Dpos]
    have h5 : 8 * q ^ 2 * (n * c) ≤ 8 * q ^ 2 * D := mul_le_mul_of_nonneg_left Dnc (by positivity)
    have h6 : 2 * y ^ 2 * c ≤ 2 * y ^ 2 * D := mul_le_mul_of_nonneg_left Dc (by positivity)
    rw [rbr]; linarith
  have h7 : (m : ℝ) / (2 * D) ≤ y := by
    rw [div_le_iff₀ (by positivity)]
    have h8 : c * y ≤ D * y := mul_le_mul_of_nonneg_right Dc y0.le
    have h9 : 0 ≤ D * y := by positivity
    linarith
  have h13 : y ≤ q ^ 2 := yz.trans (pow_le_pow_of_le_one q0.le (by linarith) (by norm_num))
  have h14 : q ^ 4 ≤ q ^ 2 := pow_le_pow_of_le_one q0.le (by linarith) (by norm_num)
  have h16 : 12 * q ^ 2 ≤ q / 2 := by nlinarith
  linarith

end Decomp.Large
