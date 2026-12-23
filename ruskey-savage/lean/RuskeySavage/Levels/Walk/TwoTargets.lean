module

public import RuskeySavage.Levels.Walk.TwoTargetsCore

@[expose] public section

/-!
# The two-target lemma

`stepMix`: the statement `StepMix` holds.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Mix

open Finset SimpleGraph RuskeySavage Combined Combined.Skel
open Classical

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ} {l : ℕ}

/-- A system of levels gives the data of the two-target lemma. -/
lemma sys_of [NeZero k] (hD : LevelData a B C k M o P Lk inn out lev W l) (hn : 54 * k ≤ n) (hn1 : 1 ≤ n) :
    Sys (passM inn out W) ((n : ℝ) ^ (-(B + C + 2))) k l lev (fun x => (ptype o (inn x)).2)
      (fun x => (ptype o (out x)).2) where
  nonneg := pass_nonneg hD
  row := pass_row hD
  col := pass_col hD
  step _ _ h := (pass_ne hD h).2
  cinn := hD.count_inn
  cout := hD.count_out
  loss := loss_two hD hn hn1
  lossR := loss_two_rev hD hn hn1

/-- **The two-target lemma.** -/
theorem _root_.Combined.stepMix : StepMix := by
  intro a B C k ha hB hC hk
  refine ⟨54 * k + 100, fun n hn M o P Lk ι _ inn out lev W l hD => ?_⟩
  have : NeZero k := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hx : (100 : ℝ) ≤ n := by exact_mod_cast (by omega : 100 ≤ n)
  have hkn : 54 * (k : ℝ) ≤ n := by exact_mod_cast (by omega : 54 * k ≤ n)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hn0 : (0 : ℝ) < n := by linarith
  have hge : (1 : ℝ) ≤ n := by linarith
  have hlr : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hD.l_low
  have hl : 0 < l := by exact_mod_cast hlr
  have hp : ∀ r : ℝ, 0 < (n : ℝ) ^ r := fun r => Real.rpow_pos_of_pos hn0 r
  have hadd : ∀ r s : ℝ, (n : ℝ) ^ r * (n : ℝ) ^ s = (n : ℝ) ^ (r + s) := fun r s => (Real.rpow_add hn0 r s).symm
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈(n : ℝ) ^ (B + C + 2)⌉₊ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ⌈8 * k * (n : ℝ) ^ (B + C + 22)⌉₊ := ⟨_, rfl⟩
  have hN1 : (n : ℝ) ^ (B + C + 2) ≤ N := hN ▸ Nat.le_ceil _
  have hN2 : (N : ℝ) < (n : ℝ) ^ (B + C + 2) + 1 := hN ▸ Nat.ceil_lt_add_one (hp _).le
  have hK1 : 8 * k * (n : ℝ) ^ (B + C + 22) ≤ K := hK ▸ Nat.le_ceil _
  have hK2 : (K : ℝ) < 8 * k * (n : ℝ) ^ (B + C + 22) + 1 :=
    hK ▸ Nat.ceil_lt_add_one (by have := hp (B + C + 22); positivity)
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by have := hp (B + C + 22); positivity) hK1
    exact_mod_cast this
  obtain ⟨η, hη⟩ : ∃ η, η = (n : ℝ) ^ (-(B + C + 2)) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ hp _
  -- the number of steps is enough
  have hm : (l : ℝ) ≤ (1 + η) ^ (N * n) := by
    have h1 : (2 : ℝ) ≤ (1 + η) ^ N := by
      have h2 : 1 + (N : ℝ) * η ≤ (1 + η) ^ N := one_add_mul_le_pow (by linarith) N
      have h3 : 1 ≤ (N : ℝ) * η := by
        calc (1 : ℝ) = (n : ℝ) ^ (B + C + 2) * η := by
              rw [hη, hadd, show B + C + 2 + -(B + C + 2) = 0 by ring, Real.rpow_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_right hN1 hη0.le
      linarith
    calc (l : ℝ) ≤ 2 ^ n := by exact_mod_cast hD.l_high
      _ ≤ ((1 + η) ^ N) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
      _ = _ := by rw [← pow_mul]
  have hKδ : 8 * (k : ℝ) ≤ η * (n : ℝ) ^ (-20 : ℝ) * K := by
    calc 8 * (k : ℝ) = η * (n : ℝ) ^ (-20 : ℝ) * (8 * k * (n : ℝ) ^ (B + C + 22)) := by
          have : (n : ℝ) ^ (-(B + C + 2)) * (n : ℝ) ^ (-20 : ℝ) * (n : ℝ) ^ (B + C + 22) = 1 := by
            rw [hadd, hadd, show -(B + C + 2) + -20 + (B + C + 22) = 0 by ring, Real.rpow_zero]
          rw [hη]; linear_combination (-(8 * (k : ℝ))) * this
      _ ≤ _ := mul_le_mul_of_nonneg_left hK1 (mul_pos hη0 (hp _)).le
  have hζ : (n : ℝ) ^ (-4 : ℝ) ≤ 1 / 128 := by
    have h1 : (n : ℝ) ^ (-4 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
    have h2 : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hn0.le]; norm_num
    rw [h2] at h1
    refine h1.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hS := sys_of hD (by omega) hn1
  rw [← hη] at hS
  obtain ⟨T, Typ, h1, h2, h3, h4, h5⟩ := hS.mix hl hη0 (card_pieces (by omega) hD) hm hK0 hKδ hζ
  refine ⟨T, Typ, h1, ?_, ?_, h4, fun b hb _ => h5 b hb⟩
  · -- size of `T`
    have e1 : (T : ℝ) ≤ 4 * (N * n) + K := by exact_mod_cast h2
    have e2 : (n : ℝ) ^ (B + C + 26) = (n : ℝ) ^ (B + C + 22) * (n : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, hadd]; congr 1; push_cast; ring
    have e3 : (n : ℝ) ^ (B + C + 2) ≤ (n : ℝ) ^ (B + C + 22) :=
      Real.rpow_le_rpow_of_exponent_le hge (by linarith)
    have e4 : 1 ≤ (n : ℝ) ^ (B + C + 22) := Real.one_le_rpow hge (by linarith)
    set X := (n : ℝ) ^ (B + C + 22)
    rw [e2]
    have e5 : (N : ℝ) * n ≤ 2 * X * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
    have e6 : 8 * (k : ℝ) * X ≤ n * X := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e7 : (10 : ℝ) * n ≤ (n : ℝ) ^ 4 := by nlinarith [pow_pos hn0 2, pow_pos hn0 3]
    have e8 : X * (10 * n) ≤ X * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_left e7 (by linarith)
    nlinarith
  · have e1 : (n : ℝ) ^ (-20 : ℝ) = (n : ℝ) ^ (-16 : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by
      rw [hadd]; norm_num
    rw [e1, ← mul_assoc] at h3
    exact le_of_mul_le_mul_right h3 (hp _)

end Combined.Mix
