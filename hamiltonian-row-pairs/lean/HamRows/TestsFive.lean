module

public import HamRows.Tests

/-!
# Exact values for `n = 5`

161280 squares, `X = 10` for 17280 of them (the cyclic group) and `X = 6` for the other 144000: mean 45/7, variance 75/49.
-/

@[expose] public section

namespace HamRows

open Finset Equiv Intercalates

/-- The 44 permutations of 5 points without fixed points. -/
def C5 : List ℕ := [
  1826, 2226, 2386, 586, 1986, 1766, 1366, 366, 2146, 1346, 346, 2402, 1202, 2102, 1142, 542, 742, 242, 2022, 1922,
  722, 222, 1778, 1478, 978, 1138, 538, 738, 238, 1398, 898, 1298, 298, 2154, 1454, 954, 2014, 1914, 714, 214, 1394,
  894, 1294, 294]

/-- Their inverses. -/
def I5 : List ℕ := [
  2226, 1826, 2402, 2154, 1778, 2102, 1478, 1454, 1202, 978, 954, 2386, 2146, 1766, 2022, 2014, 1398, 1394, 1142, 1138,
  898, 894, 1986, 1366, 1346, 1922, 1914, 1298, 1294, 742, 722, 738, 714, 586, 366, 346, 542, 538, 298, 294, 242, 222,
  238, 214]

def P5 (i : Fin 44) : Perm (Fin 5) where
  toFun := dig 5 (C5.getD i 0)
  invFun := dig 5 (I5.getD i 0)
  left_inv := by revert i; decide +kernel
  right_inv := by revert i; decide +kernel

theorem P5_inj : Function.Injective P5 := by unfold Function.Injective; decide +kernel

theorem P5_all : ∀ b, Far 1 b → ∃ i, P5 i = b := by decide +kernel

/-- The bit `44 i + j`: the rows `i` and `j` agree nowhere. -/
def FAR : ℕ := 0x2a9432150005324350e00094e82a190010d181c1a000c149496200120c6a9a200061a254a1001815196c1000b40e80740014e09c1940003a334268154000170752980002708e4a40002a85986a0001989a60a00185b2190600248d2130c00152342c06002a26c25b0002c822ca600018c50c2d0003705906220b40007691214c000a638c138000a9c480d4000c906ac24003050972440050d05c698003120a790800612e41c6000628d31b00001d03c0780006c05300ac16800a121702e8004c41cc39000074a25c180009b462418000eb19382000b0d6060d000702e18d2000c0d81b300005c0a630c000a31580f0000

/-- The bit `44 i + j`: the rows `i` and `j` form a Hamiltonian pair. -/
def HAM : ℕ := 0x894000500013203108000106822180000c100c02000c00048420012040a1a0000408244010010141928000084060044001020981900003221022805400013030088000240060a000020841042000190986020008132090000040c0110800140042406002822804100028822882000104404250002101906020340003090004800006204130000a88080c000041028c000000501720400108054210003100a080800402641020002284113000019018048000440120088048002121300a000444104190000542248100008844040800043112820002052060900060221092000808809200001808410400082048060000

/-- The bit `i`: the row `i` and the identity form a Hamiltonian pair. -/
def HAM1 : ℕ := 6971594486712

def fr (i j : Fin 44) : Bool := FAR.testBit (44 * i + j)

def hr (i j : Fin 44) : ℕ := (HAM.testBit (44 * i + j)).toNat

def h1 (i : Fin 44) : ℕ := (HAM1.testBit i).toNat

theorem fr_eq : ∀ i j, (fr i j = true ↔ Far (P5 i) (P5 j)) := by decide +kernel

/-- For 5 points: the orbit of `0` does not come back before 5 steps. -/
theorem orb_five : ∀ f : Perm (Fin 5), (∀ d, ∃ i : Fin 5, f^[i] 0 = d) ↔ f 0 ≠ 0 ∧ f (f 0) ≠ 0 ∧ f (f (f 0)) ≠ 0 ∧ f (f (f (f 0))) ≠ 0 := by
  decide +kernel

theorem hm_five (σ τ : Perm (Fin 5)) : hm 0 σ τ = if (τ.trans σ.symm) 0 ≠ 0 ∧ (τ.trans σ.symm) ((τ.trans σ.symm) 0) ≠ 0 ∧
    (τ.trans σ.symm) ((τ.trans σ.symm) ((τ.trans σ.symm) 0)) ≠ 0 ∧
    (τ.trans σ.symm) ((τ.trans σ.symm) ((τ.trans σ.symm) ((τ.trans σ.symm) 0))) ≠ 0 then 1 else 0 :=
  if_congr (orb_five (τ.trans σ.symm)) rfl rfl

theorem hr_eq : ∀ i j, hm 0 (P5 i) (P5 j) = hr i j := by
  intro i
  simp only [hm_five]
  fin_cases i <;> decide +kernel

theorem h1_eq : ∀ i, hm 0 1 (P5 i) = h1 i := by simp only [hm_five]; decide +kernel

theorem one_far : ∀ i, Far 1 (P5 i) := by decide +kernel

/-- The enumeration, one row at a time. -/
def row5 (g : ℕ → ℕ) (a : Fin 44) : ℕ :=
  ∑ b, if fr a b then ∑ c, if fr a c && fr b c then ∑ d, if fr a d && fr b d && fr c d then
    g (h1 a + h1 b + h1 c + h1 d + hr a b + hr a c + hr a d + hr b c + hr b d + hr c d) else 0 else 0 else 0

def cnt5 (g : ℕ → ℕ) : ℕ := ∑ a, row5 g a

theorem sum_five (g : ℕ → ℕ) : ∑ F ∈ latinSquares 5, g (numHam F) = 120 * cnt5 g := by
  have h := sum_latin' P5 P5_inj P5_all g
  rw [show (4 + 1 : ℕ).factorial = 120 by norm_num [Nat.factorial]] at h
  refine h.trans (congrArg (fun x => 120 * x) ?_)
  have key : ∀ a b c d : Fin 44, val g (P5 ∘ ![a, b, c, d]) = if (fr a b = true ∧ fr a c = true ∧ fr b c = true ∧ fr a d = true ∧
      fr b d = true ∧ fr c d = true) then
        g (h1 a + h1 b + h1 c + h1 d + hr a b + hr a c + hr a d + hr b c + hr b d + hr c d) else 0 := by
    intro a b c d
    unfold val
    refine if_congr ?_ (congrArg g ?_) rfl
    · simp only [fr_eq]
      have sy : ∀ i j : Fin 5, Far (Matrix.vecCons 1 (P5 ∘ ![a, b, c, d]) i) (Matrix.vecCons 1 (P5 ∘ ![a, b, c, d]) j) →
          Far (Matrix.vecCons 1 (P5 ∘ ![a, b, c, d]) j) (Matrix.vecCons 1 (P5 ∘ ![a, b, c, d]) i) := fun i j h c q => h c q.symm
      constructor
      · intro h
        exact ⟨h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide), h 1 4 (by decide), h 2 4 (by decide), h 3 4 (by decide)⟩
      · rintro ⟨q1, q2, q3, q4, q5, q6⟩ i j hij
        have o := one_far
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact o _ | exact sy _ _ (o _) | assumption | exact sy _ _ (by assumption)
    · rw [show (univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2) =
        {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} by decide]
      simp only [← h1_eq, ← hr_eq]
      simp [sum_insert, add_assoc]
  unfold cnt5 row5
  rw [Intercalates.sum_cons]
  refine sum_congr rfl fun a _ => ?_
  rw [Intercalates.sum_cons]
  refine sum_congr rfl fun b _ => ?_
  rw [Intercalates.sum_cons]
  split_ifs with q1
  · refine sum_congr rfl fun c _ => ?_
    rw [Intercalates.sum_cons]
    split_ifs with q2
    · refine sum_congr rfl fun d _ => ?_
      rw [Intercalates.sum_zero]
      refine (key a b c d).trans (if_congr ?_ rfl rfl)
      simp only [Bool.and_eq_true] at q2 ⊢
      constructor
      · rintro ⟨-, -, -, h4, h5, h6⟩
        exact ⟨⟨h4, h5⟩, h6⟩
      · rintro ⟨⟨h4, h5⟩, h6⟩
        exact ⟨q1, q2.1, q2.2, h4, h5, h6⟩
    · refine sum_eq_zero fun d _ => ?_
      rw [Intercalates.sum_zero]
      refine (key a b c d).trans (if_neg fun q => q2 ?_)
      simp only [Bool.and_eq_true]
      exact ⟨q.2.1, q.2.2.1⟩
  · refine sum_eq_zero fun c _ => ?_
    rw [Intercalates.sum_cons]
    refine sum_eq_zero fun d _ => ?_
    rw [Intercalates.sum_zero]
    exact (key a b c d).trans (if_neg fun q => q1 q.1)

/-! ### The same sum with bit operations, which the kernel evaluates quickly -/

/-- A sum over the bits of `m`. -/
def bs (m : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun j s => bif m.testBit j then f j + s else s) k

theorem bs_eq (m : ℕ) (f : ℕ → ℕ) (k : ℕ) : bs m f k = ∑ j : Fin k, if m.testBit j then f j else 0 := by
  rw [Fin.sum_univ_eq_sum_range fun j => if m.testBit j then f j else 0]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    change (bif m.testBit k then f k + bs m f k else bs m f k) = _
    cases m.testBit k
    · simp
    · simp [add_comm]

def Fr (a : ℕ) : ℕ := (FAR >>> (44 * a)) % 2 ^ 44

theorem Fr_bit (a b : Fin 44) : (Fr a).testBit b = fr a b := by
  unfold Fr fr
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [b.2]

def hN (i j : ℕ) : ℕ := (HAM >>> (44 * i + j)) % 2

theorem hN_eq (i j : Fin 44) : hN i j = hr i j := by
  unfold hN hr; rw [Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

def oN (i : ℕ) : ℕ := (HAM1 >>> i) % 2

theorem oN_eq (i : Fin 44) : oN i = h1 i := by
  unfold oN h1; rw [Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

def rowN (g : ℕ → ℕ) (a : ℕ) : ℕ :=
  bs (Fr a) (fun b => bs (Nat.land (Fr a) (Fr b)) (fun c => bs (Nat.land (Nat.land (Fr a) (Fr b)) (Fr c)) (fun d =>
    g (oN a + oN b + oN c + oN d + hN a b + hN a c + hN a d + hN b c + hN b d + hN c d)) 44) 44) 44

theorem rowN_eq (g : ℕ → ℕ) (a : Fin 44) : rowN g a = row5 g a := by
  have l : ∀ x y i : ℕ, (Nat.land x y).testBit i = (x.testBit i && y.testBit i) := fun x y i => Nat.testBit_land x y i
  unfold rowN row5
  simp only [bs_eq, l, Fr_bit, hN_eq, oN_eq]

/-- The numbers of squares with `X = 6` and `X = 10`, for each second row. -/
def N6 : List ℕ := [24, 24, 24, 30, 30, 30, 24, 30, 30, 30, 24, 24, 30, 30, 24, 30, 30, 24, 24, 30, 24, 30, 30, 24, 30, 30, 24, 24, 30, 30, 24, 24, 30, 30, 30, 24, 30, 24, 30, 24, 24, 30, 30, 24]

def N10 : List ℕ := [0, 0, 0, 6, 6, 6, 0, 6, 6, 6, 0, 0, 6, 6, 0, 6, 6, 0, 0, 6, 0, 6, 6, 0, 6, 6, 0, 0, 6, 6, 0, 0, 6, 6, 6, 0, 6, 0, 6, 0, 0, 6, 6, 0]

theorem rows_five : ∀ a : Fin 44, rowN (fun _ => 1) a = N6.getD a 0 + N10.getD a 0 ∧
    rowN (fun x => if x = 6 then 1 else 0) a = N6.getD a 0 ∧ rowN (fun x => if x = 10 then 1 else 0) a = N10.getD a 0 := by
  intro a
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases a <;> decide +kernel

theorem cnt_all : cnt5 (fun _ => 1) = 1344 :=
  (sum_congr rfl fun a _ => (rowN_eq (fun _ => 1) a).symm.trans (rows_five a).1).trans (by decide +kernel)

theorem cnt_six : cnt5 (fun x => if x = 6 then 1 else 0) = 1200 :=
  (sum_congr rfl fun a _ => (rowN_eq (fun x => if x = 6 then 1 else 0) a).symm.trans (rows_five a).2.1).trans (by decide +kernel)

theorem cnt_ten : cnt5 (fun x => if x = 10 then 1 else 0) = 144 :=
  (sum_congr rfl fun a _ => (rowN_eq (fun x => if x = 10 then 1 else 0) a).symm.trans (rows_five a).2.2).trans (by decide +kernel)

/-- `n = 5`: 161280 squares; `X = 6` for 144000 of them and `X = 10` for the other 17280. -/
theorem distribution_five : (latinSquares 5).card = 161280 ∧ ((latinSquares 5).filter fun F => numHam F = 6).card = 144000 ∧
    ((latinSquares 5).filter fun F => numHam F = 10).card = 17280 := by
  have h1 := sum_five fun _ => 1
  have h2 := sum_five fun x => if x = 6 then 1 else 0
  have h3 := sum_five fun x => if x = 10 then 1 else 0
  rw [cnt_all] at h1
  rw [cnt_six] at h2
  rw [cnt_ten] at h3
  rw [card_eq_sum_ones, card_filter, card_filter]
  exact ⟨h1, h2, h3⟩

theorem mean_five : mean 5 (fun F => (numHam F : ℝ)) = 45 / 7 := by
  rw [mean_two_values distribution_five.1 distribution_five.2.1 distribution_five.2.2 (by norm_num) (by norm_num) fun x => (x : ℝ)]
  norm_num

theorem variance_five : mean 5 (fun F => ((numHam F : ℝ) - mean 5 fun F => (numHam F : ℝ)) ^ 2) = 75 / 49 := by
  rw [mean_five, mean_two_values distribution_five.1 distribution_five.2.1 distribution_five.2.2 (by norm_num) (by norm_num)
    fun x => ((x : ℝ) - 45 / 7) ^ 2]
  norm_num

end HamRows
