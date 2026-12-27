module

public import HamBip.Block.Bound

/-!
# `stepSmallBlockH` (Proposition 6.1 of the article)

`E (f - 1)² = C₂ N / X² - 2 C₁ / X + 1` with `N` the number of the regular graphs, `X = N y_2 y_4 ⋯ y_{2m}`, `C₁` the number of the lists and
`C₂` the number of the pairs of lists with the same union.
-/

@[expose] public section

namespace HamBip.Block

open Finset Equiv Filter
open LatinSeq (Bip regs Emu Ik gaussW gaussMain Atypical bsize)
open LatinSeq.Counting (As As_nonneg As_pow As_pow_twenty tendsto_As bsize_le_As regs_card_pos)
open LatinSeq.SmallBlock (cells Tup GoodM Dk Dk_pos sparseMain sparseMain_pos main_le gaussMain_pos)
open scoped Classical Topology

noncomputable section

variable {n m : ℕ}

theorem emu_eq (hn : 2 ≤ n) (hm : 2 * m ≤ n) : Emu n (2 * m) (fun G => (gf n m G - 1) ^ 2) =
    ((tw n m).card : ℝ) * (regs n (2 * m)).card / Xm n m ^ 2 - 2 * (((lists n m).card : ℝ) / Xm n m) + 1 := by
  have hM : ((regs n (2 * m)).card : ℝ) ≠ 0 := (regs_card_pos hm).ne'
  have hP : Ph n m ≠ 0 := (Ph_pos hm).ne'
  have h1 : ∑ G ∈ regs n (2 * m), (HC m G : ℝ) = (lists n m).card := by exact_mod_cast sum_HC (m := m) hn
  have h2 : ∑ G ∈ regs n (2 * m), (HC m G : ℝ) ^ 2 = (tw n m).card := by exact_mod_cast sum_HC_sq (m := m) hn
  have h3 : ∑ G ∈ regs n (2 * m), (gf n m G - 1) ^ 2 =
      ((tw n m).card : ℝ) / Ph n m ^ 2 - 2 * ((lists n m).card : ℝ) / Ph n m + (regs n (2 * m)).card := by
    rw [← h1, ← h2, sum_div, mul_sum, sum_div, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun G _ => ?_
    unfold gf
    rw [Nat.cast_one]
    ring
  unfold Emu Xm
  rw [h3]
  field_simp

/-- The final function of the common error. -/
def gfin (σ : ℝ) : ℝ := (1 + σ) ^ 2 * (Real.exp σ * ((1 + σ) ^ 2 * Real.exp σ * (1 + 2 * σ) * (1 + 2 * σ)) + (σ * (1 + σ) + σ)) - 2 * Real.exp (-σ) + 1

theorem exists_err {ε : ℝ} (hε : 0 < ε) : ∃ σ > 0, σ ≤ 1 ∧ gfin σ ≤ ε := by
  have g0 : gfin 0 = 0 := by unfold gfin; norm_num
  have gc : Continuous gfin := by unfold gfin; fun_prop
  have h := (gc.tendsto 0).eventually_le_const (show gfin 0 < ε by rw [g0]; exact hε)
  obtain ⟨η, hη, h'⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min (η / 2) 1, by positivity, min_le_right _ _, h' ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact (min_le_left _ _).trans_lt (by linarith)

/-- **The typical profiles.** -/
theorem typical_le {C C' σ x δ₁ : ℝ} (hm : 2 ≤ m) (σ0 : 0 ≤ σ) (x0 : 0 ≤ x) (hx : 2 * m * x ≤ σ) {π ρ : Fin n → Perm (Fin (2 * m))}
    (hO : ∀ a : Fin m, |cellP π ρ (RowH a) - rowPH n (2 * m)| ≤ x * rowPH n (2 * m) ∧ |cellP π ρ (ColH a) - rowPH n (2 * m)| ≤ x * rowPH n (2 * m))
    (hD : cellP π ρ (fun g => (∀ a, RowH a g) ∧ ∀ a, ColH a g) ≤ (1 + σ) * (1 + (sg π ρ : ℝ)) * ((∏ a, cellP π ρ (RowH a)) * ∏ a, cellP π ρ (ColH a)) *
        ((1 - 1 / ((2 * m : ℝ) - 1) ^ 2) ^ (2 * m ^ 2))⁻¹)
    (hC : cellP π ρ (fun g => ((∀ a, RowH a g) ∧ ∀ a, ColH a g) ∧ g ∈ GoodM π ρ) ≤
      (1 + σ) * Real.exp (-((2 * m : ℝ) ^ 2 * (2 * m - 2) ^ 2 / (2 * (2 * m - 1) ^ 2))) * cellP π ρ (fun g => (∀ a, RowH a g) ∧ ∀ a, ColH a g) + δ₁) :
    cellP π ρ (fun g => ((∀ a, RowH a g) ∧ ∀ a, ColH a g) ∧ g ∈ GoodM π ρ) ≤
      ((1 + σ) ^ 2 * Real.exp σ * (E0 m * (rowPH n (2 * m) ^ (2 * m)) * (bb m ^ (2 * m ^ 2))⁻¹)) * (1 + (sg π ρ : ℝ)) + δ₁ := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = rowPH n (2 * m) := ⟨_, rfl⟩
  have b0 : 0 < bb m := by linarith [(bb_bounds hm).1]
  have cP0 : ∀ Q : Tup (cells π) (cells ρ) → Prop, 0 ≤ cellP π ρ Q := fun Q => by unfold cellP; positivity
  rw [← hr] at hO ⊢
  have r0 : 0 ≤ r := by
    rw [hr]; unfold rowPH
    have k3 : (3 : ℝ) ≤ ((2 * m : ℕ) : ℝ) - 1 := by
      have : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * m)
      linarith
    have h1 : 1 / (((2 * m : ℕ) : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have one : ∀ a : Fin m, cellP π ρ (RowH a) ≤ Real.exp x * r ∧ cellP π ρ (ColH a) ≤ Real.exp x * r := by
    intro a
    have e : (1 + x) * r ≤ Real.exp x * r := mul_le_mul_of_nonneg_right (by have := Real.add_one_le_exp x; linarith) r0
    obtain ⟨h1, h2⟩ := hO a
    have := (abs_le.1 h1).2
    have := (abs_le.1 h2).2
    constructor <;> linarith
  have pr : ∀ f : Fin m → ℝ, (∀ a, 0 ≤ f a) → (∀ a, f a ≤ Real.exp x * r) → ∏ a, f a ≤ (Real.exp x * r) ^ m := by
    intro f f0 hf
    calc ∏ a, f a ≤ ∏ _a : Fin m, Real.exp x * r := by gcongr with a _; exacts [fun a _ => f0 a, hf a]
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  have p1 := pr (fun a => cellP π ρ (RowH a)) (fun a => cP0 _) fun a => (one a).1
  have p2 := pr (fun a => cellP π ρ (ColH a)) (fun a => cP0 _) fun a => (one a).2
  have p3 : (∏ a, cellP π ρ (RowH a)) * ∏ a, cellP π ρ (ColH a) ≤ Real.exp σ * r ^ (2 * m) := by
    calc _ ≤ (Real.exp x * r) ^ m * (Real.exp x * r) ^ m := mul_le_mul p1 p2 (prod_nonneg fun a _ => cP0 _) (by positivity)
      _ = Real.exp (2 * m * x) * r ^ (2 * m) := by
          rw [← pow_add, ← two_mul, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx) (by positivity)
  have s0 := sg_range π ρ
  have B0 : 0 ≤ (bb m ^ (2 * m ^ 2))⁻¹ := by positivity
  have h1 : cellP π ρ (fun g => (∀ a, RowH a g) ∧ ∀ a, ColH a g) ≤ (1 + σ) * (1 + (sg π ρ : ℝ)) * (Real.exp σ * r ^ (2 * m)) * (bb m ^ (2 * m ^ 2))⁻¹ :=
    hD.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p3 (mul_nonneg (by linarith) s0)) B0)
  refine hC.trans (add_le_add ?_ le_rfl)
  have E1 : 0 ≤ (1 + σ) * E0 m := mul_nonneg (by linarith) (Real.exp_pos _).le
  calc _ ≤ (1 + σ) * E0 m * ((1 + σ) * (1 + (sg π ρ : ℝ)) * (Real.exp σ * r ^ (2 * m)) * (bb m ^ (2 * m ^ 2))⁻¹) := mul_le_mul_of_nonneg_left h1 E1
    _ = _ := by ring

/-- **The final arithmetic**: `TW` pairs of lists, `N` graphs. -/
theorem final {σ e δ₁ δ₂ TW Nr Ls X Th : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m) (σ0 : 0 < σ) (σ1 : σ ≤ 1) (hρ : 1 / ((2 * m : ℝ) - 1) ^ 2 ≤ σ) (he : 2 * m * e ≤ σ)
    (δ10 : 0 ≤ δ₁) (δ20 : 0 ≤ δ₂) (hTh : Th = (1 + σ) ^ 2 * Real.exp σ * (E0 m * (rowPH n (2 * m) ^ (2 * m)) * (bb m ^ (2 * m ^ 2))⁻¹))
    (tw1 : TW ≤ (Th * (1 + σ + δ₂) + δ₁ * (1 + σ) + δ₂) * gaussMain n (2 * m)) (tw0 : 0 ≤ TW)
    (nr1 : Nr ≤ (1 + σ) * sparseMain n (2 * m)) (nr0 : 0 ≤ Nr)
    (ml : gaussMain n (2 * m) * sparseMain n (2 * m) ≤ (1 + σ) * (n.factorial : ℝ) ^ (2 * (2 * m)) * (Dk (2 * m) * Real.exp (-((((2 * m : ℕ) : ℝ) - 1) ^ 2 / 2))))
    (x1 : Yn n ^ m * Real.exp (-(2 * m * (m - 1)) + m * (-e)) ≤ X) (x2 : X ≤ Yn n ^ m * Real.exp (-(2 * m * (m - 1)) + m * e))
    (l1 : Yn n ^ m * Real.exp (-(2 * m * (m - 1)) + m * (-e)) ≤ Ls)
    (d1 : δ₁ * ((n : ℝ) ^ (2 * m) * Real.exp ((2 * m : ℝ) ^ 2 + 3)) ≤ σ) (d2 : δ₂ * ((n : ℝ) ^ (2 * m) * Real.exp ((2 * m : ℝ) ^ 2 + 3)) ≤ σ) (d3 : δ₂ ≤ σ) :
    TW * Nr / X ^ 2 - 2 * (Ls / X) + 1 ≤ gfin σ := by
  have y0 := Yn_pos n
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have low0 : 0 < Yn n ^ m * Real.exp (-(2 * m * (m - 1)) + m * (-e)) := by positivity
  have X0 : 0 < X := low0.trans_le x1
  -- the first moment
  have first : Real.exp (-σ) ≤ Ls / X := by
    rw [le_div_iff₀ X0]
    refine le_trans ?_ l1
    calc Real.exp (-σ) * X ≤ Real.exp (-σ) * (Yn n ^ m * Real.exp (-(2 * m * (m - 1)) + m * e)) := mul_le_mul_of_nonneg_left x2 (Real.exp_pos _).le
      _ = Yn n ^ m * Real.exp (-σ + (-(2 * m * (m - 1)) + m * e)) := by rw [Real.exp_add (-σ)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  -- the second moment
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (n.factorial : ℝ) ^ (2 * (2 * m)) * (Dk (2 * m) * Real.exp (-((((2 * m : ℕ) : ℝ) - 1) ^ 2 / 2))) := ⟨_, rfl⟩
  have D0 : 0 < Dk (2 * m) := Dk_pos (by omega)
  have R0 : 0 < R := by rw [hR]; positivity
  have Th0 : 0 ≤ Th := by
    have b0 : 0 < bb m := by linarith [(bb_bounds hm).1]
    have : 0 ≤ rowPH n (2 * m) ^ (2 * m) := by rw [mul_comm 2 m, pow_mul]; positivity
    rw [hTh]; unfold E0; positivity
  have G0 : 0 < gaussMain n (2 * m) := gaussMain_pos (by omega) (by omega)
  have S0 := sparseMain_pos n (2 * m)
  have br0 : 0 ≤ Th * (1 + σ + δ₂) + δ₁ * (1 + σ) + δ₂ := by positivity
  have num : TW * Nr ≤ (Th * (1 + σ + δ₂) + δ₁ * (1 + σ) + δ₂) * ((1 + σ) ^ 2 * R) := by
    calc TW * Nr ≤ ((Th * (1 + σ + δ₂) + δ₁ * (1 + σ) + δ₂) * gaussMain n (2 * m)) * ((1 + σ) * sparseMain n (2 * m)) :=
          mul_le_mul tw1 nr1 nr0 (by positivity)
      _ = (Th * (1 + σ + δ₂) + δ₁ * (1 + σ) + δ₂) * (1 + σ) * (gaussMain n (2 * m) * sparseMain n (2 * m)) := by ring
      _ ≤ (Th * (1 + σ + δ₂) + δ₁ * (1 + σ) + δ₂) * (1 + σ) * ((1 + σ) * (n.factorial : ℝ) ^ (2 * (2 * m)) *
            (Dk (2 * m) * Real.exp (-((((2 * m : ℕ) : ℝ) - 1) ^ 2 / 2)))) := mul_le_mul_of_nonneg_left ml (by positivity)
      _ = _ := by rw [hR]; ring
  -- the denominator
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (n.factorial : ℝ) ^ (2 * (2 * m)) * (Real.exp (-((2 * m : ℝ) ^ 2 - 2 * (2 * m))) / (n : ℝ) ^ (2 * m)) := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have den : Z ≤ X ^ 2 * Real.exp σ := by
    have yn : Yn n * n = (n.factorial : ℝ) ^ 2 := by
      unfold Yn
      have : (n.factorial : ℝ) = n * (n - 1).factorial := by exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
      calc (n.factorial : ℝ) * (n - 1).factorial * n = n.factorial * (n * (n - 1).factorial) := by ring
        _ = _ := by rw [← this]; ring
    have e1 : Z = (Yn n ^ m) ^ 2 * Real.exp (-((2 * m : ℝ) ^ 2 - 2 * (2 * m))) := by
      have e2 : (n.factorial : ℝ) ^ (2 * (2 * m)) = (Yn n ^ m) ^ 2 * (n : ℝ) ^ (2 * m) := by
        rw [pow_mul, ← yn, mul_pow, ← pow_mul, mul_comm m 2]
      rw [hZ, e2]; field_simp
    have e3 := pow_le_pow_left₀ low0.le x1 2
    have e4 : Real.exp (-(2 * m * (m - 1)) + m * (-e)) ^ 2 * Real.exp (2 * m * e) = Real.exp (-((2 * m : ℝ) ^ 2 - 2 * (2 * m))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [e1]
    calc _ = (Yn n ^ m * Real.exp (-(2 * m * (m - 1)) + m * (-e))) ^ 2 * Real.exp (2 * m * e) := by
          rw [mul_pow (Yn n ^ m), mul_assoc, e4]
      _ ≤ _ := mul_le_mul e3 (Real.exp_le_exp.2 he) (Real.exp_pos _).le (by positivity)
  -- the main term
  have t1 : Th * R ≤ (1 + σ) ^ 2 * Real.exp σ * (1 + 2 * σ) * Z := by
    have id := const_id (n := n) (m := m) (by omega) hm
    have cl := const_le hm hρ
    have e : Th * R = (1 + σ) ^ 2 * Real.exp σ * (n.factorial : ℝ) ^ (2 * (2 * m)) * (Dk (2 * m) * Real.exp (-((((2 * m : ℕ) : ℝ) - 1) ^ 2 / 2)) *
        (E0 m * (rowPH n (2 * m) ^ (2 * m)) * (bb m ^ (2 * m ^ 2))⁻¹)) := by rw [hTh, hR]; ring
    rw [e, id]
    calc _ = (1 + σ) ^ 2 * Real.exp σ * (bb m ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / (2 * ((2 * m : ℝ) - 1) ^ 2)))) * Z := by rw [hZ]; ring
      _ ≤ _ := by gcongr
  -- the small terms
  have t2 : R ≤ (n : ℝ) ^ (2 * m) * Real.exp ((2 * m : ℝ) ^ 2 + 3) * Z * Real.exp (-1) := by
    have a : Dk (2 * m) * Real.exp (-((((2 * m : ℕ) : ℝ) - 1) ^ 2 / 2)) ≤ Real.exp 2 * 1 :=
      mul_le_mul (Dk_le hm) (Real.exp_le_one_iff.2 (by have : 0 ≤ (((2 * m : ℕ) : ℝ) - 1) ^ 2 / 2 := by positivity
                                                       linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    have b : (n : ℝ) ^ (2 * m) * Real.exp ((2 * m : ℝ) ^ 2 + 3) * Z * Real.exp (-1) = (n.factorial : ℝ) ^ (2 * (2 * m)) * Real.exp (2 * (2 * m) + 2) := by
      have : Real.exp ((2 * m : ℝ) ^ 2 + 3) * Real.exp (-((2 * m : ℝ) ^ 2 - 2 * (2 * m))) * Real.exp (-1) = Real.exp (2 * (2 * m) + 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hZ, ← this]; field_simp
    rw [b, hR]
    refine mul_le_mul_of_nonneg_left (a.trans ?_) (by positivity)
    rw [mul_one]; exact Real.exp_le_exp.2 (by linarith)
  have small : ∀ δ : ℝ, 0 ≤ δ → δ * ((n : ℝ) ^ (2 * m) * Real.exp ((2 * m : ℝ) ^ 2 + 3)) ≤ σ → δ * R ≤ σ * Z * Real.exp (-1) := by
    intro δ hδ h
    calc δ * R ≤ δ * ((n : ℝ) ^ (2 * m) * Real.exp ((2 * m : ℝ) ^ 2 + 3) * Z * Real.exp (-1)) := mul_le_mul_of_nonneg_left t2 hδ
      _ = δ * ((n : ℝ) ^ (2 * m) * Real.exp ((2 * m : ℝ) ^ 2 + 3)) * (Z * Real.exp (-1)) := by ring
      _ ≤ σ * (Z * Real.exp (-1)) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have s1 := small δ₁ δ10 d1
  have s2 := small δ₂ δ20 d2
  have second : TW * Nr / X ^ 2 ≤ (1 + σ) ^ 2 * (Real.exp σ * ((1 + σ) ^ 2 * Real.exp σ * (1 + 2 * σ) * (1 + 2 * σ)) + (σ * (1 + σ) + σ)) := by
    rw [div_le_iff₀ (by positivity)]
    refine num.trans ?_
    have z1 : (Th * (1 + σ + δ₂) + δ₁ * (1 + σ) + δ₂) * R ≤ ((1 + σ) ^ 2 * Real.exp σ * (1 + 2 * σ) * (1 + 2 * σ)) * Z + (σ * (1 + σ) + σ) * (Z * Real.exp (-1)) := by
      have q1 : Th * R * (1 + σ + δ₂) ≤ (1 + σ) ^ 2 * Real.exp σ * (1 + 2 * σ) * Z * (1 + 2 * σ) := mul_le_mul t1 (by linarith) (by positivity) (by positivity)
      have q2 : δ₁ * R * (1 + σ) ≤ σ * Z * Real.exp (-1) * (1 + σ) := mul_le_mul_of_nonneg_right s1 (by linarith)
      linarith
    have z2 : Z * Real.exp (-1) ≤ X ^ 2 := by
      calc Z * Real.exp (-1) ≤ X ^ 2 * Real.exp σ * Real.exp (-1) := mul_le_mul_of_nonneg_right den (Real.exp_pos _).le
        _ = X ^ 2 * Real.exp (σ - 1) := by rw [mul_assoc, ← Real.exp_add]; rfl
        _ ≤ X ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) (by positivity)
        _ = _ := mul_one _
    have z3 : ((1 + σ) ^ 2 * Real.exp σ * (1 + 2 * σ) * (1 + 2 * σ)) * Z ≤ ((1 + σ) ^ 2 * Real.exp σ * (1 + 2 * σ) * (1 + 2 * σ)) * (X ^ 2 * Real.exp σ) :=
      mul_le_mul_of_nonneg_left den (by positivity)
    have z4 : (σ * (1 + σ) + σ) * (Z * Real.exp (-1)) ≤ (σ * (1 + σ) + σ) * X ^ 2 := mul_le_mul_of_nonneg_left z2 (by positivity)
    have z5 := mul_le_mul_of_nonneg_left (z1.trans (add_le_add z3 z4)) (by positivity : 0 ≤ (1 + σ) ^ 2)
    linarith
  unfold gfin
  linarith

/-- `n^k e^(k² + 3) ≤ e^(407 A²)`. -/
theorem size_le {A : ℝ} (hA : A = As n) (A1 : 1 ≤ A) (mA : (m : ℝ) ≤ A) : (n : ℝ) ^ (2 * m) * Real.exp ((2 * m : ℝ) ^ 2 + 3) ≤ Real.exp (407 * A ^ 2) := by
  have A0 : 0 < A := by linarith
  have nA : (n : ℝ) = A ^ 200 := by rw [hA]; exact (As_pow n).symm
  have h1 : (n : ℝ) ≤ Real.exp (200 * A) := by
    rw [nA, show (200 : ℝ) * A = ((200 : ℕ) : ℝ) * A by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ A0.le (by have := Real.add_one_le_exp A; linarith) 200
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have mm : (m : ℝ) * A ≤ A * A := mul_le_mul_of_nonneg_right mA A0.le
  have m2 : (m : ℝ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ m0 mA 2
  have A2 : 1 ≤ A ^ 2 := one_le_pow₀ A1
  calc _ ≤ Real.exp (200 * A) ^ (2 * m) * Real.exp ((2 * m : ℝ) ^ 2 + 3) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _) (Real.exp_pos _).le
    _ = Real.exp (400 * (m * A) + 4 * m ^ 2 + 3) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

set_option maxRecDepth 4000 in
/-- **Proposition 6.1.** -/
theorem stepSmallBlockH : StepSmallBlockH := by
  rintro - ⟨Ca, Ca0, Aa, AV⟩ SB OP DC CC ε hε
  obtain ⟨σ, σ0, σ1, hσ⟩ := exists_err hε
  obtain ⟨C, tail⟩ := LatinSeq.results.gaussTail
  obtain ⟨C', C'0, OP⟩ := OP C
  obtain ⟨m1, hm1⟩ := exists_nat_ge (1 / σ)
  refine ⟨m1 + 2, ?_⟩
  filter_upwards [SB, tail, OP, DC C σ σ0, CC C σ σ0, LatinSeq.results.gauss σ σ0, LatinSeq.results.sparse σ σ0, main_le σ0, eventually_ge_atTop 2,
    tendsto_As.eventually_ge_atTop 500, tendsto_As.eventually_ge_atTop (1 / σ), tendsto_As.eventually_ge_atTop (2 * C' / σ),
    tendsto_As.eventually_ge_atTop (12 * Ca / σ), tendsto_As.eventually_ge_atTop (Aa : ℝ)]
    with n SB tail OP DC CC gauss sparse ml hn a1 a2 a3 a4 a5 m hm0 hmb
  have hm : 2 ≤ m := by omega
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = As n := ⟨_, rfl⟩
  rw [← hA] at a1 a2 a3 a4 a5
  have nA : (n : ℝ) = A ^ 200 := by rw [hA]; exact (As_pow n).symm
  have A0 : 0 < A := by linarith
  have A1 : 1 ≤ A := by linarith
  have up : ∀ p q : ℕ, p ≤ q → A ^ p ≤ A ^ q := fun p q h => pow_le_pow_right₀ A1 h
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have bA : (bsize n : ℝ) ≤ A := by rw [hA]; exact bsize_le_As n
  have mA : (m : ℝ) ≤ A := le_trans (by exact_mod_cast hmb) bA
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have A3 : 10 * A ≤ A ^ 200 := by
    have h1 := up 2 200 (by norm_num)
    have h2 : 500 * A ≤ A ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right a1 A0.le
    linarith
  have M2 : 2 * bsize n ≤ n := by
    have : (2 * bsize n : ℝ) ≤ n := by rw [nA]; linarith
    exact_mod_cast this
  have hmn : 2 * m ≤ n := by omega
  -- the error of `AvoidH`
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Ca * (6 * A ^ 2) / n := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; positivity
  have av : Av n (bsize n) e := by
    have gen : ∀ i < bsize n, Aa * (2 * i + 1) ≤ n ∧ Ca * (((2 * i : ℕ) : ℝ) * (((2 * i : ℕ) : ℝ) + 1)) / n ≤ e := by
      intro i hi
      have iA : (i : ℝ) + 1 ≤ A := le_trans (by exact_mod_cast hi) bA
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      constructor
      · have h1 : (Aa : ℝ) * (2 * i + 1) ≤ A * (2 * A) := mul_le_mul a5 (by linarith) (by positivity) A0.le
        have h2 : A * (2 * A) ≤ n := by
          rw [nA]
          have h3 := up 3 200 (by norm_num)
          have h4 : 500 * A ^ 2 ≤ A ^ 3 := by rw [pow_succ' A 2]; exact mul_le_mul_of_nonneg_right a1 (by positivity)
          have h5 : 0 < A ^ 2 := by positivity
          linarith [show A * (2 * A) = 2 * A ^ 2 by ring]
        exact_mod_cast h1.trans h2
      · rw [he]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ Ca0) n0.le
        push_cast
        have : (2 * (i : ℝ)) * (2 * i + 1) ≤ (2 * A) * (3 * A) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        linarith [show (2 * A) * (3 * A) = 6 * A ^ 2 by ring]
    refine ⟨hn, M2, fun i hi G hG => ?_, fun i hi G hG => ?_⟩
    · obtain ⟨g1, g2⟩ := gen i hi
      refine le_trans ?_ (AV n (2 * i) (by omega) g1 G hG).1
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Yn_pos n).le
      push_cast at g2 ⊢; linarith
    · obtain ⟨g1, g2⟩ := gen i hi
      refine (AV n (2 * i) (by omega) g1 G hG).2.trans ?_
      rw [mul_comm (Yn n)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Yn_pos n).le
      push_cast at g2 ⊢; linarith
  have he2 : 2 * m * e ≤ σ := by
    rw [div_le_iff₀ σ0] at a4
    have h1 : 2 * m * e ≤ 2 * A * e := by gcongr
    refine h1.trans ?_
    rw [he, ← mul_div_assoc, div_le_iff₀ n0, nA]
    have h2 := up 4 200 (by norm_num)
    calc 2 * A * (Ca * (6 * A ^ 2)) = 12 * Ca * A ^ 3 := by ring
      _ ≤ A * σ * A ^ 3 := mul_le_mul_of_nonneg_right a4 (by positivity)
      _ = σ * A ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 σ0.le
  -- the exponential errors
  have e20 : (n : ℝ) ^ (1 / 20 : ℝ) = A ^ 10 := by
    rw [nA, ← Real.rpow_natCast A 200, ← Real.rpow_mul A0.le, ← Real.rpow_natCast A 10]; norm_num
  have e10 : (n : ℝ) ^ (1 / 10 : ℝ) = A ^ 20 := by rw [hA]; exact (As_pow_twenty n).symm
  have sz := size_le (n := n) (m := m) hA A1 mA
  have ea : Real.exp (-A) ≤ σ := by
    rw [div_le_iff₀ σ0] at a2
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have := Real.add_one_le_exp A
    calc 1 ≤ A * σ := a2
      _ ≤ σ * Real.exp A := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) σ0.le
  have tiny : ∀ p : ℕ, 3 ≤ p → Real.exp (-(A ^ p)) * ((n : ℝ) ^ (2 * m) * Real.exp ((2 * m : ℝ) ^ 2 + 3)) ≤ σ := by
    intro p hp
    refine (mul_le_mul_of_nonneg_left sz (Real.exp_pos _).le).trans (le_trans ?_ ea)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := up 3 p hp
    have h2 : 500 * A ^ 2 ≤ A ^ 3 := by rw [pow_succ' A 2]; exact mul_le_mul_of_nonneg_right a1 (by positivity)
    have h3 : 500 * A ≤ A ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right a1 A0.le
    linarith
  -- the profiles
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = C' * m * (n : ℝ) ^ (-(1 / 10 : ℝ)) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x1 : 2 * m * x ≤ σ := by
    rw [div_le_iff₀ σ0] at a3
    have inv10 : (n : ℝ) ^ (-(1 / 10 : ℝ)) = 1 / A ^ 20 := by rw [Real.rpow_neg (Nat.cast_nonneg _), e10, one_div]
    rw [hx, inv10]
    have h1 : 2 * m * (C' * m * (1 / A ^ 20)) = 2 * C' * m ^ 2 / A ^ 20 := by ring
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : (m : ℝ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) mA 2
    have h3 := up 3 20 (by norm_num)
    calc 2 * C' * m ^ 2 ≤ A * σ * A ^ 2 := mul_le_mul a3 h2 (by positivity) (by positivity)
      _ = σ * A ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 σ0.le
  obtain ⟨Th, hTh⟩ : ∃ Th : ℝ, Th = (1 + σ) ^ 2 * Real.exp σ * (E0 m * (rowPH n (2 * m) ^ (2 * m)) * (bb m ^ (2 * m ^ 2))⁻¹) := ⟨_, rfl⟩
  have Th0 : 0 ≤ Th := by
    have b0 : 0 < bb m := by linarith [(bb_bounds hm).1]
    have : 0 ≤ rowPH n (2 * m) ^ (2 * m) := by rw [mul_comm 2 m, pow_mul]; positivity
    rw [hTh]; unfold E0; positivity
  have hk : 2 * m ≤ 2 * bsize n := by omega
  have typ : ∀ π ρ : Fin n → Perm (Fin (2 * m)), Typical C π ρ →
      cellP π ρ (fun g => ((∀ a, RowH a g) ∧ ∀ a, ColH a g) ∧ g ∈ GoodM π ρ) ≤ Th * (1 + (sg π ρ : ℝ)) + Real.exp (-(A ^ 10)) := by
    intro π ρ h
    have cc := CC m hm hmb π ρ h
    rw [e20] at cc
    rw [hTh]
    exact typical_le (C := C) (C' := C') hm σ0.le x0 x1 (fun a => by rw [hx]; exact OP m hm hmb π ρ h a) (DC m hm hmb π ρ h) cc
  have g1 := gauss (2 * m) (by omega) hk
  have g2 := tail (2 * m) (by omega) hk
  have g3 := SB m hm hmb
  rw [e10] at g2 g3
  have tw1 : ((tw n m).card : ℝ) ≤ (Th * (1 + σ + Real.exp (-(A ^ 20))) + Real.exp (-(A ^ 10)) * (1 + σ) + Real.exp (-(A ^ 20))) * gaussMain n (2 * m) := by
    refine le_trans ?_ (gh_sum_le Th0 (Real.exp_pos _).le typ g1 g3 g2)
    exact_mod_cast tw_le (m := m) hn
  obtain ⟨x1', x2'⟩ := X_bounds av m hmb
  have d3 : Real.exp (-(A ^ 20)) ≤ σ := le_trans (Real.exp_le_exp.2 (by have := up 1 20 (by norm_num); rw [pow_one] at this; linarith)) ea
  have hρ : 1 / ((2 * m : ℝ) - 1) ^ 2 ≤ σ := by
    have h1 : 1 / σ ≤ (2 * m : ℝ) - 1 := by
      have : (m1 : ℝ) + 2 ≤ m := by exact_mod_cast hm0
      linarith
    have h2 : 1 / ((2 * m : ℝ) - 1) ≤ σ := by
      have := one_div_le_one_div_of_le (by positivity) h1
      rwa [one_div_one_div] at this
    refine le_trans (one_div_le_one_div_of_le (by linarith) ?_) h2
    nlinarith
  rw [emu_eq hn hmn]
  exact (final hn hm σ0 σ1 hρ he2 (Real.exp_pos _).le (Real.exp_pos _).le hTh tw1 (Nat.cast_nonneg _) (sparse (2 * m) (by omega) hk) (Nat.cast_nonneg _)
    (ml (2 * m) (by omega)) x1' x2' (low_lists av m hmb) (tiny 10 (by norm_num)) (tiny 20 (by norm_num)) d3).trans hσ

end

end HamBip.Block
