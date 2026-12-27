module

public import HamBip.Cross.Chain
public import HamBip.Dec.Main

/-!
# `stepCross` (Lemma 6.3 of the article, upper bound)

The scale is `A = n^(1/200)`: `k ≤ 2 A`, the cells have at least `A^199 / 4` points; `J = ⌊A^4⌋`, `h = ⌈A^20⌉`, `Δ = ρ v / A^20`. Every step has a
relative error `O(A^(-4))`, and the exceptional families have probability at most `exp (-A^20 / 4)`, against `exp (-A^10)`.
-/

@[expose] public section

namespace HamBip.Cross

open Finset Equiv Filter
open HamBip.Dec
open LatinSeq (cell Atypical bsize)
open LatinSeq.SmallBlock (cells Tup mem_cells Has GoodM)
open LatinSeq.Counting (As As_nonneg As_pow As_pow_twenty tendsto_As bsize_le_As)
open scoped Classical Topology

noncomputable section

/-- The factor of one step. -/
theorem factor {κ v ρ s η δ ν L E : ℝ} (hv : 0 < v) (ν0 : 0 ≤ ν) (ρ0 : 0 ≤ ρ) (νρ : ν * ρ ≤ 1) (hκ1 : v / 2 ≤ κ) (hκ2 : κ ≤ (1 + η) * v)
    (hL : s * ρ * v - 1 ≤ L) (hs : 1 + η - s ≤ δ) (δ0 : 0 ≤ δ) (hν : 2 * ν ≤ δ * v) (hδ : 3 * δ ≤ 1) (E0 : 0 ≤ E) :
    Real.exp (-(ν * L / κ)) + E ≤ (1 + (6 * δ + 3 * E)) * Real.exp (-(ν * ρ)) := by
  have κ0 : 0 < κ := by linarith
  have νρ0 : 0 ≤ ν * ρ := mul_nonneg ν0 ρ0
  have key : ν * ρ - 3 * δ ≤ ν * L / κ := by
    rw [le_div_iff₀ κ0]
    have a1 : ν * (s * ρ * v - 1) ≤ ν * L := mul_le_mul_of_nonneg_left hL ν0
    have a2 : ν * ρ * κ ≤ ν * ρ * ((1 + η) * v) := mul_le_mul_of_nonneg_left hκ2 νρ0
    have a3 : ν * ρ * ((1 + η - s) * v) ≤ 1 * (δ * v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hv.le) νρ0 |>.trans (mul_le_mul_of_nonneg_right νρ (by positivity))
    have a4 : δ * (v / 2) ≤ δ * κ := mul_le_mul_of_nonneg_left hκ1 δ0
    nlinarith
  have e1 : Real.exp (-(ν * L / κ)) ≤ Real.exp (3 * δ) * Real.exp (-(ν * ρ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (3 * δ) ≤ 1 + 6 * δ := by
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := 3 * δ) (by rw [abs_of_nonneg (by linarith)]; exact hδ))).2
    rw [abs_of_nonneg (by linarith : 0 ≤ 3 * δ)] at this; linarith
  have e3 : 1 ≤ 3 * Real.exp (-(ν * ρ)) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(ν * ρ)) := Real.exp_le_exp.2 (by linarith)
    have h2 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith
  have e4 := Real.exp_pos (-(ν * ρ))
  have a5 := mul_le_mul_of_nonneg_right e2 e4.le
  have a6 : E ≤ E * (3 * Real.exp (-(ν * ρ))) := le_mul_of_one_le_right E0 e3
  nlinarith

/-- The product of the errors. -/
theorem prod_small {A : ℝ} {D : ℕ} (a1 : 2000 ≤ A) (DA : (D : ℝ) ≤ 4 * A ^ 2) : (1 + 10 / A ^ 4) ^ D ≤ 1 + 80 / A ^ 2 := by
  have A0 : 0 < A := by linarith
  have h1 : (1 + 10 / A ^ 4) ^ D ≤ Real.exp (D * (10 / A ^ 4)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp (10 / A ^ 4); linarith) D
  have h2 : (D : ℝ) * (10 / A ^ 4) ≤ 40 / A ^ 2 := by
    calc (D : ℝ) * (10 / A ^ 4) ≤ 4 * A ^ 2 * (10 / A ^ 4) := mul_le_mul_of_nonneg_right DA (by positivity)
      _ = _ := by field_simp; norm_num
  have h3 : 40 / A ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h4 := (abs_le.1 (Real.abs_exp_sub_one_le (x := 40 / A ^ 2) (by rw [abs_of_nonneg (by positivity)]; exact h3))).2
  rw [abs_of_nonneg (by positivity : 0 ≤ 40 / A ^ 2)] at h4
  calc _ ≤ _ := h1.trans (Real.exp_le_exp.2 h2)
    _ ≤ 1 + 2 * (40 / A ^ 2) := by linarith
    _ = _ := by ring

set_option maxRecDepth 4000 in
/-- The exceptional families, in the scale `A`. -/
theorem exc_small {A Δ D : ℝ} {h : ℕ} (a1 : 2000 ≤ A) (d1 : A ^ 177 / 8 ≤ Δ) (h1 : A ^ 20 ≤ h) (D0 : 0 ≤ D) (DA : D ≤ 4 * A ^ 2) :
    2 * (D * (D * (Real.exp (-(Δ ^ 2 / (4 * A ^ 200))) + 6 / 2 ^ h))) ≤ Real.exp (-(A ^ 10)) := by
  have A0 : 0 < A := by linarith
  have A1 : 1 ≤ A := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = A ^ 20 := ⟨_, rfl⟩
  rw [← hB] at h1
  have t1 : Real.exp (-(Δ ^ 2 / (4 * A ^ 200))) ≤ Real.exp (-(B / 2)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have d3 := pow_le_pow_left₀ (by positivity) d1 2
    rw [le_div_iff₀ (by positivity), hB]
    calc A ^ 20 / 2 * (4 * A ^ 200) = 2 * A ^ 220 := by ring
      _ ≤ A ^ 354 / 64 := by
          have h4 : A ^ 221 ≤ A ^ 354 := pow_le_pow_right₀ A1 (by norm_num)
          have h5 : 2000 * A ^ 220 ≤ A ^ 221 := by
            rw [pow_succ' A 220]; exact mul_le_mul_of_nonneg_right a1 (by positivity)
          have h6 : 0 < A ^ 220 := by positivity
          linarith
      _ = (A ^ 177 / 8) ^ 2 := by ring
      _ ≤ _ := d3
  have t2 : 6 / (2 : ℝ) ^ h ≤ 6 * Real.exp (-(B / 2)) := by
    have x1 : Real.exp (B / 2) ≤ 2 ^ h := by
      have x2 : Real.exp (1 / 2) ≤ 2 := by
        rw [← Real.le_log_iff_exp_le two_pos]; linarith [Real.log_two_gt_d9]
      calc Real.exp (B / 2) ≤ Real.exp (h * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (1 / 2) ^ h := Real.exp_nat_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le x2 h
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) x1
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = Real.exp (-(Δ ^ 2 / (4 * A ^ 200))) + 6 / 2 ^ h := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have z1 : z ≤ 7 * Real.exp (-(B / 2)) := by rw [hz]; linarith
  rw [← hz]
  have t3 : 2 * (D * (D * z)) ≤ 224 * A ^ 4 * Real.exp (-(B / 2)) := by
    have y1 : D * z ≤ 4 * A ^ 2 * (7 * Real.exp (-(B / 2))) := mul_le_mul DA z1 z0 (by positivity)
    calc 2 * (D * (D * z)) ≤ 2 * (4 * A ^ 2 * (4 * A ^ 2 * (7 * Real.exp (-(B / 2))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul DA y1 (mul_nonneg D0 z0) (by positivity)) (by norm_num)
      _ = _ := by ring
  have t4 : 224 * A ^ 4 ≤ Real.exp (224 * A ^ 4) := by have := Real.add_one_le_exp (224 * A ^ 4); linarith
  refine t3.trans ((mul_le_mul_of_nonneg_right t4 (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have u1 : A ^ 4 ≤ A ^ 19 := pow_le_pow_right₀ A1 (by norm_num)
  have u2 : A ^ 10 ≤ A ^ 19 := pow_le_pow_right₀ A1 (by norm_num)
  have u3 : 2000 * A ^ 19 ≤ A ^ 20 := by rw [pow_succ' A 19]; exact mul_le_mul_of_nonneg_right a1 (by positivity)
  have u4 : 0 < A ^ 19 := by positivity
  rw [hB]; linarith

variable {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))}

theorem DN_empty : DN π ψ ∅ = ∑ g : Tup (cells π) (cells ψ), ind ((∀ a, RowH a g) ∧ ∀ a, ColH a g) := by
  unfold DN
  refine sum_congr rfl fun g _ => ind_congr ?_
  unfold HA CF
  simp only [rowH_iff, colH_iff]
  exact and_iff_left fun c hc => absurd hc (notMem_empty c)

theorem DN_univ_ge : ∑ g : Tup (cells π) (cells ψ), ind (((∀ a, RowH a g) ∧ ∀ a, ColH a g) ∧ g ∈ GoodM π ψ) ≤ DN π ψ univ := by
  unfold DN
  refine sum_le_sum fun g _ => ?_
  by_cases h : ((∀ a, RowH a g) ∧ ∀ a, ColH a g) ∧ g ∈ GoodM π ψ
  · refine le_of_eq ((ind_pos h).trans (ind_pos ?_).symm)
    refine ⟨⟨fun a => (rowH_iff g a).1 (h.1.1 a), fun a => (colH_iff g a).1 (h.1.2 a)⟩, fun c _ d _ ne x y q => ?_⟩
    have good := (mem_filter.1 h.2).2
    rcases lt_or_gt_of_ne ne with l | l
    · exact good c d l x y q
    · exact good d c l x y ⟨q.2, q.1⟩
  · rw [ind_neg h]; exact ind_nonneg _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- **Lemma 6.3, upper bound.** -/
theorem stepCross : StepCross := by
  intro hE C ε hε
  obtain ⟨Cs, Cs0, H⟩ := step hE
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = |C| := ⟨_, rfl⟩
  have c00 : 0 ≤ c0 := by rw [hc0]; exact abs_nonneg C
  filter_upwards [eventually_ge_atTop 1, tendsto_As.eventually_ge_atTop 2000, tendsto_As.eventually_ge_atTop (80 / ε),
    tendsto_As.eventually_ge_atTop (100 * (c0 + 1)), tendsto_As.eventually_ge_atTop (100 * (Cs + 1))]
    with n hn a1 a2 a3 a4 m hm hmb π ψ hty
  obtain ⟨hcomp, ht1, ht2⟩ := hty
  rcases isEmpty_or_nonempty (Tup (cells π) (cells ψ)) with he | ⟨⟨g₀⟩⟩
  · have : cellP π ψ (fun g => ((∀ a, RowH a g) ∧ ∀ a, ColH a g) ∧ g ∈ GoodM π ψ) = 0 := by rw [cellP_ind]; simp
    rw [this]
    have : 0 ≤ cellP π ψ (fun g => (∀ a, RowH a g) ∧ ∀ a, ColH a g) := by unfold cellP; positivity
    positivity
  -- the scale
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = As n := ⟨_, rfl⟩
  rw [← hA] at a1 a2 a3 a4
  have nA : (n : ℝ) = A ^ 200 := by rw [hA]; exact (As_pow n).symm
  have A0 : 0 < A := by linarith
  have A1 : 1 ≤ A := by linarith
  have AA : 2000 * A ≤ A ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right a1 A0.le
  have up : ∀ p q : ℕ, p ≤ q → A ^ p ≤ A ^ q := fun p q h => pow_le_pow_right₀ A1 h
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have mA : (m : ℝ) ≤ A := by rw [hA]; exact le_trans (by exact_mod_cast hmb) (bsize_le_As n)
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * m := ⟨_, rfl⟩
  have K4 : 4 ≤ K := by rw [hK]; linarith
  have KA : K ≤ 2 * A := by rw [hK]; linarith
  have cK : ((2 * m : ℕ) : ℝ) = K := by rw [hK]; push_cast; ring
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = n / K := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  have vA : A ^ 199 / 2 ≤ v := by
    rw [hv, nA, div_le_div_iff₀ two_pos (by linarith)]
    calc A ^ 199 * K ≤ A ^ 199 * (2 * A) := mul_le_mul_of_nonneg_left KA (by positivity)
      _ = A ^ 200 * 2 := by ring
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = K - 1 := ⟨_, rfl⟩
  have j3 : 3 ≤ j := by rw [hj]; linarith
  have jA : j ≤ 2 * A := by rw [hj]; linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / j ^ 2 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρA : 1 / (4 * A ^ 2) ≤ ρ := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc j ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (by linarith) jA 2
      _ = _ := by ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = A ^ 20 := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  have BA : A ^ 6 ≤ B := by rw [hB]; exact up 6 20 (by norm_num)
  have BA1 : A ≤ B := by rw [hB]; simpa using up 1 20 (by norm_num)
  have inv10 : (n : ℝ) ^ (-(1 / 10 : ℝ)) = 1 / B := by rw [Real.rpow_neg (Nat.cast_nonneg _), ← As_pow_twenty, one_div, hB, hA]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = c0 / B := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; positivity
  have ηs : 100 * η ≤ 1 := by rw [hη, ← mul_div_assoc, div_le_one B0]; linarith
  have eη : |C| * (n : ℝ) ^ (-(1 / 10 : ℝ)) = η := by rw [inv10, hη, hc0]; ring
  have s1 : Sz η π := eη ▸ sz_of (by omega) ht1
  have s2 : Sz η ψ := eη ▸ sz_of (by omega) ht2
  have hc : ∀ c, (cells ψ c).card = (cells π c).card := fun c => (hcomp _ _).symm
  have sz : ∀ c, (1 - η) * v ≤ (cells π c).card ∧ ((cells π c).card : ℝ) ≤ (1 + η) * v := by
    intro c
    have h := abs_le.1 (s1.1 c)
    rw [cK, ← hv] at h
    constructor <;> linarith [h.1, h.2]
  have half : ∀ c, v / 2 ≤ (cells π c).card := fun c => le_trans (by have := mul_le_mul_of_nonneg_right ηs v0.le; linarith) (sz c).1
  have uu : ∀ (χ : Fin n → Perm (Fin (2 * m))), Sz η χ → ∀ c β, WC c β → (1 - η) * (v / j) ≤ ((cells χ c ∩ cells χ β).card : ℝ) := by
    intro χ s c β w
    have h := abs_le.1 (s.2 c β (fun e => w.1 (congrArg pr e)) fun e => w.2 (congrArg pr e))
    rw [cK, ← hj] at h
    have e : (n : ℝ) / (K * j) = v / j := by rw [hv]; field_simp
    rw [e] at h
    linarith [h.1]
  -- the parameters
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 - 3 * η - 1 / B := ⟨_, rfl⟩
  have iB : 1 / B ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) (a1.trans BA1)
  have iB0 : 0 < 1 / B := by positivity
  have s0 : 0 ≤ s := by rw [hs]; linarith
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌊s * ρ * v⌋₊ := ⟨_, rfl⟩
  have L1 : (L : ℝ) ≤ s * ρ * v := by rw [hL]; exact Nat.floor_le (by positivity)
  have L2 : s * ρ * v - 1 ≤ L := by rw [hL]; exact (Nat.sub_one_lt_floor _).le
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌊A ^ 4⌋₊ := ⟨_, rfl⟩
  have A4 : 1 ≤ A ^ 4 := one_le_pow₀ A1
  have J1 : 1 ≤ J := by rw [hJ]; exact Nat.floor_pos.2 A4
  have J2 : (J : ℝ) ≤ A ^ 4 := by rw [hJ]; exact Nat.floor_le (by positivity)
  have J3 : A ^ 4 ≤ J + 1 := by rw [hJ]; exact (Nat.lt_floor_add_one _).le
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = ⌈B⌉₊ := ⟨_, rfl⟩
  have h1 : B ≤ h := by rw [hh]; exact Nat.le_ceil _
  have h2 : (h : ℝ) ≤ 2 * B := by
    have := (Nat.ceil_lt_add_one B0.le).le
    rw [← hh] at this; linarith
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (2 * m) ^ 2 := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by rw [hD]; exact Nat.one_le_pow _ _ (by omega)
  have cD : (D : ℝ) = K ^ 2 := by rw [hD]; push_cast; rw [hK]
  have DA : (D : ℝ) ≤ 4 * A ^ 2 := by
    rw [cD]
    calc K ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (by linarith) KA 2
      _ = _ := by ring
  have TD : ∀ T : Finset (Ce (2 * m)), T.card ≤ D := fun T => by rw [hD, ← card_Ce]; exact card_le_univ T
  have cm : ((2 * m - 2 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub (by omega), hj, ← cK]; push_cast; ring
  have νj : ∀ (T : Finset (Ce (2 * m))) β, (nu T β : ℝ) ≤ (j - 1) ^ 2 := fun T β => by
    rw [← cm]; exact_mod_cast nu_le T β
  have νρ : ∀ (T : Finset (Ce (2 * m))) β, (nu T β : ℝ) * ρ ≤ 1 := by
    intro T β
    rw [hρ, mul_one_div, div_le_one (by positivity)]
    exact (νj T β).trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have νA : ∀ (T : Finset (Ce (2 * m))) β, (nu T β : ℝ) ≤ 4 * A ^ 2 := fun T β =>
    le_trans (by exact_mod_cast (card_filter_le _ _).trans (TD T)) DA
  -- the sum of the small terms
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((D * (2 * h) : ℕ) : ℝ) + (J : ℝ) * D := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have QA : Q ≤ 20 * A ^ 22 := by
    have b1 : (D : ℝ) * (2 * h) ≤ 4 * A ^ 2 * (4 * A ^ 20) := by
      rw [hB] at h2
      exact mul_le_mul DA (by linarith) (by positivity) (by positivity)
    have b2 : (J : ℝ) * D ≤ A ^ 4 * (4 * A ^ 2) := mul_le_mul J2 DA (Nat.cast_nonneg _) (by positivity)
    have b3 := up 6 22 (by norm_num)
    rw [hQ]; push_cast
    calc _ ≤ 4 * A ^ 2 * (4 * A ^ 20) + A ^ 4 * (4 * A ^ 2) := add_le_add b1 b2
      _ = 16 * A ^ 22 + 4 * A ^ 6 := by ring
      _ ≤ _ := by linarith
  have CsA : Cs ≤ A := by linarith
  have CQ : ∀ β : Ce (2 * m), Cs * (Q / (cells π β).card) ≤ 1 / A ^ 4 := by
    intro β
    have κ0 : 0 < ((cells π β).card : ℝ) := by linarith [half β]
    rw [← mul_div_assoc, div_le_div_iff₀ κ0 (by positivity), one_mul]
    refine le_trans ?_ (half β)
    calc Cs * Q * A ^ 4 ≤ A * (20 * A ^ 22) * A ^ 4 := by gcongr
      _ = 20 * A ^ 27 := by ring
      _ ≤ A ^ 199 / 4 := by
          have w1 : A ^ 28 ≤ A ^ 199 := up 28 199 (by norm_num)
          have e : A ^ 28 = A * A ^ 27 := by ring
          have w2 : 2000 * A ^ 27 ≤ A * A ^ 27 := mul_le_mul_of_nonneg_right a1 (by positivity)
          have w3 : 0 < A ^ 27 := by positivity
          linarith
      _ ≤ v / 2 := by linarith
  have CQ' : ∀ β : Ce (2 * m), Cs * Q ≤ (cells π β).card := by
    intro β
    have κ0 : 0 < ((cells π β).card : ℝ) := by linarith [half β]
    have := (CQ β).trans ((div_le_one (by positivity)).2 A4)
    rwa [← mul_div_assoc, div_le_one κ0] at this
  have Jf : (2 : ℝ) / (2 * J + 1).factorial ≤ 2 / A ^ 4 := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) (J3.trans ?_)
    have : J + 1 ≤ (2 * J + 1).factorial := (by omega : J + 1 ≤ 2 * J + 1).trans (Nat.self_le_factorial _)
    exact_mod_cast this
  -- one step
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (100 * A ^ 4) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : 3 * δ ≤ 1 := by
    rw [hδ, mul_one_div, div_le_one (by positivity)]; linarith
  have δs : 1 + η - s ≤ δ := by
    have e : 1 + η - s = (4 * c0 + 1) / B := by rw [hs, hη]; ring
    rw [e, hδ, div_le_div_iff₀ B0 (by positivity), one_mul]
    have b1 : (4 * c0 + 1) * 100 ≤ A ^ 2 := by linarith
    calc (4 * c0 + 1) * (100 * A ^ 4) = (4 * c0 + 1) * 100 * A ^ 4 := by ring
      _ ≤ A ^ 2 * A ^ 4 := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = A ^ 6 := by ring
      _ ≤ B := BA
  have δν : ∀ (T : Finset (Ce (2 * m))) β, 2 * (nu T β : ℝ) ≤ δ * v := by
    intro T β
    have h1 := νA T β
    have h2 : δ * (A ^ 199 / 2) ≤ δ * v := mul_le_mul_of_nonneg_left vA δ0.le
    have h3 : δ * (A ^ 199 / 2) = A ^ 195 / 200 := by rw [hδ]; field_simp; ring
    have h4 : A ^ 3 ≤ A ^ 195 := up 3 195 (by norm_num)
    have h5 : 2000 * A ^ 2 ≤ A ^ 3 := by
      calc 2000 * A ^ 2 ≤ A * A ^ 2 := mul_le_mul_of_nonneg_right a1 (by positivity)
        _ = _ := by ring
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 10 / A ^ 4 := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = ρ * v / B := ⟨_, rfl⟩
  have Δ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (Tup (cells π) (cells ψ)) := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos_iff.2 ⟨g₀⟩
  obtain ⟨bd, hbd⟩ : ∃ bd : ℝ, bd = D * (Real.exp (-(Δ ^ 2 / (4 * n))) + 6 / 2 ^ h) := ⟨_, rfl⟩
  have bd0 : 0 ≤ bd := by rw [hbd]; positivity
  have nonem : ∀ c, (cells ψ c).Nonempty := fun c => card_pos.1 (by
    rw [hc]; have := half c
    exact_mod_cast (by linarith : (0 : ℝ) < (cells π c).card))
  have main : ∀ (T : Finset (Ce (2 * m))) (β : Ce (2 * m)), β ∉ T → DN π ψ (insert β T) ≤ (1 + θ) * Real.exp (-(nu T β * ρ)) * DN π ψ T + bd * N := by
    intro T β hβ
    have νL : nu T β * L ≤ (cells π β).card := by
      have : (nu T β : ℝ) * L ≤ (cells π β).card := by
        calc (nu T β : ℝ) * L ≤ nu T β * (s * ρ * v) := mul_le_mul_of_nonneg_left L1 (Nat.cast_nonneg _)
          _ = (nu T β * ρ) * (s * v) := by ring
          _ ≤ 1 * (s * v) := mul_le_mul_of_nonneg_right (νρ T β) (by positivity)
          _ ≤ (1 - η) * v := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (by rw [hs]; linarith) v0.le
          _ ≤ _ := (sz β).1
      exact_mod_cast this
    have Jκ : 8 * J + 8 ≤ (cells π β).card := by
      have : (8 * J + 8 : ℝ) ≤ (cells π β).card := by
        refine le_trans ?_ (half β)
        have h4 : A ^ 5 ≤ A ^ 199 := up 5 199 (by norm_num)
        have h5 : 2000 * A ^ 4 ≤ A ^ 5 := by
          calc 2000 * A ^ 4 ≤ A * A ^ 4 := mul_le_mul_of_nonneg_right a1 (by positivity)
            _ = _ := by ring
        linarith
      exact_mod_cast this
    have st := H (π := π) (ψ := ψ) (β := β) (T := T) (L := L) (h := h) (J := J) (D := D) hβ J1 D1 (TD T) Jκ νL (by rw [← hQ]; exact CQ' β)
    rw [← hQ] at st
    have bad := bad_le (π := π) (ψ := ψ) (β := β) (T := T) (L := L) (h := h) (Δ := Δ) (N := n) n0 Δ0 nonem
      (fun c _ => by have := card_le_univ (cells π c ∩ cells π β); rw [Fintype.card_fin] at this; exact_mod_cast this)
      (fun c w => by
        rw [hc]
        have p1 := uu π s1 c β w
        have p2 := uu ψ s2 c β w
        have z : 0 ≤ (1 - η) * (v / j) := mul_nonneg (by linarith) (by positivity)
        have q1 : (L : ℝ) + Δ ≤ (1 - 3 * η) * (ρ * v) := by
          have : Δ = 1 / B * (ρ * v) := by rw [hΔ]; ring
          rw [this]
          calc (L : ℝ) + 1 / B * (ρ * v) ≤ s * ρ * v + 1 / B * (ρ * v) := by linarith
            _ = _ := by rw [hs]; ring
        have q0 : 0 ≤ (1 - 3 * η) * (ρ * v) := mul_nonneg (by linarith) (by positivity)
        calc ((L : ℝ) + Δ) * (cells π c).card ≤ (1 - 3 * η) * (ρ * v) * ((1 + η) * v) := mul_le_mul q1 (sz c).2 (Nat.cast_nonneg _) q0
          _ = (1 - 3 * η) * (1 + η) * (ρ * v ^ 2) := by ring
          _ ≤ (1 - η) ^ 2 * (ρ * v ^ 2) := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg η, show (1 - η) ^ 2 - (1 - 3 * η) * (1 + η) = 4 * η ^ 2 by ring]) (by positivity)
          _ = ((1 - η) * (v / j)) * ((1 - η) * (v / j)) := by rw [hρ]; field_simp
          _ ≤ _ := mul_le_mul p1 p2 z (Nat.cast_nonneg _))
    rw [← hN] at bad
    have bad' : ∑ g : Tup (cells π) (cells ψ), ind (Bad β T L h g) ≤ bd * N := by
      refine bad.trans (mul_le_mul_of_nonneg_right ?_ N0.le)
      rw [hbd]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast TD T) (by positivity)
    have E0 : 0 ≤ Cs * (Q / (cells π β).card) + 2 / (2 * J + 1).factorial := by positivity
    have f := factor (E := Cs * (Q / (cells π β).card) + 2 / (2 * J + 1).factorial) v0 (Nat.cast_nonneg (nu T β)) ρ0.le (νρ T β) (half β) (sz β).2 L2 δs δ0.le
      (δν T β) δ1 E0
    have θb : 6 * δ + 3 * (Cs * (Q / (cells π β).card) + 2 / (2 * J + 1).factorial) ≤ θ := by
      have e1 : δ = 1 / 100 * (1 / A ^ 4) := by rw [hδ]; field_simp
      have e2 : (2 : ℝ) / A ^ 4 = 2 * (1 / A ^ 4) := by ring
      have e3 : θ = 10 * (1 / A ^ 4) := by rw [hθ]; ring
      have := CQ β
      have x0 : 0 < 1 / A ^ 4 := by positivity
      rw [e2] at Jf
      rw [e1, e3]; linarith
    refine st.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (DN_nonneg T)) bad')
    rw [add_assoc]
    push_cast
    exact f.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have ch := chain θ0 ρ0.le (mul_nonneg bd0 N0.le) main univ
  -- the product of the errors
  have cU : (univ : Finset (Ce (2 * m))).card = D := by rw [card_univ, card_Ce, hD]
  have pr1 : (1 + θ) ^ D ≤ 1 + 80 / A ^ 2 := by rw [hθ]; exact prod_small a1 DA
  have pr2 : 80 / A ^ 2 ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at a2
    have q1 : ε * (2000 * A) ≤ ε * A ^ 2 := mul_le_mul_of_nonneg_left AA hε.le
    linarith
  have pr3 : 80 / A ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  -- the exceptional families
  have bdA : 2 * (D * bd) ≤ Real.exp (-((n : ℝ) ^ (1 / 20 : ℝ))) := by
    have e20 : (n : ℝ) ^ (1 / 20 : ℝ) = A ^ 10 := by
      rw [nA, ← Real.rpow_natCast A 200, ← Real.rpow_mul A0.le, ← Real.rpow_natCast A 10]; norm_num
    have d1 : A ^ 177 / 8 ≤ Δ := by
      have d2 : A ^ 199 / (8 * A ^ 22) = A ^ 177 / 8 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
      rw [← d2, hΔ, hB]
      have d3 : 1 / (4 * A ^ 2) * (A ^ 199 / 2) ≤ ρ * v := mul_le_mul ρA vA (by positivity) ρ0.le
      have d4 : A ^ 199 / (8 * A ^ 22) = 1 / (4 * A ^ 2) * (A ^ 199 / 2) / A ^ 20 := by
        rw [div_eq_div_iff (by positivity) (by positivity)]; field_simp; ring
      rw [d4]
      exact div_le_div_of_nonneg_right d3 (by positivity)
    rw [e20, hbd, nA]
    exact exc_small a1 d1 (by rw [← hB]; exact h1) (Nat.cast_nonneg _) DA
  -- the conclusion
  have ex : ((wp (univ : Finset (Ce (2 * m))) : ℕ) : ℝ) * ρ / 2 = (2 * m : ℝ) ^ 2 * (2 * m - 2) ^ 2 / (2 * (2 * m - 1) ^ 2) := by
    rw [wp_univ, hρ]
    push_cast
    rw [cm, hj, hK]
    have : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
    field_simp; ring
  rw [ex, cU] at ch
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.exp (-((2 * m : ℝ) ^ 2 * (2 * m - 2) ^ 2 / (2 * (2 * m - 1) ^ 2))) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; exact (Real.exp_pos _).le
  rw [← hy] at ch ⊢
  rw [cellP_ind, cellP_ind, ← DN_empty, ← hN]
  have d0 := DN_nonneg (π := π) (ψ := ψ) ∅
  have fin : DN π ψ univ ≤ (1 + ε) * y * DN π ψ ∅ + Real.exp (-((n : ℝ) ^ (1 / 20 : ℝ))) * N := by
    refine ch.trans ?_
    have z1 : (1 + θ) ^ D * (y * DN π ψ ∅) ≤ (1 + ε) * (y * DN π ψ ∅) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have z2 : (1 + θ) ^ D * (D * (bd * N)) ≤ 2 * (D * (bd * N)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have z3 : 2 * (D * (bd * N)) ≤ Real.exp (-((n : ℝ) ^ (1 / 20 : ℝ))) * N := by
      calc 2 * (D * (bd * N)) = 2 * (D * bd) * N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right bdA N0.le
    rw [mul_add]; linarith
  rw [div_le_iff₀ N0]
  refine DN_univ_ge.trans (fin.trans (le_of_eq ?_))
  field_simp

end

end HamBip.Cross
