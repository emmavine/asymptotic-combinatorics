module

public import HamiltonDecompositions.CrossSum

/-!
# `stepCross : StepCross`

The scale is `a = N^(1/200)`: `k ≤ 2a`, the cells have between `a^199/2` and `N = a^200` half-edges; `d = a^160`,
`r = R = ⌈a^20⌉`, `B = 4`. Every step has a relative error `O(a^(-3))` and the exceptional tuples have probability at
most `exp (-a^20/2)` up to a power of `a`, against `N^(-6k³) = exp (-O(a^4))` for the Hamilton cycles.
-/

@[expose] public section

namespace HamiltonDecompositions.Crs

open Finset Filter Equiv
open OneFactorizations (regs)
open OneFactorizations.Common (mOn mem_mOn Om mem_Om)
open TwoFactorizations (bsize profiles degMats Atypical cellM)
open TwoFactorizations.Cell (cellsH GoodM Fl mem_Fl card_cellsH)
open TwoFactorizations.SmallBlk (As As_nonneg As_pow tendsto_As bsize_le_As)
open HamiltonDecompositions.LH
open scoped Classical Topology

noncomputable section

variable {N k n : ℕ} {A : Fin N → Fin k → Fin k → Fin 3}

/-! ## Bounds in the scale `a` -/

/-- The constant of `η`. -/
def ceta (C : ℝ) : ℝ := 4 * (32 * C + 300)

theorem eta_le {C a K x R : ℝ} (hC : 0 ≤ C) (ha : 1 ≤ a) (hK : a ^ 199 / 2 ≤ K) (hx0 : 0 ≤ x) (hx : x ≤ 4 * a ^ 2)
    (hR0 : 0 ≤ R) (hR : R ≤ 2 * a ^ 20) :
    2 * (C * (8 * x) + 8 * R * x + 2 * R + 2 * (8 * x) * R + 4 * (2 * R + 2)) / K ≤ ceta C / a ^ 3 := by
  have ha0 : 0 < a := by linarith
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have h1 : a ^ 2 ≤ a ^ 22 := pow_le_pow_right₀ ha (by norm_num)
  have h2 : a ^ 20 ≤ a ^ 22 := pow_le_pow_right₀ ha (by norm_num)
  have h3 : 1 ≤ a ^ 22 := one_le_pow₀ ha
  have h4 : R * x ≤ 8 * a ^ 22 := by
    calc R * x ≤ (2 * a ^ 20) * (4 * a ^ 2) := mul_le_mul hR hx hx0 (by positivity)
      _ = 8 * a ^ 22 := by ring
  have h5 : C * x ≤ C * (4 * a ^ 22) := mul_le_mul_of_nonneg_left (by linarith) hC
  have h6 : 2 * (C * (8 * x) + 8 * R * x + 2 * R + 2 * (8 * x) * R + 4 * (2 * R + 2)) ≤ (64 * C + 600) * a ^ 22 := by nlinarith
  rw [div_le_div_iff₀ hK0 (by positivity)]
  unfold ceta
  have h7 : a ^ 22 * a ^ 3 ≤ a ^ 199 := by rw [← pow_add]; exact pow_le_pow_right₀ ha (by norm_num)
  calc _ ≤ (64 * C + 600) * a ^ 22 * a ^ 3 := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = (64 * C + 600) * (a ^ 22 * a ^ 3) := by ring
    _ ≤ (64 * C + 600) * (2 * K) := mul_le_mul_of_nonneg_left (h7.trans (by linarith)) (by positivity)
    _ = _ := by ring

theorem dev_le {a K x : ℝ} (ha : 1 ≤ a) (hK : a ^ 199 / 2 ≤ K) (hx0 : 0 ≤ x) (hx : x ≤ 4 * a ^ 2) :
    4 * x * a ^ 160 / K ≤ 32 / a ^ 3 := by
  have ha0 : 0 < a := by linarith
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  rw [div_le_div_iff₀ hK0 (by positivity)]
  have h7 : a ^ 165 ≤ a ^ 199 := pow_le_pow_right₀ ha (by norm_num)
  calc 4 * x * a ^ 160 * a ^ 3 ≤ 4 * (4 * a ^ 2) * a ^ 160 * a ^ 3 := by gcongr
    _ = 16 * a ^ 165 := by ring
    _ ≤ 32 * K := by linarith

theorem half_pow_le {a : ℝ} {R : ℕ} (hR : a ^ 20 ≤ R) : (1 / 2 : ℝ) ^ R ≤ Real.exp (-(a ^ 20 / 2)) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by have := Real.add_one_le_exp (-(1 / 2) : ℝ); linarith
  refine (pow_le_pow_left₀ (by norm_num) h1 R).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by linarith)

theorem exp_small {a : ℝ} (ha : 4 ≤ a) : Real.exp (-(a ^ 20 / 2)) ≤ 1 / a ^ 3 := by
  have ha0 : 0 < a := by linarith
  have h1 : a ^ 3 ≤ a ^ 20 / 2 := by
    have h2 : a ^ 3 * a ≤ a ^ 20 := by rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : a ^ 3 * 4 ≤ a ^ 3 * a := mul_le_mul_of_nonneg_left ha (by positivity)
    have : 0 ≤ a ^ 3 := by positivity
    linarith
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) (h1.trans ?_)
  linarith [Real.add_one_le_exp (a ^ 20 / 2)]

theorem fac_le {a : ℝ} {R : ℕ} (ha : 4 ≤ a) (hR : a ^ 20 ≤ R) : (4 : ℝ) ^ R / R.factorial ≤ Real.exp 8 / a ^ 3 := by
  have h1 := Real.pow_div_factorial_le_exp (x := 8) (by norm_num) R
  have h2 : (4 : ℝ) ^ R / R.factorial = 8 ^ R / R.factorial * (1 / 2) ^ R := by
    rw [show (4 : ℝ) = 8 * (1 / 2) by norm_num, mul_pow]; ring
  rw [h2, div_eq_mul_one_div (Real.exp 8)]
  exact mul_le_mul h1 ((half_pow_le hR).trans (exp_small ha)) (by positivity) (Real.exp_pos _).le

/-- The constant of `θ`. -/
def cth (C C0 : ℝ) : ℝ := 2 * ceta C * Real.exp 4 + 3 * Real.exp 8 + 32 + 16 * C0 + 16

/-- The error of the exceptional tuples. -/
def om (a : ℝ) : ℝ := 40 * a ^ 2 * Real.exp (-a)

set_option maxRecDepth 4000 in
/-- The exceptional tuples against the lower bound of the probability of the Hamilton cycles. -/
theorem rare {a : ℝ} (ha : 4 ≤ a) (hk : 3 ≤ k) (hka : (k : ℝ) ≤ 2 * a) (hN : (N : ℝ) = a ^ 200) {R : ℕ} (hR : a ^ 20 ≤ R)
    {L : ℝ} (hL : L ≤ (k : ℝ) ^ 2) :
    (k : ℝ) ^ 2 * (8 * Real.exp (-((a ^ 160) ^ 2 / (40 * N))) + 2 * (1 / 2) ^ R) ≤
      om a * (Real.exp (-L) * (1 / (N : ℝ)) ^ (6 * k ^ 3)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk2 : (k : ℝ) ^ 2 ≤ 4 * a ^ 2 := by
    have := pow_le_pow_left₀ hk0 hka 2; linarith [show (2 * a) ^ 2 = 4 * a ^ 2 by ring]
  have hk3 : (k : ℝ) ^ 3 ≤ 8 * a ^ 3 := by
    have := pow_le_pow_left₀ hk0 hka 3; linarith [show (2 * a) ^ 3 = 8 * a ^ 3 by ring]
  -- the two exponentials
  have e1 : Real.exp (-((a ^ 160) ^ 2 / (40 * N))) ≤ Real.exp (-(a ^ 20 / 2)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 : (a ^ 160) ^ 2 / (40 * N) = a ^ 120 / 40 := by
      rw [hN]; field_simp
    rw [h1]
    have h2 : a ^ 20 * a ^ 3 ≤ a ^ 120 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
    have h3 : (4 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ a ^ 20)
    have h5 : 0 ≤ a ^ 20 := by positivity
    norm_num at h4
    linarith
  have e2 := half_pow_le hR
  -- the power of `N`
  have hNe : Real.exp (-(9600 * a ^ 4)) ≤ (1 / (N : ℝ)) ^ (6 * k ^ 3) := by
    have h1 : Real.exp (-(200 * a)) ≤ 1 / (N : ℝ) := by
      rw [hN, Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show 200 * a = ((200 : ℕ) : ℝ) * a by norm_num, Real.exp_nat_mul]
      have h2 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      exact pow_le_pow_left₀ ha0.le h2 200
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h1 _)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have h2 : (k : ℝ) ^ 3 * a ≤ 8 * a ^ 3 * a := mul_le_mul_of_nonneg_right hk3 ha0.le
    nlinarith
  have hexp : Real.exp (-(a ^ 20 / 2)) ≤ Real.exp (-a) * (Real.exp (-L) * Real.exp (-(9600 * a ^ 4))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (4 : ℝ) ^ 16 ≤ a ^ 16 := pow_le_pow_left₀ (by norm_num) ha 16
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a ^ 4)
    have h3 : a ^ 4 * a ^ 16 = a ^ 20 := by ring
    have h4 : a ≤ a ^ 4 := le_self_pow₀ ha1 (by norm_num)
    have h5 : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
    rw [h3] at h2
    norm_num at h2
    linarith
  have h1 : (k : ℝ) ^ 2 * (8 * Real.exp (-((a ^ 160) ^ 2 / (40 * N))) + 2 * (1 / 2) ^ R) ≤
      4 * a ^ 2 * (10 * Real.exp (-(a ^ 20 / 2))) := mul_le_mul hk2 (by linarith) (by positivity) (by positivity)
  refine h1.trans ?_
  unfold om
  have h2 : Real.exp (-a) * (Real.exp (-L) * Real.exp (-(9600 * a ^ 4))) ≤
      Real.exp (-a) * (Real.exp (-L) * (1 / (N : ℝ)) ^ (6 * k ^ 3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNe (Real.exp_pos _).le) (Real.exp_pos _).le
  calc 4 * a ^ 2 * (10 * Real.exp (-(a ^ 20 / 2))) = 40 * a ^ 2 * Real.exp (-(a ^ 20 / 2)) := by ring
    _ ≤ 40 * a ^ 2 * (Real.exp (-a) * (Real.exp (-L) * (1 / (N : ℝ)) ^ (6 * k ^ 3))) :=
        mul_le_mul_of_nonneg_left (hexp.trans h2) (by positivity)
    _ = _ := by ring

/-- `8/(2k-1)² · k²(k-1)²/2 = k² - k - 1/4 + 1/(4(2k-1)²)`. -/
theorem exponent_eq (hk : 3 ≤ k) : 8 / (2 * (k : ℝ) - 1) ^ 2 * cp2 (univ : Finset (Ce k)) / 2 =
    (k : ℝ) ^ 2 - k - 1 / 4 + 1 / (4 * (2 * (k : ℝ) - 1) ^ 2) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  rw [cp2_univ]
  push_cast
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **The collisions for one typical profile.** -/
theorem cross_one : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {a C0 δ : ℝ}, 4 ≤ a → 0 ≤ C0 →
    3 ≤ k → (k : ℝ) ≤ 2 * a → (N : ℝ) = a ^ 200 → A ∈ profiles N k → (Om (cellsH A)).Nonempty → δ = C0 / a ^ 20 → δ ≤ 1 / 10 →
    (∀ c, |((cellsH A c).card : ℝ) - 2 * N / k| ≤ δ * (2 * N / k)) →
    (∀ c b, Cross c b → |Scb A c b - 8 * N / (k * (2 * k - 1))| ≤ δ * (8 * N / (k * (2 * k - 1)))) →
    (1 / (N : ℝ)) ^ (6 * k ^ 3) ≤ cellPr A (fun τ => ERow τ ∧ ECol τ) → cth C C0 / a ^ 3 ≤ 1 →
    2 * (k : ℝ) ^ 2 * (Real.exp 2 * (cth C C0 / a ^ 3) + om a) ≤ 1 →
    |(nT A univ : ℝ) - Real.exp (-((k : ℝ) ^ 2 - k - 1 / 4 + 1 / (4 * (2 * (k : ℝ) - 1) ^ 2))) * nT A ∅| ≤
      2 * (k : ℝ) ^ 2 * (Real.exp 2 * (cth C C0 / a ^ 3) + om a) *
        (Real.exp (-((k : ℝ) ^ 2 - k - 1 / 4 + 1 / (4 * (2 * (k : ℝ) - 1) ^ 2))) * nT A ∅) := by
  obtain ⟨C, hC, hstep⟩ := step
  refine ⟨C, hC, ?_⟩
  intro N k A a C0 δ ha hC0 hk hka hN hA hne hδ hδ1 hK hS hlow hθ1 hx
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hm : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hk2 : (k : ℝ) ^ 2 ≤ 4 * a ^ 2 := by
    have := pow_le_pow_left₀ hk0.le hka 2; linarith [show (2 * a) ^ 2 = 4 * a ^ 2 by ring]
  have p4 : ∀ m : ℕ, (4 : ℝ) ^ m ≤ a ^ m := fun m => pow_le_pow_left₀ (by norm_num) ha m
  have hN3 : 3 ≤ N := by
    have h1 : (3 : ℝ) ≤ N := by
      rw [hN]; have := le_self_pow₀ ha1 (show (200 : ℕ) ≠ 0 by norm_num); linarith
    exact_mod_cast h1
  -- the sizes of the cells
  have hKlow : ∀ c, a ^ 199 / 2 ≤ ((cellsH A c).card : ℝ) := by
    intro c
    have h1 := (abs_le.1 (hK c)).1
    have h2 : a ^ 199 / 2 ≤ (N : ℝ) / k := by
      rw [div_le_div_iff₀ two_pos hk0, hN]
      calc a ^ 199 * k ≤ a ^ 199 * (2 * a) := mul_le_mul_of_nonneg_left hka (by positivity)
        _ = a ^ 200 * 2 := by ring
    have h3 : 2 * (N : ℝ) / k = 2 * (N / k) := by ring
    rw [h3] at h1
    obtain ⟨u, hu⟩ : ∃ u, u = (N : ℝ) / k := ⟨_, rfl⟩
    have h4 : 0 ≤ u := by rw [hu]; positivity
    rw [← hu] at h1 h2
    have h5 := mul_le_mul_of_nonneg_right hδ1 h4
    linarith
  have hKup : ∀ c, ((cellsH A c).card : ℝ) ≤ N := by
    intro c
    have h1 := (abs_le.1 (hK c)).2
    have h2 : (N : ℝ) / k ≤ N / 3 := div_le_div_of_nonneg_left hN0.le (by norm_num) hk'
    have h3 : 2 * (N : ℝ) / k = 2 * (N / k) := by ring
    rw [h3] at h1
    obtain ⟨u, hu⟩ : ∃ u, u = (N : ℝ) / k := ⟨_, rfl⟩
    have h4 : 0 ≤ u := by rw [hu]; positivity
    rw [← hu] at h1 h2
    have h5 := mul_le_mul_of_nonneg_right hδ1 h4
    linarith
  -- the parameters
  set R := ⌈a ^ 20⌉₊ with hR
  have hR1 : a ^ 20 ≤ R := Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ 2 * a ^ 20 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a ^ 20)).le
    have h1 : 1 ≤ a ^ 20 := one_le_pow₀ ha1
    linarith
  have hR16 : 16 ≤ R := by
    have h1 := p4 20
    norm_num at h1
    have : (16 : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have h199 : 40 * a ^ 160 ≤ a ^ 199 / 2 := by
    have h1 : a ^ 160 * a ^ 4 ≤ a ^ 199 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (p4 4) (by positivity : 0 ≤ a ^ 160)
    norm_num at h2
    have h3 : 0 ≤ a ^ 160 := by positivity
    linarith
  have h160 : 4 ^ 2 * a ^ 20 ≤ a ^ 160 := by
    have h1 : a ^ 20 * a ^ 2 ≤ a ^ 160 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (p4 2) (by positivity : 0 ≤ a ^ 20)
    linarith
  have h20 : 1 ≤ a ^ 20 := one_le_pow₀ ha1
  have hRK : ∀ c, 4 * R + 8 ≤ (cellsH A c).card := by
    intro c
    have h1 := hKlow c
    have : (4 * R + 8 : ℝ) ≤ (cellsH A c).card := by linarith
    exact_mod_cast this
  have hKpos : ∀ c, 0 < (cellsH A c).card := fun c => by have := hRK c; omega
  have hmne : ∀ c, (mOn (cellsH A c)).Nonempty := by
    obtain ⟨τ, hτ⟩ := hne; exact fun c => ⟨_, mem_Om.1 hτ c⟩
  have hcard : ((Fintype.card (Ce k) : ℕ) : ℝ) = (k : ℝ) ^ 2 := by rw [card_Ce]; push_cast; rfl
  set lam : ℝ := 8 / (2 * (k : ℝ) - 1) ^ 2 with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlt : lam * ((k : ℝ) - 1) ^ 2 ≤ 2 := by
    rw [hlam, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  set η : ℝ := ceta C / a ^ 3 with hη
  set θ : ℝ := cth C C0 / a ^ 3 with hθ
  have ha3 : 0 < a ^ 3 := by positivity
  have hceta : 0 ≤ ceta C := by unfold ceta; positivity
  have hη0 : 0 ≤ η := by positivity
  have hθ0 : 0 ≤ θ := by rw [hθ]; unfold cth; positivity
  -- the exceptional tuples
  set Ω : ℝ := ((Om (cellsH A)).card : ℝ) with hΩ
  have hΩ0 : 0 < Ω := by rw [hΩ]; exact_mod_cast card_pos.2 hne
  set β : ℝ := (k : ℝ) ^ 2 * (8 * Real.exp (-((a ^ 160) ^ 2 / (40 * N))) + 2 * (1 / 2) ^ R) * Ω with hβ
  have hbad : ∀ b, (((Om (cellsH A)).filter (BadS A (a ^ 160) R b)).card : ℝ) ≤ β := by
    intro b
    have h1 := bad_le (A := A) (d := a ^ 160) (Kmax := N) (r := R) (by have := h20; linarith)
      (fun c => by have := hKlow c; have : 0 ≤ a ^ 160 := by positivity
                   linarith) hKup hR16 (fun c => by have := hRK c; omega) b
    rw [hcard] at h1
    exact h1
  have hn0 : (nT A ∅ : ℝ) = cellPr A (fun τ => ERow τ ∧ ECol τ) * Ω := by
    rw [nT_empty]; unfold cellPr; rw [hΩ]; field_simp
  have hL := exponent_eq hk
  rw [← hlam] at hL
  have hLk : lam * cp2 (univ : Finset (Ce k)) / 2 ≤ (k : ℝ) ^ 2 := by
    rw [hL]
    have : 1 / (4 * (2 * (k : ℝ) - 1) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hβω : β ≤ om a * (Real.exp (-(lam * cp2 (univ : Finset (Ce k)) / 2)) * nT A ∅) := by
    have h1 := mul_le_mul_of_nonneg_right (rare ha hk hka hN hR1 hLk) hΩ0.le
    have hom : 0 ≤ om a := by unfold om; positivity
    have h2 : (1 / (N : ℝ)) ^ (6 * k ^ 3) * Ω ≤ nT A ∅ := by rw [hn0]; exact mul_le_mul_of_nonneg_right hlow hΩ0.le
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
      (Real.exp_pos (-(lam * cp2 (univ : Finset (Ce k)) / 2))).le) hom
    refine le_trans (le_of_eq (by ring)) h3
  -- one step
  have hstep' : ∀ (T : Finset (Ce k)) (b : Ce k), b ∉ T →
      |(nT A (insert b T) : ℝ) - Real.exp (-(lam * (T.filter fun c => Cross c b).card)) * nT A T| ≤ θ * nT A T + β := by
    intro T b hb
    set t : ℝ := ((T.filter fun c => Cross c b).card : ℝ) with ht
    have ht0 : 0 ≤ t := Nat.cast_nonneg _
    have ht2 : lam * t ≤ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hlam0) hlt
      have h1 : (T.filter fun c => Cross c b).card ≤ (k - 1) ^ 2 :=
        (card_le_card (filter_subset_filter _ (subset_univ T))).trans (card_cross b).le
      have h2 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [ht, ← h2]; exact_mod_cast h1
    have hmu : |muT A T b - lam * t| ≤ (16 * C0 + 16) / a ^ 3 := by
      have h1 := muT_close (A := A) (b := b) hk (by omega) hδ0 hδ1 (by
        rw [hN]
        have h2 : a ^ 2 * a ^ 2 ≤ a ^ 200 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left (p4 2) (by positivity : 0 ≤ a ^ 2)
        norm_num at h3; linarith) hK (fun c hc => hS c b hc) T
      rw [← hlam, ← ht] at h1
      refine h1.trans ?_
      have h4 : 8 * δ + 2 * (k : ℝ) ^ 2 / N ≤ (8 * C0 + 8) / a ^ 3 := by
        rw [add_div]
        refine add_le_add ?_ ?_
        · rw [hδ, mul_div_assoc']
          exact div_le_div_of_nonneg_left (by positivity) ha3 (pow_le_pow_right₀ ha1 (by norm_num))
        · rw [div_le_div_iff₀ hN0 ha3, hN]
          have h5 : a ^ 2 * a ^ 3 ≤ a ^ 200 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
          have h6 := mul_le_mul_of_nonneg_right hk2 ha3.le
          linarith
      have h5 : 0 ≤ 8 * δ + 2 * (k : ℝ) ^ 2 / N := by positivity
      calc lam * t * (8 * δ + 2 * (k : ℝ) ^ 2 / N) ≤ 2 * ((8 * C0 + 8) / a ^ 3) := mul_le_mul ht2 h4 h5 (by norm_num)
        _ = _ := by ring
    have hE : 2 * (C * (8 * Fintype.card (Ce k) : ℕ) + (8 * R * Fintype.card (Ce k) : ℕ) + 2 * R +
        2 * (8 * Fintype.card (Ce k) : ℕ) * R + 4 * (2 * R + 2)) / (cellsH A b).card ≤ η := by
      push_cast
      rw [hcard]
      exact eta_le hC ha1 (hKlow b) (by positivity) hk2 (Nat.cast_nonneg _) hR2
    have hD : 4 * (Fintype.card (Ce k) : ℝ) * a ^ 160 / (cellsH A b).card ≤ 32 / a ^ 3 := by
      rw [hcard]; exact dev_le ha1 (hKlow b) (by positivity) hk2
    -- `B = 4` is enough
    have hsum1 : (16 * C0 + 16) / a ^ 3 + 32 / a ^ 3 + η ≤ θ := by
      rw [hη, hθ, ← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ ha3.le
      unfold cth
      have h1 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
      have h2 : ceta C ≤ 2 * ceta C * Real.exp 4 := by nlinarith
      have := Real.exp_pos 8
      linarith
    have h1 := hstep (T := T) (b := b) (d := a ^ 160) (B := 4) (η := η) (r := R) (R := R) hN3 hA hb (by positivity) hKpos hmne
      (hRK b) (by have : (16 : ℝ) ≤ R := by exact_mod_cast hR16
                  linarith) (by norm_num) hE (by
        have := (abs_le.1 hmu).2
        linarith)
    have h2 : |Real.exp (-muT A T b) * (nT A T : ℝ) - Real.exp (-(lam * t)) * nT A T| ≤ (16 * C0 + 16) / a ^ 3 * nT A T := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (nT A T))]
      exact mul_le_mul_of_nonneg_right ((abs_exp_neg_sub muT_nonneg (by positivity)).trans hmu) (Nat.cast_nonneg _)
    refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 := hbad b
    have h4 : 2 * η * Real.exp 4 + 3 * (4 ^ R / R.factorial) + 4 * (Fintype.card (Ce k) : ℝ) * a ^ 160 / (cellsH A b).card +
        (16 * C0 + 16) / a ^ 3 ≤ θ := by
      have h5 := fac_le ha hR1
      have h6 : θ = 2 * η * Real.exp 4 + 3 * (Real.exp 8 / a ^ 3) + 32 / a ^ 3 + (16 * C0 + 16) / a ^ 3 := by
        rw [hθ, hη]; unfold cth; ring
      rw [h6]; linarith
    have h7 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) (nT A T))
    linarith
  have h := chain (A := A) hlam0 hθ0 (by unfold om; positivity : 0 ≤ om a) hstep' hlt (by omega) hβω hx
  rw [hL] at h
  exact h

/-! ## The limit -/

theorem om_small (c : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n in atTop, 8 * As n ^ 2 * (Real.exp 2 * (c / As n ^ 3) + om (As n)) ≤ σ := by
  have h1 : Tendsto (fun a : ℝ => 8 * Real.exp 2 * c / a + 320 * (a ^ 4 * Real.exp (-a))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun a : ℝ => 8 * Real.exp 2 * c / a) atTop (𝓝 0)).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul 320)
    simpa using this
  filter_upwards [(h1.comp tendsto_As).eventually_le_const hσ, tendsto_As.eventually_ge_atTop 1] with n h2 h3
  refine le_trans (le_of_eq ?_) h2
  have h0 : 0 < As n := by linarith
  simp only [Function.comp_apply]
  unfold om
  field_simp
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **Proposition 5.3.** -/
theorem stepCross : StepCross := by
  intro _ _ rowHam hdec C ε hε
  obtain ⟨C', hrow⟩ := rowHam C
  obtain ⟨Cs, _, hone⟩ := cross_one
  set C0 := max C 0 with hC0
  have hC00 : 0 ≤ C0 := le_max_right _ _
  obtain ⟨k1, hk1⟩ := exists_nat_ge (4 / ε)
  refine ⟨k1 + 3, ?_⟩
  have hdiv : ∀ (c : ℝ) {σ : ℝ}, 0 < σ → ∀ᶠ n in atTop, c / As n ≤ σ := fun c σ hσ =>
    TwoFactorizations.SmallBlk.ev_const_div c hσ
  filter_upwards [hrow, hdec C (1 / 2) (by norm_num), om_small (cth Cs C0) (show (0 : ℝ) < min (ε / 4) 1 by positivity),
    tendsto_As.eventually_ge_atTop 4, hdiv C0 (show (0 : ℝ) < 1 / 10 by norm_num), hdiv (2 * max C' 0) (show (0 : ℝ) < 1 / 2 by norm_num),
    hdiv (cth Cs C0) one_pos] with n hrown hdecn hom ha4 e1 e2 e3 k hk0 hkb
  have hk3 : 3 ≤ k := by omega
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hkpos : (0 : ℝ) < k := by linarith
  have ha1 : 1 ≤ As n := by linarith
  have ha0 : 0 < As n := by linarith
  have hka : (k : ℝ) ≤ 2 * As n := by
    have h : (k : ℝ) ≤ 2 * (bsize n : ℝ) := by exact_mod_cast hkb
    linarith [bsize_le_As n]
  specialize hrown k (by omega) hkb
  specialize hdecn k (by omega) hkb
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * n + 1 := ⟨_, rfl⟩
  rw [← hN] at hrown hdecn ⊢
  intro A hA htA
  have hNa : (N : ℝ) = As n ^ 200 := by rw [hN]; exact (As_pow n).symm
  have hN0 : (0 : ℝ) < N := by rw [hNa]; positivity
  have hm : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  -- the exponent `1/10`
  have hneg : ((N : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) = (As n ^ 20)⁻¹ := by
    have h20 : As n ^ 20 = ((2 * n + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ) := by
      unfold TwoFactorizations.SmallBlk.As
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [Real.rpow_neg (Nat.cast_nonneg _), hN, ← h20]
  have hinv : (As n ^ 20)⁻¹ ≤ (As n)⁻¹ := inv_anti₀ ha0 (le_self_pow₀ ha1 (by norm_num))
  set δ := C0 / As n ^ 20 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hCd : C * ((N : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ := by
    rw [hneg, hδ, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hδ1 : δ ≤ 1 / 10 := by
    refine le_trans ?_ e1
    rw [hδ, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv hC00
  -- no matching at all
  rcases (Om (cellsH A)).eq_empty_or_nonempty with h0 | hne
  · have : ∀ P, cellPr A P = 0 := by intro P; unfold cellPr; rw [h0]; simp
    rw [this, this]; simp
  -- the typical profile
  have typ : ∀ B : Fin N → Fin k → Fin k → Fin 3, ¬Atypical C B →
      (∀ i j, |(cellM B i j : ℝ) - 2 * N / k| ≤ δ * (2 * N / k)) ∧
      (∀ i j, |((univ.filter fun v => B v i j = 2).card : ℝ) - N / (k * (2 * k - 1))| ≤ δ * (N / (k * (2 * k - 1)))) ∧
      ∀ i i' j j', i ≠ i' → j ≠ j' → |(∑ v, ((B v i j).val * (B v i' j').val : ℕ) : ℝ) - 8 * N / (k * (2 * k - 1))| ≤
        δ * (8 * N / (k * (2 * k - 1))) := by
    intro B htB
    unfold TwoFactorizations.Atypical at htB
    simp only [not_or] at htB
    obtain ⟨t1, t2, _, t4⟩ := htB
    refine ⟨fun i j => ?_, fun i j => ?_, fun i i' j j' h1 h2 => ?_⟩
    · have := le_of_not_gt fun h => t1 ⟨i, j, h⟩
      exact this.trans (mul_le_mul_of_nonneg_right hCd (by positivity))
    · have := le_of_not_gt fun h => t2 ⟨i, j, h⟩
      exact this.trans (mul_le_mul_of_nonneg_right hCd (by positivity))
    · have := le_of_not_gt fun h => t4 ⟨i, i', j, j', h1, h2, h⟩
      exact this.trans (mul_le_mul_of_nonneg_right hCd (by positivity))
  obtain ⟨t1, t2, t4⟩ := typ A htA
  -- the rows
  have hrows : ∀ B ∈ profiles N k, ¬Atypical C B → ∀ i, 1 / 2 * (rowP N k * cellPr B (RowAcyc B i)) ≤ cellPr B (RowHC i) := by
    intro B hB htB i
    have h := (abs_le.1 (hrown B hB htB i)).1
    rw [hneg] at h
    have h2 : 0 ≤ rowP N k * cellPr B (RowAcyc B i) := by
      refine mul_nonneg ?_ (cellPr_nonneg _ _)
      unfold rowP
      have : (0 : ℝ) ≤ k / (k - 1) := div_nonneg (by linarith) (by linarith)
      positivity
    have h1 : C' * k * (As n ^ 20)⁻¹ ≤ 1 / 2 := by
      have h3 : C' * k ≤ max C' 0 * (2 * As n) :=
        mul_le_mul (le_max_left _ _) hka hkpos.le (le_max_right _ _)
      have h4 : (As n ^ 20)⁻¹ ≤ (As n ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ ha1 (by norm_num))
      have h5 : max C' 0 * (2 * As n) * (As n ^ 2)⁻¹ = 2 * max C' 0 / As n := by field_simp
      have h6 : 0 ≤ max C' 0 := le_max_right _ _
      calc C' * k * (As n ^ 20)⁻¹ ≤ max C' 0 * (2 * As n) * (As n ^ 20)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ max C' 0 * (2 * As n) * (As n ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ 1 / 2 := by rw [h5]; exact e2
    have h7 := mul_le_mul_of_nonneg_right h1 h2
    linarith
  have hN4 : 4 ≤ N := by
    have : (4 : ℝ) ≤ N := by rw [hNa]; exact ha4.trans (le_self_pow₀ ha1 (by norm_num))
    exact_mod_cast this
  have hlow := hc_lower hk3 hN4 hδ0 hδ1 hne t1 t2 (hrows A hA htA) (hrows (trA A) (profiles_tr hA) (atypical_tr htA))
    (hdecn A hA htA)
  have hθ1 : cth Cs C0 / As n ^ 3 ≤ 1 := by
    refine le_trans ?_ e3
    refine div_le_div_of_nonneg_left ?_ ha0 (le_self_pow₀ ha1 (by norm_num))
    unfold cth ceta; positivity
  set κ : ℝ := 2 * (k : ℝ) ^ 2 * (Real.exp 2 * (cth Cs C0 / As n ^ 3) + om (As n)) with hκ
  have hcth : 0 ≤ cth Cs C0 := by unfold cth ceta; positivity
  have hκ1 : κ ≤ min (ε / 4) 1 := by
    refine le_trans ?_ hom
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (by positivity) (by unfold om; positivity))
    have := pow_le_pow_left₀ hkpos.le hka 2
    linarith [show (2 * As n) ^ 2 = 4 * As n ^ 2 by ring]
  have h := hone ha4 hC00 hk3 hka hNa hA hne hδ hδ1 (fun c => by rw [card_cellsH]; exact t1 _ _)
    (fun c b hc => by
      have := t4 _ _ _ _ hc.1 hc.2
      unfold Scb
      push_cast at this
      exact this) hlow hθ1 (hκ1.trans (min_le_right _ _))
  rw [← hκ] at h
  -- the two probabilities
  have hΩ0 : (0 : ℝ) < (Om (cellsH A)).card := by exact_mod_cast card_pos.2 hne
  have p1 : (nT A univ : ℝ) = cellPr A (fun τ => τ ∈ GoodM A ∧ ERow τ ∧ ECol τ) * (Om (cellsH A)).card := by
    rw [nT_univ (by omega) hA]; unfold cellPr; field_simp
  have p2 : (nT A ∅ : ℝ) = cellPr A (fun τ => ERow τ ∧ ECol τ) * (Om (cellsH A)).card := by
    rw [nT_empty]; unfold cellPr; field_simp
  rw [p1, p2] at h
  set Pg := cellPr A (fun τ => τ ∈ GoodM A ∧ ERow τ ∧ ECol τ) with hPg
  set P0 := cellPr A (fun τ => ERow τ ∧ ECol τ) with hP0
  have hP00 : 0 ≤ P0 := cellPr_nonneg _ _
  set s : ℝ := 1 / (4 * (2 * (k : ℝ) - 1) ^ 2) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsε : s ≤ ε / 4 := by
    have h1 : 4 / ε ≤ k := by
      have : (k1 : ℝ) + 3 ≤ k := by exact_mod_cast hk0
      linarith
    rw [div_le_iff₀ hε] at h1
    rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : (k : ℝ) ≤ (2 * (k : ℝ) - 1) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hε.le
    linarith
  set E0 := Real.exp (-(k : ℝ) ^ 2 + k + 1 / 4) with hE0
  have hE00 : 0 < E0 := Real.exp_pos _
  have hE : Real.exp (-((k : ℝ) ^ 2 - k - 1 / 4 + s)) = E0 * Real.exp (-s) := by
    rw [hE0, ← Real.exp_add]; congr 1; ring
  have h' : |Pg - E0 * Real.exp (-s) * P0| ≤ κ * (E0 * Real.exp (-s) * P0) := by
    rw [hE] at h
    have e : Pg * ((Om (cellsH A)).card : ℝ) - E0 * Real.exp (-s) * (P0 * (Om (cellsH A)).card) =
        (Pg - E0 * Real.exp (-s) * P0) * (Om (cellsH A)).card := by ring
    rw [e, abs_mul, abs_of_pos hΩ0] at h
    refine le_of_mul_le_mul_right (h.trans (le_of_eq (by ring))) hΩ0
  have hes1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hes2 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have hEP : 0 ≤ E0 * P0 := by positivity
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact mul_nonneg (by positivity) (add_nonneg (by positivity) (by unfold om; positivity))
  have g1 : κ * (E0 * Real.exp (-s) * P0) ≤ ε / 4 * (E0 * P0) := by
    have h1 : E0 * Real.exp (-s) * P0 ≤ E0 * P0 := by nlinarith
    exact mul_le_mul (hκ1.trans (min_le_left _ _)) h1 (by positivity) (by positivity)
  have g2 : |E0 * Real.exp (-s) * P0 - E0 * P0| ≤ ε / 4 * (E0 * P0) := by
    have e : E0 * Real.exp (-s) * P0 - E0 * P0 = -((1 - Real.exp (-s)) * (E0 * P0)) := by ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hEP)]
    exact mul_le_mul_of_nonneg_right (by linarith) hEP
  refine (abs_sub_le _ (E0 * Real.exp (-s) * P0) _).trans ((add_le_add (h'.trans g1) g2).trans ?_)
  nlinarith

end

end HamiltonDecompositions.Crs
