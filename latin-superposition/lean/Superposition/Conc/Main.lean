module

public import Superposition.Conc.Var

/-!
# Concentration of the conditional variance, conclusion
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-! ## The variance in `τ`, in mean over `U` and `σ` -/

theorem energy_tau : ∀ ε > 0, ∀ η > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ t : ℕ, t < n → (t : ℝ) ≤ (1 - ε) * n → ∀ σ : Perm (Fin n),
      av (fun U => av fun τ => (en a b U σ τ t - av fun τ => en a b U σ τ t) ^ 2) ≤ η * (n : ℝ) ^ 6 := by
  intro ε hε η hη
  obtain ⟨C, C0, n₁, E⟩ := extra_moment
  obtain ⟨D, D0, n₂, L⟩ := load_moment'
  obtain ⟨T, T0, Tr⟩ := tr3_mean
  set D' := 256 * D with hD'
  have D'0 : 0 ≤ D' := by positivity
  set A : ℝ := 16 * 48 ^ 2 / ε ^ 3 with hA
  have A0 : 0 < A := by positivity
  set θ : ℝ := η / (4 * A * (1 + D')) with hθ
  have θ0 : 0 < θ := by positivity
  set B : ℝ := A * (T / (2 * θ ^ 4)) + 4 * C / ε ^ 5 with hB
  have B0 : 0 ≤ B := by positivity
  refine ⟨max (max n₁ n₂) (max 30 ⌈2 * B / η⌉₊), fun n hn a b ha hb t ht htε σ => ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have h3 : 30 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h4 : 2 * B / η ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set N : ℝ := ((n - t : ℕ) : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Nat.sub_pos_of_lt ht
  have Nn : N ≤ n := by rw [hN]; exact_mod_cast Nat.sub_le n t
  have Nε : ε * n ≤ N := by rw [hN, Nat.cast_sub ht.le]; linarith
  obtain ⟨μ, hμ⟩ := L n h2 a b ha hb σ t ht
  set s : ℝ := θ * (n : ℝ) ^ 2 with hs
  have s0 : 0 < s := by positivity
  set I : Perm (Fin n) → ℝ := fun U => if s ^ 3 < tr3 a b U then 1 else 0 with hI
  have I0 : ∀ U, 0 ≤ I U := fun U => by simp only [hI]; split_ifs <;> norm_num
  -- moments of the energy
  have e2 : ∀ τ, av (fun U => en a b U σ τ t ^ 2) ≤ D' * (n : ℝ) ^ 6 := by
    intro τ
    refine (av_mono fun U => en_sq_le a b U σ τ ht μ).trans ?_
    rw [av_mul, av_sum]
    simp only [av_sum]
    have s1 : ∑ y ∈ unused σ t, ∑ v ∈ unused τ t, av (fun U => (load a b U σ τ t y v - μ) ^ 4) ≤
        N * (N * (D * (n : ℝ) ^ 2)) := by
      refine (sum_le_sum fun y hy => sum_le_sum fun v hv => hμ τ y hy v hv).trans (le_of_eq ?_)
      simp only [sum_const, nsmul_eq_mul, card_unused, hN]
    refine (mul_le_mul_of_nonneg_left s1 (by positivity)).trans ?_
    have N4 : N ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ N0.le Nn 4
    have := mul_le_mul_of_nonneg_left N4 (show 0 ≤ 256 * D * (n : ℝ) ^ 2 by positivity)
    rw [hD']
    linarith [show 256 * N ^ 2 * (N * (N * (D * (n : ℝ) ^ 2))) = 256 * D * (n : ℝ) ^ 2 * N ^ 4 by ring,
      show 256 * D * (n : ℝ) ^ 2 * (n : ℝ) ^ 4 = 256 * D * (n : ℝ) ^ 6 by ring]
  have P : av I ≤ T / (θ ^ 3 * n) := by
    have pt : ∀ U, I U ≤ 1 / s ^ 3 * tr3 a b U := by
      intro U
      simp only [hI]
      split_ifs with h
      · rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact h.le
      · exact mul_nonneg (by positivity) (tr3_nonneg a b U)
    refine (av_mono pt).trans ?_
    rw [av_mul]
    refine (mul_le_mul_of_nonneg_left (Tr n h3 a b ha hb) (by positivity)).trans (le_of_eq ?_)
    rw [hs]; field_simp
  -- `(s + n² I) en` in mean
  have key : ∀ τ, av (fun U => (s + (n : ℝ) ^ 2 * I U) * en a b U σ τ t) ≤
      (n : ℝ) ^ 5 * (θ * (1 + D') + T / (2 * θ ^ 4 * n)) := by
    intro τ
    have pt : ∀ U, (s + (n : ℝ) ^ 2 * I U) * en a b U σ τ t ≤ (θ * (n : ℝ) ^ 5 / 2 + θ / (2 * n) * en a b U σ τ t ^ 2) +
        ((n : ℝ) ^ 5 / (2 * θ) * I U + θ / (2 * n) * en a b U σ τ t ^ 2) := by
      intro U
      set x := en a b U σ τ t
      have x1 : s * x ≤ θ * (n : ℝ) ^ 5 / 2 + θ / (2 * n) * x ^ 2 := by
        have : θ * (n : ℝ) ^ 5 / 2 + θ / (2 * n) * x ^ 2 - s * x = θ / (2 * n) * ((n : ℝ) ^ 3 - x) ^ 2 := by
          rw [hs]; field_simp; ring
        have q : 0 ≤ θ / (2 * n) * ((n : ℝ) ^ 3 - x) ^ 2 := by positivity
        linarith
      have x2 : (n : ℝ) ^ 2 * I U * x ≤ (n : ℝ) ^ 5 / (2 * θ) * I U + θ / (2 * n) * x ^ 2 := by
        simp only [hI]
        split_ifs
        · have : (n : ℝ) ^ 5 / (2 * θ) * 1 + θ / (2 * n) * x ^ 2 - (n : ℝ) ^ 2 * 1 * x =
              θ / (2 * n) * ((n : ℝ) ^ 3 / θ - x) ^ 2 := by field_simp; ring
          have q : 0 ≤ θ / (2 * n) * ((n : ℝ) ^ 3 / θ - x) ^ 2 := by positivity
          linarith
        · rw [mul_zero, zero_mul, mul_zero, zero_add]; positivity
      linarith [show (s + (n : ℝ) ^ 2 * I U) * x = s * x + (n : ℝ) ^ 2 * I U * x by ring]
    refine (av_mono pt).trans ?_
    rw [av_add, av_add, av_add, av_const, av_mul, av_mul]
    have q1 := mul_le_mul_of_nonneg_left (e2 τ) (show 0 ≤ θ / (2 * n) by positivity)
    have q2 := mul_le_mul_of_nonneg_left P (show 0 ≤ (n : ℝ) ^ 5 / (2 * θ) by positivity)
    have x1 : θ / (2 * n) * (D' * (n : ℝ) ^ 6) = θ * D' * (n : ℝ) ^ 5 / 2 := by field_simp
    have x2 : (n : ℝ) ^ 5 / (2 * θ) * (T / (θ ^ 3 * n)) = (n : ℝ) ^ 5 * (T / (2 * θ ^ 4 * n)) := by field_simp
    rw [x1] at q1; rw [x2] at q2
    have x3 : 0 ≤ θ * (n : ℝ) ^ 5 := by positivity
    linarith [show (n : ℝ) ^ 5 * (θ * (1 + D') + T / (2 * θ ^ 4 * n)) =
      θ * (n : ℝ) ^ 5 + θ * D' * (n : ℝ) ^ 5 + (n : ℝ) ^ 5 * (T / (2 * θ ^ 4 * n)) by ring]
  -- the bound for each `U`
  set K : ℝ := 48 * (n : ℝ) ^ 2 / N with hK
  refine (av_mono fun U => var_tau (a := a) hb U σ ht s0.le).trans ?_
  have sw : ∀ F : Perm (Fin n) → Perm (Fin n) → ℝ, av (fun U => av fun τ => F U τ) = av fun τ => av fun U => F U τ :=
    fun F => av_comm F
  have m1 : av (fun U => (s + (n : ℝ) ^ 2 * I U) * av fun τ => en a b U σ τ t) ≤
      (n : ℝ) ^ 5 * (θ * (1 + D') + T / (2 * θ ^ 4 * n)) := by
    simp only [← av_mul]
    rw [sw]
    exact (av_mono key).trans_eq (av_const _)
  have m2 : ∑ i, ∑ j, av (fun U => av fun τ => extra a b U σ τ t i j ^ 2) ≤
      (n : ℝ) * (n * (C * ((n : ℝ) / N) ^ 4 * (n : ℝ) ^ 4)) := by
    have each : ∀ i j : Fin n, av (fun U => av fun τ => extra a b U σ τ t i j ^ 2) ≤
        C * ((n : ℝ) / N) ^ 4 * (n : ℝ) ^ 4 := by
      intro i j
      rw [sw]
      exact (av_mono fun τ => E n h1 a b ha hb σ τ t ht i j).trans_eq (av_const _)
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => each i j).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have split : av (fun U => 1 / N * (16 * (K ^ 2 * ((s + (n : ℝ) ^ 2 * I U) * av fun τ => en a b U σ τ t)) +
      4 * ∑ i, ∑ j, av fun τ => extra a b U σ τ t i j ^ 2)) =
      1 / N * (16 * (K ^ 2 * av fun U => (s + (n : ℝ) ^ 2 * I U) * av fun τ => en a b U σ τ t) +
        4 * ∑ i, ∑ j, av fun U => av fun τ => extra a b U σ τ t i j ^ 2) := by
    rw [av_mul, av_add, av_mul, av_mul, av_mul, av_sum]
    simp only [av_sum]
  change av (fun U => 1 / N * (16 * (K ^ 2 * ((s + (n : ℝ) ^ 2 * I U) * av fun τ => en a b U σ τ t)) +
      4 * ∑ i, ∑ j, av fun τ => extra a b U σ τ t i j ^ 2)) ≤ _
  rw [split]
  -- constants
  have N3 : ε ^ 3 * (n : ℝ) ^ 3 ≤ N ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) Nε 3
  have N5 : ε ^ 5 * (n : ℝ) ^ 5 ≤ N ^ 5 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) Nε 5
  have c1 : 1 / N * (16 * K ^ 2) ≤ A * n := by
    have : 1 / N * (16 * K ^ 2) = 16 * 48 ^ 2 * (n : ℝ) ^ 4 / N ^ 3 := by rw [hK]; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left N3 (show 0 ≤ A * n by positivity)
    have x : A * n * (ε ^ 3 * (n : ℝ) ^ 3) = 16 * 48 ^ 2 * (n : ℝ) ^ 4 := by rw [hA]; field_simp
    linarith
  have c2 : 1 / N * (4 * ((n : ℝ) * (n * (C * ((n : ℝ) / N) ^ 4 * (n : ℝ) ^ 4)))) ≤ 4 * C / ε ^ 5 * (n : ℝ) ^ 5 := by
    have : 1 / N * (4 * ((n : ℝ) * (n * (C * ((n : ℝ) / N) ^ 4 * (n : ℝ) ^ 4)))) = 4 * C * (n : ℝ) ^ 10 / N ^ 5 := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left N5 (show 0 ≤ 4 * C / ε ^ 5 * (n : ℝ) ^ 5 by positivity)
    have x : 4 * C / ε ^ 5 * (n : ℝ) ^ 5 * (ε ^ 5 * (n : ℝ) ^ 5) = 4 * C * (n : ℝ) ^ 10 := by field_simp
    linarith
  have r0 : 0 ≤ (n : ℝ) ^ 5 * (θ * (1 + D') + T / (2 * θ ^ 4 * n)) := by positivity
  have t1 : 1 / N * (16 * (K ^ 2 * av fun U => (s + (n : ℝ) ^ 2 * I U) * av fun τ => en a b U σ τ t)) ≤
      A * n * ((n : ℝ) ^ 5 * (θ * (1 + D') + T / (2 * θ ^ 4 * n))) := by
    have := mul_le_mul_of_nonneg_left m1 (show 0 ≤ 1 / N * (16 * K ^ 2) by positivity)
    have := mul_le_mul_of_nonneg_right c1 r0
    linarith [show 1 / N * (16 * (K ^ 2 * av fun U => (s + (n : ℝ) ^ 2 * I U) * av fun τ => en a b U σ τ t)) =
      1 / N * (16 * K ^ 2) * av fun U => (s + (n : ℝ) ^ 2 * I U) * av fun τ => en a b U σ τ t by ring]
  have t2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m2 (show (0 : ℝ) ≤ 4 by norm_num))
    (show 0 ≤ 1 / N by positivity)
  have fin1 : A * n * ((n : ℝ) ^ 5 * (θ * (1 + D') + T / (2 * θ ^ 4 * n))) =
      η / 4 * (n : ℝ) ^ 6 + A * (T / (2 * θ ^ 4)) * (n : ℝ) ^ 5 := by
    have : A * (θ * (1 + D')) = η / 4 := by rw [hθ]; field_simp
    calc _ = A * (θ * (1 + D')) * (n : ℝ) ^ 6 + A * n * ((n : ℝ) ^ 5 * (T / (2 * θ ^ 4 * n))) := by ring
      _ = _ := by rw [this]; field_simp
  have fin2 : B * (n : ℝ) ^ 5 ≤ η / 2 * (n : ℝ) ^ 6 := by
    have h : 2 * B ≤ n * η := by rwa [div_le_iff₀ hη] at h4
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ) ^ 5 / 2 by positivity)
    linarith [show 2 * B * ((n : ℝ) ^ 5 / 2) = B * (n : ℝ) ^ 5 by ring,
      show (n : ℝ) * η * ((n : ℝ) ^ 5 / 2) = η / 2 * (n : ℝ) ^ 6 by ring]
  have fin3 : B * (n : ℝ) ^ 5 = A * (T / (2 * θ ^ 4)) * (n : ℝ) ^ 5 + 4 * C / ε ^ 5 * (n : ℝ) ^ 5 := by rw [hB]; ring
  have fin4 : 0 ≤ η * (n : ℝ) ^ 6 := by positivity
  rw [mul_add]
  linarith

/-! ## Exchange of the columns and of the values -/

theorem tg_symm (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) (c i : Fin n) :
    tg b a U⁻¹ (i, c) = (tg a b U (c, i))⁻¹ := by unfold tg; simp only [mul_inv_rev, inv_inv]; rw [mul_assoc]

theorem load_symm (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (y v : Fin n) :
    load b a U⁻¹ τ σ t v y = load a b U σ τ t y v := by
  unfold load
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ ?_
  rintro ⟨i, c⟩
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  set P := tg a b U (c, i) with hP
  have e : tg b a U⁻¹ (i, c) = P⁻¹ := tg_symm a b U c i
  have h1 : (tg b a U⁻¹ (i, c)) v = y ↔ P y = v := by rw [e, Perm.inv_eq_iff_eq, eq_comm]
  have h2 : Alive b a U⁻¹ τ σ t (i, c) ↔ Alive a b U σ τ t (c, i) := by
    unfold Alive
    refine forall_congr' fun j => forall_congr' fun _ => not_congr ?_
    rw [e, Perm.inv_eq_iff_eq, eq_comm]
  have h3 : cells b a U⁻¹ τ σ t (i, c) = cells a b U σ τ t (c, i) := by
    unfold cells
    rw [e, ← hP, card_symm P]
    rfl
  rw [h3]
  exact if_congr h1 (if_congr h2 rfl rfl) rfl

theorem en_symm (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) : en b a U⁻¹ τ σ t = en a b U σ τ t := by
  have h : ∀ y v, dcl b a U⁻¹ τ σ t v y = dcl a b U σ τ t y v := by
    intro y v
    have r1 : rowm b a U⁻¹ τ σ t v = colm a b U σ τ t v := by unfold rowm colm; simp only [load_symm]
    have r2 : colm b a U⁻¹ τ σ t y = rowm a b U σ τ t y := by unfold rowm colm; simp only [load_symm]
    have r3 : totm b a U⁻¹ τ σ t = totm a b U σ τ t := by unfold totm; simp only [load_symm]; rw [sum_comm]
    unfold dcl
    rw [r1, r2, r3, load_symm]
    refine if_congr and_comm ?_ rfl
    ring
  unfold en
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by rw [h]

theorem av_inv (f : Perm (Fin n) → ℝ) : av (fun U => f U⁻¹) = av f := by
  unfold av; congr 1; exact Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl

/-- Jensen. -/
theorem sq_av_le (f : Perm (Fin n) → ℝ) : av f ^ 2 ≤ av fun σ => f σ ^ 2 := by
  have h : 0 ≤ av fun σ => (f σ - av f) ^ 2 := av_nonneg fun _ => sq_nonneg _
  have e : (fun σ => (f σ - av f) ^ 2) = fun σ => f σ ^ 2 - (2 * av f * f σ - av f ^ 2) := by funext σ; ring
  rw [e, av_sub, av_sub, av_mul, av_const] at h
  linarith [show 2 * av f * av f = 2 * av f ^ 2 by ring]

/-- The variance of a function of two independent permutations. -/
theorem var_split (F : Perm (Fin n) → Perm (Fin n) → ℝ) : av2 (fun σ τ => (F σ τ - av2 F) ^ 2) ≤
    2 * av2 (fun σ τ => (F σ τ - av fun τ => F σ τ) ^ 2) +
      2 * av fun τ => av fun σ => (F σ τ - av fun σ => F σ τ) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : Perm (Fin n) → ℝ, m = fun σ => av fun τ => F σ τ := ⟨_, rfl⟩
  have m1 : ∀ σ, m σ = av fun τ => F σ τ := fun σ => by rw [hm]
  have m2 : av2 F = av m := by rw [hm]; rfl
  have s : ∀ σ τ, (F σ τ - av m) ^ 2 ≤ 2 * (F σ τ - m σ) ^ 2 + 2 * (m σ - av m) ^ 2 := fun σ τ => by
    nlinarith [sq_nonneg (F σ τ - m σ - (m σ - av m))]
  rw [m2]
  simp only [← m1]
  refine (av2_mono s).trans ?_
  rw [av2_add, av2_mul, av2_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have e : av2 (fun σ _ => (m σ - av m) ^ 2) = av fun σ => (m σ - av m) ^ 2 := by unfold av2; simp only [av_const]
  have c := av_comm fun τ σ => (F σ τ - av fun σ => F σ τ) ^ 2
  rw [e, c]
  refine av_mono fun σ => ?_
  have k1 : av (fun τ => F σ τ - av fun σ => F σ τ) = av (fun τ => F σ τ) - av fun τ => av fun σ => F σ τ := av_sub _ _
  have k2 : av m = av fun τ => av fun σ => F σ τ := by rw [hm]; exact av_comm F
  have q : m σ - av m = av fun τ => F σ τ - av fun σ => F σ τ := by rw [k1, k2, m1]
  rw [q]
  exact sq_av_le _

/-- **The variance of the energy** in `(σ, τ)`, in mean over `U`. -/
theorem energy_var : ∀ ε > 0, ∀ η > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ t : ℕ, t < n → (t : ℝ) ≤ (1 - ε) * n →
      av (fun U => av2 fun σ τ => (en a b U σ τ t - av2 fun σ τ => en a b U σ τ t) ^ 2) ≤ η * (n : ℝ) ^ 6 := by
  intro ε hε η hη
  obtain ⟨n₀, h⟩ := energy_tau ε hε (η / 4) (by positivity)
  refine ⟨n₀, fun n hn a b ha hb t ht htε => ?_⟩
  -- the two directions
  have d1 : av (fun U => av2 fun σ τ => (en a b U σ τ t - av fun τ => en a b U σ τ t) ^ 2) ≤ η / 4 * (n : ℝ) ^ 6 := by
    unfold av2
    rw [av_comm]
    exact (av_mono fun σ => h n hn a b ha hb t ht htε σ).trans_eq (av_const _)
  have d2 : av (fun U => av fun τ => av fun σ => (en a b U σ τ t - av fun σ => en a b U σ τ t) ^ 2) ≤
      η / 4 * (n : ℝ) ^ 6 := by
    rw [av_comm]
    refine (av_mono fun τ => ?_).trans_eq (av_const _)
    have k := h n hn b a hb ha t ht htε τ
    rw [← av_inv] at k
    simp only [en_symm] at k
    exact k
  have pt : ∀ U : Perm (Fin n), av2 (fun σ τ => (en a b U σ τ t - av2 fun σ τ => en a b U σ τ t) ^ 2) ≤
      2 * av2 (fun σ τ => (en a b U σ τ t - av fun τ => en a b U σ τ t) ^ 2) +
        2 * av fun τ => av fun σ => (en a b U σ τ t - av fun σ => en a b U σ τ t) ^ 2 := by
    exact fun U => var_split fun σ τ => en a b U σ τ t
  refine (av_mono pt).trans ?_
  rw [av_add, av_mul, av_mul]
  linarith

end Superposition
