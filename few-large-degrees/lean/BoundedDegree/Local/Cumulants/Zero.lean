module

public import BoundedDegree.Local.Cumulants.SValues

@[expose] public section

/-!
# Estimates of `S_0, …, S_4` at `0`
-/

namespace BoundedDegree.Local

open Finset Complex BoundedDegree.Cum BoundedDegree
open scoped Classical

noncomputable section

variable {N j a n r v Δ L : ℕ} {G : SimpleGraph (Fin N)} {K R : ℝ}

lemma norm_alt (τs : Fin n × Fin 2 → Fin v) :
    ‖∑ τ : Fin n → Bool, (-1 : ℂ) ^ ncst τ * (Nt N j τ τs : ℂ)‖
      = |∑ τ : Fin n → Bool, (-1 : ℝ) ^ ncst τ * Nt N j τ τs| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rfl

/-- `T = t + (T - t)`. -/
lemma Ev_split (x : ℂ) : Ev G j a n r v x
    = Tv j a N n r v x (fun τ s => (Nt N j τ s : ℂ))
      + Tv j a N n r v x (fun τ s => (NT G j n v τ s : ℂ) - (Nt N j τ s : ℂ)) := by
  unfold Ev
  rw [← Tv_sub]; ring

lemma norm_sub_ofReal (x y : ℝ) : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The error `T - t` of trees. -/
lemma tree_dev (h : Ctx Δ N j a G K R) (hn0 : 0 < n) (hn : n ≤ L) (hr : r ≤ 4) (hv : v ≤ 2 * n)
    (hvn : v = n + 1) :
    ‖Tv j a N n r v 0 (fun τ s => (NT G j n v τ s : ℂ) - (Nt N j τ s : ℂ))‖
      ≤ Wm K Δ L * (N * devL L N j G) := by
  refine Tv_le h hn hr hv h.zero_mem _ (mul_nonneg (Nat.cast_nonneg _) (devL_nonneg _ _ _ _))
    fun τ s hs b hk => ?_
  obtain ⟨_, hc, _, _, _⟩ := supp h hs hk hn0
  obtain ⟨hinj, _⟩ := tree_distinct hc hvn
  have hA : AdjInj τ s := fun x _ y _ hxy => hinj hxy
  have hz : (if n = v - 1 then 1 else 0) = 1 := if_pos (by omega)
  have := dev_supp (L := L) h hs hk hn0 hn (by
    rw [hz, apairs_card hA]; have := ncst_le τ; omega)
  rw [hz, pow_one] at this
  rwa [norm_sub_ofReal]

/-- The error `T - t` for `v ≤ n`, when the shape is admissible. -/
lemma low_dev (h : Ctx Δ N j a G K R) (hn0 : 0 < n) (hn : n ≤ L) (hr : r ≤ 1) (hvn : v ≤ n)
    {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v} (hs : Function.Surjective s)
    {b : Fin r → Fin v} (hk : kap (mu j a 0) (items τ s b) ≠ 0) :
    |NT G j n v τ s - Nt N j τ s| ≤ devL L N j G ∧ |Nt N j τ s| ≤ CL L / (j : ℝ) ^ (n - v) := by
  obtain ⟨hl, _, hv0, _, _⟩ := supp h hs hk hn0
  have had := r3 (mu_zero h.psi0_ne) h.mu1 hs hk hr hvn hn0
  have hz : (if n = v - 1 then 1 else 0) = 0 := if_neg (by omega)
  have := dev_supp (L := L) h hs hk hn0 hn (by rw [hz]; omega)
  rw [hz, pow_zero, one_mul] at this
  exact ⟨this, Nt_le h hl hvn had hn⟩

lemma inv_j (h : Ctx Δ N j a G K R) : (0 : ℝ) ≤ 1 / j ∧ (1 : ℝ) / j ≤ 1 ∧ (1 : ℝ) / N ≤ 1 / j := by
  have hj := h.jpos
  refine ⟨by positivity, ?_, one_div_le_one_div_of_le hj h.jleN⟩
  rw [div_le_one hj]
  exact_mod_cast (show 1 ≤ j by have := h.j4; omega)

/-! ## `S_0` -/

lemma term0 (h : Ctx Δ N j a G K R) (hn0 : 0 < n) (hn : n ≤ L) (hv : v ≤ 2 * n) :
    ‖Ev G j a n 0 v 0 - (Z0 N j a n v : ℂ)‖
      ≤ Wm K Δ L * (4 * CL L) * (devL L N j G + 1 / (j : ℝ) ^ 2) := by
  have hj := h.jpos
  have hN := h.Npos
  have hD : 0 ≤ devL L N j G := devL_nonneg _ _ _ _
  have hW : 0 ≤ Wm K Δ L := zero_le_one.trans (one_le_Wm h.hK)
  have hC := one_le_CL L
  have hC0 : 0 ≤ CL L := zero_le_one.trans hC
  set t : ℝ := 1 / (j : ℝ) ^ 2 with ht
  have t0 : 0 ≤ t := by positivity
  have fin : ∀ M : ℝ, M ≤ 4 * CL L * (devL L N j G + t) →
      Wm K Δ L * M ≤ Wm K Δ L * (4 * CL L) * (devL L N j G + t) := fun M hM => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hM hW
  have bnd1 : devL L N j G + CL L * t ≤ 4 * CL L * (devL L N j G + t) := by
    nlinarith [mul_nonneg hC0 t0, mul_nonneg (sub_nonneg.2 hC) hD]
  have rhs0 : 0 ≤ Wm K Δ L * (4 * CL L) * (devL L N j G + t) := by positivity
  rcases lt_trichotomy v n with hvn | hvn | hvn
  swap
  · -- v = n
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> subst hvn
      · rw [Ev_101 h]
        have : Z0 N j a 1 1 = -(m2 j) / 2 := by simp [Z0]
        rw [this, sub_self, norm_zero]; exact rhs0
      · rw [Ev_202 h]
        have : Z0 N j a 2 2 = -(m2 j) ^ 2 * (1 + 1 / N) / 2 := by simp [Z0]
        rw [this, sub_self, norm_zero]; exact rhs0
    have hZ : Z0 N j a n v = 0 := by
      unfold Z0
      iterate 5 rw [if_neg (by omega)]
    rw [hZ, Complex.ofReal_zero, sub_zero, Ev_split]
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖Tv j a N n 0 v 0 (fun τ s => (Nt N j τ s : ℂ))‖ ≤ Wm K Δ L * (CL L * t) := by
      refine indep_le h hn (by omega) hv _ (by positivity) fun τ s hs b hk => ?_
      subst hvn
      obtain ⟨_, hc, _, _, _⟩ := supp h hs hk hn0
      have e : b = Fin.elim0 := funext fun i => i.elim0
      rw [e] at hk
      obtain ⟨hinj, hd⟩ := cycle_distinct h.mu1 hs hc hk h3
      refine ⟨⟨hinj, hd⟩, ?_⟩
      rw [norm_alt]
      refine ((alt_le h s hinj hd hn0 hn).2.2 rfl h3).trans_eq ?_
      rw [ht]; ring
    have a2 : ‖Tv j a N n 0 v 0 (fun τ s => (NT G j n v τ s : ℂ) - (Nt N j τ s : ℂ))‖
        ≤ Wm K Δ L * devL L N j G := by
      refine Tv_le h hn (by omega) hv h.zero_mem _ hD fun τ s hs b hk => ?_
      rw [norm_sub_ofReal]
      exact (low_dev h hn0 hn (by omega) (by omega) hs hk).1
    refine (add_le_add a1 a2).trans ?_
    rw [← mul_add, add_comm]
    exact fin _ bnd1
  · -- v < n
    rcases Nat.lt_or_ge (v + 1) n with hlow | hlow
    · have hZ : Z0 N j a n v = 0 := by
        unfold Z0
        iterate 5 rw [if_neg (by omega)]
      rw [hZ, Complex.ofReal_zero, sub_zero]
      refine (Tv_le h hn (by omega) hv h.zero_mem _ (M := devL L N j G + CL L * t)
        (by positivity) fun τ s hs b hk => ?_).trans (fin _ bnd1)
      obtain ⟨h1, h2⟩ := low_dev h hn0 hn (by omega) (by omega : v ≤ n) hs hk
      rw [norm_NT]
      have h3 : CL L / (j : ℝ) ^ (n - v) ≤ CL L * t := by
        rw [ht, mul_one_div]
        refine div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_right₀ ?_ (by omega))
        exact_mod_cast (show 1 ≤ j by have := h.j4; omega)
      have h4 := abs_sub_abs_le_abs_sub (NT G j n v τ s) (Nt N j τ s)
      have h5 := le_abs_self (NT G j n v τ s)
      linarith
    · have hvn' : n = v + 1 := by omega
      set c : ℂ := (cf N n v : ℂ) with hc
      have e : Tv j a N n 0 v 0 (fun _ _ => c) = (Z0 N j a n v : ℂ) := by
        rcases Nat.eq_zero_or_pos v with hv0 | hv0
        · subst hv0
          have : n = 1 := by omega
          subst this
          have : shapes 1 0 = ∅ := by
            refine eq_empty_of_forall_notMem fun s _ => ?_
            exact (s (0, 0)).elim0
          have hZ : Z0 N j a 1 0 = 0 := by simp [Z0]
          rw [hZ, Complex.ofReal_zero]
          unfold Tv
          rw [sum_eq_zero fun τ _ => by rw [this, sum_empty], mul_zero]
        rw [Tv_const h.psi0_ne hn0]
        have hN1 : 2 ≤ N := by have := h.N5; omega
        rcases Nat.lt_or_ge n 5 with h5 | h5
        · have : (n = 2 ∧ v = 1) ∨ (n = 3 ∧ v = 2) ∨ (n = 4 ∧ v = 3) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [E21 (mu_zero h.psi0_ne), h.mu4, h.mu2, hc, cf_self_pred (by omega)]
            have : Z0 N j a 2 1 = (m4 j a - m2 j ^ 2) / (4 * N) := by simp [Z0]
            rw [this, Nat.factorial_one]
            push_cast; ring
          · rw [E32 (mu_zero h.psi0_ne) h.mu1, h.mu4, h.mu3, h.mu2, hc, cf_32 (by omega)]
            have : Z0 N j a 3 2 = ((N : ℝ) - 1) / N ^ 2
                * (16 * m3 j a ^ 2 + 24 * (m4 j a * m2 j - m2 j ^ 3)) / 16 := by simp [Z0]
            rw [this, show (2 : ℕ).factorial = 2 by rfl]
            push_cast; ring
          · rw [E43 (mu_zero h.psi0_ne), h.mu4, h.mu2, hc, cf_43 hN1]
            have : Z0 N j a 4 3 = 3 * (((N : ℝ) - 1) * (N - 2) / N ^ 3)
                * (m4 j a * m2 j ^ 2 - m2 j ^ 4) := by simp [Z0]
            rw [this, show (3 : ℕ).factorial = 6 by rfl]
            push_cast; ring
        · have hZ : Z0 N j a n v = 0 := by
            unfold Z0
            iterate 5 rw [if_neg (by omega)]
          rw [hZ, Emg_zero (mu_zero h.psi0_ne) hn0 hv0 (by omega), mul_zero, Complex.ofReal_zero]
      rw [← e]
      refine (Ev_near h hn (by omega) hv c (M := devL L N j G + CL L * t) (by positivity)
        fun τ s hs b hk => ?_).trans (fin _ bnd1)
      have hA := adjInj_of_kap h.mu1 hs hk (by omega)
      obtain ⟨hl, _, _, _, _⟩ := supp h hs hk hn0
      have h1 := (low_dev h hn0 hn (by omega) (by omega : v ≤ n) hs hk).1
      have h2 := Nt_near h hl hA hn
      have h3 : cf N n v * (CL L / j) ≤ CL L * t := by
        have h4 := cf_le (N := N) (n := n) (v := v) (by have := h.N5; omega) (by omega)
        rw [show n - v = 1 by omega, pow_one] at h4
        refine (mul_le_mul (h4.trans (inv_j h).2.2) le_rfl (by positivity) (by positivity)).trans
          (le_of_eq ?_)
        rw [ht]; ring
      rw [hc, norm_sub_ofReal]
      exact (abs_sub_le _ (Nt N j τ s) _).trans (add_le_add h1 (h2.trans h3))
  · -- v > n
    have hZ : Z0 N j a n v = 0 := by
      unfold Z0
      iterate 5 rw [if_neg (by omega)]
    rw [hZ, Complex.ofReal_zero, sub_zero, Ev_vanish h hn0 (Or.inr (by omega)), norm_zero]
    exact rhs0

lemma G0_est (Cm : ℝ) : ∃ B : ℝ, ∀ t x2 x3 x4 c2 c4 y3 y4 : ℝ, 0 ≤ t →
      Ap (1 + Cm) t x2 (-1) → Ap (2 + Cm) t x3 y3 → Ap (9 + Cm) t x4 y4 →
      Ap 1 t c2 1 → Ap 3 t c4 1 →
      |(-(x2 * x2) * (1 / 4) + (x4 - x2 * x2) * (1 / 8)
          + c2 * (16 * (x3 * x3) + 24 * (x4 * x2 - x2 * x2 * x2)) * (1 / 96)
          + c4 * (x4 * (x2 * x2) - x2 * x2 * (x2 * x2)) * (1 / 8))
        - (-(-1 * -1) * (1 / 4) + (y4 - -1 * -1) * (1 / 8)
          + 1 * (16 * (y3 * y3) + 24 * (y4 * -1 - -1 * -1 * -1)) * (1 / 96)
          + 1 * (y4 * (-1 * -1) - -1 * -1 * (-1 * -1)) * (1 / 8))| ≤ B * t := by
  refine ⟨?B, ?_⟩
  swap
  intro t x2 x3 x4 c2 c4 y3 y4 ht h2 h3 h4 hc2 hc4
  have q := h2.mul h2
  have neg : Ap (|(-1 : ℝ)| * 1) t (-1 * 1) (-1 * 1) := by
    rw [mul_one, mul_one]; exact Ap.const ht (-1)
  have e1 := (((Ap.const ht 0).sub q).mul (Ap.const ht (1 / 4))).add
    ((h4.sub q).mul (Ap.const ht (1 / 8)))
  have e2 := (hc2.mul (((Ap.const ht 16).mul (h3.mul h3)).add
    ((Ap.const ht 24).mul ((h4.mul h2).sub (q.mul h2))))).mul (Ap.const ht (1 / 96))
  have e3 := (hc4.mul ((h4.mul q).sub (q.mul q))).mul (Ap.const ht (1 / 8))
  have := ((e1.add e2).add e3).1
  simp only [zero_sub] at this
  exact this

set_option maxHeartbeats 1000000 in
lemma S0_est (Δ L : ℕ) (hL : 4 ≤ L) (K : ℝ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j a : ℕ) (G : SimpleGraph (Fin N)) (R : ℝ), Ctx Δ N j a G K R →
      ‖Sr L G j a 0 0 - ((1 / 4 + (-1 / 4 + 2 / (3 * a)) / N : ℝ) : ℂ)‖
        ≤ C * (devL L N j G + 1 / (j : ℝ) ^ 2) := by
  obtain ⟨Cm, hCm, hm⟩ := moment_est Δ
  obtain ⟨B, hB⟩ := G0_est Cm
  refine ⟨CT K Δ L + (|B| + 1), by have := CT_nonneg hK Δ L; positivity, fun N j a G R h => ?_⟩
  have hj := h.jpos
  have hN := h.Npos
  have hD : 0 ≤ devL L N j G := devL_nonneg _ _ _ _
  obtain ⟨t0, t1, tN⟩ := inv_j h
  set t : ℝ := 1 / (j : ℝ) with htt
  have ht2 : 1 / (j : ℝ) ^ 2 = t ^ 2 := by rw [htt, div_pow, one_pow]
  have hA1 : (1 : ℝ) ≤ a := by exact_mod_cast h.ha1
  obtain ⟨m2e, m3e, m4e⟩ := hm j a h.ha1 h.haΔ h.hj
  have hCt : Cm / (j : ℝ) = Cm * t := by rw [htt]; ring
  rw [hCt] at m2e m3e m4e
  have hCt1 : Cm * t ≤ Cm := mul_le_of_le_one_right (zero_le_one.trans hCm) t1
  -- approximations
  have near : ∀ (x x0 B b : ℝ), |x - x0| ≤ Cm * t → |x0| ≤ b → b + Cm ≤ B → Cm ≤ B → Ap B t x x0 := by
    intro x x0 B b h1 h2 h3 h4
    have h5 := abs_sub_abs_le_abs_sub x x0
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right h4 t0), by linarith,
      by have := zero_le_one.trans hCm; linarith⟩
  have h2 : Ap (1 + Cm) t (m2 j) (-1) := near _ _ _ 1 (by rwa [sub_neg_eq_add]) (by norm_num)
    le_rfl (by linarith)
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.2 hA1
  have h3 : Ap (2 + Cm) t (m3 j a) (2 / Real.sqrt a) := near _ _ _ 2 m3e (by
    rw [abs_of_nonneg (by positivity)]; exact div_le_self (by norm_num) hsa) le_rfl (by linarith)
  have h6a : 6 / (a : ℝ) ≤ 6 := div_le_self (by norm_num) hA1
  have h4 : Ap (9 + Cm) t (m4 j a) (3 - 6 / a) := near _ _ _ 9 m4e (by
    have : 0 ≤ 6 / (a : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith) le_rfl (by linarith)
  set c2 : ℝ := ((N : ℝ) - 1) / N with hc2d
  set c4 : ℝ := ((N : ℝ) - 1) * (N - 2) / N ^ 2 with hc4d
  have hN5 : (5 : ℝ) ≤ N := by exact_mod_cast h.N5
  have hc2 : Ap 1 t c2 1 := by
    have e : c2 - 1 = -(1 / N) := by rw [hc2d]; field_simp; ring
    refine ⟨?_, ?_, by simp⟩
    · rw [e, abs_neg, abs_of_nonneg (by positivity), one_mul]; exact tN
    · rw [hc2d, abs_of_nonneg (div_nonneg (by linarith) hN.le), div_le_one hN]; linarith
  have hc4 : Ap 3 t c4 1 := by
    have e : c4 - 1 = -((3 * N - 2) / N ^ 2) := by rw [hc4d]; field_simp; ring
    refine ⟨?_, ?_, by norm_num⟩
    · rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left tN (by norm_num : (0 : ℝ) ≤ 3))
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hN]
      nlinarith
    · rw [hc4d, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)),
        div_le_iff₀ (by positivity)]
      nlinarith
  have key := hB t _ _ _ _ _ _ _ t0 h2 h3 h4 hc2 hc4
  -- the value of the limit
  have hy : (2 / Real.sqrt a) * (2 / Real.sqrt a) = 4 / a := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; norm_num
  have hlim : (-(-1 * -1) * (1 / 4) + (3 - 6 / (a : ℝ) - -1 * -1) * (1 / 8)
      + 1 * (16 * (2 / Real.sqrt a * (2 / Real.sqrt a)) + 24 * ((3 - 6 / a) * -1 - -1 * -1 * -1))
        * (1 / 96)
      + 1 * ((3 - 6 / a) * (-1 * -1) - -1 * -1 * (-1 * -1)) * (1 / 8))
      = -1 / 4 + 2 / (3 * a) := by
    rw [hy]; field_simp; ring
  rw [hlim] at key
  -- the sum
  have hS : Sr L G j a 0 0 = ∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹
      * ∑ v ∈ range (2 * (k + 1) + 1), Ev G j a (k + 1) 0 v 0 := by
    simp only [Sr, Lg]
    rw [psi_zero h.ha1 h.two_a, Complex.log_one, mul_zero, zero_add]
  have herr := sum_err L (fun n v => Ev G j a n 0 v 0) (fun n v => (Z0 N j a n v : ℂ))
    (B := Wm K Δ L * (4 * CL L) * (devL L N j G + 1 / (j : ℝ) ^ 2)) (by
      have := one_le_Wm (Δ := Δ) (L := L) hK
      have := one_le_CL L
      have : 0 ≤ Wm K Δ L * (4 * CL L) := by positivity
      positivity) fun n v hn0 hn hv => term0 h hn0 hn hv
  have hmain : ∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹
        * ∑ v ∈ range (2 * (k + 1) + 1), (Z0 N j a (k + 1) v : ℂ)
      = ((-(m2 j) / 2 - m2 j ^ 2 * (1 + 1 / N) / 4 + (m4 j a - m2 j ^ 2) / (8 * N)
          + ((N : ℝ) - 1) / N ^ 2 * (16 * m3 j a ^ 2 + 24 * (m4 j a * m2 j - m2 j ^ 3)) / 96
          + ((N : ℝ) - 1) * (N - 2) / N ^ 3 * (m4 j a * m2 j ^ 2 - m2 j ^ 4) / 8 : ℝ) : ℂ) := by
    rw [sum_main hL (fun n v => (Z0 N j a n v : ℂ)) fun n v hn => by
      unfold Z0
      iterate 5 rw [if_neg (by omega)]
      simp]
    simp only [sum_range_succ, sum_range_zero, Z0]
    norm_num [Nat.factorial]
    ring
  rw [← hS, hmain] at herr
  set T : ℝ := -(m2 j) / 2 - m2 j ^ 2 * (1 + 1 / N) / 4 + (m4 j a - m2 j ^ 2) / (8 * N)
    + ((N : ℝ) - 1) / N ^ 2 * (16 * m3 j a ^ 2 + 24 * (m4 j a * m2 j - m2 j ^ 3)) / 96
    + ((N : ℝ) - 1) * (N - 2) / N ^ 3 * (m4 j a * m2 j ^ 2 - m2 j ^ 4) / 8 with hT
  have hT' : |T - (1 / 4 + (-1 / 4 + 2 / (3 * a)) / N)| ≤ (|B| + 1) * t ^ 2 := by
    set G' : ℝ := -(m2 j * m2 j) * (1 / 4) + (m4 j a - m2 j * m2 j) * (1 / 8)
        + c2 * (16 * (m3 j a * m3 j a) + 24 * (m4 j a * m2 j - m2 j * m2 j * m2 j)) * (1 / 96)
        + c4 * (m4 j a * (m2 j * m2 j) - m2 j * m2 j * (m2 j * m2 j)) * (1 / 8) with hG'
    have e : T - (1 / 4 + (-1 / 4 + 2 / (3 * a)) / N)
        = -(m2 j + 1) ^ 2 / 4 + (1 / N) * (G' - (-1 / 4 + 2 / (3 * a))) := by
      rw [hT, hG', hc2d, hc4d]; field_simp; ring
    have e1 : |m2 j + 1| ≤ 2 * t := by
      have hJ : (4 : ℝ) ≤ j := by exact_mod_cast h.j4
      have h1 : (0 : ℝ) < j - 1 := by linarith
      have : m2 j + 1 = -(1 / ((j : ℝ) - 1)) := by unfold m2; field_simp; ring
      rw [this, abs_neg, abs_of_pos (by positivity), htt, mul_one_div, div_le_div_iff₀ h1 hj]
      linarith
    have a1 : |-(m2 j + 1) ^ 2 / 4| ≤ t ^ 2 := by
      rw [abs_div, abs_neg, abs_pow, show |(4 : ℝ)| = 4 by norm_num]
      have := pow_le_pow_left₀ (abs_nonneg _) e1 2
      nlinarith
    have a2 : |(1 / N : ℝ) * (G' - (-1 / 4 + 2 / (3 * a)))| ≤ |B| * t ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N), pow_two,
        show |B| * (t * t) = t * (|B| * t) by ring]
      exact mul_le_mul tN (key.trans (mul_le_mul_of_nonneg_right (le_abs_self _) t0))
        (abs_nonneg _) t0
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq (by ring)))
  have htri := norm_sub_le_norm_sub_add_norm_sub (Sr L G j a 0 0) (T : ℂ)
    ((1 / 4 + (-1 / 4 + 2 / (3 * a)) / N : ℝ) : ℂ)
  rw [norm_sub_ofReal] at htri
  refine htri.trans ?_
  refine (add_le_add herr hT').trans ?_
  rw [ht2]
  have e : (L : ℝ) * (2 * L + 1) * (Wm K Δ L * (4 * CL L) * (devL L N j G + t ^ 2))
      = CT K Δ L * (devL L N j G + t ^ 2) := by unfold CT; ring
  rw [e, add_mul]
  have h9 : (|B| + 1) * t ^ 2 ≤ (|B| + 1) * (devL L N j G + t ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) (by positivity)
  linarith

end

end BoundedDegree.Local
