module

public import BoundedDegree.Local.Cumulants.Zero

@[expose] public section

/-!
# Estimates of `S_1, …, S_4` at `0`
-/

namespace BoundedDegree.Local

open Finset Complex BoundedDegree.Cum BoundedDegree
open scoped Classical

noncomputable section

variable {N j a n r v Δ L : ℕ} {G : SimpleGraph (Fin N)} {K R : ℝ}

/-- Moments near their limits, packaged. -/
lemma Ctx.ap (h : Ctx Δ N j a G K R) {Cm : ℝ} (hCm : 1 ≤ Cm) (m2e : |m2 j + 1| ≤ Cm / j)
    (m3e : |m3 j a - 2 / Real.sqrt a| ≤ Cm / j) (m4e : |m4 j a - (3 - 6 / a)| ≤ Cm / j) :
    Ap (1 + Cm) (1 / j) (m2 j) (-1) ∧ Ap (2 + Cm) (1 / j) (m3 j a) (2 / Real.sqrt a)
      ∧ Ap (9 + Cm) (1 / j) (m4 j a) (3 - 6 / a) := by
  obtain ⟨t0, t1, _⟩ := inv_j h
  set t : ℝ := 1 / (j : ℝ) with htt
  have hA1 : (1 : ℝ) ≤ a := by exact_mod_cast h.ha1
  have hCt : Cm / (j : ℝ) = Cm * t := by rw [htt]; ring
  rw [hCt] at m2e m3e m4e
  have hCt1 : Cm * t ≤ Cm := mul_le_of_le_one_right (zero_le_one.trans hCm) t1
  have near : ∀ (x x0 B b : ℝ), |x - x0| ≤ Cm * t → |x0| ≤ b → b + Cm ≤ B → Cm ≤ B → Ap B t x x0 := by
    intro x x0 B b h1 h2 h3 h4
    have h5 := abs_sub_abs_le_abs_sub x x0
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right h4 t0), by linarith,
      by have := zero_le_one.trans hCm; linarith⟩
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.2 hA1
  have h6a : 6 / (a : ℝ) ≤ 6 := div_le_self (by norm_num) hA1
  refine ⟨near _ _ _ 1 (by rwa [sub_neg_eq_add]) (by norm_num) le_rfl (by linarith),
    near _ _ _ 2 m3e (by
      rw [abs_of_nonneg (by positivity)]; exact div_le_self (by norm_num) hsa) le_rfl (by linarith),
    near _ _ _ 9 m4e (by
      have : 0 ≤ 6 / (a : ℝ) := by positivity
      rw [abs_le]; constructor <;> linarith) le_rfl (by linarith)⟩

/-! ## `S_1` -/

def Z1 (N j a : ℕ) (n v : ℕ) : ℝ :=
  if n = 1 ∧ v = 1 then -(m3 j a) / 2
  else if n = 2 ∧ v = 2 then -(cf N 2 2) * (m2 j * m3 j a)
  else 0

lemma term1 (h : Ctx Δ N j a G K R) (hn0 : 0 < n) (hn : n ≤ L) (hv : v ≤ 2 * n) :
    ‖Ev G j a n 1 v 0 - (Z1 N j a n v : ℂ)‖
      ≤ Wm K Δ L * (2 * CL L) * (devL L N j G + 1 / (j : ℝ)) := by
  have hj := h.jpos
  have hD : 0 ≤ devL L N j G := devL_nonneg _ _ _ _
  have hW : 0 ≤ Wm K Δ L := zero_le_one.trans (one_le_Wm h.hK)
  have hC := one_le_CL L
  have hC0 : 0 ≤ CL L := zero_le_one.trans hC
  obtain ⟨t0, t1, _⟩ := inv_j h
  set t : ℝ := 1 / (j : ℝ) with ht
  have fin : Wm K Δ L * (devL L N j G + CL L * t)
      ≤ Wm K Δ L * (2 * CL L) * (devL L N j G + t) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hW
    nlinarith [mul_nonneg hC0 t0, mul_nonneg (sub_nonneg.2 hC) hD]
  have hCt : CL L / j = CL L * t := by rw [ht]; ring
  have rhs0 : 0 ≤ Wm K Δ L * (2 * CL L) * (devL L N j G + t) := by positivity
  rcases lt_trichotomy v n with hvn | hvn | hvn
  · have hZ : Z1 N j a n v = 0 := by
      unfold Z1
      iterate 2 rw [if_neg (by omega)]
    rw [hZ, Complex.ofReal_zero, sub_zero]
    refine (Tv_le h hn (by omega) hv h.zero_mem _ (M := devL L N j G + CL L * t)
      (by positivity) fun τ s hs b hk => ?_).trans fin
    obtain ⟨h1, h2⟩ := low_dev h hn0 hn le_rfl (by omega : v ≤ n) hs hk
    rw [norm_NT]
    have h3 : CL L / (j : ℝ) ^ (n - v) ≤ CL L * t := by
      rw [← hCt]
      refine div_le_div_of_nonneg_left hC0 hj (le_self_pow₀ ?_ (by omega))
      exact_mod_cast (show 1 ≤ j by have := h.j4; omega)
    have h4 := abs_sub_abs_le_abs_sub (NT G j n v τ s) (Nt N j τ s)
    have h5 := le_abs_self (NT G j n v τ s)
    linarith
  · subst hvn
    have e : Tv j a N v 1 v 0 (fun _ _ => (cf N v v : ℂ)) = (Z1 N j a v v : ℂ) := by
      rcases Nat.lt_or_ge v 3 with h3 | h3
      · have : v = 1 ∨ v = 2 := by omega
        rcases this with rfl | rfl
        · have hc : cf N 1 1 = 1 := by
            unfold cf
            have : (N : ℝ) ≠ 0 := h.Npos.ne'
            rw [Nat.descFactorial_one, pow_one, div_self this]
          rw [(cyc1 h _).1, hc]
          congr 1
          simp [Z1]; ring
        · rw [(cyc2 h _).1]
          congr 1
      · have hZ : Z1 N j a v v = 0 := by
          unfold Z1
          iterate 2 rw [if_neg (by omega)]
        rw [(tv_derivs_zero h hn0 hn0 (by omega) _).2.1, hZ, Complex.ofReal_zero]
    rw [← e]
    refine (Ev_near h hn (by omega) hv _ (M := devL L N j G + CL L * t) (by positivity)
      fun τ s hs b hk => ?_).trans fin
    rw [← hCt]
    exact NT_cycle h hn0 hn (by omega) hs hk
  · have hZ : Z1 N j a n v = 0 := by
      unfold Z1
      iterate 2 rw [if_neg (by omega)]
    rw [hZ, Complex.ofReal_zero, sub_zero, Ev_vanish h hn0 (Or.inr (by omega)), norm_zero]
    exact rhs0

lemma Z1_est (Cm : ℝ) : ∃ B : ℝ, ∀ t x2 x3 c y3 : ℝ, 0 ≤ t →
    Ap (1 + Cm) t x2 (-1) → Ap (2 + Cm) t x3 y3 → Ap 1 t c 1 →
    |-x3 / 2 + -c * (x2 * x3) / 2| ≤ B * t := by
  refine ⟨?B, ?_⟩
  swap
  intro t x2 x3 c y3 ht h2 h3 hc
  have e := (h3.mul ((Ap.const ht 1).add (hc.mul h2))).mul (Ap.const ht (-(1 / 2)))
  have := e.1
  have z : y3 * (1 + 1 * -1) * -(1 / 2) = 0 := by ring
  rw [z, sub_zero] at this
  have e2 : -x3 / 2 + -c * (x2 * x3) / 2 = x3 * (1 + c * x2) * -(1 / 2) := by ring
  rw [e2]
  exact this

lemma ap_c2 (h : Ctx Δ N j a G K R) : Ap 1 (1 / j) (cf N 2 2) 1 := by
  obtain ⟨_, _, tN⟩ := inv_j h
  have hN := h.Npos
  have hN5 : (5 : ℝ) ≤ N := by exact_mod_cast h.N5
  have ec : cf N 2 2 = ((N : ℝ) - 1) / N := by
    unfold cf
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
      Nat.cast_sub (by have := h.N5; omega)]
    push_cast
    field_simp
  have e : cf N 2 2 - 1 = -(1 / N) := by rw [ec]; field_simp; ring
  refine ⟨?_, ?_, by simp⟩
  · rw [e, abs_neg, abs_of_nonneg (by positivity), one_mul]; exact tN
  · rw [ec, abs_of_nonneg (div_nonneg (by linarith) hN.le), div_le_one hN]; linarith

lemma Sr_eq (h : Ctx Δ N j a G K R) (r : ℕ) : Sr L G j a r 0 = N * Lg j a r 0
    + ∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹ * ∑ v ∈ range (2 * (k + 1) + 1), Ev G j a (k + 1) r v 0 :=
  rfl

lemma Lg1 (h : Ctx Δ N j a G K R) : Lg j a 1 0 = 0 := h.mu1
lemma Lg2 (h : Ctx Δ N j a G K R) : Lg j a 2 0 = (m2 j : ℂ) := by
  change mu j a 0 2 - mu j a 0 1 ^ 2 = _
  rw [h.mu1, h.mu2]; ring
lemma Lg3 (h : Ctx Δ N j a G K R) : Lg j a 3 0 = (m3 j a : ℂ) := by
  change mu j a 0 3 - 3 * mu j a 0 1 * mu j a 0 2 + 2 * mu j a 0 1 ^ 3 = _
  rw [h.mu1, h.mu3]; ring
lemma Lg4 (h : Ctx Δ N j a G K R) : Lg j a 4 0 = ((m4 j a - 3 * m2 j ^ 2 : ℝ) : ℂ) := by
  change mu j a 0 4 - 4 * mu j a 0 1 * mu j a 0 3 - 3 * mu j a 0 2 ^ 2
      + 12 * mu j a 0 1 ^ 2 * mu j a 0 2 - 6 * mu j a 0 1 ^ 4 = _
  rw [h.mu1, h.mu2, h.mu4]; push_cast; ring

lemma S1_est (Δ L : ℕ) (hL : 4 ≤ L) (K : ℝ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j a : ℕ) (G : SimpleGraph (Fin N)) (R : ℝ), Ctx Δ N j a G K R →
      ‖Sr L G j a 1 0‖ ≤ C * (devL L N j G + 1 / (j : ℝ)) := by
  obtain ⟨Cm, hCm, hm⟩ := moment_est Δ
  obtain ⟨B, hB⟩ := Z1_est Cm
  have hC0 : 0 ≤ (L : ℝ) * (2 * L + 1) * (Wm K Δ L * (2 * CL L)) := by
    have := one_le_Wm (Δ := Δ) (L := L) hK
    have := one_le_CL L
    have : 0 ≤ Wm K Δ L * (2 * CL L) := by positivity
    positivity
  refine ⟨L * (2 * L + 1) * (Wm K Δ L * (2 * CL L)) + |B|, by positivity, fun N j a G R h => ?_⟩
  have hD : 0 ≤ devL L N j G := devL_nonneg _ _ _ _
  obtain ⟨t0, t1, _⟩ := inv_j h
  obtain ⟨m2e, m3e, m4e⟩ := hm j a h.ha1 h.haΔ h.hj
  obtain ⟨h2, h3, _⟩ := h.ap hCm m2e m3e m4e
  have key := hB _ _ _ _ _ t0 h2 h3 (ap_c2 h)
  have herr := sum_err L (fun n v => Ev G j a n 1 v 0) (fun n v => (Z1 N j a n v : ℂ))
    (B := Wm K Δ L * (2 * CL L) * (devL L N j G + 1 / (j : ℝ))) (by
      have := one_le_Wm (Δ := Δ) (L := L) hK
      have := one_le_CL L
      have : 0 ≤ Wm K Δ L * (2 * CL L) := by positivity
      positivity) fun n v hn0 hn hv => term1 h hn0 hn hv
  have hmain : ∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹
        * ∑ v ∈ range (2 * (k + 1) + 1), (Z1 N j a (k + 1) v : ℂ)
      = ((-(m3 j a) / 2 + -(cf N 2 2) * (m2 j * m3 j a) / 2 : ℝ) : ℂ) := by
    rw [sum_main hL (fun n v => (Z1 N j a n v : ℂ)) fun n v hn => by
      unfold Z1
      iterate 2 rw [if_neg (by omega)]
      simp]
    simp only [sum_range_succ, sum_range_zero, Z1]
    norm_num [Nat.factorial]
    ring
  rw [Sr_eq h, Lg1 h, mul_zero, zero_add]
  rw [hmain] at herr
  refine (norm_le_norm_sub_add _
    ((-(m3 j a) / 2 + -(cf N 2 2) * (m2 j * m3 j a) / 2 : ℝ) : ℂ)).trans ?_
  have h8 : ‖((-(m3 j a) / 2 + -(cf N 2 2) * (m2 j * m3 j a) / 2 : ℝ) : ℂ)‖ ≤ B * (1 / (j : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact key
  refine (add_le_add herr h8).trans ?_
  have h9 : B * (1 / (j : ℝ)) ≤ |B| * (devL L N j G + 1 / (j : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) t0).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) (abs_nonneg _))
  have e : (L : ℝ) * (2 * L + 1) * (Wm K Δ L * (2 * CL L) * (devL L N j G + 1 / (j : ℝ)))
      = (L : ℝ) * (2 * L + 1) * (Wm K Δ L * (2 * CL L)) * (devL L N j G + 1 / (j : ℝ)) := by ring
  rw [e, add_mul]
  linarith

/-! ## `S_2` -/

/-- `(N)_3 N^{-2} (D^{-2} - δ (N/D)^2)`. -/
def A2 (N j : ℕ) : ℝ := (N.descFactorial 3 : ℝ) / (N : ℝ) ^ 2
  * ((1 / ((N - 1 : ℕ) : ℝ)) ^ 2
    - (1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)) * ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 2)

def Z2 (N j a : ℕ) (n v : ℕ) : ℝ :=
  if n = 1 ∧ v = 1 then -(m4 j a - m2 j ^ 2) / 2
  else if n = 2 ∧ v = 2 then -(cf N 2 2) * (m3 j a ^ 2 + m2 j * (m4 j a - m2 j ^ 2))
  else if n = 1 ∧ v = 2 then m2 j ^ 2
  else if n = 2 ∧ v = 3 then 2 * m2 j ^ 3 * A2 N j
  else 0

/-- The exact value of the trees with `n = 1, 2`. -/
lemma tree12 (h : Ctx Δ N j a G K R) (hn : n = 1 ∨ n = 2) :
    Tv j a N n 2 (n + 1) 0 (fun τ s => (Nt N j τ s : ℂ)) = (Z2 N j a n (n + 1) : ℂ) := by
  have hN2 : 2 ≤ N := by have := h.N5; omega
  have hj0 : 0 < j := by have := h.j4; omega
  have hD : ((N - 1 : ℕ) : ℝ) = N - 1 := h.D_eq
  rcases hn with rfl | rfl
  · have hA : ∀ s : Fin 1 × Fin 2 → Fin (1 + 1), Function.Surjective s → TreeS s →
        Conn (fun i => s (i, 0)) (fun i => s (i, 1))
          ∧ ∑ τ : Fin 1 → Bool, (-1 : ℝ) ^ ncst τ * Nt N j τ s = 1 := by
      intro s hs ht
      have hinj : Function.Injective (qof s) := fun i k hik => ht.1 i k hik
      refine ⟨fun P hP hne w => ?_, ?_⟩
      · have hne01 : s (0, 0) ≠ s (0, 1) := fun e => ht.2 0 (Sym2.mk_isDiag_iff.2 e)
        have all : ∀ u, P u ↔ P (s (0, 0)) := by
          intro u
          have : u = s (0, 0) ∨ u = s (0, 1) := by omega
          rcases this with rfl | rfl
          exacts [Iff.rfl, (hP 0).symm]
        obtain ⟨u, hu⟩ := hne
        exact (all w).2 ((all u).1 hu)
      · rw [alt_t hN2 hj0 s hinj ht.2]
        have : meet s = ∅ := by
          unfold meet
          rw [powersetCard_eq_empty.2 (by simp), filter_empty]
        have e : (N.descFactorial (1 + 1) : ℝ) = N * (N - 1) := by
          rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega)]
          push_cast; ring
        have hN0 : (N : ℝ) ≠ 0 := h.Npos.ne'
        have h1 : (N : ℝ) - 1 ≠ 0 := by rw [← hD]; exact h.D_pos.ne'
        rw [this, card_empty, Nat.cast_zero, mul_zero, zero_mul, sub_zero, e, hD]
        field_simp
    have hc : ∑ s ∈ shapes 1 (1 + 1), (if TreeS s then gc s else 0) = 4 := by
      unfold shapes TreeS qof gc
      decide +kernel
    rw [Tv_tree h rfl 4 hA hc]
    congr 1
    have : Z2 N j a 1 (1 + 1) = m2 j ^ 2 := by simp [Z2]
    rw [this]
    norm_num [Nat.factorial]
    ring
  · have hA : ∀ s : Fin 2 × Fin 2 → Fin (2 + 1), Function.Surjective s → TreeS s →
        Conn (fun i => s (i, 0)) (fun i => s (i, 1))
          ∧ ∑ τ : Fin 2 → Bool, (-1 : ℝ) ^ ncst τ * Nt N j τ s = A2 N j := by
      intro s hs ht
      have hinj : Function.Injective (qof s) := fun i k hik => ht.1 i k hik
      have shared : ∃ x, x ∈ qof s 0 ∧ x ∈ qof s 1 := by
        have key : ∀ e e' : Sym2 (Fin 3), ¬e.IsDiag → ¬e'.IsDiag → e ≠ e' → ∃ x, x ∈ e ∧ x ∈ e' := by
          decide +kernel
        exact key _ _ (ht.2 0) (ht.2 1) fun e => absurd (ht.1 0 1 e) (by decide)
      obtain ⟨x, x0, x1⟩ := shared
      refine ⟨fun P hP hne w => ?_, ?_⟩
      · have link : ∀ i, x ∈ qof s i → ∀ u ∈ qof s i, (P u ↔ P x) := by
          intro i hx u hu
          have h1 : ∀ y ∈ qof s i, (P y ↔ P (s (i, 0))) := by
            intro y hy
            rcases Sym2.mem_iff.1 hy with rfl | rfl
            exacts [Iff.rfl, (hP i).symm]
          rw [h1 u hu, h1 x hx]
        have all : ∀ u, P u ↔ P x := by
          intro u
          obtain ⟨⟨i, b⟩, hib⟩ := hs u
          have hu : u ∈ qof s i := by
            refine Sym2.mem_iff.2 ?_
            fin_cases b
            exacts [Or.inl hib.symm, Or.inr hib.symm]
          have hx : x ∈ qof s i := by
            fin_cases i
            exacts [x0, x1]
          exact link i hx u hu
        obtain ⟨u, hu⟩ := hne
        exact (all w).2 ((all u).1 hu)
      · rw [alt_t hN2 hj0 s hinj ht.2]
        have : meet s = {univ} := by
          unfold meet
          have e : (univ : Finset (Fin 2)).powersetCard 2 = {univ} := by decide
          rw [e, filter_singleton, if_pos]
          refine ⟨x, fun i _ => ?_⟩
          fin_cases i
          exacts [x0, x1]
        rw [this, card_singleton, Nat.cast_one, mul_one]
        unfold A2
        simp
    have hc : ∑ s ∈ shapes 2 (2 + 1), (if TreeS s then gc s else 0) = 48 := by
      unfold shapes TreeS qof gc
      decide +kernel
    rw [Tv_tree h rfl 48 hA hc]
    congr 1
    have : Z2 N j a 2 (2 + 1) = 2 * m2 j ^ 3 * A2 N j := by simp [Z2]
    rw [this]
    norm_num [Nat.factorial]
    ring

lemma term2 (h : Ctx Δ N j a G K R) (hn0 : 0 < n) (hn : n ≤ L) (hv : v ≤ 2 * n) :
    ‖Ev G j a n 2 v 0 - (Z2 N j a n v : ℂ)‖
      ≤ Wm K Δ L * (2 * CL L) * (N * (devL L N j G + 1 / (j : ℝ) ^ 2)) := by
  have hj := h.jpos
  have hN := h.Npos
  have hD : 0 ≤ devL L N j G := devL_nonneg _ _ _ _
  have hW : 0 ≤ Wm K Δ L := zero_le_one.trans (one_le_Wm h.hK)
  have hC := one_le_CL L
  have hC0 : 0 ≤ CL L := zero_le_one.trans hC
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.N5; omega)
  set t : ℝ := 1 / (j : ℝ) ^ 2 with ht
  have t0 : 0 ≤ t := by positivity
  have jN : 1 / (j : ℝ) ≤ N * t := by
    rw [ht, mul_one_div, div_le_div_iff₀ hj (by positivity), one_mul, pow_two]
    exact mul_le_mul_of_nonneg_right h.jleN hj.le
  have fin : ∀ M : ℝ, M ≤ 2 * CL L * (N * (devL L N j G + t)) →
      Wm K Δ L * M ≤ Wm K Δ L * (2 * CL L) * (N * (devL L N j G + t)) := fun M hM => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hM hW
  have x0 : 0 ≤ CL L * (N * t) := by positivity
  have x1 : (N : ℝ) * devL L N j G ≤ CL L * (N * devL L N j G) := le_mul_of_one_le_left (by positivity) hC
  have x2 : devL L N j G ≤ N * devL L N j G := le_mul_of_one_le_left hD hN1
  have x3 : 0 ≤ CL L * (N * devL L N j G) := by positivity
  have x4 : CL L / j ≤ CL L * (N * t) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left jN hC0
  have rhs0 : 0 ≤ Wm K Δ L * (2 * CL L) * (N * (devL L N j G + t)) := by positivity
  rcases (show v ≤ n - 1 ∨ v = n ∨ v = n + 1 ∨ n + 1 < v by omega) with hvn | hvn | hvn | hvn
  · have hZ : Z2 N j a n v = 0 := by
      unfold Z2
      iterate 4 rw [if_neg (by omega)]
    rw [hZ, Complex.ofReal_zero, sub_zero]
    refine (Ev_det h hn0 hn (by omega) hv h.zero_mem 2 fun τ s _ b _ => by omega).trans (fin _ ?_)
    have e : (N : ℝ) / (j : ℝ) ^ 2 = N * t := by rw [ht]; ring
    rw [e]
    have : N * t ≤ CL L * (N * t) := le_mul_of_one_le_left (by positivity) hC
    nlinarith
  · subst hvn
    have e : Tv j a N v 2 v 0 (fun _ _ => (cf N v v : ℂ)) = (Z2 N j a v v : ℂ) := by
      rcases Nat.lt_or_ge v 3 with h3 | h3
      · have : v = 1 ∨ v = 2 := by omega
        rcases this with rfl | rfl
        · have hc : cf N 1 1 = 1 := by
            unfold cf
            have : (N : ℝ) ≠ 0 := h.Npos.ne'
            rw [Nat.descFactorial_one, pow_one, div_self this]
          rw [(cyc1 h _).2, hc]
          congr 1
          simp [Z2]; ring
        · rw [(cyc2 h _).2]
          congr 1
      · have hZ : Z2 N j a v v = 0 := by
          unfold Z2
          iterate 4 rw [if_neg (by omega)]
        rw [(tv_derivs_zero h hn0 hn0 (by omega) _).2.2, hZ, Complex.ofReal_zero]
    rw [← e]
    refine (Ev_near h hn (by omega) hv _ (M := devL L N j G + CL L / j) (by positivity)
      fun τ s hs b hk => NT_cycle h hn0 hn le_rfl hs hk).trans (fin _ ?_)
    nlinarith
  · subst hvn
    rw [Ev_split]
    have a2 := tree_dev (L := L) (r := 2) h hn0 hn (by omega) hv rfl
    have a2' : Wm K Δ L * (N * devL L N j G) ≤ Wm K Δ L * (CL L * (N * devL L N j G)) :=
      mul_le_mul_of_nonneg_left x1 hW
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · rw [tree12 h (by omega), add_sub_cancel_left]
      refine a2.trans (a2'.trans (fin _ ?_))
      nlinarith
    have hZ : Z2 N j a n (n + 1) = 0 := by
      unfold Z2
      iterate 4 rw [if_neg (by omega)]
    rw [hZ, Complex.ofReal_zero, sub_zero]
    have a1 : ‖Tv j a N n 2 (n + 1) 0 (fun τ s => (Nt N j τ s : ℂ))‖ ≤ Wm K Δ L * (CL L / j) := by
      refine indep_le h hn (by omega) hv _ (by positivity) fun τ s hs b hk => ?_
      obtain ⟨_, hc, _, _, _⟩ := supp h hs hk hn0
      obtain ⟨hinj, hd⟩ := tree_distinct hc rfl
      refine ⟨⟨hinj, hd⟩, ?_⟩
      rw [norm_alt]
      exact (alt_le h s hinj hd hn0 hn).2.1 rfl h3
    refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
    rw [← mul_add]
    refine fin _ ?_
    nlinarith
  · have hZ : Z2 N j a n v = 0 := by
      unfold Z2
      iterate 4 rw [if_neg (by omega)]
    rw [hZ, Complex.ofReal_zero, sub_zero, Ev_vanish h hn0 (Or.inl hvn), norm_zero]
    exact rhs0

/-- The algebraic identity behind `X = N m2 + m2² + m2³ A2 + N`. -/
lemma X_est (h : Ctx Δ N j a G K R) :
    |N * m2 j + m2 j ^ 2 + m2 j ^ 3 * A2 N j + N| ≤ 21 * N / (j : ℝ) ^ 2 := by
  have hj := h.jpos
  have hN := h.Npos
  have hJ4 : (4 : ℝ) ≤ j := by exact_mod_cast h.j4
  have hJN : (j : ℝ) ≤ N - 1 := by rw [← h.D_eq]; exact h.D_ge
  set J : ℝ := (j : ℝ) with hJ
  set M : ℝ := (N : ℝ) with hM
  have h1 : 0 < J - 1 := by linarith
  have h2 : 0 < M - 1 := by linarith
  set η : ℝ := (M - 2) / (M * (M - 1)) + 1 / (J * (M - 1)) - 1 / (M - 1) ^ 2 with hη
  have eA : A2 N j = 1 - (M - 1) / J + η := by
    have e : (N.descFactorial 3 : ℝ) = M * (M - 1) * (M - 2) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_sub (by have := h.N5; omega : 2 ≤ N),
        Nat.cast_sub (by have := h.N5; omega : 1 ≤ N), ← hM]
      push_cast; ring
    unfold A2
    rw [e, h.D_eq, ← hM, ← hJ, hη]
    field_simp
    ring
  have key : M * m2 j + m2 j ^ 2 + m2 j ^ 3 * A2 N j + M
      = M * (2 * J - 1) / (J - 1) ^ 3 - 2 * J ^ 2 / (J - 1) ^ 3 - J ^ 3 * η / (J - 1) ^ 3 := by
    rw [eA]
    unfold m2
    rw [← hJ]
    field_simp
    ring
  have hη3 : |η| ≤ 3 / J := by
    have a1 : (M - 2) / (M * (M - 1)) ≤ 1 / J := by
      rw [div_le_div_iff₀ (mul_pos hN h2) hj]
      nlinarith [mul_le_mul_of_nonneg_left (show J ≤ M by linarith) (show 0 ≤ M - 2 by linarith)]
    have a2 : 1 / (J * (M - 1)) ≤ 1 / J := by
      refine one_div_le_one_div_of_le hj (le_mul_of_one_le_right hj.le (by linarith))
    have a3 : 1 / (M - 1) ^ 2 ≤ 1 / J := by
      refine one_div_le_one_div_of_le hj ?_
      nlinarith
    have b1 : 0 ≤ (M - 2) / (M * (M - 1)) := div_nonneg (by linarith) (mul_nonneg hN.le h2.le)
    have b2 : 0 ≤ 1 / (J * (M - 1)) := div_nonneg zero_le_one (mul_nonneg hj.le h2.le)
    have b3 : 0 ≤ 1 / (M - 1) ^ 2 := by positivity
    have e3 : (3 : ℝ) / J = 1 / J + 1 / J + 1 / J := by ring
    have b4 : 0 ≤ 1 / J := by positivity
    rw [abs_le, hη, e3]
    constructor <;> linarith
  have hc : J ^ 3 / 3 ≤ (J - 1) ^ 3 := by
    have : 3 * J / 4 ≤ J - 1 := by linarith
    have := pow_le_pow_left₀ (by positivity) this 3
    nlinarith [pow_pos hj 3]
  have hc0 : 0 < (J - 1) ^ 3 := pow_pos h1 3
  have num : |M * (2 * J - 1) - 2 * J ^ 2 - J ^ 3 * η| ≤ 7 * M * J := by
    have p1 : |J ^ 3 * η| ≤ 3 * J ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ J ^ 3)]
      refine (mul_le_mul_of_nonneg_left hη3 (by positivity)).trans_eq ?_
      field_simp
    have p2 : J ^ 2 ≤ M * J := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) hj.le
    have p3 : 0 ≤ M * (2 * J - 1) := mul_nonneg hN.le (by linarith)
    obtain ⟨q1, q2⟩ := abs_le.1 p1
    have p4 : 0 ≤ M * J := mul_nonneg hN.le hj.le
    rw [abs_le]
    constructor <;> nlinarith
  rw [key, ← sub_div, ← sub_div, abs_div, abs_of_pos hc0, div_le_div_iff₀ hc0 (by positivity)]
  have := mul_le_mul_of_nonneg_right num (by positivity : (0 : ℝ) ≤ J ^ 2)
  have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 21 * M)
  nlinarith

lemma Y_est (Cm : ℝ) : ∃ B : ℝ, ∀ t x2 x3 x4 c y3 y4 q : ℝ, 0 ≤ t → y3 * y3 = q → y4 = 3 - 6 * q / 4 →
    Ap (1 + Cm) t x2 (-1) → Ap (2 + Cm) t x3 y3 → Ap (9 + Cm) t x4 y4 → Ap 1 t c 1 →
    |-(x4 - x2 ^ 2) / 2 - c * (x3 ^ 2 + x2 * (x4 - x2 ^ 2)) / 2 + q / 2| ≤ B * t := by
  refine ⟨?B, ?_⟩
  swap
  intro t x2 x3 x4 c y3 y4 q ht hq hy h2 h3 h4 hc
  have d := h4.sub (h2.mul h2)
  have e := (d.mul (Ap.const ht (-(1 / 2)))).sub
    ((hc.mul ((h3.mul h3).add (h2.mul d))).mul (Ap.const ht (1 / 2)))
  have := e.1
  have z : (y4 - -1 * -1) * -(1 / 2) - 1 * (y3 * y3 + -1 * (y4 - -1 * -1)) * (1 / 2) = -(q / 2) := by
    rw [hq, hy]; ring
  rw [z, sub_neg_eq_add] at this
  have e2 : -(x4 - x2 ^ 2) / 2 - c * (x3 ^ 2 + x2 * (x4 - x2 ^ 2)) / 2 + q / 2
      = (x4 - x2 * x2) * -(1 / 2) - c * (x3 * x3 + x2 * (x4 - x2 * x2)) * (1 / 2) + q / 2 := by ring
  rw [e2]
  exact this

lemma S2_est (Δ L : ℕ) (hL : 4 ≤ L) (K : ℝ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j a : ℕ) (G : SimpleGraph (Fin N)) (R : ℝ), Ctx Δ N j a G K R →
      ‖Sr L G j a 2 0 + ((N + 2 / a : ℝ) : ℂ)‖ ≤ C * (N * (devL L N j G + 1 / (j : ℝ) ^ 2)) := by
  obtain ⟨Cm, hCm, hm⟩ := moment_est Δ
  obtain ⟨B, hB⟩ := Y_est Cm
  have hC0 : 0 ≤ (L : ℝ) * (2 * L + 1) * (Wm K Δ L * (2 * CL L)) := by
    have := one_le_Wm (Δ := Δ) (L := L) hK
    have := one_le_CL L
    have : 0 ≤ Wm K Δ L * (2 * CL L) := by positivity
    positivity
  refine ⟨L * (2 * L + 1) * (Wm K Δ L * (2 * CL L)) + (21 + |B|), by positivity,
    fun N j a G R h => ?_⟩
  have hD : 0 ≤ devL L N j G := devL_nonneg _ _ _ _
  have hj := h.jpos
  have hN := h.Npos
  obtain ⟨t0, t1, _⟩ := inv_j h
  obtain ⟨m2e, m3e, m4e⟩ := hm j a h.ha1 h.haΔ h.hj
  obtain ⟨h2, h3, h4⟩ := h.ap hCm m2e m3e m4e
  have hA1 : (1 : ℝ) ≤ a := by exact_mod_cast h.ha1
  have key := hB _ _ _ _ _ _ _ (4 / a) t0 (by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; norm_num) (by ring) h2 h3 h4 (ap_c2 h)
  have herr := sum_err L (fun n v => Ev G j a n 2 v 0) (fun n v => (Z2 N j a n v : ℂ))
    (B := Wm K Δ L * (2 * CL L) * (N * (devL L N j G + 1 / (j : ℝ) ^ 2))) (by
      have := one_le_Wm (Δ := Δ) (L := L) hK
      have := one_le_CL L
      have : 0 ≤ Wm K Δ L * (2 * CL L) := by positivity
      positivity) fun n v hn0 hn hv => term2 h hn0 hn hv
  set Y : ℝ := -(m4 j a - m2 j ^ 2) / 2
    - cf N 2 2 * (m3 j a ^ 2 + m2 j * (m4 j a - m2 j ^ 2)) / 2 with hY
  have hmain : ∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹
        * ∑ v ∈ range (2 * (k + 1) + 1), (Z2 N j a (k + 1) v : ℂ)
      = ((Y + m2 j ^ 2 + m2 j ^ 3 * A2 N j : ℝ) : ℂ) := by
    rw [sum_main hL (fun n v => (Z2 N j a n v : ℂ)) fun n v hn => by
      unfold Z2
      iterate 4 rw [if_neg (by omega)]
      simp]
    simp only [sum_range_succ, sum_range_zero, Z2, hY]
    norm_num [Nat.factorial]
    ring
  rw [hmain] at herr
  rw [Sr_eq h, Lg2 h]
  set E : ℂ := ∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹
    * ∑ v ∈ range (2 * (k + 1) + 1), Ev G j a (k + 1) 2 v 0 with hE
  set X : ℝ := N * m2 j + m2 j ^ 2 + m2 j ^ 3 * A2 N j + N with hX
  have e : (N : ℂ) * (m2 j : ℂ) + E + ((N + 2 / a : ℝ) : ℂ)
      = (E - ((Y + m2 j ^ 2 + m2 j ^ 3 * A2 N j : ℝ) : ℂ)) + ((X + (Y + 4 / a / 2) : ℝ) : ℂ) := by
    rw [hX]; push_cast; ring
  rw [e]
  set t : ℝ := 1 / (j : ℝ) ^ 2 with ht
  have t0' : 0 ≤ t := by positivity
  have jN : 1 / (j : ℝ) ≤ N * t := by
    rw [ht, mul_one_div, div_le_div_iff₀ hj (by positivity), one_mul, pow_two]
    exact mul_le_mul_of_nonneg_right h.jleN hj.le
  have hX1 : |X| ≤ 21 * (N * (devL L N j G + t)) := by
    refine (X_est h).trans ?_
    have : 21 * (N : ℝ) / (j : ℝ) ^ 2 = 21 * (N * t) := by rw [ht]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) hN.le)
      (by norm_num)
  have hY1 : |Y + 4 / a / 2| ≤ |B| * (N * (devL L N j G + t)) := by
    refine key.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) t0).trans
      (mul_le_mul_of_nonneg_left (jN.trans ?_) (abs_nonneg _)))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) hN.le
  refine (norm_add_le _ _).trans ?_
  have h5 : ‖((X + (Y + 4 / a / 2) : ℝ) : ℂ)‖ ≤ (21 + |B|) * (N * (devL L N j G + t)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hX1 hY1)
  refine (add_le_add herr h5).trans (le_of_eq ?_)
  ring

/-- The deterministic form of `S_2`, used for concavity. -/
lemma S2_det (Δ L : ℕ) (hL : 4 ≤ L) (K : ℝ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j a : ℕ) (G : SimpleGraph (Fin N)) (R : ℝ), Ctx Δ N j a G K R →
      ‖Sr L G j a 2 0 + (N : ℂ)‖ ≤ C * (N / j) := by
  have hW := one_le_Wm (Δ := Δ) (L := L) hK
  have hC := one_le_CL L
  refine ⟨L * (2 * L + 1) * (Wm K Δ L * CL L) + 2, by
    have : 0 ≤ Wm K Δ L * CL L := by positivity
    positivity, fun N j a G R h => ?_⟩
  have hj := h.jpos
  have hN := h.Npos
  have hC0 : 0 ≤ CL L := zero_le_one.trans hC
  have hW0 : 0 ≤ Wm K Δ L := zero_le_one.trans hW
  have hterm : ∀ n v, 0 < n → n ≤ L → v ≤ 2 * n →
      ‖Ev G j a n 2 v 0 - 0‖ ≤ Wm K Δ L * CL L * (N / j) := by
    intro n v hn0 hn hv
    have rhs0 : 0 ≤ Wm K Δ L * CL L * (N / j) := by positivity
    have le1 : (N : ℝ) / j ≤ CL L * (N / j) := le_mul_of_one_le_left (by positivity) hC
    rw [sub_zero]
    rcases (show v ≤ n ∨ v = n + 1 ∨ n + 1 < v by omega) with hvn | hvn | hvn
    · refine (Ev_det h hn0 hn (by omega) hv h.zero_mem 1 fun τ s _ b _ => by omega).trans ?_
      rw [pow_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left le1 hW0
    · subst hvn
      have e : Ev G j a n 2 (n + 1) 0
          = Tv j a N n 2 (n + 1) 0 (fun τ s => (NT G j n (n + 1) τ s : ℂ) - (N : ℂ)) := by
        unfold Ev
        rw [← Tv_sub, (tv_derivs_zero h hn0 (Nat.succ_pos n) (by omega) (N : ℂ)).2.2, sub_zero]
      rw [e, mul_assoc]
      refine Tv_le h hn (by omega) hv h.zero_mem _ (by positivity) fun τ s hs b hk => ?_
      obtain ⟨_, hc, _, _, _⟩ := supp h hs hk hn0
      have := tree_NT G h.hG (by have := h.j4; omega) h.hjN' τ s hc rfl
      rw [← Complex.ofReal_natCast, norm_sub_ofReal]
      refine this.trans ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold CL
      have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 8 * ((L : ℝ) + 1) ^ 2 := by
        have : ((n + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (show n + 1 ≤ L + 1 by omega)
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
        nlinarith [sq_nonneg ((L : ℝ) + 1)]
      exact h1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    · rw [Ev_vanish h hn0 (Or.inl hvn), norm_zero]
      exact rhs0
  have herr := sum_err L (fun n v => Ev G j a n 2 v 0) (fun _ _ => 0)
    (B := Wm K Δ L * CL L * (N / j)) (by positivity) hterm
  simp only [sum_const_zero, mul_zero, sub_zero] at herr
  rw [Sr_eq h, Lg2 h]
  have e : (N : ℂ) * (m2 j : ℂ) + ∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹
        * ∑ v ∈ range (2 * (k + 1) + 1), Ev G j a (k + 1) 2 v 0 + (N : ℂ)
      = (∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹
        * ∑ v ∈ range (2 * (k + 1) + 1), Ev G j a (k + 1) 2 v 0) + ((N * m2 j + N : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  have h1 : |(N : ℝ) * m2 j + N| ≤ 2 * (N / j) := by
    have hJ : (4 : ℝ) ≤ j := by exact_mod_cast h.j4
    have h2 : (0 : ℝ) < j - 1 := by linarith
    have : (N : ℝ) * m2 j + N = -(N / ((j : ℝ) - 1)) := by unfold m2; field_simp; ring
    rw [this, abs_neg, abs_of_pos (div_pos hN h2), ← mul_div_assoc, div_le_div_iff₀ h2 hj]
    nlinarith [mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ 2 * (j - 1) by linarith) hN.le]
  have h3 : ‖((N * m2 j + N : ℝ) : ℂ)‖ ≤ 2 * (N / j) := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact h1
  refine (norm_add_le _ _).trans ((add_le_add herr h3).trans (le_of_eq ?_))
  ring

/-! ## `S_3`, `S_4` -/

lemma S34_est (Δ L : ℕ) (K : ℝ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j a : ℕ) (G : SimpleGraph (Fin N)) (R : ℝ), Ctx Δ N j a G K R → ∀ r, r = 3 ∨ r = 4 →
      ‖Sr L G j a r 0 - N * Lg j a r 0‖ ≤ C * (N * (devL L N j G + 1 / (j : ℝ))) := by
  have hW := one_le_Wm (Δ := Δ) (L := L) hK
  have hC := one_le_CL L
  refine ⟨L * (2 * L + 1) * (Wm K Δ L * CL L), by
    have : 0 ≤ Wm K Δ L * CL L := by positivity
    positivity, fun N j a G R h r hr => ?_⟩
  have hj := h.jpos
  have hN := h.Npos
  have hD : 0 ≤ devL L N j G := devL_nonneg _ _ _ _
  have hC0 : 0 ≤ CL L := zero_le_one.trans hC
  have hW0 : 0 ≤ Wm K Δ L := zero_le_one.trans hW
  have hterm : ∀ n v, 0 < n → n ≤ L → v ≤ 2 * n →
      ‖Ev G j a n r v 0 - 0‖ ≤ Wm K Δ L * CL L * (N * (devL L N j G + 1 / (j : ℝ))) := by
    intro n v hn0 hn hv
    have rhs0 : 0 ≤ Wm K Δ L * CL L * (N * (devL L N j G + 1 / (j : ℝ))) := by positivity
    rw [sub_zero]
    rcases (show v ≤ n ∨ v = n + 1 ∨ n + 1 < v by omega) with hvn | hvn | hvn
    · refine (Ev_det h hn0 hn (by omega) hv h.zero_mem 1 fun τ s _ b _ => by omega).trans ?_
      rw [pow_one, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hW0
      have e : (N : ℝ) / j = N * (1 / j) := by ring
      rw [e]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) hN.le).trans
        (le_mul_of_one_le_left (by positivity) hC)
    · subst hvn
      rw [Ev_split]
      have a2 := tree_dev (L := L) (r := r) h hn0 hn (by omega) hv rfl
      have a1 : ‖Tv j a N n r (n + 1) 0 (fun τ s => (Nt N j τ s : ℂ))‖
          ≤ Wm K Δ L * (CL L * (N / j)) := by
        refine indep_le h hn (by omega) hv _ (by positivity) fun τ s hs b hk => ?_
        obtain ⟨_, hc, _, _, _⟩ := supp h hs hk hn0
        obtain ⟨hinj, hd⟩ := tree_distinct hc rfl
        refine ⟨⟨hinj, hd⟩, ?_⟩
        rw [norm_alt]
        exact (alt_le h s hinj hd hn0 hn).1 rfl
      refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
      rw [← mul_add, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hW0
      have e : CL L * (N * (devL L N j G + 1 / (j : ℝ)))
          = CL L * (N / j) + CL L * (N * devL L N j G) := by ring
      rw [e]
      exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hC)
    · rw [Ev_vanish h hn0 (Or.inl hvn), norm_zero]
      exact rhs0
  have herr := sum_err L (fun n v => Ev G j a n r v 0) (fun _ _ => 0)
    (B := Wm K Δ L * CL L * (N * (devL L N j G + 1 / (j : ℝ)))) (by positivity) hterm
  simp only [sum_const_zero, mul_zero, sub_zero] at herr
  rw [Sr_eq h, add_sub_cancel_left]
  refine herr.trans (le_of_eq ?_)
  ring

end

end BoundedDegree.Local
