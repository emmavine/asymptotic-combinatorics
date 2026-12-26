module

public import Resolutions.Install.Sizes
public import Groups.Install.Numbers

/-!
# The numerical conditions of the installation

`q = n^(-a/13)`, `s = n^(-a/26)`, `Q = 2 q n`, `S = 2 s n`; the inequality for the exchanges is `Groups.Inst.tot_two`.
-/

@[expose] public section

namespace Resolutions.Inst

open Finset Filter
open scoped Classical

/-- Enough blocks for the initial choice: one half of the blocks through a point are available. -/
theorem tot_one {n K c₀ : ℕ} {Q : ℝ} (Q0 : 0 ≤ Q) (hK : (K : ℝ) + 4 ≤ 2 * Q) (hQ : (38 + (1 + c₀) * (12 + 4 * c₀)) * Q < n / 4) :
    K + 2 * (⌊Q⌋₊ + (2 * ⌊2 * Q⌋₊ + (16 * ⌊2 * Q⌋₊ + 1)) +
      ((1 + c₀) * (⌊4 * Q⌋₊ + (2 * ⌊2 * Q⌋₊ + ⌊2 * Q⌋₊ * c₀) * 2) + (n / 4 + 1))) < n := by
  have h1 : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le Q0
  have h2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by positivity)
  have h4 : (⌊4 * Q⌋₊ : ℝ) ≤ 4 * Q := Nat.floor_le (by positivity)
  have h5 : ((n / 4 : ℕ) : ℝ) ≤ n / 4 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n) (n := 4)
  have c0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have a : (1 + (c₀ : ℝ)) * (⌊4 * Q⌋₊ + (2 * ⌊2 * Q⌋₊ + ⌊2 * Q⌋₊ * c₀) * 2) ≤ (1 + c₀) * (4 * Q + (2 * (2 * Q) + 2 * Q * c₀) * 2) := by
    have : (⌊2 * Q⌋₊ : ℝ) * c₀ ≤ 2 * Q * c₀ := mul_le_mul_of_nonneg_right h2 c0
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b : (1 + (c₀ : ℝ)) * (4 * Q + (2 * (2 * Q) + 2 * Q * c₀) * 2) = (1 + c₀) * (12 + 4 * c₀) * Q := by ring
  rw [b] at a
  have : ((K + 2 * (⌊Q⌋₊ + (2 * ⌊2 * Q⌋₊ + (16 * ⌊2 * Q⌋₊ + 1)) +
      ((1 + c₀) * (⌊4 * Q⌋₊ + (2 * ⌊2 * Q⌋₊ + ⌊2 * Q⌋₊ * c₀) * 2) + (n / 4 + 1))) : ℕ) : ℝ) < n := by
    push_cast at a h5 ⊢
    linarith
  exact_mod_cast this

/-- What is needed about `n`. -/
structure Big (a Cp : ℝ) (K c₀ n : ℕ) : Prop where
  old : Groups.Inst.Big a (2 * Cp) K c₀ n
  small : (38 + (1 + (c₀ : ℝ)) * (12 + 4 * c₀)) * (n : ℝ) ^ (-(a / 13)) ≤ 1 / 16

theorem ev_big {a Cp : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) (hC : 1 ≤ Cp) (K c₀ : ℕ) : ∀ᶠ n : ℕ in atTop, Big a Cp K c₀ n := by
  filter_upwards [Groups.Inst.ev_big ha ha1 (show 1 ≤ 2 * Cp by linarith) K c₀,
    Groups.Labels.log_pow_mul_le (16 * (38 + (1 + (c₀ : ℝ)) * (12 + 4 * c₀))) 0 (show -(a / 13) < 0 by linarith)] with n h1 h2
  simp only [pow_zero, mul_one, Real.rpow_zero] at h2
  exact ⟨h1, by linarith⟩

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

/-- The interface of the exchanges with a larger constant. -/
theorem hasExchanges_mono {E : Finset (Finset W)} {Ck C C' : ℝ} (h : HasExchanges E Ck C) (hC : C ≤ C') : HasExchanges E Ck C' := by
  intro k x y e f h1 h2
  obtain ⟨μ, m1, m2, m3, m4, m5, m6⟩ := h k x y e f h1 h2
  have a : C * Real.log (Fintype.card W) ^ 2 ≤ C' * Real.log (Fintype.card W) ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  have b : C * Real.log (Fintype.card W) ^ 2 / Fintype.card W ≤ C' * Real.log (Fintype.card W) ^ 2 / Fintype.card W :=
    div_le_div_of_nonneg_right a (Nat.cast_nonneg _)
  have b' : C * Real.log (Fintype.card W) ^ 2 / (Fintype.card W : ℝ) ^ 2 ≤ C' * Real.log (Fintype.card W) ^ 2 / (Fintype.card W : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right a (sq_nonneg _)
  exact ⟨μ, m1, m2, fun o ho => ⟨(m3 o ho).1, (m3 o ho).2.trans a⟩, fun v hv => (m4 v hv).trans b, fun t => (m5 t).trans b,
    fun t ht => (m6 t ht).trans b'⟩

variable {E : Finset (Finset W)} {U : ι → Finset W} {K : ℕ}

/-- The numerical conclusion for a given list. -/
theorem finish {d : Draw W ι} {mv : Finset (Move W ι)} {l : Finset (Op W ι)} {a Ck Cp Q : ℝ} {c₀ : ℕ} (ha : 0 < a)
    (B : Big a Cp K c₀ (Fintype.card W)) (Cp1 : 1 ≤ Cp) (HP : HasExchanges E Ck Cp) (hCk : 2 * Ck ≤ c₀)
    (hQ : Q = 2 * ((Fintype.card W : ℝ) ^ (-(a / 13)) * Fintype.card W))
    (Z : Size E U d mv l K ⌊Q⌋₊ ⌊2 * Q⌋₊ ⌊4 * Q⌋₊ c₀) (X : Ctx E U d mv l) (lab : ∀ o ∈ l, ∑ q ∈ o.2, (q.1 - q.2) = 0)
    (hk : ∀ o ∈ l, (o.2.card : ℝ) ≤ Ck * Real.log (Fintype.card W)) :
    ∃ P : ι → Finset (Finset W), (∀ i, P i ⊆ E \ d.E₀) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i v, v ∈ U i ∨ v ∈ d.R i → deg (P i) v = 0) ∧ (∀ i, ∀ v ∈ d.T i, deg (P i) v = 2) ∧
      (∀ i v, v ∉ d.T i → deg (P i) v ≤ 1) ∧
      (∀ i, ((P i).card : ℝ) ≤ (100 + 200 * (c₀ : ℝ)) * Real.sqrt (Groups.qq a (Fintype.card W)) * Fintype.card W) ∧
      (∀ v, ((∑ i, deg (P i) v : ℕ) : ℝ) ≤ (100 + 200 * (c₀ : ℝ)) * Real.sqrt (Groups.qq a (Fintype.card W)) * Fintype.card W) ∧
      ∀ D : ι × W → ℤ, CGen mv l D → ∃ P' : ι → Finset (Finset W), (∀ i j, i ≠ j → Disjoint (P' i) (P' j)) ∧
        univ.biUnion P' = univ.biUnion P ∧ ∀ i v, (deg (P' i) v : ℤ) = deg (P i) v - D (i, v) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card W := ⟨_, rfl⟩
  have B1 := B.old
  rw [← hn] at B B1 hQ hk ⊢
  have np : (0 : ℝ) < n := by exact_mod_cast B1.pos
  -- the numbers
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (n : ℝ) ^ (-(a / 13)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (n : ℝ) ^ (-(a / 26)) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have s0 : 0 < s := by rw [hs]; positivity
  have sq : s * s = q := by rw [hs, hq, ← Real.rpow_add np]; congr 1; ring
  have qq' : Groups.qq a n = q := by unfold Groups.qq; rw [hq]
  have sqr : Real.sqrt (Groups.qq a n) = s := by rw [qq', ← sq, Real.sqrt_mul_self s0.le]
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast B1.pos
  have s1 : s ≤ 1 := by rw [hs]; exact Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
  rw [← hq] at hQ
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * s * n := ⟨_, rfl⟩
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have KQ : 2 * (3 * (K : ℝ) + 2) ≤ Q := by have := B1.kq; rw [← hq] at this; rw [hQ]; linarith
  have Q1 : 1 ≤ Q := by linarith
  have QS : Q ≤ S := by
    have : q * n ≤ s * n := by rw [← sq]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left s0.le s1) np.le
    rw [hQ, hS]; linarith
  have S1 : 1 ≤ S := Q1.trans QS
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log n := ⟨_, rfl⟩
  have L1 : 1 ≤ L := by rw [hL]; exact B1.log
  have c0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Cp * Real.log n ^ 2 := ⟨_, rfl⟩
  have Λ1 : 1 ≤ Λ := by rw [hΛ, ← hL]; exact one_le_mul_of_one_le_of_one_le Cp1 (one_le_pow₀ L1)
  have hkk : ((⌊(c₀ : ℝ) * L⌋₊ : ℕ) : ℝ) ≤ c₀ * L := Nat.floor_le (mul_nonneg c0 (by linarith))
  have hlam : ((⌊Λ⌋₊ : ℕ) : ℝ) ≤ Λ := Nat.floor_le (by linarith)
  have wQ : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have SQ : Q * n ≤ S * S := by
    have : 0 ≤ q * n * n := by positivity
    have e : S * S = 4 * (q * n * n) := by rw [hS, ← sq]; ring
    rw [e, hQ]; linarith
  have sl : 2 * s * Λ * ((25 + 26 * c₀) * Λ + (43 + 66 * c₀) * (1 + 4 * (c₀ * L))) < 1 := by
    refine lt_of_le_of_lt ?_ B1.sl
    have e : 2 * Cp * Real.log n ^ 2 = 2 * Λ := by rw [hΛ]; ring
    rw [← hs, ← hL] at *
    rw [hL, e, show s * (2 * Λ) = 2 * s * Λ by ring]
    refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (by positivity)
  have tot := Groups.Inst.tot_two (n := n) (K := K) (kk := ⌊(c₀ : ℝ) * L⌋₊) (lam := ⌊Λ⌋₊) B1.pos hS S1 Q1 QS (by linarith) Λ1 hlam hkk sl
  have hk' : ∀ o ∈ l, 2 * o.2.card ≤ ⌊(c₀ : ℝ) * L⌋₊ := fun o ho => Nat.le_floor (by
    have h1 := hk o ho
    rw [← hL] at h1
    have h2 := mul_le_mul_of_nonneg_right hCk (by linarith : 0 ≤ L)
    push_cast; linarith)
  subst hn
  rw [hΛ] at tot
  obtain ⟨P, p1, p2, p3, p4, p5, p6, p7, p8⟩ := conclusion (cap₁ := 16 * ⌊2 * Q⌋₊ + 1) (ov₁ := Fintype.card W / 4 + 1) (cap₂ := ⌈S⌉₊)
    (lam := ⌊Cp * Real.log (Fintype.card W) ^ 2⌋₊) (ov₂ := ⌈6 * c₀ * (Cp * Real.log (Fintype.card W) ^ 2) * S⌉₊)
    (kk := ⌊(c₀ : ℝ) * L⌋₊) HP Z X (Nat.succ_pos _) (by
      have h : Fintype.card W ≤ (Fintype.card W / 4 + 1) * 4 := by omega
      calc Fintype.card W * (2 * ⌊2 * Q⌋₊) * 2 = Fintype.card W * (4 * ⌊2 * Q⌋₊) := by ring
        _ ≤ ((Fintype.card W / 4 + 1) * 4) * (4 * ⌊2 * Q⌋₊) := Nat.mul_le_mul_right _ h
        _ = (Fintype.card W / 4 + 1) * (16 * ⌊2 * Q⌋₊) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _))
    (tot_one (by linarith) (by linarith) (by
      have := mul_le_mul_of_nonneg_right B.small np.le
      rw [← hq] at this
      rw [hQ]; linarith)) lab hk' hk
    (Nat.lt_floor_add_one _) (Nat.ceil_pos.2 (by linarith)) (by
      rw [← hΛ]
      have h1 : ((Fintype.card W * (⌊2 * Q⌋₊ * c₀) * (3 * ⌊Λ⌋₊) : ℕ) : ℝ) ≤ ((⌈6 * c₀ * Λ * S⌉₊ * ⌈S⌉₊ : ℕ) : ℝ) := by
        push_cast
        calc (Fintype.card W : ℝ) * (⌊2 * Q⌋₊ * c₀) * (3 * ⌊Λ⌋₊) ≤ Fintype.card W * (2 * Q * c₀) * (3 * Λ) := by gcongr
          _ = 6 * c₀ * Λ * (Q * Fintype.card W) := by ring
          _ ≤ 6 * c₀ * Λ * (S * S) := mul_le_mul_of_nonneg_left SQ (by positivity)
          _ = (6 * c₀ * Λ * S) * S := by ring
          _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by linarith) (Nat.cast_nonneg _)
      exact_mod_cast h1) (by linarith) tot
  have sΛ : 2 * s * Λ ≤ 1 := by
    have h1 : 1 ≤ (25 + 26 * c₀) * Λ + (43 + 66 * c₀) * (1 + 4 * (c₀ * L)) := by
      have z1 : 0 ≤ (c₀ : ℝ) * Λ := mul_nonneg c0 (by linarith)
      have z2 : 0 ≤ (43 + 66 * (c₀ : ℝ)) * (1 + 4 * (c₀ * L)) := by
        have := mul_nonneg c0 (by linarith : 0 ≤ L)
        positivity
      linarith
    exact (le_mul_of_one_le_right (mul_nonneg (by positivity) (by linarith)) h1).trans sl.le
  have e4 : (100 + 200 * (c₀ : ℝ)) * s * (Fintype.card W : ℝ) = 50 * S + 100 * (c₀ * S) := by rw [hS]; ring
  have c0S : 0 ≤ (c₀ : ℝ) * S := mul_nonneg c0 (by linarith)
  refine ⟨P, p1, p2, p3, p4, p5, fun i => ?_, fun v => ?_, p8⟩
  · rw [sqr, e4]
    have h0 := p6 i
    rw [← hΛ] at h0
    refine (Nat.cast_le (α := ℝ).2 h0).trans ?_
    push_cast
    have h1 : (⌊2 * Q⌋₊ : ℝ) * c₀ * ⌊Λ⌋₊ ≤ 2 * Q * c₀ * Λ := by gcongr
    have h2 : 2 * Q * c₀ * Λ = c₀ * S * (2 * s * Λ) := by rw [hQ, hS, ← sq]; ring
    have h3 : c₀ * S * (2 * s * Λ) ≤ c₀ * S * 1 := mul_le_mul_of_nonneg_left sΛ c0S
    linarith
  · rw [sqr, e4]
    refine (Nat.cast_le (α := ℝ).2 (p7 v)).trans ?_
    push_cast
    have h1 : (⌈S⌉₊ : ℝ) ≤ S + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have h2 : (⌊2 * Q⌋₊ : ℝ) * c₀ ≤ 2 * S * c₀ := mul_le_mul_of_nonneg_right (by linarith) c0
    have h3 : (c₀ : ℝ) ≤ S * c₀ := le_mul_of_one_le_left c0 S1
    have h5 : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le (by linarith)
    linarith

end Resolutions.Inst
