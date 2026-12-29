module

public import Mathlib

@[expose] public section

/-!
# Online selection

A deterministic form of the Chernoff bound for a sequence of choices with forbidden outcomes: as long as the exponential moments, restricted to the
allowed outcomes, are at most the mass of these outcomes, one can go on without increasing the potential `∑ exp (g_s - B_s)`.
-/

namespace Decomp.Large

open Finset

variable {Ω S : Type} [Fintype Ω] [Fintype S]

open Classical in
/-- The mean of `h` on the outcomes compatible with the list `l`. -/
noncomputable def free (ν : Ω → ℝ) (R : Ω → Ω → Prop) (l : List Ω) (h : Ω → ℝ) : ℝ := ∑ φ, if ∃ ψ ∈ l, R φ ψ then 0 else ν φ * h φ

theorem online (ν : Ω → ℝ) (ν0 : ∀ φ, 0 ≤ ν φ) (g : S → Ω → ℝ) (B : S → ℝ) (hB : ∑ s, Real.exp (-B s) ≤ 1) (R : Ω → Ω → Prop) (n : ℕ)
    (H : ∀ l : List Ω, l.length < n → (∀ φ ∈ l, ν φ ≠ 0) → (∀ s, (l.map (g s)).sum ≤ B s) →
      0 < free ν R l (fun _ => 1) ∧ ∀ s, free ν R l (fun φ => Real.exp (g s φ)) ≤ free ν R l fun _ => 1) :
    ∃ l : List Ω, l.length = n ∧ (∀ φ ∈ l, ν φ ≠ 0) ∧ l.Pairwise (fun φ ψ => ¬ R φ ψ) ∧ ∀ s, (l.map (g s)).sum ≤ B s := by
  classical
  -- the potential
  let Pot : List Ω → ℝ := fun l => ∑ s, Real.exp ((l.map (g s)).sum - B s)
  have each : ∀ l, Pot l ≤ 1 → ∀ s, (l.map (g s)).sum ≤ B s := by
    intro l hl s
    have h1 := (single_le_sum (f := fun s => Real.exp ((l.map (g s)).sum - B s)) (fun s _ => (Real.exp_pos _).le) (mem_univ s)).trans hl
    have h2 := Real.exp_le_one_iff.1 h1
    linarith
  have key : ∀ m ≤ n, ∃ l : List Ω, l.length = m ∧ (∀ φ ∈ l, ν φ ≠ 0) ∧ l.Pairwise (fun φ ψ => ¬ R φ ψ) ∧ Pot l ≤ 1 := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨[], rfl, by simp, List.Pairwise.nil, by simpa [Pot] using hB⟩
    | succ m ih =>
      intro hm
      obtain ⟨l, l1, l2, l3, l4⟩ := ih (by omega)
      obtain ⟨Z0, h1⟩ := H l (by omega) l2 (each l l4)
      set Z := free ν R l fun _ => 1 with hZ
      -- the mean of the new potential
      have h2 : ∑ φ, (if ∃ ψ ∈ l, R φ ψ then 0 else ν φ * Pot (φ :: l)) ≤ ∑ φ, if ∃ ψ ∈ l, R φ ψ then 0 else ν φ * 1 := by
        calc ∑ φ, (if ∃ ψ ∈ l, R φ ψ then 0 else ν φ * Pot (φ :: l))
            = ∑ s, Real.exp ((l.map (g s)).sum - B s) * free ν R l (fun φ => Real.exp (g s φ)) := by
              simp only [free, mul_sum]
              rw [sum_comm]
              refine sum_congr rfl fun φ _ => ?_
              split_ifs with c
              · simp
              · simp only [Pot, mul_sum]
                refine sum_congr rfl fun s _ => ?_
                rw [List.map_cons, List.sum_cons, add_sub_assoc, Real.exp_add]; ring
          _ ≤ ∑ s, Real.exp ((l.map (g s)).sum - B s) * Z := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (Real.exp_pos _).le
          _ = Pot l * Z := by rw [← sum_mul]
          _ ≤ Z := by nlinarith
      obtain ⟨φ, hφ1, hφ2, hφ3⟩ : ∃ φ, ν φ ≠ 0 ∧ (¬ ∃ ψ ∈ l, R φ ψ) ∧ Pot (φ :: l) ≤ 1 := by
        by_contra hc
        push Not at hc
        obtain ⟨φ₀, -, h0⟩ := exists_ne_zero_of_sum_ne_zero Z0.ne'
        have c0 : ¬ ∃ ψ ∈ l, R φ₀ ψ := fun c => h0 (if_pos c)
        have n0 : ν φ₀ ≠ 0 := fun c => h0 (by rw [if_neg c0, c, zero_mul])
        refine absurd h2 (not_le.2 (sum_lt_sum (fun φ _ => ?_) ⟨φ₀, mem_univ _, ?_⟩))
        · split_ifs with c
          · exact le_rfl
          · by_cases c' : ν φ = 0
            · rw [c', zero_mul, zero_mul]
            · push Not at c
              exact mul_le_mul_of_nonneg_left (hc φ c' c).le (ν0 φ)
        · rw [if_neg c0, if_neg c0]
          push Not at c0
          exact mul_lt_mul_of_pos_left (hc φ₀ n0 c0) (lt_of_le_of_ne (ν0 _) (Ne.symm n0))
      refine ⟨φ :: l, by rw [List.length_cons, l1], ?_, ?_, hφ3⟩
      · intro ψ hψ
        rcases List.mem_cons.1 hψ with rfl | h
        exacts [hφ1, l2 ψ h]
      · refine List.pairwise_cons.2 ⟨fun ψ hψ c => hφ2 ⟨ψ, hψ, c⟩, l3⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := key n le_rfl
  exact ⟨l, l1, l2, l3, each l l4⟩

/-- A budget for a statistic with values in `[0, 1]` and mean at most `μ`. -/
lemma free_exp_le (ν : Ω → ℝ) (ν0 : ∀ φ, 0 ≤ ν φ) (R : Ω → Ω → Prop) (l : List Ω) (hZ : 1 / 2 ≤ free ν R l fun _ => 1) {f : Ω → ℝ} {μ : ℝ}
    (f0 : ∀ φ, 0 ≤ f φ) (f1 : ∀ φ, ν φ ≠ 0 → f φ ≤ 1) (hμ : ∑ φ, ν φ * f φ ≤ μ) : free ν R l (fun φ => Real.exp (f φ - 4 * μ)) ≤ free ν R l fun _ => 1 := by
  classical
  have μ0 : 0 ≤ μ := (sum_nonneg fun φ _ => mul_nonneg (ν0 φ) (f0 φ)).trans hμ
  have h1 : free ν R l (fun φ => Real.exp (f φ - 4 * μ)) = Real.exp (-(4 * μ)) * free ν R l fun φ => Real.exp (f φ) := by
    simp only [free, mul_sum]
    refine sum_congr rfl fun φ _ => ?_
    split_ifs
    · simp
    · rw [sub_eq_add_neg, Real.exp_add]; ring
  have h2 : free ν R l (fun φ => Real.exp (f φ)) ≤ free ν R l (fun _ => 1) + 2 * μ := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hμ zero_le_two) _)
    simp only [free, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun φ _ => ?_
    have p := mul_nonneg (ν0 φ) (f0 φ)
    split_ifs
    · linarith
    · by_cases c : ν φ = 0
      · rw [c]; simp
      · have h3 : Real.exp (f φ) ≤ 1 + 2 * f φ := by
          have h4 := Real.exp_bound_div_one_sub_of_interval (f0 φ)
          have h5 := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.2 (f1 φ c)) (f0 φ) (by ring)
          simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h5
          have := Real.exp_one_lt_d9
          nlinarith [f0 φ]
        nlinarith [mul_le_mul_of_nonneg_left h3 (ν0 φ)]
  set Z := free ν R l fun _ => 1
  rw [h1, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have h3 := Real.add_one_le_exp (4 * μ)
  nlinarith

/-- Upper budget for an event of probability `1 / M`. -/
lemma free_upper (ν : Ω → ℝ) (ν0 : ∀ φ, 0 ≤ ν φ) (R : Ω → Ω → Prop) (l : List Ω) {ε m : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) (m0 : 0 ≤ m)
    (hZ : 1 - ε / 2 ≤ free ν R l fun _ => 1) (E : Ω → Prop) [DecidablePred E] (hE : ∑ φ, (if E φ then ν φ else 0) = m) :
    free ν R l (fun φ => Real.exp ((if E φ then ε else 0) - (ε + 3 * ε ^ 2) * m)) ≤ free ν R l fun _ => 1 := by
  classical
  have h1 : free ν R l (fun φ => Real.exp ((if E φ then ε else 0) - (ε + 3 * ε ^ 2) * m)) =
      Real.exp (-((ε + 3 * ε ^ 2) * m)) * free ν R l fun φ => Real.exp (if E φ then ε else 0) := by
    simp only [free, mul_sum]
    refine sum_congr rfl fun φ _ => ?_
    split_ifs <;> first | (rw [sub_eq_add_neg, Real.exp_add]; ring) | simp
  have h3 : Real.exp ε ≤ 1 + ε + ε ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := ε) (by rw [abs_of_pos e0]; linarith)
    linarith [(abs_le.1 this).2]
  have h2 : free ν R l (fun φ => Real.exp (if E φ then ε else 0)) ≤ free ν R l (fun _ => 1) + (ε + ε ^ 2) * m := by
    rw [← hE]
    simp only [free, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun φ _ => ?_
    have p : 0 ≤ (ε + ε ^ 2) * ν φ := mul_nonneg (by positivity) (ν0 φ)
    split_ifs
    · linarith
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left h3 (ν0 φ)]
    · simp
  set Z := free ν R l fun _ => 1
  rw [h1, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have h4 := Real.add_one_le_exp ((ε + 3 * ε ^ 2) * m)
  have h5 : (ε + ε ^ 2) * m ≤ (ε + 3 * ε ^ 2) * m * Z := by
    have h6 : (ε + ε ^ 2) ≤ (ε + 3 * ε ^ 2) * (1 - ε / 2) := by nlinarith [mul_pos e0 e0]
    calc (ε + ε ^ 2) * m ≤ (ε + 3 * ε ^ 2) * (1 - ε / 2) * m := mul_le_mul_of_nonneg_right h6 m0
      _ = (ε + 3 * ε ^ 2) * m * (1 - ε / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
  have hZ0 : 0 ≤ Z := by linarith
  nlinarith

/-- Lower budget for an event of probability `m`, if the forbidden outcomes take at most a part `ε` of it. -/
lemma free_lower (ν : Ω → ℝ) (ν0 : ∀ φ, 0 ≤ ν φ) (R : Ω → Ω → Prop) (l : List Ω) {ε m : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) (m0 : 0 ≤ m)
    (hZ0 : 0 ≤ free ν R l fun _ => 1) (hZ : free ν R l (fun _ => 1) ≤ 1) (E : Ω → Prop) [DecidablePred E]
    (hE : (1 - ε) * m ≤ free ν R l fun φ => if E φ then 1 else 0) :
    free ν R l (fun φ => Real.exp ((if E φ then -ε else 0) + (ε - 2 * ε ^ 2) * m)) ≤ free ν R l fun _ => 1 := by
  classical
  have h1 : free ν R l (fun φ => Real.exp ((if E φ then -ε else 0) + (ε - 2 * ε ^ 2) * m)) =
      Real.exp ((ε - 2 * ε ^ 2) * m) * free ν R l fun φ => Real.exp (if E φ then -ε else 0) := by
    simp only [free, mul_sum]
    refine sum_congr rfl fun φ _ => ?_
    split_ifs <;> first | (rw [Real.exp_add]; ring) | simp
  have h3 : Real.exp (-ε) ≤ 1 - ε + ε ^ 2 / 2 := by
    have := Real.quadratic_le_exp_of_nonneg e0.le
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h4 : 0 ≤ 1 - ε + ε ^ 2 / 2 := by nlinarith
    calc (1 : ℝ) ≤ (1 - ε + ε ^ 2 / 2) * (1 + ε + ε ^ 2 / 2) := by nlinarith [sq_nonneg (ε ^ 2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left this h4
  have h2 : free ν R l (fun φ => Real.exp (if E φ then -ε else 0)) ≤ free ν R l (fun _ => 1) - (ε - ε ^ 2 / 2) * free ν R l fun φ => if E φ then 1 else 0 := by
    simp only [free, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun φ _ => ?_
    split_ifs
    · simp
    · nlinarith [mul_le_mul_of_nonneg_left h3 (ν0 φ)]
    · simp
  set Z := free ν R l fun _ => 1
  set Y := free ν R l fun φ => if E φ then 1 else 0
  set t := (ε - 2 * ε ^ 2) * m with ht
  have t0 : 0 ≤ t := mul_nonneg (by nlinarith) m0
  have h5 : t ≤ (ε - ε ^ 2 / 2) * Y := by
    have h6 : ε - 2 * ε ^ 2 ≤ (ε - ε ^ 2 / 2) * (1 - ε) := by nlinarith [mul_pos e0 (mul_pos e0 e0)]
    calc t ≤ (ε - ε ^ 2 / 2) * (1 - ε) * m := mul_le_mul_of_nonneg_right h6 m0
      _ = (ε - ε ^ 2 / 2) * ((1 - ε) * m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by nlinarith)
  have h7 : free ν R l (fun φ => Real.exp (if E φ then -ε else 0)) ≤ Real.exp (-t) * Z := by
    have h8 := Real.add_one_le_exp (-t)
    have h9 := mul_le_mul_of_nonneg_right h8 hZ0
    nlinarith
  rw [h1]
  calc Real.exp t * _ ≤ Real.exp t * (Real.exp (-t) * Z) := mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
    _ = Z := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end Decomp.Large
