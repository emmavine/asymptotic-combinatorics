module

public import CircularSchedules.Cycles.Asym

/-!
# Attaching rounds one at a time, and closing a cycle

`OneStep` is Lemma 6 (proved in `Degrees/Lemma6.lean`), `PpLimit` the equivalent of `pp n`
(`Degrees/Basics.lean`). Here they are hypotheses.
-/

@[expose] public section

namespace CircularSchedules.Cycles
open Finset Equiv Schedules Sequential Filter CircularSchedules.Seq Kernel
open scoped Classical Topology

noncomputable section

/-- Lemma 6: one constraint, whatever the past. -/
def OneStep : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m : ℕ) (σ : Fin m → Perm (Fin (2 * n))), IsSchedule σ →
    (m : ℝ) * Real.log (2 * n) ^ 2 ≤ 2 * n → ∀ i,
      |(((nxt σ).filter fun a => con (σ i) a).card : ℝ) - p0 n * (nxt σ).card| ≤ ε * (p0 n * (nxt σ).card)

/-- The limit of `pp n √(2n)`. -/
def PpLimit : Prop := Tendsto (fun n : ℕ => pp n * Real.sqrt (2 * n : ℕ)) atTop (𝓝 (Real.sqrt (Real.pi / 2)))

lemma c_pos : 0 < c := by unfold c; positivity

lemma p0_pos {n : ℕ} (hn : 1 ≤ n) : 0 < p0 n := by
  have : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (by omega : 0 < 2 * n)
  exact div_pos c_pos (Real.sqrt_pos.2 this)

/-- Lemma 6 for a fixed number of rounds, without the logarithm. -/
lemma oneStep_fixed (H : OneStep) (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ σ : Fin m → Perm (Fin (2 * n)), IsSchedule σ → ∀ i,
      |(((nxt σ).filter fun a => con (σ i) a).card : ℝ) - p0 n * (nxt σ).card| ≤ ε * (p0 n * (nxt σ).card) := by
  obtain ⟨n₀, h⟩ := H ε hε
  have lim : Tendsto (fun x : ℝ => (m : ℝ) * (Real.log x ^ 2 / (1 * x + 0))) atTop (𝓝 ((m : ℝ) * 0)) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul _
  rw [mul_zero] at lim
  have cast : Tendsto (fun n : ℕ => (2 * n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (((lim.comp cast).eventually (ge_mem_nhds one_pos)).and (eventually_gt_atTop 0))
  refine ⟨max n₀ n₁, fun n hn σ hσ i => h n ((le_max_left _ _).trans hn) m σ hσ ?_ i⟩
  obtain ⟨h2, h3⟩ := h1 n ((le_max_right _ _).trans hn)
  have n0 : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := by exact_mod_cast h3
                                  linarith
  simp only [Function.comp, one_mul, add_zero] at h2
  rwa [mul_div_assoc', div_le_one n0] at h2

/-- `pp n ≤ (1 + ε) e^(-1/2) p0 n` for large `n`. -/
lemma pp_le (H : PpLimit) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, pp n ≤ (1 + ε) * (Real.exp (-(1 / 2)) * p0 n) := by
  have q0 : 0 < Real.sqrt (Real.pi / 2) := by positivity
  obtain ⟨n₀, h⟩ := eventually_atTop.1 ((H.eventually (gt_mem_nhds (by nlinarith :
    Real.sqrt (Real.pi / 2) < (1 + ε) * Real.sqrt (Real.pi / 2)))).and (eventually_gt_atTop 0))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := h n hn
  have s0 : 0 < Real.sqrt (2 * n : ℕ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < 2 * n))
  have e : Real.exp (-(1 / 2)) * p0 n = Real.sqrt (Real.pi / 2) / Real.sqrt (2 * n : ℕ) := by
    unfold p0 c
    have : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    calc _ = (Real.exp (-(1 / 2)) * Real.exp (1 / 2)) * Real.sqrt (Real.pi / 2) / Real.sqrt (2 * n : ℕ) := by ring
      _ = _ := by rw [this, one_mul]
  rw [e, mul_div_assoc', le_div_iff₀ s0]
  exact h1.le

variable {n m : ℕ}

/-- Sums over tuples with one more round. -/
lemma sum_tuples_succ {N : ℕ} (f : (Fin (m + 1) → Perm (Fin N)) → ℝ) :
    ∑ σ ∈ tuples N (m + 1), f σ = ∑ ρ ∈ tuples N m, ∑ a ∈ nxt ρ, f (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) := by
  rw [sum_sigma']
  symm
  refine sum_bij' (fun x _ => Fin.snoc (α := fun _ => Perm (Fin N)) x.1 x.2)
    (fun σ _ => ⟨Fin.init (α := fun _ => Perm (Fin N)) σ, σ (Fin.last m)⟩) (fun x hx => ?_) (fun σ hσ => ?_) (fun x _ => ?_)
    (fun σ _ => ?_) fun x _ => rfl
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hx
    exact mem_filter.2 ⟨mem_univ _, sched_snoc'.2 ⟨(mem_filter.1 h1).2, h2⟩⟩
  · have h1 := (mem_filter.1 hσ).2
    rw [← Fin.snoc_init_self (α := fun _ => Perm (Fin N)) σ] at h1
    obtain ⟨h2, h3⟩ := sched_snoc'.1 h1
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, h2⟩, h3⟩
  · simp only [Fin.init_snoc, Fin.snoc_last]
  · exact Fin.snoc_init_self _

lemma card_tuples_succ {N : ℕ} : ((tuples N (m + 1)).card : ℝ) = ∑ ρ ∈ tuples N m, ((nxt ρ).card : ℝ) := by
  have := sum_tuples_succ (N := N) (m := m) fun _ => (1 : ℝ)
  simpa using this

/-- Lower bound for the number of tuples. -/
lemma tuples_ge (r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (1 - ε) * Z n r * (tuples (2 * n) r).card ≤ (tuples (2 * n) (r + 1)).card := by
  obtain ⟨n₀, h⟩ := nxt_asym r hε
  refine ⟨n₀, fun n hn => ?_⟩
  rw [card_tuples_succ, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun ρ hρ => ?_
  have := (abs_le.1 ((h n hn).2 ρ (mem_filter.1 hρ).2)).1
  linarith

/-- **One more round, attached to a given one.** If a property of `m` rounds holds for at most `Q p₀^j` of all `m`-tuples, then,
together with one constraint on a new round, it holds for at most `(1 + ε) Q p₀^(j+1)`. -/
theorem attach (H : OneStep) (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (R : (Fin m → Perm (Fin (2 * n))) → Prop) (i : Fin m),
      (((tuples (2 * n) (m + 1)).filter fun σ => R (Fin.init (α := fun _ => Perm (Fin (2 * n))) σ) ∧
        con (σ i.castSucc) (σ (Fin.last m))).card : ℝ) * (tuples (2 * n) m).card ≤
      (1 + ε) * p0 n * ((tuples (2 * n) m).filter R).card * (tuples (2 * n) (m + 1)).card := by
  obtain ⟨δ, δ0, δ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (1 + δ) * (1 + δ) ≤ (1 + ε) * (1 - δ) := by
    refine ⟨min (1 / 2) (ε / (4 + ε)), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have h1 := min_le_left (1 / 2 : ℝ) (ε / (4 + ε))
    have h2 := min_le_right (1 / 2 : ℝ) (ε / (4 + ε))
    have h3 : 0 < min (1 / 2 : ℝ) (ε / (4 + ε)) := by positivity
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  obtain ⟨n₁, h1⟩ := oneStep_fixed H m δ0
  obtain ⟨n₂, h2⟩ := nxt_asym m δ0
  obtain ⟨n₃, h3⟩ := tuples_ge m δ0
  refine ⟨max n₁ (max n₂ n₃), fun n hn R i => ?_⟩
  have g1 := h1 n ((le_max_left _ _).trans hn)
  obtain ⟨big, g2⟩ := h2 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have g3 := h3 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have pos := p0_pos (n := n) (by omega)
  have Z0 : 0 ≤ Z n m := by unfold Z; positivity
  set t : ℝ := ((tuples (2 * n) m).card : ℝ)
  have key : (((tuples (2 * n) (m + 1)).filter fun σ => R (Fin.init (α := fun _ => Perm (Fin (2 * n))) σ) ∧
        con (σ i.castSucc) (σ (Fin.last m))).card : ℝ) ≤ ((tuples (2 * n) m).filter R).card * ((1 + δ) * (p0 n * ((1 + δ) * Z n m))) := by
    rw [card_filter, Nat.cast_sum, sum_congr rfl fun σ _ => Nat.cast_ite _ _ _, sum_tuples_succ]
    calc _ ≤ ∑ ρ ∈ tuples (2 * n) m, if R ρ then (1 + δ) * (p0 n * ((1 + δ) * Z n m)) else 0 := sum_le_sum fun ρ hρ => by
          have sρ := (mem_filter.1 hρ).2
          simp only [Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]
          by_cases hR : R ρ
          · rw [if_pos hR]
            simp only [hR, true_and]
            have e : ∑ a ∈ nxt ρ, (if con (ρ i) a then ((1 : ℕ) : ℝ) else ((0 : ℕ) : ℝ)) =
                ((nxt ρ).filter fun a => con (ρ i) a).card := by rw [card_filter]; push_cast; rfl
            rw [e]
            have a1 := (abs_le.1 (g1 ρ sρ i)).2
            have a2 := (abs_le.1 (g2 ρ sρ)).2
            have a3 : p0 n * (nxt ρ).card ≤ p0 n * ((1 + δ) * Z n m) := mul_le_mul_of_nonneg_left (by linarith) pos.le
            calc _ ≤ (1 + δ) * (p0 n * (nxt ρ).card) := by linarith
              _ ≤ _ := mul_le_mul_of_nonneg_left a3 (by linarith)
          · rw [if_neg hR]; simp [hR]
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
  have t0 : 0 ≤ t := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ ((tuples (2 * n) m).filter R).card := Nat.cast_nonneg _
  calc _ ≤ ((tuples (2 * n) m).filter R).card * ((1 + δ) * (p0 n * ((1 + δ) * Z n m))) * t := mul_le_mul_of_nonneg_right key t0
    _ = ((1 + δ) * (1 + δ)) * (((tuples (2 * n) m).filter R).card * p0 n * Z n m * t) := by ring
    _ ≤ ((1 + ε) * (1 - δ)) * (((tuples (2 * n) m).filter R).card * p0 n * Z n m * t) :=
        mul_le_mul_of_nonneg_right hδ (by positivity)
    _ = (1 + ε) * p0 n * ((tuples (2 * n) m).filter R).card * ((1 - δ) * Z n m * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left g3 (by positivity)

end
end CircularSchedules.Cycles
