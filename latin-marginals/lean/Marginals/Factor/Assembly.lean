module

public import Marginals.Factor.Transport

@[expose] public section

/-!
# The steps imply the theorem

`main_of_steps` is **conditional**: its hypotheses are the propositions of `Steps.lean`.
-/

namespace Marginals.Factor
open Finset Marginals.Full

variable {h : ℕ}

/-! ## Elementary facts -/

theorem free_update {σ : ℕ → Equiv.Perm (Vtx h)} {k j : ℕ} (τ : Equiv.Perm (Vtx h)) (hj : j ≤ k) (x u : Vtx h) :
    Free (Function.update σ k τ) j x u ↔ Free σ j x u := by
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [Function.update_of_ne (by omega)]

theorem free_succ_update {σ : ℕ → Equiv.Perm (Vtx h)} {k : ℕ} (τ : Equiv.Perm (Vtx h)) (x u : Vtx h) :
    Free (Function.update σ k τ) (k + 1) x u ↔ Free σ k x u ∧ τ x ≠ u := by
  constructor
  · intro H
    exact ⟨(free_update τ le_rfl x u).1 ⟨H.1, fun j hj => H.2 j (by omega)⟩, by simpa using H.2 k (by omega)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1.1, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
    · exact ((free_update τ le_rfl x u).2 h1).2 j h'
    · simpa using h2

theorem Compatible.update {σ : ℕ → Equiv.Perm (Vtx h)} {k : ℕ} (H : Compatible σ k) {τ : Equiv.Perm (Vtx h)}
    (hτ : IsMatching τ) (hf : ∀ x, Free σ k x (τ x)) : Compatible (Function.update σ k τ) (k + 1) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
  · rw [Function.update_of_ne (by omega)]
    exact ⟨(H i h').1, fun x => (free_update τ (by omega) x _).2 ((H i h').2 x)⟩
  · rw [Function.update_self]
    exact ⟨hτ, fun x => (free_update τ le_rfl x _).2 (hf x)⟩

section valid
variable {S : Setup} {a₀ ω₀ : ℝ}

theorem Setup.Valid.h_pos (H : S.Valid h a₀ ω₀) : 0 < h := by have := H.h_ge; omega
theorem Setup.Valid.n_pos (H : S.Valid h a₀ ω₀) : (0 : ℝ) < (2 * h : ℕ) := by
  have := H.h_pos; exact_mod_cast (by omega : 0 < 2 * h)
theorem Setup.Valid.m_lt (H : S.Valid h a₀ ω₀) : S.m < 2 * h - 1 := by
  have := H.total; have := H.q_pos; omega
theorem Setup.Valid.beta_pos (H : S.Valid h a₀ ω₀) : 0 < S.β := H.gamma_pos.trans_le H.gamma_le
theorem Setup.Valid.tgt_pos (H : S.Valid h a₀ ω₀) (x u : Vtx h) : 0 < S.tgt x u := by
  unfold Setup.tgt target; split_ifs
  · exact H.gamma_pos
  · exact H.beta_pos
theorem Setup.Valid.tgt_le (H : S.Valid h a₀ ω₀) (x u : Vtx h) : S.tgt x u ≤ S.β := by
  unfold Setup.tgt target; split_ifs
  · exact H.gamma_le
  · exact le_rfl

theorem weight_nonneg (H : S.Valid h a₀ ω₀) {Y : Vtx h → Vtx h → ℕ → ℝ} (hY : Weight S.P.a S.P.ω S.m S.tgt Y) {j : ℕ}
    (hj : j < S.m) (x u : Vtx h) : 0 ≤ Y x u j := by
  by_cases hx : x = u
  · subst hx; rw [hY.diag]
  · have := H.n_pos; have := H.pars.a_pos
    exact (by positivity : 0 ≤ S.P.a / (2 * h : ℕ)).trans (hY.lower x u hx j hj)

end valid

/-! ## The potential decreases in the mean -/

theorem pot_step (hL : LineStep) (hD : CodegreeStep) {S : Setup} {a₀ ω₀ : ℝ} (H : S.Valid h a₀ ω₀)
    {Y : Vtx h → Vtx h → ℕ → ℝ} (hY : Weight S.P.a S.P.ω S.m S.tgt Y) {σ : ℕ → Equiv.Perm (Vtx h)} {k : ℕ} (hk : k < S.m)
    (hg : Good S Y σ k) {f p} (hp : IsDraw S Y σ k (S.P.corr (2 * h) k) f p) :
    ∑ τ, p τ * pot S Y (Function.update σ k τ) (k + 1) ≤ pot S Y σ k := by
  have hE : S.P.env (2 * h) k ≤ 1 / 2 := env_le_half H.pars (by have := H.m_lt; omega)
  have sw : ∀ {ι κ : Type} (U : Finset ι) (T : Finset κ) (F : Equiv.Perm (Vtx h) → ι → κ → ℝ),
      ∑ τ, p τ * ∑ i ∈ U, ∑ c ∈ T, F τ i c = ∑ i ∈ U, ∑ c ∈ T, ∑ τ, p τ * F τ i c := by
    intro ι κ U T F
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have sw1 : ∀ F : Equiv.Perm (Vtx h) → Vtx h → ℝ, ∑ τ, p τ * ∑ x, F τ x = ∑ x, ∑ τ, p τ * F τ x := by
    intro F; simp only [mul_sum]; exact sum_comm
  have sw3 : ∀ F : Equiv.Perm (Vtx h) → Bool → Vtx h → Vtx h → ℝ,
      ∑ τ, p τ * ∑ b, ∑ x, ∑ x', F τ b x x' = ∑ b, ∑ x, ∑ x', ∑ τ, p τ * F τ b x x' := by
    intro F
    rw [sum_congr rfl fun τ _ => mul_sum _ _ _, sum_comm]
    exact sum_congr rfl fun b _ => sw _ _ fun τ x x' => F τ b x x'
  simp only [pot, mul_add, sum_add_distrib]
  have e1 := sw univ (range S.m) (fun τ x c => linePot S Y 1 (Function.update σ k τ) (k + 1) (fun u => Y x u c) x)
  have e2 := sw univ (range S.m) (fun τ x c => linePot S Y (-1) (Function.update σ k τ) (k + 1) (fun u => Y x u c) x)
  have e3 := sw1 (fun τ x => linePot S Y 1 (Function.update σ k τ) (k + 1) (sideWeight x) x)
  have e4 := sw3 (fun τ b x x' => if x ≠ x' then coPot S Y (Function.update σ k τ) (k + 1) b x x' else 0)
  rw [e1, e2, e3, e4]
  have hrow : ∀ x, ∀ c < S.m, lineSum Y S.tgt S.m σ k (fun u => Y x u c) x ≤ 3 / 2 := fun x c hc => by
    have := (abs_le.1 (hg.row x c hc)).2; linarith
  have hω := H.pars.omega_nonneg
  have line := hL h S a₀ ω₀ H Y hY σ k hk hg f p hp
  gcongr with x _ c hc x _ c hc x _ b _ x _ x' _
  · have hc := mem_range.1 hc
    exact line 1 (Or.inl rfl) _ x (fun u => weight_nonneg H hY hc x u) (fun u => hY.upper x u c hc) (hrow x c hc)
  · have hc := mem_range.1 hc
    exact line (-1) (Or.inr rfl) _ x (fun u => weight_nonneg H hY hc x u) (fun u => hY.upper x u c hc) (hrow x c hc)
  · refine line 1 (Or.inl rfl) _ x (fun u => ?_) (fun u => ?_) ?_
    · unfold sideWeight; split_ifs <;> positivity
    · unfold sideWeight; split_ifs
      · exact H.side
      · exact hω
    · have := hg.side x; linarith
  · by_cases hx : x = x'
    · simp [hx]
    · simp only [ne_eq, hx, not_false_eq_true, if_true]
      exact hD h S a₀ ω₀ H Y hY σ k hk hg f p hp b x x' hx

theorem value_zero (S : Setup) (l Y : Vtx h → Vtx h → ℕ → ℝ) (σ σ' : ℕ → Equiv.Perm (Vtx h)) :
    value S l Y σ 0 = value S l Y σ' 0 := by
  simp [value, dens, Free]

/-! ## The greedy choice -/

/-- Loss of value at step `k`. -/
noncomputable def loss (S : Setup) (l : Vtx h → Vtx h → ℕ → ℝ) (M : ℝ) (k : ℕ) : ℝ :=
  S.P.φ / (2 * h : ℕ) * (∑ x, ∑ u, |l x u k| + 4 / S.P.s * M)

theorem sum_loss_le {S : Setup} {a₀ ω₀ : ℝ} (H : S.Valid h a₀ ω₀) {l Y : Vtx h → Vtx h → ℕ → ℝ}
    (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hl : ∀ x j, l x x j = 0) {M : ℝ} (hM : 0 ≤ M) (hmass : mass l Y S.m ≤ M) {k : ℕ}
    (hk : k ≤ S.m) : ∑ j ∈ range k, loss S l M j ≤ 1 / 20 * M := by
  have ha := H.pars.a_pos
  have hs := H.pars.s_pos
  have hφ := H.pars.phi_pos
  have hn := H.n_pos
  have hkn : (k : ℝ) ≤ (2 * h : ℕ) := by exact_mod_cast (by have := H.m_lt; omega : k ≤ 2 * h)
  have h1 : ∑ j ∈ range k, ∑ x, ∑ u, |l x u j| ≤ (2 * h : ℕ) / S.P.a * M := by
    calc ∑ j ∈ range k, ∑ x, ∑ u, |l x u j|
        ≤ ∑ j ∈ range S.m, ∑ x, ∑ u, |l x u j| :=
          sum_le_sum_of_subset_of_nonneg (range_mono hk) fun j _ _ => by positivity
      _ = ∑ x, ∑ u, ∑ j ∈ range S.m, |l x u j| := by
          rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
      _ ≤ ∑ x, ∑ u, ∑ j ∈ range S.m, (2 * h : ℕ) / S.P.a * (|l x u j| * Y x u j) := by
          refine sum_le_sum fun x _ => sum_le_sum fun u _ => sum_le_sum fun j hj => ?_
          by_cases hx : x = u
          · subst hx; simp [hl]
          have := hY.lower x u hx j (mem_range.1 hj)
          have h2 : 1 ≤ (2 * h : ℕ) / S.P.a * Y x u j := by
            calc (1 : ℝ) = (2 * h : ℕ) / S.P.a * (S.P.a / (2 * h : ℕ)) := by field_simp
              _ ≤ _ := by gcongr
          calc |l x u j| = |l x u j| * 1 := (mul_one _).symm
            _ ≤ |l x u j| * ((2 * h : ℕ) / S.P.a * Y x u j) := by gcongr
            _ = _ := by ring
      _ = (2 * h : ℕ) / S.P.a * mass l Y S.m := by simp only [mass, mul_sum]
      _ ≤ _ := by gcongr
  calc ∑ j ∈ range k, loss S l M j
      = S.P.φ / (2 * h : ℕ) * (∑ j ∈ range k, ∑ x, ∑ u, |l x u j| + k * (4 / S.P.s * M)) := by
        simp only [loss, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ S.P.φ / (2 * h : ℕ) * ((2 * h : ℕ) / S.P.a * M + (2 * h : ℕ) * (4 / S.P.s * M)) := by gcongr
    _ = S.P.φ * (1 / S.P.a + 4 / S.P.s) * M := by field_simp
    _ ≤ _ := by gcongr; exact H.pars.loss_le

theorem greedy (hDr : Draw) (hL : LineStep) (hD : CodegreeStep) (hS : PotentialStart) (hG : PotentialGood) (hV : ValueStep)
    (hVR : ValueRange) {S : Setup} {a₀ ω₀ : ℝ} (H : S.Valid h a₀ ω₀) {l Y : Vtx h → Vtx h → ℕ → ℝ}
    (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hl : ∀ x j, l x x j = 0) {M : ℝ} (hM : 0 < M) (hmass : mass l Y S.m ≤ M)
    (hlast : lastCost S l ≤ M) (σ₀ : ℕ → Equiv.Perm (Vtx h)) : ∀ k ≤ S.m, ∃ σ, Compatible σ k ∧
      value S l Y σ₀ 0 - ∑ j ∈ range k, loss S l M j - 1 / 20 * M ≤
        value S l Y σ k - 4 * (2 * h : ℕ) / S.P.a * M * pot S Y σ k := by
  have ha := H.pars.a_pos
  have hn := H.n_pos
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨σ₀, fun i hi => absurd hi (by omega), ?_⟩
    have h1 := hS h S a₀ ω₀ H Y hY σ₀
    have h2 : 4 * (2 * h : ℕ) / S.P.a * M * pot S Y σ₀ 0 ≤ 1 / 20 * M := by
      calc _ ≤ 4 * (2 * h : ℕ) / S.P.a * M * (5 * ((2 * h : ℕ) : ℝ) ^ 2 * Real.exp (-(S.P.L * S.P.θ / 2))) := by gcongr
        _ = 4 * (2 * h : ℕ) / S.P.a * (5 * ((2 * h : ℕ) : ℝ) ^ 2 * Real.exp (-(S.P.L * S.P.θ / 2))) * M := by ring
        _ ≤ _ := by gcongr; exact H.pars.start_small
    simp only [range_zero, sum_empty, sub_zero]
    linarith
  | succ k ih =>
    intro hk
    obtain ⟨σ, hσ, hσV⟩ := ih (by omega)
    have hk' : k < S.m := by omega
    have h1 : pot S Y σ k ≤ 1 := by
      have h2 := hVR h S a₀ ω₀ H Y hY l M hl hmass hlast σ k hk'.le
      rw [value_zero S l Y σ σ₀] at h2
      have h3 := sum_loss_le H hY hl hM.le hmass hk'.le
      have h4 : 1 ≤ (2 * h : ℕ) / S.P.a := by
        have := H.pars.n_large
        have := H.pars.s_pos
        have : 0 < 2 / S.P.s := by positivity
        linarith
      have h5 : 4 * (2 * h : ℕ) / S.P.a * M * pot S Y σ k ≤ 4 * (2 * h : ℕ) / S.P.a * M * 1 := by
        have e1 : 2 * (2 * h : ℕ) / S.P.a * M = 2 * ((2 * h : ℕ) / S.P.a * M) := by ring
        have e2 : 4 * (2 * h : ℕ) / S.P.a * M * 1 = 4 * ((2 * h : ℕ) / S.P.a * M) := by ring
        have h6 : M ≤ (2 * h : ℕ) / S.P.a * M := le_mul_of_one_le_left hM.le h4
        rw [e2]; rw [e1] at h2
        linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    have hgood := hG h S a₀ ω₀ H Y hY σ k hk'.le hσ h1
    obtain ⟨f, p, hp⟩ := hDr h S a₀ ω₀ H Y hY σ k hk' hgood
    have h2 := pot_step hL hD H hY hk' hgood hp
    have h3 := hV h S a₀ ω₀ H Y hY l M hmass hlast σ k hk' hgood f p hp
    have h4 : value S l Y σ₀ 0 - ∑ j ∈ range (k + 1), loss S l M j - 1 / 20 * M ≤
        ∑ τ, p τ * (value S l Y (Function.update σ k τ) (k + 1) -
          4 * (2 * h : ℕ) / S.P.a * M * pot S Y (Function.update σ k τ) (k + 1)) := by
      have e : ∑ τ, p τ * (value S l Y (Function.update σ k τ) (k + 1) -
          4 * (2 * h : ℕ) / S.P.a * M * pot S Y (Function.update σ k τ) (k + 1)) =
          ∑ τ, p τ * value S l Y (Function.update σ k τ) (k + 1) -
          4 * (2 * h : ℕ) / S.P.a * M * ∑ τ, p τ * pot S Y (Function.update σ k τ) (k + 1) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun τ _ => by ring
      have h5 : 4 * (2 * h : ℕ) / S.P.a * M * ∑ τ, p τ * pot S Y (Function.update σ k τ) (k + 1) ≤
          4 * (2 * h : ℕ) / S.P.a * M * pot S Y σ k := by gcongr
      rw [e, sum_range_succ]
      have : loss S l M k = S.P.φ / (2 * h : ℕ) * (∑ x, ∑ u, |l x u k| + 4 / S.P.s * M) := rfl
      linarith
    obtain ⟨τ, hτ, hτV⟩ := exists_of_weighted hp.nonneg hp.total h4
    exact ⟨_, hσ.update (hp.matching τ hτ).1 (hp.matching τ hτ).2, hτV⟩

/-! ## The approximate theorem on vertex pairs -/

/-- Every linear form is almost reached by a sequence of `2 h - 1` disjoint perfect matchings. -/
theorem plan_of_steps (hSh : ShiftedWeight) (hDr : Draw) (hL : LineStep) (hD : CodegreeStep) (hS : PotentialStart)
    (hG : PotentialGood) (hV : ValueStep) (hVR : ValueRange) (hE : EndDegrees) (hA : Absorption) {S : Setup} {a₀ ω₀ : ℝ}
    (ha₀ : 0 < a₀) (H : S.Valid h a₀ ω₀) {Y l : Vtx h → Vtx h → ℕ → ℝ} (hY : Base a₀ ω₀ Y) (hl : ∀ x j, l x x j = 0)
    (hA3 : ∀ x u, ∑ j ∈ Ico S.m (2 * h - 1), Y x u j ≤ 3 / S.b)
    (hlast : ∑ x, ∑ u, ∑ j ∈ Ico S.m (2 * h - 1), |l x u j| * Y x u j ≤ 2 / S.b * mass l Y (2 * h - 1)) :
    ∃ σ, Compatible σ (2 * h - 1) ∧
      ∑ x, ∑ u, ∑ j ∈ range (2 * h - 1), l x u j * Y x u j - 1 / 3 * mass l Y (2 * h - 1) ≤
        ∑ j ∈ range (2 * h - 1), ∑ x, l x (σ j x) j := by
  classical
  have hn := H.n_pos
  have hm : (0 : ℝ) < S.m := by exact_mod_cast H.m_pos
  have hb : (0 : ℝ) < S.b := by exact_mod_cast H.b_pos
  have hq : (0 : ℝ) < S.q := by exact_mod_cast H.q_pos
  have hmn := H.m_lt.le
  have hW := hSh h S a₀ ω₀ H Y hY hA3
  set Z := shifted Y S.m S.tgt with hZ
  set M₀ := mass l Y (2 * h - 1) with hM₀
  have hY0 : ∀ x u, ∀ j < 2 * h - 1, 0 ≤ Y x u j := by
    intro x u j hj
    by_cases hx : x = u
    · subst hx; rw [hY.diag]
    · exact (by positivity : 0 ≤ a₀ / (2 * h : ℕ)).trans (hY.lower x u hx j hj)
  -- `|l| ≤ (N / a₀) |l| Y`
  have hlY : ∀ x u, ∀ j < 2 * h - 1, |l x u j| ≤ (2 * h : ℕ) / a₀ * (|l x u j| * Y x u j) := by
    intro x u j hj
    by_cases hx : x = u
    · subst hx; simp [hl]
    have h2 : 1 ≤ (2 * h : ℕ) / a₀ * Y x u j := by
      calc (1 : ℝ) = (2 * h : ℕ) / a₀ * (a₀ / (2 * h : ℕ)) := by field_simp
        _ ≤ _ := by gcongr; exact hY.lower x u hx j hj
    calc |l x u j| = |l x u j| * 1 := (mul_one _).symm
      _ ≤ |l x u j| * ((2 * h : ℕ) / a₀ * Y x u j) := by gcongr
      _ = _ := by ring
  have hM0 : 0 ≤ M₀ := sum_nonneg fun x _ => sum_nonneg fun u _ => sum_nonneg fun j hj =>
    mul_nonneg (abs_nonneg _) (hY0 x u j (mem_range.1 hj))
  -- effect of the modification of the weights
  set δ : ℝ := 3 / (S.b * S.m) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hdiff : ∀ x u j, x ≠ u → |Z x u j - Y x u j| ≤ δ := by
    intro x u j hx
    have h1 : 0 ≤ ∑ j ∈ Ico S.m (2 * h - 1), Y x u j := sum_nonneg fun j hj => hY0 x u j (mem_Ico.1 hj).2
    have h2 := hA3 x u
    have h3 := (H.tgt_pos x u).le
    have h4 := (H.tgt_le x u).trans H.beta_le
    have e : Z x u j - Y x u j = (∑ i ∈ Ico S.m (2 * h - 1), Y x u i - S.tgt x u) / S.m := by
      simp [hZ, shifted, hx]
    rw [e, abs_div, abs_of_pos hm, hδ, ← div_div]
    gcongr
    rw [abs_le]; constructor <;> linarith
  have hprod : ∀ x u, ∀ j < 2 * h - 1, |l x u j * Z x u j - l x u j * Y x u j| ≤
      δ * ((2 * h : ℕ) / a₀) * (|l x u j| * Y x u j) := by
    intro x u j hj
    by_cases hx : x = u
    · subst hx; simp [hl]
    rw [← mul_sub, abs_mul]
    calc |l x u j| * |Z x u j - Y x u j| ≤ ((2 * h : ℕ) / a₀ * (|l x u j| * Y x u j)) * δ :=
          mul_le_mul (hlY x u j hj) (hdiff x u j hx) (abs_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (hY0 x u j hj)))
      _ = _ := by ring
  have hcost := H.cost
  set c₁ : ℝ := δ * ((2 * h : ℕ) / a₀) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set c₂ : ℝ := 2 / S.b * (S.β / S.q * ((2 * h : ℕ) / a₀)) with hc₂
  have hβ := H.beta_pos
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hcs : 2 / S.b + c₂ + c₁ ≤ 1 / 10 := by
    calc _ = _ := by rw [hc₂, hc₁, hδ]; ring
      _ ≤ _ := hcost
  have h2b : 0 ≤ 2 / (S.b : ℝ) := by positivity
  -- sizes
  have hsplit : ∀ F : Vtx h → Vtx h → ℕ → ℝ, ∑ x, ∑ u, ∑ j ∈ range (2 * h - 1), F x u j =
      ∑ x, ∑ u, ∑ j ∈ range S.m, F x u j + ∑ x, ∑ u, ∑ j ∈ Ico S.m (2 * h - 1), F x u j := by
    intro F
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => (sum_range_add_sum_Ico _ hmn).symm
  have hlast0 : 0 ≤ ∑ x, ∑ u, ∑ j ∈ Ico S.m (2 * h - 1), |l x u j| * Y x u j :=
    sum_nonneg fun x _ => sum_nonneg fun u _ => sum_nonneg fun j hj =>
      mul_nonneg (abs_nonneg _) (hY0 x u j (mem_Ico.1 hj).2)
  have hfirst : ∑ x, ∑ u, ∑ j ∈ range S.m, |l x u j| * Y x u j ≤ M₀ := by
    have := hsplit fun x u j => |l x u j| * Y x u j
    have e : M₀ = ∑ x, ∑ u, ∑ j ∈ range (2 * h - 1), |l x u j| * Y x u j := rfl
    linarith
  have hdiffsum : |∑ x, ∑ u, ∑ j ∈ range S.m, l x u j * Z x u j - ∑ x, ∑ u, ∑ j ∈ range S.m, l x u j * Y x u j| ≤
      c₁ * M₀ := by
    simp only [← sum_sub_distrib]
    calc _ ≤ ∑ x, ∑ u, ∑ j ∈ range S.m, |l x u j * Z x u j - l x u j * Y x u j| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun u _ => abs_sum_le_sum_abs _ _))
      _ ≤ ∑ x, ∑ u, ∑ j ∈ range S.m, c₁ * (|l x u j| * Y x u j) :=
          sum_le_sum fun x _ => sum_le_sum fun u _ => sum_le_sum fun j hj =>
            hprod x u j ((mem_range.1 hj).trans_le hmn)
      _ = c₁ * ∑ x, ∑ u, ∑ j ∈ range S.m, |l x u j| * Y x u j := by simp only [mul_sum]
      _ ≤ _ := by gcongr
  have hmassZ : mass l Z S.m ≤ (1 + c₁) * M₀ := by
    calc mass l Z S.m ≤ ∑ x, ∑ u, ∑ j ∈ range S.m, (1 + c₁) * (|l x u j| * Y x u j) := by
          refine sum_le_sum fun x _ => sum_le_sum fun u _ => sum_le_sum fun j hj => ?_
          have hj' := (mem_range.1 hj).trans_le hmn
          have h1 := (le_abs_self _).trans (hprod x u j hj')
          have h2 := (neg_abs_le _).trans' (neg_le_neg (hprod x u j hj'))
          have h3 : |l x u j| * Z x u j - |l x u j| * Y x u j ≤ c₁ * (|l x u j| * Y x u j) := by
            rcases le_total 0 (l x u j) with h0 | h0
            · rw [abs_of_nonneg h0] at *; exact h1
            · rw [abs_of_nonpos h0] at *; linarith
          linarith
      _ = (1 + c₁) * ∑ x, ∑ u, ∑ j ∈ range S.m, |l x u j| * Y x u j := by simp only [mul_sum]
      _ ≤ _ := by gcongr
  have hlc : lastCost S l ≤ c₂ * M₀ := by
    calc lastCost S l ≤ ∑ x, ∑ u, ∑ j ∈ Ico S.m (2 * h - 1),
          S.β / S.q * ((2 * h : ℕ) / a₀) * (|l x u j| * Y x u j) := by
          refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
          have h1 : ∑ j ∈ Ico S.m (2 * h - 1), |l x u j| ≤
              ∑ j ∈ Ico S.m (2 * h - 1), (2 * h : ℕ) / a₀ * (|l x u j| * Y x u j) :=
            sum_le_sum fun j hj => hlY x u j (mem_Ico.1 hj).2
          calc _ ≤ (∑ j ∈ Ico S.m (2 * h - 1), (2 * h : ℕ) / a₀ * (|l x u j| * Y x u j)) * S.β / S.q := by
                gcongr
                · exact (H.tgt_pos x u).le
                · exact (sum_nonneg fun j _ => abs_nonneg _).trans h1
                · exact H.tgt_le x u
            _ = _ := by rw [mul_div_assoc, sum_mul]; exact sum_congr rfl fun j _ => by ring
      _ = S.β / S.q * ((2 * h : ℕ) / a₀) * ∑ x, ∑ u, ∑ j ∈ Ico S.m (2 * h - 1), |l x u j| * Y x u j := by
          simp only [mul_sum]
      _ ≤ S.β / S.q * ((2 * h : ℕ) / a₀) * (2 / S.b * M₀) := by gcongr
      _ = _ := by rw [hc₂]; ring
  -- the sequential phase
  have hc₁' : c₁ ≤ 1 / 10 := by linarith
  have hc₂' : c₂ ≤ 1 / 10 := by linarith
  obtain ⟨M, hMpos, hMmass, hMlast, hMle⟩ : ∃ M : ℝ, 0 < M ∧ mass l Z S.m ≤ M ∧ lastCost S l ≤ M ∧
      (M ≤ 11 / 10 * M₀ ∨ M₀ = 0) := by
    rcases hM0.eq_or_lt with h0 | h0
    · refine ⟨1, one_pos, ?_, ?_, Or.inr h0.symm⟩
      · rw [← h0, mul_zero] at hmassZ; linarith
      · rw [← h0, mul_zero] at hlc; linarith
    · refine ⟨11 / 10 * M₀, by positivity, hmassZ.trans ?_, hlc.trans ?_, Or.inl le_rfl⟩
      · gcongr; linarith
      · gcongr; linarith
  obtain ⟨σ, hσ, hσV⟩ := greedy hDr hL hD hS hG hV hVR H hW hl hMpos hMmass hMlast (fun _ => 1) S.m le_rfl
  have hloss := sum_loss_le H hW hl hMpos.le hMmass le_rfl
  have hpot0 : 0 ≤ pot S Z σ S.m := by
    unfold pot linePot coPot
    refine add_nonneg (add_nonneg (by positivity) (by positivity)) (sum_nonneg fun b _ => sum_nonneg fun x _ =>
      sum_nonneg fun x' _ => ?_)
    split_ifs <;> positivity
  have hagood : pot S Z σ S.m ≤ 1 := by
    have h2 := hVR h S a₀ ω₀ H Z hW l M hl hMmass hMlast σ S.m le_rfl
    rw [value_zero S l Z σ (fun _ => 1)] at h2
    have ha := H.pars.a_pos
    have h4 : 1 ≤ (2 * h : ℕ) / S.P.a := by
      have := H.pars.n_large
      have := H.pars.s_pos
      have : 0 < 2 / S.P.s := by positivity
      linarith
    have h6 : M ≤ (2 * h : ℕ) / S.P.a * M := le_mul_of_one_le_left hMpos.le h4
    have e1 : 2 * (2 * h : ℕ) / S.P.a * M = 2 * ((2 * h : ℕ) / S.P.a * M) := by ring
    have e2 : 4 * (2 * h : ℕ) / S.P.a * M * 1 = 4 * ((2 * h : ℕ) / S.P.a * M) := by ring
    have h5 : 4 * (2 * h : ℕ) / S.P.a * M * pot S Z σ S.m ≤ 4 * (2 * h : ℕ) / S.P.a * M * 1 := by
      rw [e2]; rw [e1] at h2; linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hgood := hG h S a₀ ω₀ H Z hW σ S.m le_rfl hσ hagood
  -- the end
  obtain ⟨hΔ, hκ⟩ := hE h S a₀ ω₀ H Z hW σ hgood
  obtain ⟨σ', hσ', hcomp, hend⟩ := hA h S.m S.q S.Δ S.R S.T S.κ H.total H.R_pos H.T_ge H.q_ge H.kappa_ge σ hσ hΔ hκ l
  refine ⟨σ', hcomp, ?_⟩
  have hVm : value S l Z σ S.m ≤ ∑ j ∈ range (2 * h - 1), ∑ x, l x (σ' j x) j := by
    rw [← sum_range_add_sum_Ico _ hmn, value]
    refine add_le_add (le_of_eq (sum_congr rfl fun j hj => ?_)) (le_trans ?_ hend)
    · rw [hσ' j (mem_range.1 hj)]
    · rw [(sum_comm.trans (sum_congr rfl fun x _ => sum_comm) : ∑ j ∈ Ico S.m (2 * h - 1), ∑ x, ∑ u,
        (if Free σ S.m x u then l x u j else 0) / (S.q : ℝ) = _)]
      refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
      have ht := H.tgt_pos x u
      by_cases hf : Free σ S.m x u
      · simp only [coef, dens, tail, hf, if_true, Ico_self, sum_empty, zero_sub, add_zero, ← sum_div]
        have e : -((∑ j ∈ Ico S.m (2 * h - 1), |l x u j|) * S.tgt x u / S.q) * (1 / S.tgt x u) =
            (-∑ j ∈ Ico S.m (2 * h - 1), |l x u j|) / S.q := by field_simp
        rw [e]
        gcongr
        rw [← sum_neg_distrib]
        exact sum_le_sum fun j _ => neg_abs_le _
      · simp [dens, hf]
  have hV0 : value S l Z (fun _ => 1) 0 = ∑ x, ∑ u, ∑ j ∈ range S.m, l x u j * Z x u j - lastCost S l := by
    simp only [value, range_zero, sum_empty, zero_add, lastCost, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
    by_cases hx : x = u
    · subst hx; simp [dens, Free, hl]
    · have ht : tail Z S.tgt S.m 0 x u = 1 := by
        have := hW.cell x u hx
        rw [tail, ← range_eq_Ico, this]; ring
      have hf : Free (fun _ => (1 : Equiv.Perm (Vtx h))) 0 x u := ⟨hx, fun j hj => absurd hj (by omega)⟩
      rw [dens, if_pos hf, ht, div_one, mul_one, coef, range_eq_Ico]
  have hlastl : ∑ x, ∑ u, ∑ j ∈ Ico S.m (2 * h - 1), l x u j * Y x u j ≤ 2 / S.b * M₀ :=
    (sum_le_sum fun x _ => sum_le_sum fun u _ => sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (hY0 x u j (mem_Ico.1 hj).2)).trans hlast
  have hs := hsplit fun x u j => l x u j * Y x u j
  have hd := (abs_le.1 hdiffsum).1
  have hpos4 : 0 ≤ 4 * (2 * h : ℕ) / S.P.a * M * pot S Z σ S.m := by
    have := H.pars.a_pos; positivity
  rcases hMle with hMle | h0
  · nlinarith
  · -- the form vanishes
    have hz : ∀ x u, ∀ j < 2 * h - 1, l x u j = 0 := by
      intro x u j hj
      have h1 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun u _ => sum_nonneg fun j hj =>
        mul_nonneg (abs_nonneg _) (hY0 x u j (mem_range.1 hj))).1 h0 x (mem_univ _)
      have h2 := (sum_eq_zero_iff_of_nonneg fun u _ => sum_nonneg fun j hj =>
        mul_nonneg (abs_nonneg _) (hY0 x u j (mem_range.1 hj))).1 h1 u (mem_univ _)
      have h3 := (sum_eq_zero_iff_of_nonneg fun j hj =>
        mul_nonneg (abs_nonneg _) (hY0 x u j (mem_range.1 hj))).1 h2 j (mem_range.2 hj)
      have h4 := hlY x u j hj
      rw [h3, mul_zero] at h4
      exact abs_eq_zero.1 (le_antisymm h4 (abs_nonneg _))
    have e1 : ∑ x, ∑ u, ∑ j ∈ range (2 * h - 1), l x u j * Y x u j = 0 :=
      sum_eq_zero fun x _ => sum_eq_zero fun u _ => sum_eq_zero fun j hj => by rw [hz x u j (mem_range.1 hj), zero_mul]
    have e2 : ∑ j ∈ range (2 * h - 1), ∑ x, l x (σ' j x) j = 0 :=
      sum_eq_zero fun j hj => sum_eq_zero fun x _ => hz _ _ j (mem_range.1 hj)
    rw [e1, e2, h0]; norm_num

/-! ## The main theorem -/

/-- **Conditional theorem**: the steps of `Steps.lean` imply the main theorem. -/
theorem main_of_steps (hDu : Duality) (hB : Blocks) (hSh : ShiftedWeight) (hDr : Draw) (hL : LineStep) (hD : CodegreeStep)
    (hS : PotentialStart) (hG : PotentialGood) (hV : ValueStep) (hVR : ValueRange) (hE : EndDegrees) (hA : Absorption)
    (hK : Constants) : FactorMainTheorem := by
  intro c hc
  have ha₀ : 0 < min c 1 / 2 := by positivity
  obtain ⟨κ, hκ, h₀, hset⟩ := hK (min c 1 / 2) ha₀ (by have := min_le_right c 1; linarith)
  refine ⟨2 / 3 * κ, by positivity, 2 * h₀ + 2, fun N hN hNe w hw hlow hup => ?_⟩
  obtain ⟨h, rfl⟩ : ∃ h, N = 2 * h := by obtain ⟨r, hr⟩ := hNe; exact ⟨r, by omega⟩
  obtain ⟨S, H⟩ := hset h (by omega)
  have hn := H.n_pos
  have hh := H.h_pos
  have hlog : 0 < Real.log (2 * h : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * h))
  set a₀ := min c 1 / 2 with ha₀'
  set ω₀ := κ / Real.log (2 * h : ℕ) with hω₀
  have hω₀0 : 0 < ω₀ := by positivity
  refine hDu (2 * h) w (fun e j => (by positivity : 0 < c / (2 * h : ℕ)).trans_le (hlow e j)) hw fun Y hY hYw l => ?_
  have hYl : ∀ e j, a₀ / (2 * h : ℕ) ≤ Y e j := fun e j => by
    refine le_trans ?_ (hYw e j).1
    refine le_trans ?_ (div_le_div_of_nonneg_right (hlow e j) (by norm_num : (0 : ℝ) ≤ 2))
    rw [ha₀', div_right_comm]
    gcongr
    exact min_le_left _ _
  have hYu : ∀ e j, Y e j ≤ ω₀ := fun e j => by
    refine (hYw e j).2.trans ?_
    calc 3 / 2 * w e j ≤ 3 / 2 * (2 / 3 * κ / Real.log (2 * h : ℕ)) := by gcongr; exact hup e j
      _ = ω₀ := by rw [hω₀]; ring
  have hY0 : ∀ e j, 0 ≤ Y e j := fun e j => (by positivity : 0 ≤ a₀ / (2 * h : ℕ)).trans (hYl e j)
  have hmn := H.m_lt.le
  let E : Vtx h ≃ Fin (2 * h) := Fintype.equivOfCardEq (by simp [mul_comm])
  -- choice of the last colours
  obtain ⟨ρ, hρ3, hρ2⟩ := hB (2 * h - 1) S.m S.q S.b (by have := H.total; omega) H.blocks H.b_pos (Vtx h × Vtx h)
    (fun i j => pairs (fun e => Y e j) (E i.1) (E i.2))
    (fun i j => pairs (fun e => |l e j| * Y e j) (E i.1) (E i.2)) ω₀ S.t H.t_pos H.t_le
    (by
      refine lt_of_le_of_lt (le_of_eq ?_) H.t_ge
      congr 1
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast; ring)
    (fun i j => by
      by_cases hx : E i.1 = E i.2
      · rw [hx, pairs_self]
      · rw [pairs_of_ne _ hx]; exact hY0 _ _)
    (fun i j => by
      by_cases hx : E i.1 = E i.2
      · rw [hx, pairs_self]; exact hω₀0.le
      · rw [pairs_of_ne _ hx]; exact hYu _ _)
    (fun i => by
      by_cases hx : E i.1 = E i.2
      · simp [hx, pairs_self]
      · simp only [pairs_of_ne _ hx]; exact (hY.edge _).le)
    (fun i j => by
      by_cases hx : E i.1 = E i.2
      · rw [hx, pairs_self]
      · rw [pairs_of_ne _ hx]; exact mul_nonneg (abs_nonneg _) (hY0 _ _))
  have hIco : ∀ (G : ℕ → ℝ) (F : Fin (2 * h - 1) → ℝ), (∀ j : Fin (2 * h - 1), G j = F j) →
      ∑ j ∈ Ico S.m (2 * h - 1), G j = ∑ j with S.m ≤ j.1, F j := by
    intro G F hGF
    have e1 : ∑ j ∈ Ico S.m (2 * h - 1), G j = ∑ j ∈ range (2 * h - 1), if S.m ≤ j then G j else 0 := by
      rw [← sum_filter]
      congr 1; ext j; simp [and_comm]
    rw [e1, ← Fin.sum_univ_eq_sum_range (fun j => if S.m ≤ j then G j else 0), sum_filter]
    exact sum_congr rfl fun j _ => by rw [hGF]
  have hbase := base_arr E ρ hω₀0.le hY hYl hYu
  obtain ⟨σ, hσ, hσV⟩ := plan_of_steps hSh hDr hL hD hS hG hV hVR hE hA ha₀ H hbase (l := arr E ρ l) (arr_diag E ρ l)
    (fun x u => by
      rw [hIco _ (fun j => pairs (fun e => Y e (ρ j)) (E x) (E u)) (arr_fin E ρ Y x u)]
      exact hρ3 (x, u))
    (by
      rw [mass_arr]
      have e1 : ∑ x, ∑ u, ∑ j ∈ Ico S.m (2 * h - 1), |arr E ρ l x u j| * arr E ρ Y x u j =
          ∑ i : Vtx h × Vtx h, ∑ j with S.m ≤ j.1, pairs (fun e => |l e (ρ j)| * Y e (ρ j)) (E i.1) (E i.2) := by
        refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
        refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => hIco _ _ fun j => ?_
        rw [arr_fin, arr_fin, pairs_abs, pairs_mul]
      have e2 : ∑ i : Vtx h × Vtx h, ∑ j, pairs (fun e => |l e j| * Y e j) (E i.1) (E i.2) =
          2 * ∑ e, ∑ c, |l e c| * Y e c := by
        rw [Fintype.sum_prod_type, ← mass_arr E ρ l Y, mass]
        refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
        rw [← Fin.sum_univ_eq_sum_range (fun j => |arr E ρ l x u j| * arr E ρ Y x u j), ← Equiv.sum_comp ρ]
        exact sum_congr rfl fun j _ => by rw [arr_fin, arr_fin, pairs_abs, pairs_mul]
      rw [e1, ← e2]
      exact hρ2)
  obtain ⟨C, hC⟩ := factorization_of_compatible E ρ hσ l
  refine ⟨C, ?_⟩
  rw [sum_mul_arr, mass_arr, ← hC] at hσV
  linarith

end Marginals.Factor
