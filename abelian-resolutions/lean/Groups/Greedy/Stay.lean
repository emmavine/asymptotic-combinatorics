module

public import Groups.Greedy.Step

/-!
# The greedy procedure stays close to its heuristic

The degrees of the vertices and the traces on the test sets, normalised by the expected powers of `p_j`, are the coupled
coordinates of `Coupled.lean`.
-/

@[expose] public section

namespace Groups.Grd

open Finset Schedules

variable {V F : Type} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] (X : Hyp V F)

/-! ## The coordinates -/

def dc (w : F → ℝ) (u : V) (f : F) : ℝ := if u ∈ vs X f then w f else 0

def dA (u : V) (f : F) : Finset V := (vs X f).erase u

noncomputable def sc {σ : Type} (S : σ → Finset V) (m : σ → ℝ) (s : σ) (v : V) : ℝ := if v ∈ S s then (m s)⁻¹ else 0

/-- The normalised degrees and the normalised traces. -/
noncomputable def YY {σ : Type} (w : F → ℝ) (η : ℝ) (S : σ → Finset V) (m : σ → ℝ) : V ⊕ σ → List (Option F) → ℝ
  | .inl u, h => cnt X (dc X w u) (dA X u) h / pj η h.length ^ 3
  | .inr s, h => cnt X (sc S m s) (fun v => {v}) h / pj η h.length ^ 1

variable {X}
variable {σ : Type} {w : F → ℝ} {η : ℝ} {S : σ → Finset V} {m : σ → ℝ} {h : List (Option F)}

theorem YY_inl_nil (u : V) : YY X w η S m (.inl u) [] = ∑ f, if u ∈ vs X f then w f else 0 := by
  simp [YY, cnt, alive_nil, pj, dc]

theorem YY_inr_nil (s : σ) : YY X w η S m (.inr s) [] = (S s).card / m s := by
  simp [YY, cnt, alive_nil, pj, sc, div_eq_mul_inv]

/-- The probability of removal of a living vertex. -/
theorem rem_eq (hp : pj η h.length ≠ 0) {v : V} (hv : v ∈ alive X h) :
    rem X w η h v = η / pj η h.length * YY X w η S m (.inl v) h := by
  simp only [YY, rem, cnt, rate, sum_div, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  unfold dc dA
  by_cases h1 : v ∈ vs X f
  · have e : (vs X f).erase v ⊆ alive X h ↔ vs X f ⊆ alive X h := erase_subset_iff_of_mem hv
    by_cases h2 : vs X f ⊆ alive X h
    · rw [if_pos h1, if_pos h2, if_pos (e.2 h2), if_pos h1]; field_simp
    · rw [if_pos h1, if_neg h2, if_neg fun q => h2 (e.1 q)]; simp
  · simp [h1]

theorem YY_inr (s : σ) : YY X w η S m (.inr s) h = (S s ∩ alive X h).card / m s / pj η h.length := by
  simp only [YY, cnt, sc, pow_one]
  congr 1
  have : ∀ v, (if ({v} : Finset V) ⊆ alive X h then (if v ∈ S s then (m s)⁻¹ else 0) else 0) =
      if v ∈ S s ∩ alive X h then (m s)⁻¹ else 0 := by
    intro v
    by_cases h1 : v ∈ S s <;> by_cases h2 : v ∈ alive X h <;> simp [h1, h2]
  simp only [this, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rfl

/-- The total probability of a selection. -/
theorem four_total : 4 * ∑ f, rate X w η h f = ∑ v ∈ alive X h, rem X w η h v := by
  unfold rem
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]
  by_cases h1 : vs X f ⊆ alive X h
  · rw [inter_eq_right.2 h1, card_vs]; norm_num
  · unfold rate; rw [if_neg h1]; ring

/-! ## The sum of the rates -/

theorem pj_step (j : ℕ) : pj η (j + 1) = pj η j - η := by unfold pj; push_cast; ring

theorem sum_rates {ps : ℝ} {N : ℕ} (ps0 : 0 < ps) (η0 : 0 ≤ η) (hN : ∀ j ≤ N, ps ≤ pj η j) :
    ∑ j ∈ range N, η / pj η j ≤ -Real.log ps := by
  have key : ∀ M ≤ N, ∑ j ∈ range M, η / pj η j ≤ -Real.log (pj η M) := by
    intro M
    induction M with
    | zero => intro _; simp [pj]
    | succ M ih =>
      intro hM
      have p0 : 0 < pj η M := ps0.trans_le (hN M (by omega))
      have p1 : 0 < pj η (M + 1) := ps0.trans_le (hN _ hM)
      rw [sum_range_succ]
      have a := Real.log_le_sub_one_of_pos (div_pos p1 p0)
      rw [Real.log_div p1.ne' p0.ne', pj_step] at a
      have b : (pj η M - η) / pj η M - 1 = -(η / pj η M) := by field_simp; ring
      rw [b] at a
      rw [pj_step]
      linarith [ih (by omega)]
  refine (key N le_rfl).trans (neg_le_neg (Real.log_le_log ps0 (hN N le_rfl)))

/-! ## One step, one coordinate -/

section One

variable {κ : Type} {Y : κ → List (Option F) → ℝ} {δ : ℝ} (w0 : ∀ f, 0 ≤ w f) (η0 : 0 ≤ η)
variable {O : Type} [Fintype O] {c : O → ℝ} {A : O → Finset V} {e : ℕ} {ω κ₀ ρ ps : ℝ}

include w0 η0

theorem var_one (g : Go Y δ X w η h) (hw : ∀ f, w f ≤ ω) (ω0 : 0 ≤ ω) (c0 : ∀ o, 0 ≤ c o) (he : e = 1 ∨ e = 3)
    (cA : ∀ o, c o ≠ 0 → (A o).card = e) (ps0 : 0 < ps) (ps1 : ps ≤ 1) (hp : ps ≤ pj η h.length)
    (hp' : ps ≤ pj η (h.length + 1)) (hη : η / pj η h.length ≤ 1 / 2) (ρ0 : 0 ≤ ρ)
    (hρ : ∀ v ∈ alive X h, |rem X w η h v - η / pj η h.length| ≤ η / pj η h.length * ρ)
    (hy : cnt X c A h ≤ 2 * pj η h.length ^ e) (κ0 : 0 ≤ κ₀) (hκ : ∀ v, ∑ o, (if v ∈ A o then c o else 0) ≤ κ₀)
    (small : ρ + 3 * (ω / pj η h.length ^ 3) ≤ 1) :
    (ker Y δ X w η w0 η0).mean (fun a => (cnt X c A (h ++ [a]) / pj η (h ++ [a]).length ^ e -
      (ker Y δ X w η w0 η0).mean (fun a => cnt X c A (h ++ [a]) / pj η (h ++ [a]).length ^ e) h) ^ 2) h ≤
      384 * κ₀ * η / ps ^ 4 := by
  have p0 : 0 < pj η h.length := ps0.trans_le hp
  have e3 : e ≤ 3 := by omega
  have hl : ∀ a : Option F, pj η (h ++ [a]).length = pj η (h.length + 1) := fun a => by
    rw [List.length_append, List.length_singleton]
  simp only [hl]
  have q0 : 0 < pj η (h.length + 1) := ps0.trans_le hp'
  refine (var_cnt_le w0 η0 g c0 κ0 hκ (pow_pos q0 e)).trans ?_
  have b := (abs_le.1 (mloss_bounds w0 η0 hw ω0 c0 e3 cA p0 ρ0 hρ)).2
  have qe : pj η (h.length + 1) = pj η h.length * (1 - η / pj η h.length) := by rw [pj_step]; field_simp
  set p := pj η h.length with hpd
  set x := η / p with hx
  set C := cnt X c A h with hC
  have x0 : 0 ≤ x := div_nonneg η0 p0.le
  have C0 : 0 ≤ C := cnt_nonneg X c A c0 h
  have m1 : mloss X w η c A h ≤ 12 * p ^ e * x := by
    have h1 : (e : ℝ) * x * C ≤ 3 * x * C := by
      have : (e : ℝ) ≤ 3 := by exact_mod_cast e3
      gcongr
    have h2 : C * (x * (3 * ρ + 9 * (ω / p ^ 3))) ≤ C * (x * 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) x0) C0
    have h3 : 6 * x * C ≤ 6 * x * (2 * p ^ e) := mul_le_mul_of_nonneg_left hy (by positivity)
    nlinarith
  have r8 : (1 / 8 : ℝ) ≤ (1 - x) ^ e := by
    have a1 := pow_le_pow_left₀ (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ 1 - x) e
    refine le_trans ?_ a1
    rcases he with rfl | rfl <;> norm_num
  have ps3 : ps ^ 3 ≤ pj η (h.length + 1) ^ e :=
    (pow_le_pow_of_le_one ps0.le ps1 e3).trans (pow_le_pow_left₀ ps0.le hp' e)
  have pe : 0 < p ^ e := pow_pos p0 e
  have big : ps ^ 3 * (p ^ e * (1 / 8)) ≤ (pj η (h.length + 1) ^ e) ^ 2 := by
    have : (pj η (h.length + 1) ^ e) ^ 2 = pj η (h.length + 1) ^ e * (p ^ e * (1 - x) ^ e) := by
      rw [sq]; congr 1; rw [qe, mul_pow]
    rw [this]
    exact mul_le_mul ps3 (mul_le_mul_of_nonneg_left r8 pe.le) (by positivity) (by positivity)
  have ps3' : 0 < ps ^ 3 := by positivity
  calc 4 * κ₀ * mloss X w η c A h / (pj η (h.length + 1) ^ e) ^ 2
      ≤ 4 * κ₀ * (12 * p ^ e * x) / (ps ^ 3 * (p ^ e * (1 / 8))) := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left m1 (by positivity)) (by positivity) big
    _ = 384 * κ₀ * x / ps ^ 3 := by field_simp; ring
    _ ≤ 384 * κ₀ * (η / ps) / ps ^ 3 := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) ps3'.le
        exact div_le_div_of_nonneg_left η0 ps0 hp
    _ = _ := by field_simp

theorem jump_one (g : Go Y δ X w η h) (c0 : ∀ o, 0 ≤ c o) (he : e ≤ 3) (ps0 : 0 < ps) (ps1 : ps ≤ 1)
    (hp' : ps ≤ pj η (h.length + 1)) (κ0 : 0 ≤ κ₀) (hκ : ∀ v, ∑ o, (if v ∈ A o then c o else 0) ≤ κ₀) (a : Option F) :
    |cnt X c A (h ++ [a]) / pj η (h ++ [a]).length ^ e -
      (ker Y δ X w η w0 η0).mean (fun a => cnt X c A (h ++ [a]) / pj η (h ++ [a]).length ^ e) h| ≤ 4 * κ₀ / ps ^ 3 := by
  have hl : ∀ a : Option F, pj η (h ++ [a]).length = pj η (h.length + 1) := fun a => by
    rw [List.length_append, List.length_singleton]
  simp only [hl]
  have q0 : 0 < pj η (h.length + 1) := ps0.trans_le hp'
  refine (jump_le w0 η0 g c0 κ0 hκ (pow_pos q0 e) a).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    ((pow_le_pow_of_le_one ps0.le ps1 he).trans (pow_le_pow_left₀ ps0.le hp' e))

end One

end Groups.Grd
