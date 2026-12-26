module

public import Groups.Greedy.Stay

/-!
# All the coordinates stay close to their initial values
-/

@[expose] public section

namespace Groups.Grd

open Finset Schedules

variable {V F : Type} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

/-- The numerical conditions on the parameters. -/
structure Par {V F : Type} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] (X : Hyp V F) {σ : Type} (w : F → ℝ)
    (S : σ → Finset V) (m : σ → ℝ) (η ω κ ε δ ps : ℝ) (N : ℕ) : Prop where
  w0 : ∀ f, 0 ≤ w f
  η0 : 0 < η
  hw : ∀ f, w f ≤ ω
  hd : ∀ u, |∑ f, (if u ∈ vs X f then w f else 0) - 1| ≤ ε
  ωκ : ω ≤ κ
  κ0 : 0 < κ
  m0 : ∀ s, 0 < m s
  mκ : ∀ s, (m s)⁻¹ ≤ κ
  mS : ∀ s, ((S s).card : ℝ) ≤ m s
  ps0 : 0 < ps
  ps1 : ps ≤ 1
  hη : η ≤ ps / 2
  hN : N * η ≤ 1 - ps
  δ0 : 0 ≤ δ
  small : δ + ε + 3 * (ω / ps ^ 3) ≤ 1
  tot : ∃ s, S s = univ ∧ η * (1 + ε + δ) * ((1 + δ) * m s) ≤ 4

variable {X : Hyp V F} {σ : Type} {w : F → ℝ} {S : σ → Finset V} {m : σ → ℝ} {η ω κ ε δ ps : ℝ} {N : ℕ}

namespace Par

variable (P : Par X w S m η ω κ ε δ ps N)
include P

theorem pj_ge {j : ℕ} (hj : j ≤ N) : ps ≤ pj η j := by
  unfold pj
  have : (j : ℝ) * η ≤ N * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) P.η0.le
  linarith [P.hN]

theorem pj_le (j : ℕ) : pj η j ≤ 1 := by
  unfold pj
  have : 0 ≤ (j : ℝ) * η := mul_nonneg (Nat.cast_nonneg j) P.η0.le
  linarith

theorem half {j : ℕ} (hj : j ≤ N) : η / pj η j ≤ 1 / 2 := by
  rw [div_le_iff₀ (P.ps0.trans_le (P.pj_ge hj))]
  linarith [P.pj_ge hj, P.hη]

theorem ω0 (f : F) : 0 ≤ ω := (P.w0 f).trans (P.hw f)

theorem init_inl (u : V) : |YY X w η S m (.inl u) [] - 1| ≤ ε := by rw [YY_inl_nil]; exact P.hd u

theorem init_inr (s : σ) : 0 ≤ YY X w η S m (.inr s) [] ∧ YY X w η S m (.inr s) [] ≤ 1 := by
  rw [YY_inr_nil]
  exact ⟨div_nonneg (Nat.cast_nonneg _) (P.m0 s).le, (div_le_one (P.m0 s)).2 (P.mS s)⟩

/-- The probabilities of removal, when the degrees have moved by at most `z`. -/
theorem rem_near {h : List (Option F)} (hh : h.length ≤ N) {z : ℝ}
    (hz : ∀ y, |YY X w η S m y h - YY X w η S m y []| ≤ z) :
    ∀ v ∈ alive X h, |rem X w η h v - η / pj η h.length| ≤ η / pj η h.length * (z + ε) := by
  intro v hv
  have p0 := P.ps0.trans_le (P.pj_ge hh)
  rw [rem_eq (S := S) (m := m) p0.ne' hv]
  have e : η / pj η h.length * YY X w η S m (.inl v) h - η / pj η h.length =
      η / pj η h.length * (YY X w η S m (.inl v) h - 1) := by ring
  rw [e, abs_mul, abs_of_nonneg (div_nonneg P.η0.le p0.le)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg P.η0.le p0.le)
  have a := abs_le.1 (hz (.inl v))
  have b := abs_le.1 (P.init_inl v)
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- As long as the coordinates are good, the total probability is at most one. -/
theorem total_le {h : List (Option F)} (hh : h.length ≤ N) (g : Coup.Gd (YY X w η S m) δ h) :
    ∑ f, rate X w η h f ≤ 1 := by
  obtain ⟨s, hs, ht⟩ := P.tot
  have p0 := P.ps0.trans_le (P.pj_ge hh)
  have now : ∀ y, |YY X w η S m y h - YY X w η S m y []| ≤ δ := by simpa using g h.length le_rfl
  have x0 : 0 ≤ η / pj η h.length := div_nonneg P.η0.le p0.le
  have a1 : ∑ v ∈ alive X h, rem X w η h v ≤ (alive X h).card * (η / pj η h.length * (1 + ε + δ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    have := (abs_le.1 (P.rem_near hh now v hv)).2
    linarith
  have a2 : ((alive X h).card : ℝ) ≤ (1 + δ) * m s * pj η h.length := by
    have b := (abs_le.1 (now (.inr s))).2
    have b' := (P.init_inr s).2
    have b2 : YY X w η S m (.inr s) h ≤ 1 + δ := by linarith
    rw [YY_inr, hs, univ_inter, div_le_iff₀ p0, div_le_iff₀ (P.m0 s)] at b2
    linarith
  have ε0 : 0 ≤ ε ∨ (alive X h).card = 0 := by
    rcases (alive X h).eq_empty_or_nonempty with q | ⟨v, _⟩
    · right; rw [q, card_empty]
    · left; exact (abs_nonneg _).trans (P.hd v)
  have a3 : 4 * ∑ f, rate X w η h f ≤ 4 := by
    rw [four_total]
    rcases ε0 with ε0 | z
    · refine a1.trans (le_trans (mul_le_mul_of_nonneg_right a2 (mul_nonneg x0 (by linarith [P.δ0]))) ?_)
      refine le_trans (le_of_eq ?_) ht
      field_simp
    · rw [z] at a1
      push_cast at a1; linarith
  linarith

theorem go {h : List (Option F)} (hh : h.length ≤ N) (g : Coup.Gd (YY X w η S m) δ h) :
    Go (YY X w η S m) δ X w η h := ⟨g, P.total_le hh g⟩

/-- The three estimates for one count. -/
theorem three {h : List (Option F)} (hh : h.length < N) (g : Coup.Gd (YY X w η S m) δ h) (ω0 : 0 ≤ ω) (ε0 : 0 ≤ ε)
    {O : Type} [Fintype O] {c : O → ℝ} {A : O → Finset V} {e : ℕ} (c0 : ∀ o, 0 ≤ c o) (he : e = 1 ∨ e = 3)
    (cA : ∀ o, c o ≠ 0 → (A o).card = e) (hκ : ∀ v, ∑ o, (if v ∈ A o then c o else 0) ≤ κ)
    (hy : cnt X c A h / pj η h.length ^ e ≤ 2) :
    (∀ z, 0 ≤ z → (∀ y, |YY X w η S m y h - YY X w η S m y []| ≤ z) →
      |(ker (YY X w η S m) δ X w η P.w0 P.η0.le).mean (fun a => cnt X c A (h ++ [a]) / pj η (h ++ [a]).length ^ e) h -
        cnt X c A h / pj η h.length ^ e| ≤ 48 * (η / max ps (pj η h.length)) * (z + (ε + η / ps + 3 * (ω / ps ^ 3)))) ∧
    (∀ a, |cnt X c A (h ++ [a]) / pj η (h ++ [a]).length ^ e -
      (ker (YY X w η S m) δ X w η P.w0 P.η0.le).mean (fun a => cnt X c A (h ++ [a]) / pj η (h ++ [a]).length ^ e) h| ≤
        4 * κ / ps ^ 3) ∧
    (ker (YY X w η S m) δ X w η P.w0 P.η0.le).mean (fun a => (cnt X c A (h ++ [a]) / pj η (h ++ [a]).length ^ e -
      (ker (YY X w η S m) δ X w η P.w0 P.η0.le).mean (fun a => cnt X c A (h ++ [a]) / pj η (h ++ [a]).length ^ e) h) ^ 2) h ≤
      384 * κ * η / ps ^ 4 := by
  have hp := P.pj_ge hh.le
  have hp' := P.pj_ge (show h.length + 1 ≤ N from hh)
  have p0 := P.ps0.trans_le hp
  have G := P.go hh.le g
  have now : ∀ y, |YY X w η S m y h - YY X w η S m y []| ≤ δ := by simpa using g h.length le_rfl
  have hy' : cnt X c A h ≤ 2 * pj η h.length ^ e := (div_le_iff₀ (pow_pos p0 e)).1 hy
  have t1 : ω / pj η h.length ^ 3 ≤ ω / ps ^ 3 :=
    div_le_div_of_nonneg_left ω0 (pow_pos P.ps0 3) (pow_le_pow_left₀ P.ps0.le hp 3)
  have t2 : η / pj η h.length ≤ η / ps := div_le_div_of_nonneg_left P.η0.le P.ps0 hp
  refine ⟨fun z z0 hz => ?_, fun a => jump_one P.w0 P.η0.le G c0 (by omega) P.ps0 P.ps1 hp' P.κ0.le hκ a, ?_⟩
  · refine (drift_le P.w0 P.η0.le G P.hw ω0 c0 he cA p0 (P.half hh.le) (by linarith) (P.rem_near hh.le hz) hy').trans ?_
    rw [max_eq_right hp]
    refine mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) (div_nonneg P.η0.le p0.le))
  · exact var_one P.w0 P.η0.le G P.hw ω0 c0 he cA P.ps0 P.ps1 hp hp' (P.half hh.le) (by linarith [P.δ0])
      (P.rem_near hh.le now) hy' P.κ0.le hκ (by linarith [P.small])

theorem dc_nonneg (u : V) (f : F) : 0 ≤ dc X w u f := by
  unfold dc; split_ifs <;> [exact P.w0 f; exact le_rfl]

theorem dc_card (u : V) (f : F) (hf : dc X w u f ≠ 0) : (dA X u f).card = 3 := by
  unfold dc at hf
  have : u ∈ vs X f := by by_contra q; exact hf (if_neg q)
  unfold dA
  rw [card_erase_of_mem this, card_vs]

theorem dc_codeg (ω0 : 0 ≤ ω) (u v : V) : ∑ f, (if v ∈ dA X u f then dc X w u f else 0) ≤ κ := by
  refine le_trans ?_ P.ωκ
  rcases eq_or_ne v u with e | e
  · rw [sum_eq_zero]
    · exact ω0
    · intro f _
      refine if_neg ?_
      rw [e]; exact notMem_erase _ _
  · refine le_trans (sum_le_sum fun f _ => ?_) (pair_le (X := X) ω0 P.hw e)
    unfold dA dc
    by_cases h1 : v ∈ vs X f <;> by_cases h2 : u ∈ vs X f <;> simp [h1, h2, e]

theorem sc_nonneg (s : σ) (v : V) : 0 ≤ sc S m s v := by
  unfold sc; split_ifs <;> [exact (inv_pos.2 (P.m0 s)).le; exact le_rfl]

theorem sc_codeg (s : σ) (v : V) : ∑ o, (if v ∈ ({o} : Finset V) then sc S m s o else 0) ≤ κ := by
  simp only [mem_singleton, sum_ite_eq, mem_univ, if_true]
  unfold sc; split_ifs
  · exact P.mκ s
  · exact P.κ0.le

/-- **All the coordinates stay within `δ` of their initial values.** -/
theorem stay [Fintype σ] [Nonempty V] (ω0 : 0 ≤ ω) {lam : ℝ} (l0 : 0 ≤ lam)
    (hδ : (lam + (ε + η / ps + 3 * (ω / ps ^ 3))) * (ps⁻¹) ^ 48 ≤ δ) :
    (ker (YY X w η S m) δ X w η P.w0 P.η0.le).pr N (fun h => ¬Coup.Gd (YY X w η S m) δ h) ≤
      Fintype.card (V ⊕ σ) * (N + 1) *
        (2 * Real.exp (-min (lam ^ 2 / (4 * (384 * κ / ps ^ 4))) (lam / (2 * (4 * κ / ps ^ 3))))) := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (P.hd (Classical.arbitrary V))
  have q1 : 0 ≤ η / ps := div_nonneg P.η0.le P.ps0.le
  have q2 : 0 ≤ ω / ps ^ 3 := div_nonneg ω0 (pow_pos P.ps0 3).le
  have κ0 := P.κ0
  have ps0 := P.ps0
  have η0 := P.η0
  have two : ∀ h : List (Option F), Coup.Gd (YY X w η S m) δ h → ∀ y, YY X w η S m y h ≤ 2 := by
    intro h g y
    have a := (abs_le.1 (g h.length le_rfl y)).2
    rw [List.take_length] at a
    have b : YY X w η S m y [] ≤ 1 + ε := by
      rcases y with u | s
      · linarith [(abs_le.1 (P.init_inl u)).2]
      · linarith [(P.init_inr s).2]
    linarith [P.small]
  have all : ∀ h : List (Option F), h.length < N → Coup.Gd (YY X w η S m) δ h → ∀ y,
      (∀ z, 0 ≤ z → (∀ y, |YY X w η S m y h - YY X w η S m y []| ≤ z) →
        |(ker (YY X w η S m) δ X w η P.w0 P.η0.le).mean (fun a => YY X w η S m y (h ++ [a])) h - YY X w η S m y h| ≤
          48 * (η / max ps (pj η h.length)) * (z + (ε + η / ps + 3 * (ω / ps ^ 3)))) ∧
      (∀ a, |YY X w η S m y (h ++ [a]) -
        (ker (YY X w η S m) δ X w η P.w0 P.η0.le).mean (fun a => YY X w η S m y (h ++ [a])) h| ≤ 4 * κ / ps ^ 3) ∧
      (ker (YY X w η S m) δ X w η P.w0 P.η0.le).mean (fun a => (YY X w η S m y (h ++ [a]) -
        (ker (YY X w η S m) δ X w η P.w0 P.η0.le).mean (fun a => YY X w η S m y (h ++ [a])) h) ^ 2) h ≤
        384 * κ * η / ps ^ 4 := by
    intro h hh g y
    have t := two h g y
    rcases y with u | s
    · exact P.three hh g ω0 ε0 (P.dc_nonneg u) (.inr rfl) (P.dc_card u) (P.dc_codeg ω0 u) t
    · exact P.three hh g ω0 ε0 (P.sc_nonneg s) (.inl rfl) (fun _ _ => card_singleton _) (P.sc_codeg s) t
  have rn : ∀ j, 0 ≤ 48 * (η / max ps (pj η j)) := fun j =>
    mul_nonneg (by norm_num) (div_nonneg η0.le (ps0.le.trans (le_max_left _ _)))
  refine Coup.coupled _ _ δ (r := fun j => 48 * (η / max ps (pj η j))) (e := ε + η / ps + 3 * (ω / ps ^ 3)) (by positivity)
    (by positivity) l0 (by positivity) rn (le_trans ?_ hδ) (fun h hh g z z0 hz y => (all h hh g y).1 z z0 hz)
    (fun h hh g y a _ => (all h hh g y).2.1 a) (fun _ => 384 * κ * η / ps ^ 4) (fun _ => by positivity) ?_
    (fun h hh g y => (all h hh g y).2.2)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_sum]
    have e : ∑ j ∈ range N, η / max ps (pj η j) = ∑ j ∈ range N, η / pj η j :=
      sum_congr rfl fun j hj => by rw [max_eq_right (P.pj_ge (mem_range.1 hj).le)]
    rw [e]
    have s := sum_rates ps0 η0.le fun j hj => P.pj_ge hj
    calc _ ≤ Real.exp (48 * -Real.log ps) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left s (by norm_num))
      _ = _ := by
        rw [← Real.log_inv, show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (inv_pos.2 ps0)]
  · rw [sum_const, card_range, nsmul_eq_mul]
    have : (N : ℝ) * η ≤ 1 := by linarith [P.hN]
    calc (N : ℝ) * (384 * κ * η / ps ^ 4) = (N * η) * (384 * κ / ps ^ 4) := by ring
      _ ≤ 1 * (384 * κ / ps ^ 4) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _

end Par

end Groups.Grd
