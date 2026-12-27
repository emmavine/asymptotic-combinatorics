module

public import HamRows.Mean.Last
public import HamRows.Mean.Rows
public import Intercalates.Regular.Main
public import Intercalates.Lemma2C
public import Variance.Laws.Donsker
public import LatinSeq.Theorem

/-!
# `n E_U (Λ - 1)²` tends to zero on the good event

`fL C s h = n (log det - 1)²` if the first `s` rows and all the rows of `h` satisfy `Spec C`, and `0` otherwise. For the row by row law it
has a mean `o(1)` and a bounded exponential moment; the inequality of Donsker and Varadhan gives the mean under the uniform law.
-/

@[expose] public section

namespace HamRows.Msq

open Finset Equiv Intercalates Filter
open Intercalates.Assembly (EU rounds)
open Schedules (Kern)
open scoped Classical Topology

variable {n : ℕ}

noncomputable def fL (C : ℝ) (s : ℕ) (h : List (Perm (Fin n))) : ℝ :=
  if Spec C (h.take s) ∧ Spec C h then n * (Real.log (detL h s) - 1) ^ 2 else 0

theorem fL_nonneg (C : ℝ) (s : ℕ) (h : List (Perm (Fin n))) : 0 ≤ fL C s h := by unfold fL; split_ifs <;> positivity

/-- **One row.** -/
theorem one_row (TM : TraceMoments) (TE : TraceExp) {C : ℝ} (C0 : 0 < C) : ∃ l > (0 : ℝ), ∃ B : ℝ, 1 ≤ B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ h : List (Perm (Fin n)), Rect h → 1000 * (h.length + 1) ≤ n →
      ex (hostG h) (fun σ => Real.exp (l * fL C h.length (h ++ [σ]))) ≤ B ∧ ex (hostG h) (fun σ => fL C h.length (h ++ [σ])) ≤ K ∧
      (Reg (hostG h) n h.length (Rn n) → ex (hostG h) (fun σ => fL C h.length (h ++ [σ])) ≤ K * (1 / n + (n : ℝ) ^ (-(2 / 5) : ℝ))) := by
  obtain ⟨K₁, K₁0, n₁, L⟩ := log_last C0
  obtain ⟨Cm, n₂, M⟩ := TM C C0
  obtain ⟨c, c0, Ce, n₃, E⟩ := TE C C0
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 3 * K₁ ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |Ce| / c := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨c / Q, by positivity, Real.exp c * |Ce| + 1, by linarith [mul_nonneg (Real.exp_pos c).le (abs_nonneg Ce)],
    Q * (1 + 2 * D + |Cm|), by positivity, max (max n₁ n₂) (max n₃ 1000), fun n hn h hh ht => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn4 : 1000 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have ne : (matchings (hostG h)).Nonempty := matchings_nonempty (isHost_of_rect hh) (by omega)
  have ta : ∀ σ : Perm (Fin n), (h ++ [σ]).take h.length = h := fun σ => by simp
  have p0 : 0 ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) := by positivity
  by_cases sp : Spec C h
  swap
  · have z : ∀ σ : Perm (Fin n), fL C h.length (h ++ [σ]) = 0 := fun σ => by
      unfold fL; rw [ta]; exact if_neg fun q => sp q.1
    simp only [z, mul_zero, Real.exp_zero]
    rw [ex_const ne, ex_const ne]
    exact ⟨by linarith [mul_nonneg (Real.exp_pos c).le (abs_nonneg Ce)], by positivity, fun _ => by positivity⟩
  -- the pointwise bound
  have pt : ∀ σ ∈ matchings (hostG h), fL C h.length (h ++ [σ]) ≤ Q * (1 / n + Tr 2 h σ ^ 2 / (n : ℝ) ^ 3 + Tr 3 h σ ^ 2 / (n : ℝ) ^ 5) := by
    intro σ hσ
    unfold fL
    split_ifs with q
    · obtain ⟨-, -, l⟩ := L n hn1 h hh ht σ hσ q.2
      have l2 := sq_le_sq' (abs_le.1 l).1 (abs_le.1 l).2
      have l3 := mul_le_mul_of_nonneg_left l2 n0.le
      refine l3.trans ?_
      have s2 : Tr 2 h σ ^ 2 = |Tr 2 h σ| ^ 2 := (sq_abs _).symm
      have s3 : Tr 3 h σ ^ 2 = |Tr 3 h σ| ^ 2 := (sq_abs _).symm
      rw [s2, s3, hQ]
      generalize |Tr 2 h σ| = a
      generalize |Tr 3 h σ| = b
      have m : (1 / (n : ℝ) + a / (n : ℝ) ^ 2 + b / (n : ℝ) ^ 3) ^ 2 ≤ 3 * ((1 / (n : ℝ)) ^ 2 + (a / (n : ℝ) ^ 2) ^ 2 + (b / (n : ℝ) ^ 3) ^ 2) := by
        nlinarith [sq_nonneg (1 / (n : ℝ) - a / (n : ℝ) ^ 2), sq_nonneg (1 / (n : ℝ) - b / (n : ℝ) ^ 3), sq_nonneg (a / (n : ℝ) ^ 2 - b / (n : ℝ) ^ 3)]
      calc _ = n * K₁ ^ 2 * (1 / (n : ℝ) + a / (n : ℝ) ^ 2 + b / (n : ℝ) ^ 3) ^ 2 := by ring
        _ ≤ n * K₁ ^ 2 * (3 * ((1 / (n : ℝ)) ^ 2 + (a / (n : ℝ) ^ 2) ^ 2 + (b / (n : ℝ) ^ 3) ^ 2)) := mul_le_mul_of_nonneg_left m (by positivity)
        _ = _ := by field_simp
    · positivity
  have e := E n hn3 h hh (by omega) sp
  obtain ⟨-, -, m2⟩ := M n hn2 h hh (by omega) sp
  have e' := e.trans (le_abs_self Ce)
  -- second moments from the exponential moment
  have q2 : ex (hostG h) (fun σ => Tr 2 h σ ^ 2 / (n : ℝ) ^ 3) ≤ D := by
    rw [hD, le_div_iff₀ c0, mul_comm, ← ex_const_mul]
    refine le_trans (ex_mono fun σ _ => ?_) e'
    have : 0 ≤ c * Tr 3 h σ ^ 2 / (n : ℝ) ^ 4 := by positivity
    have := Real.add_one_le_exp (c * Tr 2 h σ ^ 2 / (n : ℝ) ^ 3 + c * Tr 3 h σ ^ 2 / (n : ℝ) ^ 4)
    rw [← mul_div_assoc]; linarith
  have q3 : ex (hostG h) (fun σ => Tr 3 h σ ^ 2 / (n : ℝ) ^ 5) ≤ D * (1 / n) := by
    have q : ex (hostG h) (fun σ => Tr 3 h σ ^ 2 / (n : ℝ) ^ 4) ≤ D := by
      rw [hD, le_div_iff₀ c0, mul_comm, ← ex_const_mul]
      refine le_trans (ex_mono fun σ _ => ?_) e'
      have : 0 ≤ c * Tr 2 h σ ^ 2 / (n : ℝ) ^ 3 := by positivity
      have := Real.add_one_le_exp (c * Tr 2 h σ ^ 2 / (n : ℝ) ^ 3 + c * Tr 3 h σ ^ 2 / (n : ℝ) ^ 4)
      rw [← mul_div_assoc]; linarith
    have e5 : (fun σ => Tr 3 h σ ^ 2 / (n : ℝ) ^ 5) = fun σ => 1 / n * (Tr 3 h σ ^ 2 / (n : ℝ) ^ 4) := by
      funext σ; field_simp
    rw [e5, ex_const_mul, mul_comm D]
    exact mul_le_mul_of_nonneg_left q (by positivity)
  have i1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one n0]; exact n1
  have mean : ex (hostG h) (fun σ => fL C h.length (h ++ [σ])) ≤ Q * (1 / n + ex (hostG h) (fun σ => Tr 2 h σ ^ 2 / (n : ℝ) ^ 3) +
      ex (hostG h) (fun σ => Tr 3 h σ ^ 2 / (n : ℝ) ^ 5)) := by
    refine (ex_mono pt).trans (le_of_eq ?_)
    rw [ex_const_mul, ex_add, ex_add, ex_const ne]
  refine ⟨?_, ?_, fun reg => ?_⟩
  · have b : ∀ σ ∈ matchings (hostG h), Real.exp (c / Q * fL C h.length (h ++ [σ])) ≤
        Real.exp c * Real.exp (c * Tr 2 h σ ^ 2 / (n : ℝ) ^ 3 + c * Tr 3 h σ ^ 2 / (n : ℝ) ^ 4) := by
      intro σ hσ
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left (pt σ hσ) (by positivity : 0 ≤ c / Q)
      have h2 : c / Q * (Q * (1 / n + Tr 2 h σ ^ 2 / (n : ℝ) ^ 3 + Tr 3 h σ ^ 2 / (n : ℝ) ^ 5)) =
          c * (1 / n) + c * Tr 2 h σ ^ 2 / (n : ℝ) ^ 3 + c * Tr 3 h σ ^ 2 / (n : ℝ) ^ 4 * (1 / n) := by field_simp
      rw [h2] at h1
      have h3 : 0 ≤ c * Tr 3 h σ ^ 2 / (n : ℝ) ^ 4 := by positivity
      have h4 := mul_le_mul_of_nonneg_left i1 h3
      have h5 := mul_le_mul_of_nonneg_left i1 c0.le
      linarith
    refine (ex_mono b).trans ?_
    rw [ex_const_mul]
    have := mul_le_mul_of_nonneg_left e' (Real.exp_pos c).le
    linarith
  · refine mean.trans (mul_le_mul_of_nonneg_left ?_ Q0.le)
    have h4 := mul_le_mul_of_nonneg_left i1 D0
    have := abs_nonneg Cm
    linarith
  · have m2 := m2 reg
    have q : ex (hostG h) (fun σ => Tr 2 h σ ^ 2 / (n : ℝ) ^ 3) ≤ |Cm| * (n : ℝ) ^ (-(2 / 5) : ℝ) := by
      have e5 : (fun σ => Tr 2 h σ ^ 2 / (n : ℝ) ^ 3) = fun σ => 1 / (n : ℝ) ^ 3 * Tr 2 h σ ^ 2 := by funext σ; ring
      rw [e5, ex_const_mul]
      have pw : 1 / (n : ℝ) ^ 3 * (n : ℝ) ^ (13 / 5 : ℝ) = (n : ℝ) ^ (-(2 / 5) : ℝ) := by
        rw [one_div, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_neg n0.le, ← Real.rpow_add n0]; norm_num
      calc 1 / (n : ℝ) ^ 3 * ex (hostG h) (fun σ => Tr 2 h σ ^ 2) ≤ 1 / (n : ℝ) ^ 3 * (|Cm| * (n : ℝ) ^ (13 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left (m2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)
        _ = |Cm| * (1 / (n : ℝ) ^ 3 * (n : ℝ) ^ (13 / 5 : ℝ)) := by ring
        _ = _ := by rw [pw]
    refine mean.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Q0.le
    have pn : 0 ≤ 1 / (n : ℝ) := by positivity
    have a1 := mul_nonneg D0 p0
    have a2 := mul_nonneg D0 pn
    have a3 := mul_nonneg (abs_nonneg Cm) pn
    linarith

/-- `e^{l x} ≤ 1 + l e^{l L} x + e^{-l L} e^{2 l x}`. -/
theorem exp_split {l L x : ℝ} (l0 : 0 ≤ l) (x0 : 0 ≤ x) : Real.exp (l * x) ≤ 1 + l * Real.exp (l * L) * x + Real.exp (-(l * L)) * Real.exp (2 * l * x) := by
  rcases le_total x L with q | q
  · have a : Real.exp (l * x) ≤ 1 + l * x * Real.exp (l * x) := by
      have h1 := Real.add_one_le_exp (-(l * x))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (l * x)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have b : l * x * Real.exp (l * x) ≤ l * x * Real.exp (l * L) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left q l0)) (mul_nonneg l0 x0)
    have : 0 ≤ Real.exp (-(l * L)) * Real.exp (2 * l * x) := by positivity
    linarith
  · have a : Real.exp (l * x) ≤ Real.exp (-(l * L)) * Real.exp (2 * l * x) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left q l0
      linarith
    have : 0 ≤ l * Real.exp (l * L) * x := by positivity
    linarith

/-- The two bounds for the first `s + 1` rows, under the row by row law. -/
theorem seq_bounds (TM : TraceMoments) (TE : TraceExp) {C : ℝ} (C0 : 0 < C) : ∃ l > (0 : ℝ), ∃ B : ℝ, 1 ≤ B ∧ ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ s : ℕ, 1000 * (s + 1) ≤ n → (qKern n).E (s + 1) (fun h => Real.exp (l * fL C s h)) [] ≤ B ∧ (qKern n).E (s + 1) (fL C s) [] ≤ ε := by
  obtain ⟨l, l0, B, B1, K, K0, n₁, O⟩ := one_row TM TE C0
  obtain ⟨n₂, big⟩ := bigOf (Regular.stepRegular edgeProbability)
  refine ⟨l, l0, B, B1, fun ε hε => ?_⟩
  -- the error tends to zero
  have lim : Tendsto (fun n : ℕ => K * (1 / (n : ℝ) + (n : ℝ) ^ (-(2 / 5) : ℝ)) + K * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20))) atTop (𝓝 0) := by
    have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have a1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop cast
    have a2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 / 5) : ℝ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp cast
    have a3 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (by norm_num)).comp cast)
    simpa using ((a1.add a2).const_mul K).add (a3.const_mul K)
  obtain ⟨n₃, small⟩ := eventually_atTop.1 (lim.eventually (ge_mem_nhds hε))
  refine ⟨max (max n₁ n₂) n₃, fun n hn s hs => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : n₃ ≤ n := (le_max_right _ _).trans hn
  have b := big n hn2
  -- the last row
  have last : ∀ f : List (Perm (Fin n)) → ℝ, (qKern n).E (s + 1) f [] =
      (qKern n).E s (fun h => ex (hostG h) fun σ => f (h ++ [σ])) [] := by
    intro f
    rw [Kern.E_succ_real]
    refine E_congr_rect (T := s) (by omega) s [] rect_nil (by simp) fun h hl hr => ?_
    rw [List.nil_append] at hr ⊢
    exact mean_ex (nextSet_nonempty hr (by omega)) _
  constructor
  · rw [last]
    refine (E_mono_rect (by omega) (g := fun _ => B) fun h hl hr => ?_).trans (le_of_eq (Kern.E_const _ _ _ _))
    have := (O n hn1 h hr (by omega)).1
    rwa [hl] at this
  · rw [last]
    have main := E_good_le b (k := s) (by omega) (fun h => ex (hostG h) fun σ => fL C s (h ++ [σ])) (fun _ => K * (1 / (n : ℝ) + (n : ℝ) ^ (-(2 / 5) : ℝ)))
      K K0 (fun _ => by positivity) (fun h hl g => by
        have := (O n hn1 h g.1 (by omega)).2.2 g.2
        rwa [hl] at this) (fun h hl hr => by
        have := (O n hn1 h hr (by omega)).2.1
        rwa [hl] at this)
    rw [Kern.E_const] at main
    exact main.trans (small n hn3)

/-- **The uniform law.** -/
theorem EU_fL (TM : TraceMoments) (TE : TraceExp) {C : ℝ} (C0 : 0 < C) : ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s : ℕ, 1000 * (s + 1) ≤ n →
    EU n (fun F => fL C s (rounds (s + 1) F)) ≤ ε := by
  intro ε hε
  obtain ⟨l₁, l₁0, B, B1, S⟩ := seq_bounds TM TE C0
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = l₁ / 2 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have el : 0 < ε * l / 3 := by positivity
  -- the level
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.exp (-(l * L)) * B ≤ ε * l / 3 := by
    refine ⟨-(Real.log (ε * l / 3 / B)) / l, le_of_eq ?_⟩
    have B0 : 0 < B := by linarith
    rw [mul_div_cancel₀ _ l0.ne', neg_neg, Real.exp_log (by positivity)]; field_simp
  have w0 : 0 < l * Real.exp (l * L) := by positivity
  obtain ⟨n₁, S⟩ := S (ε * l / 3 / (l * Real.exp (l * L))) (by positivity)
  obtain ⟨n₂, R⟩ := LatinSeq.theoremEntropyLinear (1 / 2) (by norm_num) (ε * l / 3) el
  refine ⟨max n₁ n₂, fun n hn s hs => ?_⟩
  obtain ⟨s1, s2⟩ := S n ((le_max_left _ _).trans hn) s hs
  have r := R n ((le_max_right _ _).trans hn) (s + 1) (by
    have : 1000 * (((s + 1 : ℕ) : ℝ)) ≤ n := by exact_mod_cast hs
    have : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith)
  refine (Variance.Laws.donsker n (s + 1) (by omega) (fL C s) l l0).trans ?_
  rw [div_le_iff₀ l0]
  have e : (qKern n).E (s + 1) (fun h => Real.exp (l * fL C s h)) [] ≤ 1 + (ε * l / 3 + ε * l / 3) := by
    have a : (qKern n).E (s + 1) (fun h => Real.exp (l * fL C s h)) [] ≤ (qKern n).E (s + 1)
        (fun h => (1 + l * Real.exp (l * L) * fL C s h) + Real.exp (-(l * L)) * Real.exp (l₁ * fL C s h)) [] := by
      refine Kern.E_mono _ fun h _ => ?_
      have := exp_split (L := L) l0.le (fL_nonneg C s h)
      rwa [show 2 * l = l₁ by rw [hl]; ring] at this
    refine a.trans ?_
    rw [Kern.E_add, Kern.E_add, Kern.E_const, Kern.E_mul, Kern.E_mul, add_assoc]
    refine add_le_add le_rfl (add_le_add ?_ ?_)
    · rwa [le_div_iff₀ w0, mul_comm] at s2
    · exact (mul_le_mul_of_nonneg_left s1 (Real.exp_pos _).le).trans hL
  have pos : 0 < (qKern n).E (s + 1) (fun h => Real.exp (l * fL C s h)) [] := by
    have : (qKern n).E (s + 1) (fun _ => (1 : ℝ)) [] ≤ (qKern n).E (s + 1) (fun h => Real.exp (l * fL C s h)) [] :=
      Kern.E_mono _ fun h _ => Real.one_le_exp (mul_nonneg l0.le (fL_nonneg C s h))
    rw [Kern.E_const] at this
    linarith
  have lg := Real.log_le_sub_one_of_pos pos
  linarith

end HamRows.Msq
