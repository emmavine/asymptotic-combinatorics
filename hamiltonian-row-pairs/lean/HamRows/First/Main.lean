module

public import HamRows.First.Uniform
public import Schedules.Blocks
public import Intercalates.Mean.Colours

/-!
# Proposition 6.1

The martingale central limit theorem of `Schedules` with the moments of `Uniform`; then the compensator (at most `DeltaL`) and the distance
of the laws.
-/

@[expose] public section

namespace HamRows.First

open Finset Equiv Intercalates HamRows.Squares Filter
open Intercalates.Assembly (EU rounds norm_EU_sub_le)
open Intercalates.Blocks (pathSum_range)
open Schedules (Kern pathSum)
open scoped Classical Topology

noncomputable section

variable {n m : ℕ} {u : ℕ → ℕ → ℝ}

/-! ## The martingale and the centred sum -/

theorem mart_eq (hm : 2 * m ≤ n) {h : List (Perm (Fin n))} (hl : h.length = m) (hh : Rect h) : martL u h = pathSum (xi u) h := by
  unfold martL
  rw [pathSum_range, pathSum_range]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  have ne : (nextSet (h.take s)).Nonempty := nextSet_nonempty (rect_take hh s) (by rw [take_len hs]; omega)
  unfold xi mu
  rw [mean_ex ne]

/-- The compensator. -/
theorem comp_le (hu : Coef u) (h : List (Perm (Fin n))) : |statL u h - martL u h| ≤ DeltaL h := by
  unfold statL martL DeltaL
  rw [pathSum_range, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  have hs := mem_range.1 hs
  have e : ∑ r ∈ range s, u r s * (hamI (row h r) (row h s) - Real.exp 1 / n) - (Yu u (h.take s) (row h s) - ex (hostG (h.take s)) (Yu u (h.take s))) =
      ∑ r ∈ range s, u r s * (pH (h.take s) r - Real.exp 1 / n) := by
    rw [ex_Yu]
    unfold Yu
    rw [take_len hs, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [row_take (mem_range.1 hr)]; ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu r s)

theorem norm_EU_diff (f g : (Fin n → Perm (Fin n)) → ℂ) : ‖EU n f - EU n g‖ ≤ EU n fun F => ‖f F - g F‖ := by
  unfold EU
  rw [← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-! ## Proposition 6.1 -/

theorem stepFirstRows : StepFirstRows := by
  intro PN DS TT _
  obtain ⟨κ, κ0, κ1, UM⟩ := uniform_moments PN DS TT
  refine ⟨κ, κ0, κ1, fun m u c₁ hc₁ hm hu hV hx => ?_⟩
  have m1000 : ∀ n, 1000 * m n ≤ n := fun n => by
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := hm n
    have : (1000 * m n : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  set V : ℕ → ℝ := fun n => Vu (u n) (m n) n with hVd
  -- the uniform bounds along the sequence
  have ev : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, 0 < V n ∧ (qKern n).E (m n) (fun h => |M2 (u n) (m n) h - V n|) [] ≤ ε * V n ∧
      ∑ s ∈ range (m n), (qKern n).E s (fun h => (qKern n).mean (fun σ => xi (u n) h σ ^ 4) h) [] ≤ ε * V n ^ 2 := by
    intro ε hε
    obtain ⟨L, L0, n₀, H⟩ := UM c₁ hc₁ ε hε
    filter_upwards [hV, hx.eventually_ge_atTop L, eventually_ge_atTop (max n₀ 1)] with n h1 h2 h3
    have n0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans h3
    rw [le_div_iff₀ n0] at h2
    exact H n ((le_max_left _ _).trans h3) (m n) (hm n) h2 (u n) (hu n) h1
  have pos : ∀ᶠ n in atTop, 0 < V n := (ev 1 one_pos).mono fun n h => h.1
  -- the martingale under the row by row law
  have clt : ∀ v : ℝ, Tendsto (fun n => (qKern n).E (m n) (fun h =>
      Complex.exp (Complex.I * (v * (martL (u n) h / √(V n)) : ℝ))) []) atTop (𝓝 (Complex.exp (-((v ^ 2 / 2 : ℝ) : ℂ)))) := by
    intro v
    set ξ : ∀ n, List (Perm (Fin n)) → Perm (Fin n) → ℝ := fun n h σ => (√(V n))⁻¹ * xi (u n) h σ with hξ
    have main := Schedules.martingaleCLT (fun n => Perm (Fin n)) (fun n => qKern n) m ξ 1 zero_le_one (fun n h _ => ?_) ?_ ?_ v
    · rw [show v ^ 2 * 1 / 2 = v ^ 2 / 2 by ring] at main
      refine main.congr fun n => ?_
      refine E_congr_rect (T := m n) (by have := m1000 n; omega) (m n) [] rect_nil (by simp) fun h hl hh => ?_
      have hl : h.length = m n := by simpa using hl
      have hh : Rect h := by simpa using hh
      have e : pathSum (ξ n) h = martL (u n) h / √(V n) := by
        rw [mart_eq (by have := m1000 n; omega) hl hh, pathSum_range, pathSum_range, sum_div]
        exact sum_congr rfl fun s _ => by rw [hξ]; exact inv_mul_eq_div _ _
      simp only [List.nil_append]
      rw [e]
    · have : ξ n h = fun σ => (√(V n))⁻¹ * xi (u n) h σ := rfl
      rw [this, Kern.mean_mul]
      have z := mean_xi (u n) h
      rw [z, mul_zero]
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, HN⟩ := eventually_atTop.1 (ev (ε / 2) (by positivity))
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨V0, h1, -⟩ := HN n hn
      have e : (qKern n).E (m n) (fun h => |(∑ t ∈ range (m n), (qKern n).mean (fun a => ξ n (h.take t) a ^ 2) (h.take t)) - 1|) [] =
          (V n)⁻¹ * (qKern n).E (m n) (fun h => |M2 (u n) (m n) h - V n|) [] := by
        rw [← Kern.E_mul]
        refine Kern.E_congr _ fun h _ => ?_
        have : ∑ t ∈ range (m n), (qKern n).mean (fun a => ξ n (h.take t) a ^ 2) (h.take t) = (V n)⁻¹ * M2 (u n) (m n) h := by
          unfold M2 cv
          rw [mul_sum]
          refine sum_congr rfl fun s _ => ?_
          rw [← Kern.mean_mul]
          refine congrArg (fun f => (qKern n).mean f (h.take s)) (funext fun σ => ?_)
          rw [hξ]; dsimp only
          rw [mul_pow, inv_pow, Real.sq_sqrt V0.le]
        rw [this, show (V n)⁻¹ * M2 (u n) (m n) h - 1 = (V n)⁻¹ * (M2 (u n) (m n) h - V n) by field_simp, abs_mul, abs_of_pos (inv_pos.2 V0)]
      rw [e, dist_zero_right, Real.norm_of_nonneg (mul_nonneg (inv_pos.2 V0).le (Kern.E_nonneg _ fun _ => abs_nonneg _)),
        inv_mul_lt_iff₀ V0]
      have : 0 < ε * V n := by positivity
      linarith
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, HN⟩ := eventually_atTop.1 (ev (ε / 2) (by positivity))
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨V0, -, h1⟩ := HN n hn
      have e : (qKern n).E (m n) (fun h => ∑ t ∈ range (m n), (qKern n).mean (fun a => ξ n (h.take t) a ^ 4) (h.take t)) [] =
          (V n ^ 2)⁻¹ * ∑ s ∈ range (m n), (qKern n).E s (fun h => (qKern n).mean (fun σ => xi (u n) h σ ^ 4) h) [] := by
        rw [Kern.E_sum, mul_sum]
        refine sum_congr rfl fun s hs => ?_
        rw [Kern.E_take (qKern n) (mem_range.1 hs).le fun h => (qKern n).mean (fun a => ξ n h a ^ 4) h, ← Kern.E_mul]
        refine Kern.E_congr _ fun h _ => ?_
        rw [← Kern.mean_mul]
        refine congrArg (fun f => (qKern n).mean f h) (funext fun σ => ?_)
        rw [hξ]; dsimp only
        rw [mul_pow, inv_pow, show √(V n) ^ 4 = (√(V n) ^ 2) ^ 2 by ring, Real.sq_sqrt V0.le]
      have nn : 0 ≤ ∑ s ∈ range (m n), (qKern n).E s (fun h => (qKern n).mean (fun σ => xi (u n) h σ ^ 4) h) [] :=
        sum_nonneg fun s _ => Kern.E_nonneg _ fun h => Kern.mean_nonneg _ (fun σ => by positivity) h
      rw [e, dist_zero_right, Real.norm_of_nonneg (mul_nonneg (by positivity) nn), inv_mul_lt_iff₀ (by positivity)]
      have : 0 < ε * V n ^ 2 := by positivity
      linarith
  refine ⟨fun v => ?_, clt, fun c₂ _ _ => ?_⟩
  · -- the centred sum under the uniform law
    obtain ⟨c, hc, C, C0, n₁, TV⟩ := dist_small
    have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have tv0 : Tendsto (fun n : ℕ => 2 * (C * (n : ℝ) ^ (-c))) atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_atTop hc).comp cast).const_mul C).const_mul 2
    have diff : Tendsto (fun n => (EU n fun F => Complex.exp (Complex.I * (v * (statL (u n) (rounds (m n) F) / √(V n)) : ℝ))) -
        (qKern n).E (m n) (fun h => Complex.exp (Complex.I * (v * (martL (u n) h / √(V n)) : ℝ))) []) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set A := |v| / √c₁ with hA
      have A0 : 0 ≤ A := by positivity
      obtain ⟨n₂, D⟩ := DS (ε / (4 * (A + 1))) (by positivity)
      obtain ⟨N, HN⟩ := eventually_atTop.1 (((tendsto_order.1 tv0).2 (ε / 2) (by positivity)).and (hV.and (pos.and
        (hx.eventually_ge_atTop 1))))
      refine ⟨max (max n₁ n₂) (max N 1), fun n hn => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := HN n (by omega)
      have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have mle : m n ≤ n := by have := m1000 n; omega
      rw [dist_zero_right]
      set f : List (Perm (Fin n)) → ℂ := fun h => Complex.exp (Complex.I * (v * (statL (u n) h / √(V n)) : ℝ)) with hf
      set g : List (Perm (Fin n)) → ℂ := fun h => Complex.exp (Complex.I * (v * (martL (u n) h / √(V n)) : ℝ)) with hg
      have b1 : ‖EU n (fun F => g (rounds (m n) F)) - (qKern n).E (m n) g []‖ < ε / 2 := by
        refine lt_of_le_of_lt (norm_EU_sub_le mle g fun h => by rw [hg]; exact (Complex.norm_exp_I_mul_ofReal _).le) (lt_of_le_of_lt ?_ h1)
        exact mul_le_mul_of_nonneg_left (TV n (by omega) (m n) (m1000 n)) (by norm_num)
      have b2 : ‖EU n (fun F => f (rounds (m n) F)) - EU n (fun F => g (rounds (m n) F))‖ ≤ ε / 4 := by
        refine (norm_EU_diff _ _).trans ?_
        have pt : EU n (fun F => ‖f (rounds (m n) F) - g (rounds (m n) F)‖) ≤ EU n (fun F => |v| / √(V n) * DeltaL (rounds (m n) F)) := by
          refine Intercalates.Mean.EU_mono fun F _ => ?_
          refine (Schedules.norm_cexp_sub _ _).trans ?_
          have e : v * (statL (u n) (rounds (m n) F) / √(V n)) - v * (martL (u n) (rounds (m n) F) / √(V n)) =
              v / √(V n) * (statL (u n) (rounds (m n) F) - martL (u n) (rounds (m n) F)) := by ring
          rw [e, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (comp_le (hu n) _) (by positivity)
        refine pt.trans ?_
        rw [Intercalates.Mean.EU_const_mul]
        have d := (D n (by omega) (m n) (m1000 n)).1
        -- `m² n^(-3/2) / √V ≤ 1 / √c₁`
        have M0 : (0 : ℝ) < m n := by
          rw [le_div_iff₀ n0, one_mul] at h4
          have : (0 : ℝ) < (m n : ℝ) ^ 2 := lt_of_lt_of_le n0 h4
          exact lt_of_le_of_ne (Nat.cast_nonneg _) fun q => by rw [← q] at this; simp at this
        have sV : √c₁ * (m n / √(n : ℝ)) ≤ √(V n) := by
          refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt h2)
          rw [mul_div_assoc, Real.sqrt_mul hc₁.le, Real.sqrt_div (by positivity), Real.sqrt_sq M0.le]
        have sn : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
        have sc : 0 < √c₁ := Real.sqrt_pos.2 hc₁
        have pw : (n : ℝ) ^ (-(3 / 2) : ℝ) = 1 / (n * √(n : ℝ)) := by
          rw [Real.rpow_neg n0.le, Real.sqrt_eq_rpow, one_div]
          congr 1
          nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add n0]; norm_num
        have q : |v| / √(V n) * ((m n : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2) : ℝ)) ≤ A := by
          calc |v| / √(V n) * ((m n : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2) : ℝ)) ≤
              |v| / (√c₁ * (m n / √(n : ℝ))) * ((m n : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2) : ℝ)) := by gcongr
            _ = A * (m n / n) := by rw [pw, hA]; field_simp
            _ ≤ A * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one n0]; exact_mod_cast mle) A0
            _ = A := mul_one A
        have dd := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ |v| / √(V n))
        refine dd.trans ?_
        have e : |v| / √(V n) * (ε / (4 * (A + 1)) * ((m n : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2) : ℝ))) =
            ε / (4 * (A + 1)) * (|v| / √(V n) * ((m n : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2) : ℝ))) := by ring
        rw [e]
        refine (mul_le_mul_of_nonneg_left q (by positivity)).trans ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have tri := norm_sub_le_norm_sub_add_norm_sub (EU n (fun F => f (rounds (m n) F))) (EU n (fun F => g (rounds (m n) F)))
        ((qKern n).E (m n) g [])
      linarith
    have := diff.add (clt v)
    simp only [sub_add_cancel, zero_add] at this
    exact this
  · -- the second moment
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, HN⟩ := eventually_atTop.1 (ev (ε / 2) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨V0, h1, -⟩ := HN n hn
    have m2 : 2 * m n ≤ n := by have := m1000 n; omega
    have e : (qKern n).E (m n) (fun h => martL (u n) h ^ 2) [] = (qKern n).E (m n) (M2 (u n) (m n)) [] := by
      have a : (qKern n).E (m n) (fun h => martL (u n) h ^ 2) [] = (qKern n).E (m n) (fun h => pathSum (xi (u n)) h ^ 2) [] :=
        E_congr_rect m2 (m n) [] rect_nil (by simp) fun h hl hh => by
          simp only [List.nil_append] at hh ⊢
          rw [mart_eq m2 (by simpa using hl) hh]
      rw [a, Schedules.Kern.E_pathSum_sq (qKern n) (m n) (xi (u n)) fun h _ => mean_xi (u n) h]
      unfold M2
      rw [Kern.E_sum]
      exact sum_congr rfl fun s hs => (Kern.E_take (qKern n) (mem_range.1 hs).le (cv (u n))).symm
    have d : |(qKern n).E (m n) (M2 (u n) (m n)) [] - V n| ≤ ε / 2 * V n := by
      refine le_trans ?_ h1
      have : (qKern n).E (m n) (M2 (u n) (m n)) [] - V n = (qKern n).E (m n) (fun h => M2 (u n) (m n) h - V n) [] := by
        rw [Kern.E_sub, Kern.E_const]
      rw [this, ← Real.norm_eq_abs]
      exact Kern.norm_E_le _ _ _ _
    rw [e, Real.dist_eq, show (qKern n).E (m n) (M2 (u n) (m n)) [] / V n - 1 = (V n)⁻¹ * ((qKern n).E (m n) (M2 (u n) (m n)) [] - V n) by
      field_simp, abs_mul, abs_of_pos (inv_pos.2 V0), inv_mul_lt_iff₀ V0]
    have : 0 < ε * V n := by positivity
    linarith

end

end HamRows.First
