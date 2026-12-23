module

public import ArcMarginals.Realization.Witness.Lemma

@[expose] public section

/-!
# Consequences of the bound on the touched sites
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Witness

open Finset

noncomputable section

variable {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]

/-- The touched-site bound for a weight on (initial, final, touched). -/
def TouchBound (J : Ω × Ω × Finset V → ℝ) (s : ℕ) (G : ℝ) : Prop :=
  ∀ w : V → ℝ, (∀ v, 0 ≤ w v ∧ w v ≤ 1 / (2 * (s : ℝ))) →
    ∑ o, J o * ∏ v ∈ o.2.2, (1 + w v) ≤ ∏ v, (1 + 4 * G * w v)

variable {J : Ω × Ω × Finset V → ℝ} {s : ℕ} {G : ℝ}

/-- A given site is touched with probability at most `4 G`. -/
lemma prob_touched (J0 : ∀ o, 0 ≤ J o) (total : ∑ o, J o = 1) (h : TouchBound J s G) (s0 : 0 < s)
    (v : V) : ∑ o, (if v ∈ o.2.2 then J o else 0) ≤ 4 * G := by
  set t : ℝ := 1 / (2 * (s : ℝ)) with ht
  have t0 : 0 < t := by
    have : (0 : ℝ) < s := by exact_mod_cast s0
    positivity
  have hw := h (fun u => if u = v then t else 0) fun u => by
    split_ifs
    exacts [⟨t0.le, le_rfl⟩, ⟨le_rfl, t0.le⟩]
  have r : ∏ u, (1 + 4 * G * if u = v then t else 0) = 1 + 4 * G * t := by
    rw [prod_eq_single v (fun u _ ne => by simp [ne]) (fun c => absurd (mem_univ _) c), if_pos rfl]
  have l : ∑ o, J o * ∏ u ∈ o.2.2, (1 + if u = v then t else 0)
      = 1 + t * ∑ o, (if v ∈ o.2.2 then J o else 0) := by
    have each : ∀ o, J o * ∏ u ∈ o.2.2, (1 + if u = v then t else 0)
        = J o + t * (if v ∈ o.2.2 then J o else 0) := by
      intro o
      have : ∏ u ∈ o.2.2, (1 + if u = v then t else 0) = if v ∈ o.2.2 then 1 + t else 1 := by
        have e : ∀ u, (1 + if u = v then t else 0) = if u = v then 1 + t else 1 := fun u => by
          split_ifs <;> simp
        simp only [e, prod_ite_eq']
      rw [this]
      split_ifs <;> ring
    rw [sum_congr rfl fun o _ => each o, sum_add_distrib, total, mul_sum]
  rw [l, r] at hw
  refine le_of_mul_le_mul_left ?_ t0
  linarith

/-- A set `F` of sites is touched with probability at most `4 G |F|`. -/
lemma prob_touches (J0 : ∀ o, 0 ≤ J o) (total : ∑ o, J o = 1) (h : TouchBound J s G) (s0 : 0 < s)
    (F : Finset V) : ∑ o, (if Disjoint o.2.2 F then 0 else J o) ≤ 4 * G * F.card := by
  have step : ∀ o : Ω × Ω × Finset V,
      (if Disjoint o.2.2 F then 0 else J o) ≤ ∑ v ∈ F, if v ∈ o.2.2 then J o else 0 := by
    intro o
    have nn : ∀ v ∈ F, 0 ≤ if v ∈ o.2.2 then J o else 0 := fun v _ => by
      split_ifs; exacts [J0 o, le_rfl]
    split_ifs with d
    · exact sum_nonneg nn
    · obtain ⟨v, vT, vF⟩ := not_disjoint_iff.1 d
      refine le_trans (le_of_eq ?_) (single_le_sum nn vF)
      rw [if_pos vT]
  refine (sum_le_sum fun o _ => step o).trans ?_
  rw [sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun v _ => prob_touched J0 total h s0 v

/-- few touched sites in a spread out weight `u`. -/
lemma touched_tail (J0 : ∀ o, 0 ≤ J o) (h : TouchBound J s G) (s0 : 0 < s) (G0 : 0 ≤ G)
    (u : V → ℝ) (u0 : ∀ v, 0 ≤ u v) (u1 : ∑ v, u v ≤ 1) (m : ℝ) (m0 : 0 < m) (um : ∀ v, u v ≤ m)
    (δ : ℝ) (hδ : 16 * G ≤ δ) :
    ∑ o, (if δ ≤ ∑ v ∈ o.2.2, u v then J o else 0) ≤ Real.exp (-δ / (8 * s * m)) := by
  have sr : (0 : ℝ) < s := by exact_mod_cast s0
  set c : ℝ := 2 * s * m with hc
  have c0 : 0 < c := by positivity
  set w : V → ℝ := fun v => u v / c with hw
  have wb : ∀ v, 0 ≤ w v ∧ w v ≤ 1 / (2 * (s : ℝ)) := by
    intro v
    refine ⟨div_nonneg (u0 v) c0.le, ?_⟩
    rw [hw]
    simp only
    rw [div_le_iff₀ c0]
    refine (um v).trans (le_of_eq ?_)
    rw [hc]; field_simp
  have w1 : ∀ v, w v ≤ 1 := by
    intro v
    refine (wb v).2.trans ?_
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ s := by exact_mod_cast s0
    linarith
  have low : ∀ v, Real.exp (w v / 2) ≤ 1 + w v := by
    intro v
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := w v / 2) (by
      rw [abs_of_nonneg (by linarith [(wb v).1])]; linarith [w1 v])
    have h2 := (abs_le.1 h1).2
    have h3 := mul_le_mul_of_nonneg_left (w1 v) (wb v).1
    nlinarith [(wb v).1]
  have up : ∑ o, J o * ∏ v ∈ o.2.2, (1 + w v) ≤ Real.exp (4 * G / c) := by
    refine (h w wb).trans ?_
    have step : ∏ v, (1 + 4 * G * w v) ≤ ∏ v, Real.exp (4 * G * w v) :=
      prod_le_prod₀ (fun v _ => by have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) G0) (wb v).1
                                   linarith)
        fun v _ => by linarith [Real.add_one_le_exp (4 * G * w v)]
    refine step.trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum, hw]
    simp only
    rw [← sum_div, mul_div_assoc']
    exact (div_le_div_iff_of_pos_right c0).2 (mul_le_of_le_one_right (by linarith) u1)
  have markov : (∑ o, if δ ≤ ∑ v ∈ o.2.2, u v then J o else 0) * Real.exp (δ / (2 * c))
      ≤ ∑ o, J o * ∏ v ∈ o.2.2, (1 + w v) := by
    rw [sum_mul]
    refine sum_le_sum fun o _ => ?_
    have pos : 0 ≤ ∏ v ∈ o.2.2, (1 + w v) := prod_nonneg fun v _ => by linarith [(wb v).1]
    split_ifs with hd
    swap
    · rw [zero_mul]; exact mul_nonneg (J0 o) pos
    refine mul_le_mul_of_nonneg_left ?_ (J0 o)
    refine le_trans ?_ (prod_le_prod₀ (fun v _ => (Real.exp_pos _).le) fun v _ => low v)
    rw [← Real.exp_sum, Real.exp_le_exp, ← sum_div, hw]
    simp only
    rw [← sum_div, div_div, mul_comm c]
    exact (div_le_div_iff_of_pos_right (by positivity)).2 hd
  have both := markov.trans up
  rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at both
  refine both.trans (Real.exp_le_exp.2 ?_)
  have e : 4 * G / c - δ / (2 * c) = (16 * G - 2 * δ) / (8 * s * m) := by
    rw [hc]; field_simp; ring
  rw [e]
  exact (div_le_div_iff_of_pos_right (by positivity)).2 (by linarith)

/-! ## Transport of a joint law along an encoding of the configurations -/

/-- Sums against `J` can be computed on the encoded configurations. -/
lemma sum_pull {Ω' W : Type*} [Fintype Ω'] [DecidableEq Ω'] [Fintype W] (g : Ω' → Ω) (hg : Function.Injective g)
    (J : Ω × Ω × W → ℝ) (hJ : ∀ o, J o ≠ 0 → o.1 ∈ Set.range g ∧ o.2.1 ∈ Set.range g)
    (f : Ω × Ω × W → ℝ) :
    ∑ a : Ω' × Ω' × W, J (g a.1, g a.2.1, a.2.2) * f (g a.1, g a.2.1, a.2.2) = ∑ o, J o * f o := by
  refine Fintype.sum_of_injective (fun a : Ω' × Ω' × W => (g a.1, g a.2.1, a.2.2)) ?_ _ _ ?_
    fun a => rfl
  · rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨hg e.1, hg e.2.1, e.2.2⟩
  · intro o ho
    have : J o = 0 := by
      by_contra c
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hJ o c
      exact ho ⟨(x, y, o.2.2), by simp [hx, hy]⟩
    rw [this, zero_mul]

end

end Realization.Witness
