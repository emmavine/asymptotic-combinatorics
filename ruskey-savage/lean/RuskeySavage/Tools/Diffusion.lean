module

public import RuskeySavage.Tools.Walk

@[expose] public section

/-!
# The diffusion lemma

`diffusion_core` allows vertices of degree zero (there `z` must vanish), so it applies directly to the
restriction of a weight to a region or to a set of active positions. No infinite series is used:
`(I - P) g = h` is solved by injectivity in finite dimension, then
`g = ½ ∑_{l<s} D^l h + D^s g` and `‖D^s g‖_∞ ≤ ½ ‖g‖_∞` give `‖g‖_∞ ≤ s ‖h‖_∞`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {α : Type*} [Fintype α] [DecidableEq α] {E : Finset (Sym2 α)} {Y : Sym2 α → ℝ}

lemma pstep_const {c : ℝ} (f : α → ℝ) (hf : ∀ v, f v = c) {u : α} (hu : wdeg Y u ≠ 0) :
    pstep (walkOf Y) f u = c := by
  unfold pstep
  simp only [hf]
  rw [← sum_mul, sum_walkOf_eq hu, one_mul]

lemma pstep_of_deg_zero (f : α → ℝ) {u : α} (hu : wdeg Y u = 0) :
    pstep (walkOf Y) f u = 0 := by
  unfold pstep walkOf
  simp [hu]

lemma half_sub (f g : α → ℝ) :
    half Y (fun v => f v - g v) = fun v => half Y f v - half Y g v := by
  funext v
  change (f v - g v + pstep (walkOf Y) (fun v => f v - g v) v) / 2 =
    (f v + pstep (walkOf Y) f v) / 2 - (g v + pstep (walkOf Y) g v) / 2
  rw [pstep_sub]
  ring

/-- Solving `(I - P) g = h` for `h` centered, when the gap is positive. The solution is centered. -/
lemma exists_poisson (hY : IsWeight E Y) {l : ℝ} (hl : 0 < l) (hg : HasGap Y l) {h : α → ℝ}
    (h0 : ∑ u, wdeg Y u * h u = 0) :
    ∃ g : α → ℝ, (∀ u, g u - pstep (walkOf Y) g u = h u) ∧ ∑ u, wdeg Y u * g u = 0 := by
  set R := ∑ u, wdeg Y u with hR
  have hR0 : 0 ≤ R := sum_nonneg fun u _ => hY.wdeg_nonneg u
  -- the operator `g ↦ g - P g + ⟨g, 1⟩`
  let T : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun g u => g u - pstep (walkOf Y) g u + ∑ v, wdeg Y v * g v
      map_add' := fun f g => by
        funext u
        have := congrFun (pstep_add (walkOf Y) f g) u
        change (f u + g u) - pstep (walkOf Y) (fun v => f v + g v) u +
          ∑ v, wdeg Y v * (f v + g v) = _
        rw [this]
        simp only [mul_add, sum_add_distrib, Pi.add_apply]
        ring
      map_smul' := fun c f => by
        funext u
        have := congrFun (pstep_smul (walkOf Y) c f) u
        change c * f u - pstep (walkOf Y) (fun v => c * f v) u + ∑ v, wdeg Y v * (c * f v) = _
        rw [this]
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub, mul_sum]
        congr 1
        exact sum_congr rfl fun v _ => by ring }
  have hT : ∀ g u, T g u = g u - pstep (walkOf Y) g u + ∑ v, wdeg Y v * g v := fun _ _ => rfl
  -- the image has mean `R ⟨g, 1⟩`
  have hmean : ∀ g, ∑ u, wdeg Y u * T g u = R * ∑ v, wdeg Y v * g v := by
    intro g
    simp only [hT, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [sum_wdeg_pstep hY, sub_self, zero_add, ← sum_mul]
  have hcent : ∀ g, ∑ u, wdeg Y u * T g u = 0 → ∑ v, wdeg Y v * g v = 0 := by
    intro g hg0
    rw [hmean] at hg0
    rcases mul_eq_zero.1 hg0 with h1 | h1
    · have hz : ∀ v, wdeg Y v = 0 := fun v =>
        (sum_eq_zero_iff_of_nonneg fun u _ => hY.wdeg_nonneg u).1 h1 v (mem_univ v)
      exact sum_eq_zero fun v _ => by rw [hz v, zero_mul]
    · exact h1
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hTg
    have hg0 : ∑ v, wdeg Y v * g v = 0 := hcent g (by simp [hTg])
    have hfix : ∀ u, g u = pstep (walkOf Y) g u := fun u => by
      have := congrFun hTg u
      rw [hT, hg0, add_zero] at this
      exact sub_eq_zero.1 this
    have hE : energy Y g = 0 := by
      rw [energy_eq_inner hY, sub_eq_zero]
      exact sum_congr rfl fun u _ => by rw [← hfix u]; ring
    have h1 := gap_centered hY hl.le hg hg0
    rw [hE] at h1
    have h2 : ∑ u, wdeg Y u * g u ^ 2 = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun u _ => mul_nonneg (hY.wdeg_nonneg u) (sq_nonneg _))
      by_contra hc
      exact absurd h1 (not_le.2 (mul_pos hl (not_le.1 hc)))
    funext u
    by_cases hu : wdeg Y u = 0
    · rw [hfix u, pstep_of_deg_zero g hu]; rfl
    · have := (sum_eq_zero_iff_of_nonneg fun u _ =>
        mul_nonneg (hY.wdeg_nonneg u) (sq_nonneg (g u))).1 h2 u (mem_univ u)
      rcases mul_eq_zero.1 this with h3 | h3
      · exact absurd h3 hu
      · exact pow_eq_zero_iff two_ne_zero |>.1 h3
  obtain ⟨g, hTg⟩ := LinearMap.injective_iff_surjective.1 hinj h
  have hg0 := hcent g (by rw [hTg]; exact h0)
  exact ⟨g, fun u => by rw [← hTg, hT, hg0, add_zero], hg0⟩

/-- Uniform bound for the solution of `(I - P) g = h`. `s` steps of `D` divide the uniform norm of a
centered function by two as soon as `(1 - l/2)^(2s) ∑ r ≤ ¼ r_v` for every `v` of positive degree. -/
lemma poisson_bound (hY : IsWeight E Y) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hg : HasGap Y l)
    {g h : α → ℝ} (hsol : ∀ u, g u - pstep (walkOf Y) g u = h u)
    (hg0 : ∑ u, wdeg Y u * g u = 0) (hz : ∀ u, wdeg Y u = 0 → h u = 0) {s : ℕ}
    (hs : ∀ v, 0 < wdeg Y v → ((1 - l / 2) ^ s) ^ 2 * ∑ u, wdeg Y u ≤ 1 / 4 * wdeg Y v) {m : ℝ}
    (hm : 0 ≤ m) (hh : ∀ u, |h u| ≤ m) (u : α) : |g u| ≤ s * m := by
  have hgz : ∀ u, wdeg Y u = 0 → g u = 0 := fun u hu => by
    have := hsol u
    rw [pstep_of_deg_zero g hu, hz u hu, sub_zero] at this
    exact this
  obtain ⟨u₀, -, hmax⟩ := exists_max_image univ (fun u => |g u|) ⟨u, mem_univ u⟩
  set G := |g u₀| with hG
  have hG0 : 0 ≤ G := abs_nonneg _
  have hgG : ∀ v, |g v| ≤ G := fun v => hmax v (mem_univ v)
  -- telescoping: `g = ½ ∑_{l<s} D^l h + D^s g`
  have hstep : ∀ t : ℕ, ∀ v, |((half Y)^[t] g) v - ((half Y)^[t + 1] g) v| ≤ m / 2 := by
    have hhalf : ∀ f : α → ℝ, ∀ c : ℝ, 0 ≤ c → (∀ v, |f v| ≤ c) → ∀ v, |half Y f v| ≤ c := by
      intro f c hc hf v
      have h1 := abs_pstep_le (walkOf_nonneg hY) (sum_walkOf_le hY) hc hf v
      unfold half
      rw [abs_div, abs_two, div_le_iff₀ two_pos]
      linarith [abs_add_le (f v) (pstep (walkOf Y) f v), hf v]
    have hdiff : ∀ t : ℕ, (fun v => ((half Y)^[t] g) v - ((half Y)^[t + 1] g) v) =
        (half Y)^[t] (fun v => h v / 2) := by
      intro t
      induction t with
      | zero =>
        funext v
        simp only [Function.iterate_zero, id_eq, Function.iterate_succ, Function.comp_apply, half]
        rw [← hsol v]; ring
      | succ t ih =>
        rw [Function.iterate_succ_apply' (half Y) t (fun v => h v / 2), ← ih, half_sub]
        funext v
        rw [Function.iterate_succ_apply' (half Y) (t + 1), Function.iterate_succ_apply' (half Y) t]
    intro t
    have key : ∀ t : ℕ, ∀ v, |((half Y)^[t] (fun v => h v / 2)) v| ≤ m / 2 := by
      intro t
      induction t with
      | zero =>
        intro v
        simp only [Function.iterate_zero, id_eq, abs_div, abs_two]
        exact div_le_div_of_nonneg_right (hh v) two_pos.le
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact hhalf _ _ (by positivity) ih
    intro v
    have h1 : ((half Y)^[t] g) v - ((half Y)^[t + 1] g) v =
        ((half Y)^[t] (fun v => h v / 2)) v := congrFun (hdiff t) v
    rw [h1]
    exact key t v
  have htel : ∀ t : ℕ, ∀ v, |g v - ((half Y)^[t] g) v| ≤ t * (m / 2) := by
    intro t v
    induction t with
    | zero => simp
    | succ t ih =>
      have e : g v - ((half Y)^[t + 1] g) v = (g v - ((half Y)^[t] g) v) +
        (((half Y)^[t] g) v - ((half Y)^[t + 1] g) v) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith [hstep t v]
  -- contraction in the weighted norm, read at `u₀`
  have hcontr : |((half Y)^[s] g) u₀| ≤ G / 2 := by
    by_cases hu : wdeg Y u₀ = 0
    · -- there `g` and all its iterates vanish
      have hit : ∀ t : ℕ, ((half Y)^[t] g) u₀ = 0 := fun t => by
        induction t with
        | zero => exact hgz u₀ hu
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          unfold half at ih ⊢
          rw [ih, pstep_of_deg_zero _ hu]; norm_num
      rw [hit s, abs_zero]; positivity
    · have hu' : 0 < wdeg Y u₀ := lt_of_le_of_ne (hY.wdeg_nonneg u₀) (Ne.symm hu)
      have h1 := (half_iter_sq_le hY hl hl1 hg hg0 s).1
      have h2 : wdeg Y u₀ * ((half Y)^[s] g) u₀ ^ 2 ≤
          ∑ u, wdeg Y u * ((half Y)^[s] g) u ^ 2 :=
        single_le_sum (f := fun u => wdeg Y u * ((half Y)^[s] g) u ^ 2)
          (fun u _ => mul_nonneg (hY.wdeg_nonneg u) (sq_nonneg _)) (mem_univ u₀)
      have h3 : ∑ u, wdeg Y u * g u ^ 2 ≤ (∑ u, wdeg Y u) * G ^ 2 := by
        rw [sum_mul]
        refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hY.wdeg_nonneg u)
        rw [← sq_abs (g u)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgG u) 2
      have h4 : wdeg Y u₀ * ((half Y)^[s] g) u₀ ^ 2 ≤ wdeg Y u₀ * (G / 2) ^ 2 := by
        calc _ ≤ ((1 - l / 2) ^ s) ^ 2 * ((∑ u, wdeg Y u) * G ^ 2) :=
              (h2.trans h1).trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
          _ = (((1 - l / 2) ^ s) ^ 2 * ∑ u, wdeg Y u) * G ^ 2 := by ring
          _ ≤ (1 / 4 * wdeg Y u₀) * G ^ 2 :=
              mul_le_mul_of_nonneg_right (hs u₀ hu') (sq_nonneg G)
          _ = wdeg Y u₀ * (G / 2) ^ 2 := by ring
      exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left h4 hu') (by positivity)
  have hfin : G ≤ s * (m / 2) + G / 2 := by
    have e : g u₀ = (g u₀ - ((half Y)^[s] g) u₀) + ((half Y)^[s] g) u₀ := by ring
    calc G = |(g u₀ - ((half Y)^[s] g) u₀) + ((half Y)^[s] g) u₀| := by rw [← e]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (htel s u₀) hcontr)
  exact (hgG u).trans (by linarith)

/-- The signed variation `L_{uv} = σ_u Y_{uv} (g_u - g_v)`, written symmetrically. -/
noncomputable def variation (Y : Sym2 α → ℝ) (σ g : α → ℝ) : Sym2 α → ℝ := fun e =>
  Y e * Sym2.lift ⟨fun u v => (σ u - σ v) / 2 * (g u - g v), fun u v => by ring⟩ e

lemma variation_mk (Y : Sym2 α → ℝ) (σ g : α → ℝ) (u v : α) :
    variation Y σ g s(u, v) = Y s(u, v) * ((σ u - σ v) / 2 * (g u - g v)) := rfl

/-- **The diffusion lemma**, general form. Vertices of degree zero are allowed. `m i` bounds `P^i f`; the
text uses `m i = ‖f‖_∞` for `i < j`. -/
theorem diffusion_core {n : ℕ} (hn : 1 ≤ n) {B C₂ : ℝ} (hB : 0 ≤ B) (hC₂ : 0 ≤ C₂)
    (hY : IsWeight E Y) {σ z : α → ℝ} (hσ1 : ∀ v, σ v = 1 ∨ σ v = -1)
    (hσ : ∀ u v, s(u, v) ∈ E → σ u = -σ v) (hz : ∀ v, wdeg Y v = 0 → z v = 0)
    (hg : HasGap Y ((n : ℝ) ^ (-B)))
    (hmass : ∀ v, 0 < wdeg Y v → ∑ u, wdeg Y u ≤ Real.exp (C₂ * n) * wdeg Y v)
    (hbal : ∑ v, σ v * z v = 0) (j : ℕ) :
    ∃ L : Sym2 α → ℝ, (∀ e, Y e = 0 → L e = 0) ∧ (∀ v, ∑ u, L s(v, u) = z v) ∧
      ∀ m : ℕ → ℝ, (∀ i ≤ j, 0 ≤ m i) →
        (∀ i ≤ j, ∀ v, |iterP (walkOf Y) i (fun w => σ w * z w / wdeg Y w) v| ≤ m i) →
        ∀ e, |L e| ≤ 2 * Y e *
          (∑ i ∈ range j, m i + (C₂ + 3) * (n : ℝ) ^ (B + 1) * m j) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set f : α → ℝ := fun w => σ w * z w / wdeg Y w with hf
  set l : ℝ := (n : ℝ) ^ (-B) with hl
  have hl0 : 0 < l := Real.rpow_pos_of_pos hn0 _
  have hl1 : l ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hrf : ∀ v, wdeg Y v * f v = σ v * z v := fun v => by
    by_cases h : wdeg Y v = 0
    · rw [h, zero_mul, hz v h, mul_zero]
    · exact mul_div_cancel₀ _ h
  have hfz : ∀ i v, wdeg Y v = 0 → iterP (walkOf Y) i f v = 0 := fun i v hv => by
    cases i with
    | zero => change σ v * z v / wdeg Y v = 0; rw [hv, div_zero]
    | succ i => exact pstep_of_deg_zero _ hv
  set h : α → ℝ := iterP (walkOf Y) j f with hh
  have h0 : ∑ u, wdeg Y u * h u = 0 := by
    rw [hh, sum_wdeg_iterP hY]; simp only [hrf]; exact hbal
  obtain ⟨g', hsol, hg'0⟩ := exists_poisson hY hl0 hg h0
  -- number of steps
  set s : ℕ := ⌈(C₂ + 2) * (n : ℝ) ^ (B + 1)⌉₊ with hs
  have hnB : 1 ≤ (n : ℝ) ^ (B + 1) := Real.one_le_rpow hn1 (by linarith)
  have hs1 : (C₂ + 2) * (n : ℝ) ^ (B + 1) ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) ≤ (C₂ + 3) * (n : ℝ) ^ (B + 1) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (C₂ + 2) * (n : ℝ) ^ (B + 1) by positivity)).le
    calc (s : ℝ) ≤ (C₂ + 2) * (n : ℝ) ^ (B + 1) + 1 := this
      _ ≤ _ := by linarith
  have hcon : ((1 - l / 2) ^ s) ^ 2 ≤ Real.exp (-((C₂ + 2) * n)) := by
    have h1 : 1 - l / 2 ≤ Real.exp (-(l / 2)) := by linarith [Real.add_one_le_exp (-(l / 2))]
    have h2 : 0 ≤ 1 - l / 2 := by linarith
    rw [← pow_mul]
    refine (pow_le_pow_left₀ h2 h1 _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h3 : (C₂ + 2) * n ≤ s * l := by
      calc (C₂ + 2) * n = (C₂ + 2) * (n : ℝ) ^ (B + 1) * l := by
            rw [hl, mul_assoc, ← Real.rpow_add hn0,
              show B + 1 + -B = 1 by ring, Real.rpow_one]
        _ ≤ s * l := mul_le_mul_of_nonneg_right hs1 hl0.le
    push_cast
    linarith
  have hsb : ∀ v, 0 < wdeg Y v → ((1 - l / 2) ^ s) ^ 2 * ∑ u, wdeg Y u ≤ 1 / 4 * wdeg Y v := by
    intro v hv
    have h1 : 0 ≤ ∑ u, wdeg Y u := sum_nonneg fun u _ => hY.wdeg_nonneg u
    calc _ ≤ Real.exp (-((C₂ + 2) * n)) * (Real.exp (C₂ * n) * wdeg Y v) :=
          mul_le_mul hcon (hmass v hv) h1 (Real.exp_pos _).le
      _ = Real.exp (-(2 * n)) * wdeg Y v := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 / 4 * wdeg Y v := by
          refine mul_le_mul_of_nonneg_right ?_ hv.le
          have h2 : Real.exp (-(2 * n)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
          have h3 : Real.exp (-2) ≤ 1 / 4 := by
            have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h5 : (4 : ℝ) ≤ Real.exp 2 := by
              have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              rw [this]; nlinarith
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (by norm_num) h5
          linarith
  -- the function `g = ∑_{i<j} P^i f + g'` solves `(I - P) g = f`
  set g : α → ℝ := fun v => ∑ i ∈ range j, iterP (walkOf Y) i f v + g' v with hgdef
  have hgsol : ∀ u, g u - pstep (walkOf Y) g u = f u := by
    intro u
    have h1 : pstep (walkOf Y) g u =
        ∑ i ∈ range j, iterP (walkOf Y) (i + 1) f u + pstep (walkOf Y) g' u := by
      rw [hgdef, pstep_add]
      unfold pstep
      simp only [mul_sum]
      rw [sum_comm]
      rfl
    have h2 := sum_range_sub' (fun i => iterP (walkOf Y) i f u) j
    rw [sum_sub_distrib] at h2
    have h3 := hsol u
    have h4 : iterP (walkOf Y) 0 f u = f u := rfl
    rw [h1]
    simp only [hgdef]
    rw [h4] at h2
    linarith
  refine ⟨variation Y σ g, fun e he => by unfold variation; rw [he, zero_mul], ?_, ?_⟩
  · intro v
    have h1 : ∀ u, variation Y σ g s(v, u) = σ v * (Y s(v, u) * g v - Y s(v, u) * g u) := by
      intro u
      rw [variation_mk]
      by_cases he : s(v, u) ∈ E
      · have := hσ v u he
        rw [show σ u = -σ v by linarith]; ring
      · rw [hY.off _ he]; ring
    simp only [h1]
    rw [← mul_sum, sum_sub_distrib, ← sum_mul, ← wdeg_mul_pstep hY]
    have h2 := hgsol v
    have h3 := hrf v
    have h4 : (∑ u, Y s(v, u)) = wdeg Y v := rfl
    rw [h4, ← mul_sub, h2, h3, ← mul_assoc]
    rcases hσ1 v with h5 | h5 <;> rw [h5] <;> ring
  · intro m hm0 hm e
    have hg' : ∀ u, |g' u| ≤ (C₂ + 3) * (n : ℝ) ^ (B + 1) * m j := fun u =>
      (poisson_bound hY hl0.le hl1 hg hsol hg'0 (fun u hu => hfz j u hu) hsb (hm0 j le_rfl)
        (hm j le_rfl) u).trans (mul_le_mul_of_nonneg_right hs2 (hm0 j le_rfl))
    set G := ∑ i ∈ range j, m i + (C₂ + 3) * (n : ℝ) ^ (B + 1) * m j with hG
    have hgG : ∀ u, |g u| ≤ G := fun u => by
      refine (abs_add_le _ _).trans (add_le_add ?_ (hg' u))
      exact (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun i hi => hm i (mem_range.1 hi).le u)
    induction e using Sym2.ind with
    | h u v =>
      rw [variation_mk, abs_mul, abs_of_nonneg (hY.nonneg _)]
      have h1 : |(σ u - σ v) / 2| ≤ 1 := by
        rcases hσ1 u with h5 | h5 <;> rcases hσ1 v with h6 | h6 <;> rw [h5, h6] <;> norm_num
      have h2 : |g u - g v| ≤ 2 * G := by
        have := abs_sub (g u) (g v)
        linarith [hgG u, hgG v]
      have h3 : |(σ u - σ v) / 2 * (g u - g v)| ≤ 2 * G := by
        rw [abs_mul]
        calc _ ≤ 1 * |g u - g v| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ 2 * G := by rw [one_mul]; exact h2
      calc _ ≤ Y s(u, v) * (2 * G) := mul_le_mul_of_nonneg_left h3 (hY.nonneg _)
        _ = _ := by ring

end Combined.Proofs

namespace Combined

open Finset SimpleGraph RuskeySavage Proofs

/-- **The diffusion lemma** as stated in `RuskeySavage/Statements/Tools`, with the constant `2 (C₂ + 3)`. -/
theorem toolDiffusion : ToolDiffusion := by
  intro n B C₂ j hn hB hC₂ α _ _ E Y σ z hY hσ1 hσ hpos hg hmass hbal
  obtain ⟨L, h1, h2, h3⟩ := diffusion_core hn hB (by linarith) hY hσ1 hσ
    (fun v hv => absurd hv (hpos v).ne') hg (fun v _ => hmass v) hbal j
  refine ⟨L, h1, h2, fun m₁ m₂ hm₁ hm₂ e => ?_⟩
  have hv : ∃ v : α, v = v := by
    induction e using Sym2.ind with | h u v => exact ⟨u, rfl⟩
  obtain ⟨v₀, -⟩ := hv
  have hm10 : 0 ≤ m₁ := (abs_nonneg _).trans (hm₁ v₀)
  have hm20 : 0 ≤ m₂ := (abs_nonneg _).trans (hm₂ v₀)
  have h := h3 (fun i => if i < j then m₁ else m₂) (fun i _ => by split_ifs <;> assumption)
    (fun i hi v => by
      split_ifs with hij
      · exact abs_iterP_le (walkOf_nonneg hY) (sum_walkOf_le hY) hm10 hm₁ i v
      · obtain rfl : i = j := by omega
        exact hm₂ v) e
  refine h.trans ?_
  have e1 : ∑ i ∈ range j, (if i < j then m₁ else m₂) = j * m₁ := by
    rw [sum_congr rfl fun i hi => if_pos (mem_range.1 hi), sum_const, card_range, nsmul_eq_mul]
  rw [e1, if_neg (lt_irrefl j)]
  have hYe := hY.nonneg e
  have h4 : 0 ≤ (j : ℝ) * m₁ := by positivity
  have h5 : 0 ≤ (n : ℝ) ^ (B + 1) * m₂ := by positivity
  have h6 : j * m₁ + (C₂ + 3) * (n : ℝ) ^ (B + 1) * m₂ ≤
      (C₂ + 3) * (j * m₁ + (n : ℝ) ^ (B + 1) * m₂) := by nlinarith
  calc _ ≤ 2 * Y e * ((C₂ + 3) * (j * m₁ + (n : ℝ) ^ (B + 1) * m₂)) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

end Combined
