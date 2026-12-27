module

public import Intercalates.Mean.Colours

@[expose] public section

/-!
# `StepMean` (`ExpMoment → MeanRow → LatinSeq.TheoremEntropyLinear → TheoremMean`)

The change of law is the entropy inequality `entropy_ineq`; the
exponential moments give `exp_pathSum_le`; the conditional mean is averaged with `Mean/Colours.lean`.
-/

namespace Intercalates.Mean

open Finset Equiv Filter
open Intercalates.Assembly
open Schedules (Kern pathSum pathSum_append)
open scoped Topology

variable {n : ℕ}

/-! ## Only the Latin rectangles count -/

theorem rect_ofFn {t : ℕ} {σ : Fin t → Perm (Fin n)} (h : LatinSeq.IsRectangle σ) : Rect (List.ofFn σ) := by
  unfold Rect
  rw [List.pairwise_ofFn]
  exact fun i j ij c => h i j ij.ne c

theorem seqLaw_nonneg (n t : ℕ) (σ : Fin t → Perm (Fin n)) : 0 ≤ LatinSeq.seqLaw n t σ := by
  unfold LatinSeq.seqLaw
  split_ifs
  · exact prod_nonneg fun _ _ => by positivity
  · exact le_rfl

theorem E_mono_rect {m : ℕ} (hm : m ≤ n) {f g : List (Perm (Fin n)) → ℝ}
    (H : ∀ l, Rect l → l.length = m → f l ≤ g l) : (qKern n).E m f [] ≤ (qKern n).E m g [] := by
  rw [E_qKern_eq_seq hm, E_qKern_eq_seq hm]
  refine sum_le_sum fun σ _ => ?_
  by_cases h : LatinSeq.IsRectangle σ
  · exact smul_le_smul_of_nonneg_left (H _ (rect_ofFn h) (by simp)) (seqLaw_nonneg _ _ _)
  · have : LatinSeq.seqLaw n m σ = 0 := by
      unfold LatinSeq.seqLaw; exact if_neg h
    simp [this]

theorem nextSet_nonempty' {l : List (Perm (Fin n))} (hl : Rect l) (hn : l.length < n) : (nextSet l).Nonempty := by
  have hp : LatinSeq.IsPartial fun i : Fin l.length => l.get i := by
    intro i j ij c
    rcases lt_or_gt_of_ne ij with h | h
    · exact List.pairwise_iff_get.1 hl i j h c
    · exact (List.pairwise_iff_get.1 hl j i h c).symm
  classical
  obtain ⟨τ, hτ⟩ := card_pos.1 (LatinSeq.Z_rem_pos hp hn)
  refine ⟨τ, ?_⟩
  have q : ∀ c, hostG l c (τ c) := by
    intro c ρ hρ
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hρ
    exact (LatinSeq.rem_apply _ _ _).1 ((mem_filter.1 hτ).2 c) i
  simpa [nextSet, matchings] using q

theorem mean_qKern' {l : List (Perm (Fin n))} (hne : (nextSet l).Nonempty) (g : Perm (Fin n) → ℝ) :
    ∑ x, (qKern n).p l x * g x = ex (hostG l) g := by
  have e : ∀ x, (qKern n).p l x * g x = if x ∈ nextSet l then ((nextSet l).card : ℝ)⁻¹ * g x else 0 := by
    intro x
    simp only [qKern, if_pos hne]
    split_ifs <;> simp
  rw [sum_congr rfl fun x _ => e x, sum_ite_mem, univ_inter, ← mul_sum]
  unfold ex nextSet
  rw [div_eq_inv_mul]

theorem ex_const_mul' {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} [DecidableRel G] (c : ℝ)
    (f : Perm V → ℝ) : ex G (fun σ => c * f σ) = c * ex G f := by
  unfold ex; rw [← mul_sum, mul_div_assoc]

/-! ## The entropy inequality -/

theorem entropy_ineq {t : ℕ} (ht : t ≤ n) (f : (Fin t → Perm (Fin n)) → ℝ) :
    ∑ σ, LatinSeq.uniformLaw n t σ * f σ ≤
      LatinSeq.relEnt n t + Real.log (∑ σ, LatinSeq.seqLaw n t σ * Real.exp (f σ)) := by
  set Z := ∑ σ : Fin t → Perm (Fin n), LatinSeq.seqLaw n t σ * Real.exp (f σ) with hZ
  have term0 : ∀ σ : Fin t → Perm (Fin n), 0 ≤ LatinSeq.seqLaw n t σ * Real.exp (f σ) :=
    fun σ => mul_nonneg (seqLaw_nonneg _ _ _) (Real.exp_pos _).le
  have Z0 : 0 < Z := by
    have ex1 : ∃ σ : Fin t → Perm (Fin n), 0 < LatinSeq.seqLaw n t σ := by
      by_contra c
      push Not at c
      have h1 : ∑ σ : Fin t → Perm (Fin n), LatinSeq.seqLaw n t σ ≤ 0 := sum_nonpos fun σ _ => c σ
      rw [LatinSeq.sum_seqLaw ht] at h1
      linarith
    obtain ⟨σ, hσ⟩ := ex1
    exact sum_pos' (fun σ _ => term0 σ) ⟨σ, mem_univ _, mul_pos hσ (Real.exp_pos _)⟩
  have pt : ∀ σ : Fin t → Perm (Fin n), LatinSeq.uniformLaw n t σ * f σ ≤
      LatinSeq.uniformLaw n t σ * Real.log (LatinSeq.uniformLaw n t σ / LatinSeq.seqLaw n t σ)
        + (LatinSeq.seqLaw n t σ * Real.exp (f σ) / Z - LatinSeq.uniformLaw n t σ)
        + LatinSeq.uniformLaw n t σ * Real.log Z := by
    intro σ
    rcases (uniformLaw_nonneg n t σ).lt_or_eq with u | u
    swap
    · rw [← u]
      simp only [zero_mul, zero_add, sub_zero, add_zero]
      exact div_nonneg (term0 σ) Z0.le
    have p := LatinSeq.seqLaw_pos ht u
    set U := LatinSeq.uniformLaw n t σ
    set P := LatinSeq.seqLaw n t σ
    have y0 : 0 < P * Real.exp (f σ) / (Z * U) := div_pos (mul_pos p (Real.exp_pos _)) (mul_pos Z0 u)
    have l := Real.log_le_sub_one_of_pos y0
    rw [Real.log_div (mul_pos p (Real.exp_pos _)).ne' (mul_pos Z0 u).ne', Real.log_mul p.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_mul Z0.ne' u.ne'] at l
    rw [Real.log_div u.ne' p.ne']
    have m := mul_le_mul_of_nonneg_left l u.le
    have c : U * (P * Real.exp (f σ) / (Z * U) - 1) = P * Real.exp (f σ) / Z - U := by
      field_simp
    rw [c] at m
    linarith
  refine (sum_le_sum fun σ _ => pt σ).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div, ← hZ, ← sum_mul,
    LatinSeq.sum_uniformLaw ht, div_self Z0.ne']
  unfold LatinSeq.relEnt
  ring

/-! ## Paths -/

theorem rounds_take {t s : ℕ} (ts : t ≤ s) (F : Fin n → Perm (Fin n)) : (rounds s F).take t = rounds t F := by
  refine List.ext_getElem (by simp [rounds, ts]) fun i h1 h2 => ?_
  simp [rounds]

theorem pathSum_rounds (ξ : List (Perm (Fin n)) → Perm (Fin n) → ℝ) (s : ℕ) (F : Fin n → Perm (Fin n)) :
    pathSum ξ (rounds s F) = ∑ t ∈ range s, ξ (rounds t F) (ext F t) := by
  induction s with
  | zero =>
    rw [sum_range_zero, show rounds 0 F = [] by simp [rounds]]
    unfold pathSum
    exact sum_eq_zero fun t _ => absurd t.2 (by simp)
  | succ s ih =>
    have e : rounds (s + 1) F = rounds s F ++ [ext F s] := by
      unfold rounds
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [e, pathSum_append, ih, sum_range_succ]

theorem At_range {a : ℕ} {h : List (Perm (Fin n))} (ha : h.length ≤ a) : At (range a) h.length = range h.length := by
  unfold At
  exact filter_true_of_mem fun i hi => mem_range.2 ((mem_range.1 hi).trans_le ha)

/-- The increment of the martingale. -/
noncomputable def xi (θ : ℝ) (a : ℕ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : ℝ :=
  θ / n * (YA (range a) h σ - BA (range a) h)

theorem exp_pathSum_le {C θ : ℝ} {a : ℕ} (ha : 1000 * a ≤ n)
    (mgf : ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n →
      ex (hostG h) (fun σ => Real.exp (θ / n * (YA (range h.length) h σ - BA (range h.length) h))) ≤
        Real.exp (C * θ ^ 2 / n)) :
    ∀ m ≤ a, (qKern n).E m (fun l => Real.exp (pathSum (xi θ a) l)) [] ≤ Real.exp (C * θ ^ 2 / n) ^ m := by
  intro m
  induction m with
  | zero =>
    intro _
    have : pathSum (xi (n := n) θ a) [] = 0 := by simp [pathSum]
    simp [Kern.E, this]
  | succ m ih =>
    intro hm
    rw [Kern.E_succ_real, pow_succ']
    refine (E_mono_rect (g := fun l => Real.exp (C * θ ^ 2 / n) * Real.exp (pathSum (xi θ a) l))
      (by omega) fun l hl len => ?_).trans ?_
    · have hne := nextSet_nonempty' hl (by omega)
      have e : ∀ x, Real.exp (pathSum (xi θ a) (l ++ [x])) =
          Real.exp (pathSum (xi θ a) l) * Real.exp (xi θ a l x) := by
        intro x; rw [pathSum_append, Real.exp_add]
      have r : (qKern n).mean (fun x => Real.exp (pathSum (xi θ a) (l ++ [x]))) l =
          Real.exp (pathSum (xi θ a) l) * ex (hostG l) (fun x => Real.exp (xi θ a l x)) := by
        rw [← ex_const_mul', ← mean_qKern' hne]
        unfold Kern.mean
        exact sum_congr rfl fun x _ => by simp only [e x, smul_eq_mul]
      rw [r, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have q := mgf l hl (by omega)
      have A : At (range a) l.length = At (range l.length) l.length := by
        rw [At_range (by omega), At_range le_rfl]
      have Yq : YA (range a) l = YA (range l.length) l := by
        funext σ; unfold YA; rw [A]
      unfold xi BA
      rw [Yq]
      exact q
    · have e : (qKern n).E m (fun l => Real.exp (C * θ ^ 2 / n) * Real.exp (pathSum (xi θ a) l)) [] =
          Real.exp (C * θ ^ 2 / n) * (qKern n).E m (fun l => Real.exp (pathSum (xi θ a) l)) [] := by
        rw [E_qKern_eq, E_qKern_eq, mul_sum]
        exact sum_congr rfl fun _ _ => by simp only [smul_eq_mul]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le

/-- `|E_U Σ_{t<a} (Y_t − B_t)|` in terms of the relative entropy. -/
theorem EU_martingale {C θ : ℝ} {a : ℕ} (ha : 1000 * a ≤ n)
    (mgf : ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n →
      ex (hostG h) (fun σ => Real.exp (θ / n * (YA (range h.length) h σ - BA (range h.length) h))) ≤
        Real.exp (C * θ ^ 2 / n)) :
    θ / n * EU n (fun F => ∑ t ∈ range a, (YA (range a) (rounds t F) (ext F t) - BA (range a) (rounds t F))) ≤
      LatinSeq.relEnt n a + a * (C * θ ^ 2 / n) := by
  have han : a ≤ n := by omega
  set f : (Fin a → Perm (Fin n)) → ℝ := fun σ => pathSum (xi θ a) (List.ofFn σ) with hf
  have d := entropy_ineq han f
  have lhs : ∑ σ, LatinSeq.uniformLaw n a σ * f σ =
      θ / n * EU n (fun F => ∑ t ∈ range a, (YA (range a) (rounds t F) (ext F t) - BA (range a) (rounds t F))) := by
    have s := sum_uniformLaw_smul (n := n) han f
    simp only [smul_eq_mul] at s
    rw [s, ← EU_const_mul]
    refine EU_congr fun F _ => ?_
    rw [hf]
    dsimp only
    rw [show List.ofFn (fun i : Fin a => ext F i) = rounds a F from rfl, pathSum_rounds, mul_sum]
    rfl
  have Zle : ∑ σ, LatinSeq.seqLaw n a σ * Real.exp (f σ) ≤ Real.exp (C * θ ^ 2 / n) ^ a := by
    have e1 : ∑ σ, LatinSeq.seqLaw n a σ * Real.exp (f σ) =
        (qKern n).E a (fun l => Real.exp (pathSum (xi θ a) l)) [] := by
      rw [E_qKern_eq_seq han]
      exact sum_congr rfl fun σ _ => (smul_eq_mul _ _).symm
    rw [e1]
    exact exp_pathSum_le ha mgf a le_rfl
  have Z0 : 0 < ∑ σ : Fin a → Perm (Fin n), LatinSeq.seqLaw n a σ * Real.exp (f σ) := by
    have ex1 : ∃ σ : Fin a → Perm (Fin n), 0 < LatinSeq.seqLaw n a σ := by
      by_contra c
      push Not at c
      have h1 : ∑ σ : Fin a → Perm (Fin n), LatinSeq.seqLaw n a σ ≤ 0 := sum_nonpos fun σ _ => c σ
      rw [LatinSeq.sum_seqLaw han] at h1
      linarith
    obtain ⟨σ, hσ⟩ := ex1
    exact sum_pos' (fun σ _ => mul_nonneg (seqLaw_nonneg _ _ _) (Real.exp_pos _).le)
      ⟨σ, mem_univ _, mul_pos hσ (Real.exp_pos _)⟩
  have lg : Real.log (∑ σ, LatinSeq.seqLaw n a σ * Real.exp (f σ)) ≤ a * (C * θ ^ 2 / n) := by
    refine (Real.log_le_log Z0 Zle).trans (le_of_eq ?_)
    rw [Real.log_pow, Real.log_exp]
  rw [lhs] at d
  linarith

/-! ## The two means -/

theorem EU_Y {a t : ℕ} (ta : t < a) (tn : t < n) :
    EU n (fun F => YA (range a) (rounds t F) (ext F t)) = t * alph n := by
  have e : ∀ F : Fin n → Perm (Fin n), YA (range a) (rounds t F) (ext F t) = ∑ i ∈ range t, Zc F i t t := by
    intro F
    have A : At (range a) (rounds t F).length = range t := by
      rw [At_range (by rw [length_rounds]; omega), length_rounds]
    unfold YA
    rw [A]
    refine sum_congr rfl fun i hi => ?_
    rw [Zc_same, row, getD_rounds (mem_range.1 hi)]
  rw [EU_congr fun F _ => e F, EU_sum,
    sum_congr rfl fun i hi => EU_Zc_two ((mem_range.1 hi).trans tn) tn (mem_range.1 hi).ne,
    sum_const, card_range, nsmul_eq_mul]

theorem EU_VA {a t : ℕ} (ta : t < a) (tn : t ≤ n) :
    EU n (fun F => VA (range a) (rounds t F)) =
      (t : ℝ) * (((t : ℝ) - 1) * alph n + ((t : ℝ) - 1) * ((t : ℝ) - 2) * bet n) := by
  have e : ∀ F ∈ latinSquares n, VA (range a) (rounds t F) =
      ∑ i ∈ range t, ∑ j ∈ (range t).erase i, ∑ l ∈ (range t).erase i, Zc F i j l := by
    intro F hF
    have A : At (range a) (rounds t F).length = range t := by
      rw [At_range (by rw [length_rounds]; omega), length_rounds]
    unfold VA
    rw [A]
    refine sum_congr rfl fun i hi => ?_
    rw [row, getD_rounds (mem_range.1 hi),
      coll_rounds (mem_latinSquares.1 hF) tn ((mem_range.1 hi).trans_le tn)]
  rw [EU_congr e, EU_sum, sum_congr rfl fun i hi => EU_sum_Zc tn (mem_range.1 hi), sum_const, card_range,
    nsmul_eq_mul]

/-- The algebra of (6): the main term of the conditional mean, averaged. -/
theorem main_alg {x t α β V : ℝ} (hx : 1000000 ≤ x) (t0 : 0 ≤ t) (tx : 1000 * t ≤ x) (α0 : 0 ≤ α)
    (ab : α + (x - 2) * β = x / 2) (ht1 : |(t - 1) * (t - 2)| ≤ (t + 1) * (x - 2))
    (hV : V = t * ((t - 1) * α + (t - 1) * (t - 2) * β)) :
    |(t * (x * (x - 2 * t + 1) / 2) + V) / (x - t) ^ 2 * (1 - 1 / x) - t / 2| ≤ 8 * (1 + α) * (t * (t + 1)) / x ^ 2 := by
  have x0 : (0 : ℝ) < x := by linarith
  have x2 : (0 : ℝ) < x - 2 := by linarith
  have xt : (0 : ℝ) < x - t := by linarith
  set r : ℝ := (t - 1) * α + (t - 1) * (t - 2) * β - t ^ 2 / 2 with hr
  have hβ : β = 1 / 2 + (1 - α) / (x - 2) := by
    field_simp
    linear_combination 2 * ab
  have rb : |r| ≤ 3 * (t + 1) * (1 + α) := by
    set q : ℝ := (t - 1) * (t - 2) / (x - 2) with hq
    have qb : |q| ≤ t + 1 := by
      rw [hq, abs_div, abs_of_pos x2, div_le_iff₀ x2]; exact ht1
    have e : r = (t - 1) * α + (2 - 3 * t) / 2 + q * (1 - α) := by
      rw [hr, hq, hβ]; field_simp; ring
    have b1 : |(t - 1) * α| ≤ (t + 1) * α := by
      rw [abs_mul, abs_of_nonneg α0]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) α0
    have b2 : |(2 - 3 * t) / 2| ≤ 2 * (t + 1) := abs_le.2 ⟨by linarith, by linarith⟩
    have b3 : |q * (1 - α)| ≤ (t + 1) * (1 + α) := by
      rw [abs_mul]
      exact mul_le_mul qb (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have := mul_nonneg t0 α0
    nlinarith only [b1, b2, b3, this, t0, α0]
  have split : (t * (x * (x - 2 * t + 1) / 2) + V) / (x - t) ^ 2 * (1 - 1 / x) - t / 2 =
      t * (2 * x * t - t ^ 2 - x) / (2 * x * (x - t) ^ 2) + t * r * (1 - 1 / x) / (x - t) ^ 2 := by
    rw [hV, hr]; field_simp; ring
  have sq : x ^ 2 ≤ 2 * (x - t) ^ 2 := by nlinarith
  have P0 : 0 ≤ t * (t + 1) := mul_nonneg t0 (by linarith)
  have b1 : |t * (2 * x * t - t ^ 2 - x) / (2 * x * (x - t) ^ 2)| ≤ 2 * (t * (t + 1)) / x ^ 2 := by
    have num : |2 * x * t - t ^ 2 - x| ≤ 2 * x * (t + 1) := by
      have h1 : t ^ 2 ≤ x * t := by nlinarith
      have h2 := mul_nonneg x0.le t0
      exact abs_le.2 ⟨by nlinarith only [h1, h2, x0], by nlinarith only [h2, x0, sq_nonneg t]⟩
    rw [abs_div, abs_mul, abs_of_nonneg t0, abs_of_pos (show 0 < 2 * x * (x - t) ^ 2 by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left num (mul_nonneg t0 (sq_nonneg x))
    have h2 := mul_le_mul_of_nonneg_left sq (mul_nonneg (mul_nonneg x0.le P0) (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith only [h1, h2]
  have b2 : |t * r * (1 - 1 / x) / (x - t) ^ 2| ≤ 6 * (1 + α) * (t * (t + 1)) / x ^ 2 := by
    have one : |1 - 1 / x| ≤ 1 := by
      have h1 : 1 / x ≤ 1 := by rw [div_le_one x0]; linarith
      have h2 : 0 ≤ 1 / x := by positivity
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have num : |t * r * (1 - 1 / x)| ≤ 3 * (1 + α) * (t * (t + 1)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg t0]
      refine (mul_le_of_le_one_right (mul_nonneg t0 (abs_nonneg _)) one).trans ?_
      exact (mul_le_mul_of_nonneg_left rb t0).trans (le_of_eq (by ring))
    rw [abs_div, abs_of_pos (show 0 < (x - t) ^ 2 by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have B0 : 0 ≤ 3 * (1 + α) * (t * (t + 1)) := mul_nonneg (by linarith) P0
    have h1 := mul_le_mul_of_nonneg_right num (sq_nonneg x)
    have h2 := mul_le_mul_of_nonneg_left sq B0
    nlinarith only [h1, h2]
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have := mul_nonneg α0 P0
  nlinarith only [this, P0]

theorem EU_B {Cr : ℝ} (Cr0 : 0 ≤ Cr) (big : 1000000 ≤ n)
    (row6 : ∀ (A : Finset ℕ) (h : List (Perm (Fin n))), Rect h → 1000 * h.length ≤ n →
      |BA A h - (aA A h.length * ((n : ℝ) * ((n : ℝ) - 2 * h.length + 1) / 2) + VA A h) / ((n : ℝ) - h.length) ^ 2 *
          (1 - 1 / n)| ≤ Cr * (aA A h.length * ((h.length : ℝ) + 1) / (n : ℝ) ^ 2))
    {a t : ℕ} (ta : t < a) (ha : 1000 * a ≤ n) :
    |EU n (fun F => BA (range a) (rounds t F)) - t / 2| ≤
      (8 + Cr) * (1 + alph n) * ((t : ℝ) * ((t : ℝ) + 1)) / (n : ℝ) ^ 2 := by
  have tn : t ≤ n := by omega
  have aAt : aA (range a) t = t := by
    have h : At (range a) t = range t := by
      unfold At
      exact filter_true_of_mem fun i hi => mem_range.2 ((mem_range.1 hi).trans ta)
    unfold aA; rw [h, card_range]
  set M : (Fin n → Perm (Fin n)) → ℝ := fun F =>
    ((t : ℝ) * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) + VA (range a) (rounds t F)) / ((n : ℝ) - t) ^ 2 * (1 - 1 / n)
    with hM
  have close : |EU n (fun F => BA (range a) (rounds t F)) - EU n M| ≤
      Cr * ((t : ℝ) * ((t : ℝ) + 1) / (n : ℝ) ^ 2) := by
    refine abs_EU_sub_le fun F hF => ?_
    have rect : Rect (rounds t F) := by
      refine rect_ofFn fun i j ij c => ?_
      intro q
      have hi : (i : ℕ) < n := i.2.trans_le tn
      have hj : (j : ℕ) < n := j.2.trans_le tn
      rw [ext_of_lt F hi, ext_of_lt F hj] at q
      obtain ⟨m, -, u⟩ := (mem_latinSquares.1 hF) c (F ⟨i, hi⟩ c)
      have := congrArg Fin.val ((u ⟨i, hi⟩ rfl).trans (u ⟨j, hj⟩ q.symm).symm)
      exact ij (Fin.ext this)
    have h := row6 (range a) (rounds t F) rect (by rw [length_rounds]; omega)
    rw [length_rounds, aAt] at h
    exact h
  have meanM : EU n M = ((t : ℝ) * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) +
      EU n (fun F => VA (range a) (rounds t F))) / ((n : ℝ) - t) ^ 2 * (1 - 1 / n) := by
    have e : ∀ F, M F = ((1 - 1 / (n : ℝ)) / ((n : ℝ) - t) ^ 2) * ((t : ℝ) * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2)) +
        ((1 - 1 / (n : ℝ)) / ((n : ℝ) - t) ^ 2) * VA (range a) (rounds t F) := by
      intro F; simp only [hM]; ring
    have add : ∀ (c : ℝ) (g : (Fin n → Perm (Fin n)) → ℝ), EU n (fun F => c + g F) = c + EU n g := by
      intro c g
      have h : EU n (fun F => c + g F) = EU n (fun _ => c) + EU n g := by
        unfold EU; rw [sum_add_distrib, smul_add]
      rw [h, EU_const]
    rw [EU_congr fun F _ => e F, add, EU_const_mul]; ring
  have x6 : (1000000 : ℝ) ≤ n := by exact_mod_cast big
  have tx : 1000 * (t : ℝ) ≤ n := by exact_mod_cast (by omega : 1000 * t ≤ n)
  have prod : |((t : ℝ) - 1) * ((t : ℝ) - 2)| ≤ ((t : ℝ) + 1) * ((n : ℝ) - 2) := by
    have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t
      · rw [abs_le]; constructor <;> (push_cast; linarith)
      · rw [abs_le]; constructor <;> (push_cast; linarith)
    · have h2 : (2 : ℝ) ≤ t := by exact_mod_cast h
      rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have alg := main_alg x6 (Nat.cast_nonneg t) tx (alph_nonneg n) (alph_bet (by omega)) prod (EU_VA (n := n) ta tn)
  rw [← meanM] at alg
  refine (abs_sub_le _ (EU n M) _).trans ((add_le_add close alg).trans ?_)
  have α0 := alph_nonneg n
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  rw [mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have := mul_nonneg (mul_nonneg Cr0 α0) (mul_nonneg t0 (show (0 : ℝ) ≤ t + 1 by linarith))
  nlinarith only [this]

/-! ## The theorem -/

/-- The estimate of `alph` for one choice of the window `a = n / m`. -/
theorem alph_estimate {C Cr : ℝ} (C0 : 0 ≤ C) (Cr0 : 0 ≤ Cr) {m : ℕ} (hm : 1000 ≤ m) (hmn : 4 * m ≤ n)
    (big : 1000000 ≤ n)
    (mgf : ∀ θ : ℝ, |θ| = 1 / (m : ℝ) ^ 2 → ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n →
      ex (hostG h) (fun σ => Real.exp (θ / n * (YA (range h.length) h σ - BA (range h.length) h))) ≤
        Real.exp (C * θ ^ 2 / n))
    (row6 : ∀ (A : Finset ℕ) (h : List (Perm (Fin n))), Rect h → 1000 * h.length ≤ n →
      |BA A h - (aA A h.length * ((n : ℝ) * ((n : ℝ) - 2 * h.length + 1) / 2) + VA A h) / ((n : ℝ) - h.length) ^ 2 *
          (1 - 1 / n)| ≤ Cr * (aA A h.length * ((h.length : ℝ) + 1) / (n : ℝ) ^ 2)) :
    (n : ℝ) * |alph n - 1 / 2| ≤
      (8 + Cr) * (1 + alph n) / m + 8 * C / m + 16 * (m : ℝ) ^ 4 * |LatinSeq.relEnt n (n / m)| := by
  set a := n / m with ha
  set H := |LatinSeq.relEnt n a| with hH
  have H0 : 0 ≤ H := abs_nonneg _
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mR : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := by linarith
  have am : a * m ≤ n := Nat.div_mul_le_self n m
  have am2 : n < (a + 1) * m := by
    have h1 := Nat.div_add_mod n m
    have h2 := Nat.mod_lt n (show 0 < m by omega)
    rw [← ha] at h1
    have e : (a + 1) * m = m * a + m := by ring
    omega
  have a4 : 4 ≤ a := by rw [ha, Nat.le_div_iff_mul_le (by omega)]; exact hmn
  have an : 1000 * a ≤ n := (Nat.mul_le_mul_right a hm).trans (by rw [Nat.mul_comm]; exact am)
  have amR : (a : ℝ) * m ≤ n := by exact_mod_cast am
  have am2R : (n : ℝ) < ((a : ℝ) + 1) * m := by exact_mod_cast am2
  have a4R : (4 : ℝ) ≤ a := by exact_mod_cast a4
  set θ : ℝ := 1 / (m : ℝ) ^ 2 with hθ
  have θ0 : 0 < θ := by positivity
  set S : ℝ := ∑ t ∈ range a, (t : ℝ) with hS
  have Sv : S = (a : ℝ) * ((a : ℝ) - 1) / 2 := sum_cast_range a
  have Sl : (a : ℝ) ^ 2 / 4 ≤ S := by rw [Sv]; nlinarith
  have S0 : 0 < S := lt_of_lt_of_le (by positivity) Sl
  have α0 := alph_nonneg n
  set α := alph n with hα
  set Δ := EU n (fun F => ∑ t ∈ range a, (YA (range a) (rounds t F) (ext F t) - BA (range a) (rounds t F))) with hΔ
  have Δb : |Δ| ≤ n * H / θ + C * a * θ := by
    have up := EU_martingale (C := C) (θ := θ) an (mgf θ (abs_of_pos θ0))
    have dn := EU_martingale (C := C) (θ := -θ) an (mgf (-θ) (by rw [abs_neg, abs_of_pos θ0]))
    rw [← hΔ] at up dn
    rw [neg_sq] at dn
    have q : LatinSeq.relEnt n a + a * (C * θ ^ 2 / n) ≤ H + a * (C * θ ^ 2 / n) :=
      add_le_add (le_abs_self _) le_rfl
    have u1 := up.trans q
    have d1 := dn.trans q
    have c : 0 < θ / (n : ℝ) := div_pos θ0 n0
    have e : θ / (n : ℝ) * (n * H / θ + C * a * θ) = H + a * (C * θ ^ 2 / n) := by
      field_simp
    rw [neg_div, neg_mul] at d1
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_left ?_ c
      rw [mul_neg, e]
      linarith
    · refine le_of_mul_le_mul_left ?_ c
      rw [e]; exact u1
  have YB : Δ = S * α - ∑ t ∈ range a, EU n (fun F => BA (range a) (rounds t F)) := by
    rw [hΔ, EU_sum, hS, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    have ta := mem_range.1 ht
    rw [EU_sub, EU_Y ta (by omega)]
  set E : ℝ := (8 + Cr) * (1 + α) * a / (n : ℝ) ^ 2 with hE
  have E0 : 0 ≤ E := by
    have : 0 ≤ (8 + Cr) * (1 + α) := mul_nonneg (by linarith) (by linarith)
    positivity
  have Bb : |(∑ t ∈ range a, EU n (fun F => BA (range a) (rounds t F))) - S / 2| ≤ S * E := by
    rw [hS, sum_div, ← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
    have ta := mem_range.1 ht
    refine (EU_B Cr0 big row6 ta an).trans ?_
    rw [hE, ← hα, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    have ta1 : (t : ℝ) + 1 ≤ a := by exact_mod_cast ta
    have c : 0 ≤ (8 + Cr) * (1 + α) := mul_nonneg (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left ta1 (mul_nonneg c (Nat.cast_nonneg t))
    nlinarith only [this]
  have main : S * |α - 1 / 2| ≤ S * E + (n * H / θ + C * a * θ) := by
    have e : S * |α - 1 / 2| = |S * (α - 1 / 2)| := by rw [abs_mul, abs_of_pos S0]
    have e2 : S * (α - 1 / 2) = Δ + ((∑ t ∈ range a, EU n (fun F => BA (range a) (rounds t F))) - S / 2) := by
      rw [YB]; ring
    rw [e, e2]
    exact (abs_add_le _ _).trans (by linarith)
  have t1 : (n : ℝ) * E ≤ (8 + Cr) * (1 + α) / m := by
    have e : (n : ℝ) * E = (8 + Cr) * (1 + α) * (a / n) := by
      rw [hE]; field_simp
    rw [e, div_eq_mul_one_div ((8 + Cr) * (1 + α))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (by linarith))
    rw [div_le_div_iff₀ n0 m0, one_mul]; exact amR
  have am3 : (n : ℝ) / 2 ≤ (a : ℝ) * m := by
    have : (m : ℝ) ≤ n / 4 := by
      have : (4 : ℝ) * m ≤ n := by exact_mod_cast hmn
      linarith
    nlinarith
  have S16 : (n : ℝ) ^ 2 ≤ 16 * (m : ℝ) ^ 2 * S := by
    have p := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n / 2) am3 2
    have q := mul_le_mul_of_nonneg_left Sl (show (0 : ℝ) ≤ 16 * (m : ℝ) ^ 2 by positivity)
    nlinarith only [p, q]
  have t2 : (n : ℝ) * (n * H / θ) ≤ S * (16 * (m : ℝ) ^ 4 * H) := by
    have e : (n : ℝ) * (n * H / θ) = (n : ℝ) ^ 2 * ((m : ℝ) ^ 2 * H) := by
      rw [hθ]; field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_right S16 (by positivity)).trans (le_of_eq (by ring))
  have t3 : (n : ℝ) * (C * a * θ) ≤ S * (8 * C / m) := by
    have e : (n : ℝ) * (C * a * θ) = C * ((n : ℝ) * a) / (m : ℝ) ^ 2 := by
      rw [hθ]; field_simp
    have e2 : S * (8 * C / (m : ℝ)) = C * (8 * S * m) / (m : ℝ) ^ 2 := by
      field_simp
    rw [e, e2]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ C0) (sq_nonneg _)
    have n1 : (n : ℝ) ≤ 2 * ((a : ℝ) * m) := by linarith
    have q := mul_le_mul_of_nonneg_right n1 (show (0 : ℝ) ≤ a by positivity)
    have r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Sl (show (0 : ℝ) ≤ 8 by norm_num)) m0.le
    nlinarith only [q, r]
  have all : S * ((n : ℝ) * |α - 1 / 2|) ≤
      S * ((8 + Cr) * (1 + α) / m + 8 * C / m + 16 * (m : ℝ) ^ 4 * H) := by
    have e : S * ((n : ℝ) * |α - 1 / 2|) = n * (S * |α - 1 / 2|) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left main n0.le).trans ?_
    have e2 : (n : ℝ) * (S * E + (n * H / θ + C * a * θ)) = S * (n * E) + n * (n * H / θ) + n * (C * a * θ) := by ring
    rw [e2]
    have a1 := mul_le_mul_of_nonneg_left t1 S0.le
    rw [mul_add, mul_add]
    linarith
  exact le_of_mul_le_mul_left all S0

set_option maxHeartbeats 1600000 in
/-- Proof of `StepMean`. -/
theorem stepMean : StepMean := by
  intro hExp hRow hEnt
  obtain ⟨C₀, θ₀, θ₀0, n₁, mgf⟩ := hExp
  obtain ⟨Cr₀, n₂, row6⟩ := hRow
  set C := max C₀ 0 with hC
  set Cr := max Cr₀ 0 with hCr
  have C0 : 0 ≤ C := le_max_right _ _
  have Cr0 : 0 ≤ Cr := le_max_right _ _
  set K : ℝ := 8 + Cr + 8 * C + 16 with hK
  have K0 : 0 < K := by positivity
  unfold TheoremMean
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max 1000 (2 * K)) (max (2 * K / ε) (1 / θ₀)))
  have m1 : (1000 : ℝ) ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have m2 : 2 * K ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have m3 : 2 * K / ε ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have m4 : 1 / θ₀ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have m1000 : 1000 ≤ m := by exact_mod_cast m1
  have m0 : (0 : ℝ) < m := by linarith
  have θb : 1 / (m : ℝ) ^ 2 ≤ θ₀ := by
    have h1 : 1 / (m : ℝ) ≤ θ₀ := by
      rw [div_le_iff₀ θ₀0] at m4
      rw [div_le_iff₀ m0]; linarith
    refine le_trans ?_ h1
    exact one_div_le_one_div_of_le m0 (le_self_pow₀ (by linarith) two_ne_zero)
  obtain ⟨n₃, ent⟩ := hEnt (1 / 2) (by norm_num) (1 / (m : ℝ) ^ 5) (by positivity)
  refine ⟨max (max n₁ n₂) (max n₃ (max (4 * m) 1000000)), fun n hn => ?_⟩
  have big : 1000000 ≤ n := by omega
  have mn : 4 * m ≤ n := by omega
  have est := alph_estimate (n := n) (C := C) (Cr := Cr) C0 Cr0 m1000 mn big
    (fun θ hθ h rect len => by
      refine (mgf n (by omega) h rect len θ (hθ ▸ θb)).trans ?_
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    (fun A h rect len => by
      refine (row6 n (by omega) A h rect len).trans ?_
      refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
      have : 0 ≤ aA A h.length := Nat.cast_nonneg _
      positivity)
  have H : 16 * (m : ℝ) ^ 4 * |LatinSeq.relEnt n (n / m)| ≤ 16 / m := by
    have half : ((n / m : ℕ) : ℝ) ≤ 1 / 2 * n := by
      have h1 : n / m * 2 ≤ n := by
        have h2 := Nat.div_mul_le_self n m
        have h3 : n / m * 2 ≤ n / m * m := Nat.mul_le_mul_left _ (by omega)
        omega
      have h4 : ((n / m : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast h1
      linarith
    have h5 := ent n (by omega) (n / m) half
    have h6 : 0 ≤ LatinSeq.relEnt n (n / m) := LatinSeq.relEnt_nonneg (Nat.div_le_self _ _)
    rw [abs_of_nonneg h6]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
    field_simp
  set α := alph n with hα
  have α0 : 0 ≤ α := alph_nonneg n
  have main : (n : ℝ) * |α - 1 / 2| ≤ K * (1 + α) / m := by
    refine (est.trans (add_le_add le_rfl H)).trans ?_
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ m0.le
    have h1 := mul_nonneg C0 α0
    rw [hK]; nlinarith only [h1, α0, Cr0]
  have nR : (1000000 : ℝ) ≤ n := by exact_mod_cast big
  have α2 : α ≤ 2 := by
    have h1 : K * (1 + α) / m ≤ (1 + α) / 2 := by
      rw [div_le_div_iff₀ m0 two_pos]
      have := mul_le_mul_of_nonneg_right m2 (show 0 ≤ 1 + α by linarith)
      linarith
    have h2 : |α - 1 / 2| ≤ (n : ℝ) * |α - 1 / 2| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    have h3 := le_abs_self (α - 1 / 2)
    linarith
  have fin : (n : ℝ) * |α - 1 / 2| ≤ 3 * K / m := by
    refine main.trans (div_le_div_of_nonneg_right ?_ m0.le)
    have := mul_le_mul_of_nonneg_left (show 1 + α ≤ 3 by linarith) K0.le
    linarith
  have val : (mean n (fun F => (numIntercalates F : ℝ)) - (n : ℝ) * ((n : ℝ) - 1) / 4) / n =
      ((n : ℝ) - 1) / 2 * (α - 1 / 2) := by
    have n0 : (n : ℝ) ≠ 0 := by intro q; linarith
    rw [mean_numIntercalates, ← hα]; field_simp; ring
  rw [Real.dist_eq, sub_zero, val, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((n : ℝ) - 1) / 2 by linarith)]
  have b1 : ((n : ℝ) - 1) / 2 * |α - 1 / 2| ≤ (n : ℝ) * |α - 1 / 2| / 2 := by
    have := abs_nonneg (α - 1 / 2)
    nlinarith only [this]
  have b2 : 3 * K / m / 2 < ε := by
    rw [div_le_iff₀ hε] at m3
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith only [m3, K0]
  linarith

end Intercalates.Mean
