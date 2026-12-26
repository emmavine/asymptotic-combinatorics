module

public import Intercalates.Blocks.Base

@[expose] public section

/-!
# Proposition 12 (`StepBlocks`)
-/

namespace Intercalates.Blocks

open Finset Equiv Filter
open scoped Topology
open Schedules (Kern pathSum blockStart blk blk_end_le blk_le_total blk_disj blk_Disjoint Pab sum_range_blk norm_cexp_sub
  four_bound martingaleCLT)

variable {n l : ℕ}

/-- The covariance of lemma 11(b). -/
noncomputable def cov (A A' : Finset ℕ) (h : List (Perm (Fin n))) : ℝ :=
  ex (hostG h) fun σ => (YA A h σ - BA A h) * (YA A' h σ - BA A' h)

/-- Lemma 11 for one `n`, with a nonnegative constant. -/
structure Est (n : ℕ) (C : ℝ) (b : Finset ℕ → ℕ → ℝ) : Prop where
  pos : 0 ≤ C
  mean : ∀ A : Finset ℕ, ∀ t ≤ n / 1000, (qKern n).E t (fun h => |BA A h - b A t|) [] ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 5)
  val : ∀ A : Finset ℕ, ∀ t ≤ n / 1000,
    |b A t - aA A t / 2| ≤ C * (aA A t * ((t : ℝ) + 1) / (n : ℝ) ^ 2 + (n : ℝ) ^ (-(1 : ℝ) / 5))
  cov : ∀ A A' : Finset ℕ, A = A' ∨ Disjoint A A' → ∀ t ≤ n / 1000,
    (qKern n).E t (fun h => |cov A A' h - if A = A' then aA A t / 2 else 0|) [] ≤ C * Rn n
  four : ∀ A : Finset ℕ, ∀ t ≤ n / 1000,
    (qKern n).E t (fun h => ex (hostG h) (fun σ => (YA A h σ - BA A h) ^ 4)) [] ≤ C * ((n : ℝ) ^ 2 * Rn n)

theorem exists_est (h1 : MeanConc) (h2 : CovConc) (h3 : FourthBound) :
    ∃ C : ℝ, ∃ b : ℕ → Finset ℕ → ℕ → ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, Est n C (b n) := by
  classical
  obtain ⟨C1, n1, h1⟩ := h1
  obtain ⟨C2, n2, h2⟩ := h2
  obtain ⟨C3, n3, h3⟩ := h3
  set C := max (max C1 (max C2 C3)) 0 with hC
  have c1 : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : C2 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have c3 : C3 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  refine ⟨C, fun n A => if q : n ≥ n1 then (h1 n q A).choose else 0, max n1 (max n2 n3), fun n hn => ?_⟩
  have q1 : n ≥ n1 := (le_max_left _ _).trans hn
  have q2 : n ≥ n2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have q3 : n ≥ n3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have p : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 5) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have R0 := Rn_nonneg n
  refine ⟨le_max_right _ _, fun A t ht => ?_, fun A t ht => ?_, fun A A' d t ht => ?_, fun A t ht => ?_⟩
  · simp only [dif_pos q1]
    exact ((h1 n q1 A).choose_spec t ht).1.trans (mul_le_mul_of_nonneg_right c1 p)
  · simp only [dif_pos q1]
    refine ((h1 n q1 A).choose_spec t ht).2.trans (mul_le_mul_of_nonneg_right c1 (add_nonneg ?_ p))
    have := aA_nonneg A t
    positivity
  · exact (h2 n q2 A A' d t ht).trans (mul_le_mul_of_nonneg_right c2 R0)
  · exact (h3 n q3 A t ht).trans (mul_le_mul_of_nonneg_right c3 (by positivity))

/-! ## One step -/

/-- Conditional variance and fourth moment of the increment. -/
theorem step_var {C : ℝ} {b : Finset ℕ → ℕ → ℝ} (E : Est n C b) (n0 : 0 < n) {ℓ : Fin l → ℕ} (lp : ∀ a, 0 < ℓ a)
    (lam : Fin l → Fin l → ℝ) {t : ℕ} (tN : t < n / 1000) :
    (qKern n).E t (fun g => |(qKern n).mean (fun σ => xi n ℓ lam g σ ^ 2) g -
        ∑ a, muc n ℓ lam a t ^ 2 * (aA (blk ℓ a) t / 2)|) [] ≤
      ((∑ a, ∑ b, |lam a b|) / n) ^ 2 * ((l : ℝ) ^ 2 * (C * Rn n)) := by
  classical
  set M := (∑ a, ∑ b, |lam a b|) / (n : ℝ) with hM
  have mus := sum_abs_muc n0 ℓ lam t
  rw [← hM] at mus
  have M0 : 0 ≤ M := (sum_nonneg fun _ _ => abs_nonneg _).trans mus
  have t2 : 2 * t < n := by omega
  have pt : ∀ g : List (Perm (Fin n)), g.length = t → Rect g → |(qKern n).mean (fun σ => xi n ℓ lam g σ ^ 2) g -
      ∑ a, muc n ℓ lam a t ^ 2 * (aA (blk ℓ a) t / 2)| ≤
      ∑ a, ∑ a', M ^ 2 * |cov (blk ℓ a) (blk ℓ a') g - (if blk ℓ a = blk ℓ a' then aA (blk ℓ a) t / 2 else 0)| := by
    intro g gl gs
    have ne := nextSet_nonempty gs (by omega)
    set mu : Fin l → ℝ := fun a => muc n ℓ lam a t with hmu
    have v1 : (qKern n).mean (fun σ => xi n ℓ lam g σ ^ 2) g =
        ∑ a, ∑ a', mu a * mu a' * cov (blk ℓ a) (blk ℓ a') g := by
      rw [mean_ex ne]
      have e : (fun σ => xi n ℓ lam g σ ^ 2) = fun σ => ∑ a, ∑ a',
          mu a * mu a' * ((YA (blk ℓ a) g σ - BA (blk ℓ a) g) * (YA (blk ℓ a') g σ - BA (blk ℓ a') g)) := by
        funext σ
        rw [xi_good ne, gl, sq, sum_mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by simp only [hmu]; ring
      rw [e, ex_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [ex_sum]
      exact sum_congr rfl fun a' _ => ex_const_mul _ _
    have eqb : ∀ a a', blk ℓ a = blk ℓ a' ↔ a = a' := by
      refine fun a a' => ⟨fun q => ?_, fun q => q ▸ rfl⟩
      have m : blockStart ℓ a ∈ blk ℓ a := by
        unfold blk
        have := lp a
        rw [mem_Ico]; omega
      exact blk_disj ℓ m (q ▸ m)
    have v2 : ∑ a, muc n ℓ lam a t ^ 2 * (aA (blk ℓ a) t / 2) = ∑ a, ∑ a', mu a * mu a' *
        (if blk ℓ a = blk ℓ a' then aA (blk ℓ a) t / 2 else 0) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single a]
      · rw [if_pos rfl]; simp only [hmu]; ring
      · intro a' _ q
        rw [if_neg fun e => q ((eqb a a').1 e).symm, mul_zero]
      · exact fun q => absurd (mem_univ _) q
    rw [v1, v2, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a' _ => ?_)
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_mul, sq]
    have one : ∀ a, |mu a| ≤ M := fun a =>
      (single_le_sum (f := fun a => |mu a|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans mus
    exact mul_le_mul (one a) (one a') (abs_nonneg _) M0
  refine (E_mono_rect t2.le pt).trans ?_
  rw [(qKern n).E_sum]
  have each : ∀ a a' : Fin l, (qKern n).E t (fun g => M ^ 2 * |cov (blk ℓ a) (blk ℓ a') g -
      (if blk ℓ a = blk ℓ a' then aA (blk ℓ a) t / 2 else 0)|) [] ≤ M ^ 2 * (C * Rn n) := by
    intro a a'
    rw [(qKern n).E_mul]
    refine mul_le_mul_of_nonneg_left (E.cov _ _ ?_ t tN.le) (sq_nonneg _)
    rcases eq_or_ne a a' with q | q
    · exact Or.inl (q ▸ rfl)
    · exact Or.inr (blk_Disjoint ℓ q)
  refine le_trans (sum_le_sum (g := fun _ => (l : ℝ) * (M ^ 2 * (C * Rn n))) fun a _ => ?_) (le_of_eq ?_)
  · rw [(qKern n).E_sum]
    refine (sum_le_sum fun a' _ => each a a').trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem step_four {C : ℝ} {b : Finset ℕ → ℕ → ℝ} (E : Est n C b) (n0 : 0 < n) (ℓ : Fin l → ℕ)
    (lam : Fin l → Fin l → ℝ) {t : ℕ} (tN : t < n / 1000) :
    (qKern n).E t (fun g => (qKern n).mean (fun σ => xi n ℓ lam g σ ^ 4) g) [] ≤
      ((∑ a, ∑ b, |lam a b|) / n) ^ 4 * ((l : ℝ) * (C * ((n : ℝ) ^ 2 * Rn n))) := by
  set M := (∑ a, ∑ b, |lam a b|) / (n : ℝ) with hM
  have mus := sum_abs_muc n0 ℓ lam t
  rw [← hM] at mus
  have M0 : 0 ≤ M := (sum_nonneg fun _ _ => abs_nonneg _).trans mus
  have t2 : 2 * t < n := by omega
  have pt : ∀ g : List (Perm (Fin n)), g.length = t → Rect g → (qKern n).mean (fun σ => xi n ℓ lam g σ ^ 4) g ≤
      ∑ a, M ^ 4 * ex (hostG g) (fun σ => (YA (blk ℓ a) g σ - BA (blk ℓ a) g) ^ 4) := by
    intro g gl gs
    have ne := nextSet_nonempty gs (by omega)
    rw [mean_ex ne, sum_congr rfl fun a _ => (ex_const_mul _ _).symm, ← ex_sum]
    refine ex_mono fun σ _ => ?_
    rw [xi_good ne, gl, ← mul_sum]
    exact four_bound _ _ mus
  refine (E_mono_rect t2.le pt).trans ?_
  rw [(qKern n).E_sum]
  refine le_trans (sum_le_sum (g := fun _ => M ^ 4 * (C * ((n : ℝ) ^ 2 * Rn n))) fun a _ => ?_) (le_of_eq ?_)
  · rw [(qKern n).E_mul]
    exact mul_le_mul_of_nonneg_left (E.four _ t tN.le) (pow_nonneg M0 _)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## The statistic and the martingale -/

/-- The centring. -/
noncomputable def cc (b : Finset ℕ → ℕ → ℝ) (ℓ : Fin l → ℕ) (a a' : Fin l) : ℝ :=
  ∑ k ∈ range (ℓ a'), b (blk ℓ a) (blockStart ℓ a' + k)

/-- The normalised statistic. -/
noncomputable def stat (n : ℕ) (b : Finset ℕ → ℕ → ℝ) (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ)
    (h : List (Perm (Fin n))) : ℝ :=
  ∑ a, ∑ a' ∈ Ici a, lam a a' * (((blockStat h ℓ a a' : ℝ) - cc b ℓ a a') / n)

/-- What replacing `B` by `b` costs. -/
noncomputable def gap (n : ℕ) (b : Finset ℕ → ℕ → ℝ) (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ)
    (h : List (Perm (Fin n))) : ℝ :=
  ∑ a, ∑ a' ∈ Ici a, |lam a a'| / n * ∑ k ∈ range (ℓ a'),
    |BA (blk ℓ a) (h.take (blockStart ℓ a' + k)) - b (blk ℓ a) (blockStart ℓ a' + k)|

theorem abs_stat_sub_le (n0 : 0 < n) (b : Finset ℕ → ℕ → ℝ) {ℓ : Fin l → ℕ} (lam : Fin l → Fin l → ℝ)
    (tot : ∑ a, ℓ a ≤ n / 1000) {h : List (Perm (Fin n))} (hl : h.length = ∑ a, ℓ a) (hh : Rect h) :
    |stat n b ℓ lam h - pathSum (xi n ℓ lam) h| ≤ gap n b ℓ lam h := by
  have NR : (0 : ℝ) < n := by exact_mod_cast n0
  have P : pathSum (xi n ℓ lam) h = ∑ a, ∑ a' ∈ Ici a, lam a a' / n *
      ∑ k ∈ range (ℓ a'), (YA (blk ℓ a) (h.take (blockStart ℓ a' + k)) (row h (blockStart ℓ a' + k)) -
        BA (blk ℓ a) (h.take (blockStart ℓ a' + k))) := by
    rw [pathSum_range, hl]
    have e : ∀ t ∈ range (∑ a, ℓ a), xi n ℓ lam (h.take t) (row h t) =
        ∑ a, ∑ a' ∈ Ici a, (if t ∈ blk ℓ a' then lam a a' / n *
          (YA (blk ℓ a) (h.take t) (row h t) - BA (blk ℓ a) (h.take t)) else 0) := by
      intro t ht
      rw [mem_range] at ht
      have len : (h.take t).length = t := by rw [List.length_take]; omega
      have ne := nextSet_nonempty (rect_take hh t) (by omega)
      rw [xi_good ne, len]
      refine sum_congr rfl fun a _ => ?_
      unfold muc
      rw [sum_div, sum_mul]
      refine sum_congr rfl fun a' _ => ?_
      split_ifs
      · rfl
      · rw [zero_div, zero_mul]
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_
    rw [sum_range_blk ℓ a' (fun t => lam a a' / n *
      (YA (blk ℓ a) (h.take t) (row h t) - BA (blk ℓ a) (h.take t))), ← mul_sum]
  have Se : stat n b ℓ lam h = ∑ a, ∑ a' ∈ Ici a, lam a a' / n *
      ∑ k ∈ range (ℓ a'), (YA (blk ℓ a) (h.take (blockStart ℓ a' + k)) (row h (blockStart ℓ a' + k)) -
        b (blk ℓ a) (blockStart ℓ a' + k)) := by
    unfold stat cc
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' ha' => ?_
    rw [blockStat_eq hl (mem_Ici.1 ha'), sum_sub_distrib]
    ring
  rw [Se, P, ← sum_sub_distrib]
  unfold gap
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a' _ => ?_)
  rw [← mul_sub, abs_mul, abs_div, abs_of_pos NR]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) NR.le)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => le_of_eq ?_)
  rw [sub_sub_sub_cancel_left]

theorem E_gap_le {C : ℝ} {b : Finset ℕ → ℕ → ℝ} (E : Est n C b) (n0 : 0 < n) {ℓ : Fin l → ℕ}
    (lam : Fin l → Fin l → ℝ) (tot : ∑ a, ℓ a ≤ n / 1000) :
    (qKern n).E (∑ a, ℓ a) (gap n b ℓ lam) [] ≤ (∑ a, ∑ a', |lam a a'|) * (C * (n : ℝ) ^ (-(1 : ℝ) / 5)) := by
  have NR : (0 : ℝ) < n := by exact_mod_cast n0
  set e := C * (n : ℝ) ^ (-(1 : ℝ) / 5) with he
  have e0 : 0 ≤ e := mul_nonneg E.pos (Real.rpow_nonneg NR.le _)
  have one : ∀ a a' : Fin l, (qKern n).E (∑ a, ℓ a) (fun h => |lam a a'| / n * ∑ k ∈ range (ℓ a'),
      |BA (blk ℓ a) (h.take (blockStart ℓ a' + k)) - b (blk ℓ a) (blockStart ℓ a' + k)|) [] ≤ |lam a a'| * e := by
    intro a a'
    rw [(qKern n).E_mul, (qKern n).E_sum]
    have r : ∀ k ∈ range (ℓ a'), (qKern n).E (∑ a, ℓ a) (fun h =>
        |BA (blk ℓ a) (h.take (blockStart ℓ a' + k)) - b (blk ℓ a) (blockStart ℓ a' + k)|) [] ≤ e := by
      intro k hk
      rw [mem_range] at hk
      have tT : blockStart ℓ a' + k < ∑ a, ℓ a := by
        have := blk_le_total ℓ a'
        omega
      rw [(qKern n).E_take tT.le (fun g => |BA (blk ℓ a) g - b (blk ℓ a) (blockStart ℓ a' + k)|)]
      exact E.mean _ _ (tT.le.trans tot)
    have ln : (ℓ a' : ℝ) ≤ n := by
      have := blk_le_total ℓ a'
      exact_mod_cast (show ℓ a' ≤ n by omega)
    refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ r) (div_nonneg (abs_nonneg _) NR.le)).trans ?_
    rw [card_range, nsmul_eq_mul, div_mul_eq_mul_div, div_le_iff₀ NR]
    have := mul_le_mul_of_nonneg_left ln (mul_nonneg (abs_nonneg (lam a a')) e0)
    linarith
  unfold gap
  rw [(qKern n).E_sum, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [(qKern n).E_sum, sum_mul]
  exact (sum_le_sum fun a' _ => one a a').trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (abs_nonneg _) e0)

/-! ## The centring -/

theorem abs_cc_sub_le {C : ℝ} {b : Finset ℕ → ℕ → ℝ} (E : Est n C b) (n0 : 0 < n) {ℓ : Fin l → ℕ}
    (tot : ∑ a, ℓ a ≤ n / 1000) {a a' : Fin l} (ab : a ≤ a') :
    |cc b ℓ a a' - blockMain ℓ a a'| ≤ C * ((ℓ a : ℝ) * ℓ a' * (∑ x, ℓ x : ℕ) / (n : ℝ) ^ 2) +
      C * (n : ℝ) ^ (-(1 : ℝ) / 5) * n := by
  have NR : (0 : ℝ) < n := by exact_mod_cast n0
  have C0 := E.pos
  set e := (n : ℝ) ^ (-(1 : ℝ) / 5) with he
  have e0 : 0 ≤ e := Real.rpow_nonneg NR.le _
  have main : blockMain ℓ a a' = ∑ k ∈ range (ℓ a'), aA (blk ℓ a) (blockStart ℓ a' + k) / 2 := by
    rw [← sum_div, sum_aA_blk ℓ ab]
    unfold blockMain Pab
    rcases lt_or_eq_of_le ab with q | q
    · rw [if_neg q.ne, if_pos q]
    · subst q
      rw [if_pos rfl, if_neg (lt_irrefl _)]; ring
  have each : ∀ k ∈ range (ℓ a'), |b (blk ℓ a) (blockStart ℓ a' + k) - aA (blk ℓ a) (blockStart ℓ a' + k) / 2| ≤
      C * ((ℓ a : ℝ) * (∑ x, ℓ x : ℕ) / (n : ℝ) ^ 2 + e) := by
    intro k hk
    rw [mem_range] at hk
    set t := blockStart ℓ a' + k with ht
    have tT : t < ∑ x, ℓ x := by
      have := blk_le_total ℓ a'
      omega
    refine (E.val (blk ℓ a) t (tT.le.trans tot)).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) C0)
    have al : aA (blk ℓ a) t ≤ ℓ a := by
      unfold blk
      rw [aA_blk]
      exact_mod_cast (show min t (blockStart ℓ a + ℓ a) - blockStart ℓ a ≤ ℓ a by omega)
    have tt : (t : ℝ) + 1 ≤ (∑ x, ℓ x : ℕ) := by exact_mod_cast (show t + 1 ≤ ∑ x, ℓ x by omega)
    exact div_le_div_of_nonneg_right (mul_le_mul al tt (by positivity) (Nat.cast_nonneg _)) (sq_nonneg _)
  have ln : (ℓ a' : ℝ) ≤ n := by
    have := blk_le_total ℓ a'
    exact_mod_cast (show ℓ a' ≤ n by omega)
  rw [main]
  unfold cc
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
  rw [card_range, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left ln (mul_nonneg C0 e0)
  have e1 : (ℓ a' : ℝ) * (C * ((ℓ a : ℝ) * (∑ x, ℓ x : ℕ) / (n : ℝ) ^ 2 + e)) =
      C * ((ℓ a : ℝ) * ℓ a' * (∑ x, ℓ x : ℕ) / (n : ℝ) ^ 2) + C * e * ℓ a' := by ring
  rw [e1]
  linarith

/-! ## The limit -/

/-- Proof of `StepBlocks`. -/
theorem stepBlocks : StepBlocks := by
  intro h1 h2 h3
  obtain ⟨C, b, n₀, est⟩ := exists_est h1 h2 h3
  have C0 : 0 ≤ C := (est n₀ le_rfl).pos
  refine ⟨C, fun l x ℓ x0 hsum hlim => ?_⟩
  have tot : ∀ n, ∑ a, ℓ n a ≤ n / 1000 := fun n => by have := hsum n; omega
  have ev : ∀ᶠ n in atTop, 0 < n ∧ Est n C (b n) :=
    (eventually_gt_atTop 0).and (eventually_atTop.2 ⟨n₀, est⟩)
  refine ⟨fun n a a' => cc (b n) (ℓ n) a a', fun lam => ?_, fun ε ε0 => ?_⟩
  swap
  · have lim := tendsto_fifth.const_mul C
    rw [mul_zero] at lim
    obtain ⟨m, H⟩ := eventually_atTop.1 (ev.and (lim.eventually (gt_mem_nhds ε0)))
    refine ⟨m, fun n hn a a' ab => ?_⟩
    obtain ⟨⟨n0, E⟩, small⟩ := H n hn
    refine (abs_cc_sub_le E n0 (tot n) ab).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg _)
  -- the central limit theorem
  set v : ℝ := ∑ a, ∑ a' ∈ Ici a, lam a a' ^ 2 * blockVar x a a' with hv
  set Lam : ℝ := ∑ a, ∑ a', |lam a a'| with hLam
  have Lam0 : 0 ≤ Lam := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have v0 : 0 ≤ v := by
    refine sum_nonneg fun a _ => sum_nonneg fun a' _ => mul_nonneg (sq_nonneg _) ?_
    unfold blockVar
    have := (x0 a).le
    have := (x0 a').le
    split_ifs <;> positivity
  have inv0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]; exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have lpos : ∀ᶠ n in atTop, ∀ a, 0 < ℓ n a := by
    rw [eventually_all]
    intro a
    filter_upwards [(hlim a).eventually (lt_mem_nhds (x0 a))] with n h
    rcases Nat.eq_zero_or_pos (ℓ n a) with q | q
    · rw [q, Nat.cast_zero, zero_div] at h; exact absurd h (lt_irrefl _)
    · exact q
  set w : ℕ → ℕ → ℝ := fun n t => ∑ a, muc n (ℓ n) lam a t ^ 2 * (aA (blk (ℓ n) a) t / 2) with hw
  have wlim : Tendsto (fun n => ∑ t ∈ range (∑ a, ℓ n a), w n t) atTop (𝓝 v) := by
    have e : (fun n => ∑ t ∈ range (∑ a, ℓ n a), w n t) = fun n => ∑ a, ∑ a' ∈ Ici a,
        lam a a' ^ 2 * (Pab (ℓ n) a a' / (2 * (n : ℝ) ^ 2)) := by
      funext n; exact sum_w (ℓ n) lam
    rw [e, hv]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun a' ha' => Tendsto.const_mul _ ?_
    rcases lt_or_eq_of_le (mem_Ici.1 ha') with q | q
    · have e1 : blockVar x a a' = x a * x a' / 2 := by unfold blockVar; rw [if_neg q.ne]
      rw [e1]
      refine (((hlim a).mul (hlim a')).div_const 2).congr fun n => ?_
      unfold Pab; rw [if_pos q]; ring
    · subst q
      have e1 : blockVar x a a = x a * (x a - 0) / 4 := by unfold blockVar; rw [if_pos rfl]; ring
      rw [e1]
      refine (((hlim a).mul ((hlim a).sub inv0)).div_const 4).congr fun n => ?_
      unfold Pab; rw [if_neg (lt_irrefl _)]; ring
  have Tn : ∀ n, 0 < n → ((∑ a, ℓ n a : ℕ) : ℝ) ≤ n := fun n n0 => by
    have := tot n
    exact_mod_cast (show ∑ a, ℓ n a ≤ n by omega)
  set cv : ∀ n, List (Perm (Fin n)) → ℝ := fun n g => (qKern n).mean (fun σ => xi n (ℓ n) lam g σ ^ 2) g with hcv
  set cf : ∀ n, List (Perm (Fin n)) → ℝ := fun n g => (qKern n).mean (fun σ => xi n (ℓ n) lam g σ ^ 4) g with hcf
  have hV : Tendsto (fun n => (qKern n).E (∑ a, ℓ n a)
      (fun h => |(∑ t ∈ range (∑ a, ℓ n a), cv n (h.take t)) - v|) []) atTop (𝓝 0) := by
    set K : ℝ := Lam ^ 2 * (l : ℝ) ^ 2 * C with hK
    have lim : Tendsto (fun n : ℕ => K * (Rn n / (n : ℝ)) +
        |(∑ t ∈ range (∑ a, ℓ n a), w n t) - v|) atTop (𝓝 0) := by
      have a := tendsto_Rn_div.const_mul K
      have b := (wlim.sub_const v).abs
      rw [sub_self, abs_zero] at b
      have := a.add b
      rwa [mul_zero, add_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun n => (qKern n).E_nonneg fun _ => abs_nonneg _) ?_ lim
    filter_upwards [ev, lpos] with n ⟨n0, E⟩ lp
    have NR : (0 : ℝ) < n := by exact_mod_cast n0
    have tri : ∀ h : List (Perm (Fin n)), |(∑ t ∈ range (∑ a, ℓ n a), cv n (h.take t)) - v| ≤
        (∑ t ∈ range (∑ a, ℓ n a), |cv n (h.take t) - w n t|) + |(∑ t ∈ range (∑ a, ℓ n a), w n t) - v| := by
      intro h
      refine (abs_sub_le _ (∑ t ∈ range (∑ a, ℓ n a), w n t) _).trans (add_le_add ?_ le_rfl)
      rw [← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    refine ((qKern n).E_mono fun h _ => tri h).trans ?_
    rw [(qKern n).E_add, (qKern n).E_const, (qKern n).E_sum]
    refine add_le_add ?_ le_rfl
    set B := (Lam / (n : ℝ)) ^ 2 * ((l : ℝ) ^ 2 * (C * Rn n)) with hB
    have B0 : 0 ≤ B := by have := Rn_nonneg n; positivity
    have le : ∀ t ∈ range (∑ a, ℓ n a), (qKern n).E (∑ a, ℓ n a) (fun h => |cv n (h.take t) - w n t|) [] ≤ B := by
      intro t ht
      rw [mem_range] at ht
      rw [(qKern n).E_take ht.le (fun g => |cv n g - w n t|)]
      exact step_var E n0 lp lam (ht.trans_le (tot n))
    refine (sum_le_card_nsmul _ _ _ le).trans ?_
    rw [card_range, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Tn n n0) B0).trans (le_of_eq ?_)
    rw [hB, hK]
    field_simp
  have hF : Tendsto (fun n => (qKern n).E (∑ a, ℓ n a)
      (fun h => ∑ t ∈ range (∑ a, ℓ n a), cf n (h.take t)) []) atTop (𝓝 0) := by
    set K : ℝ := Lam ^ 4 * (l : ℝ) * C with hK
    have lim : Tendsto (fun n : ℕ => K * (Rn n / (n : ℝ))) atTop (𝓝 0) := by
      have a := tendsto_Rn_div.const_mul K
      rwa [mul_zero] at a
    have cf0 : ∀ n g, 0 ≤ cf n g := fun n g => (qKern n).mean_nonneg (fun _ => by positivity) g
    refine squeeze_zero' (Eventually.of_forall fun n => (qKern n).E_nonneg fun _ =>
      sum_nonneg fun _ _ => cf0 _ _) ?_ lim
    filter_upwards [ev] with n ⟨n0, E⟩
    have NR : (0 : ℝ) < n := by exact_mod_cast n0
    rw [(qKern n).E_sum]
    set B := (Lam / (n : ℝ)) ^ 4 * ((l : ℝ) * (C * ((n : ℝ) ^ 2 * Rn n))) with hB
    have B0 : 0 ≤ B := by have := Rn_nonneg n; positivity
    have le : ∀ t ∈ range (∑ a, ℓ n a), (qKern n).E (∑ a, ℓ n a) (fun h => cf n (h.take t)) [] ≤ B := by
      intro t ht
      rw [mem_range] at ht
      rw [(qKern n).E_take ht.le (cf n)]
      exact step_four E n0 (ℓ n) lam (ht.trans_le (tot n))
    refine (sum_le_card_nsmul _ _ _ le).trans ?_
    rw [card_range, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Tn n n0) B0).trans (le_of_eq ?_)
    rw [hB, hK]
    field_simp
  have clt := martingaleCLT (fun n => Perm (Fin n)) (fun n => qKern n) (fun n => ∑ a, ℓ n a)
    (fun n => xi n (ℓ n) lam) v v0 (fun n g _ => mean_xi (ℓ n) lam g) hV hF 1
  -- the statistic differs from the martingale by a negligible term
  have small : Tendsto (fun n => (qKern n).E (∑ a, ℓ n a)
      (fun h => Complex.exp (Complex.I * (stat n (b n) (ℓ n) lam h : ℝ))) [] - (qKern n).E (∑ a, ℓ n a)
      (fun h => Complex.exp (Complex.I * ((1 * pathSum (xi n (ℓ n) lam) h : ℝ)))) []) atTop (𝓝 0) := by
    have lim : Tendsto (fun n : ℕ => Lam * (C * (n : ℝ) ^ (-(1 : ℝ) / 5))) atTop (𝓝 0) := by
      have a := (tendsto_fifth.const_mul C).const_mul Lam
      rwa [mul_zero, mul_zero] at a
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [ev] with n ⟨n0, E⟩
    have := tot n
    rw [← (qKern n).E_sub]
    refine ((qKern n).norm_E_le _ _ _).trans ?_
    refine (E_mono_rect (T := ∑ a, ℓ n a) (g := gap n (b n) (ℓ n) lam) (by omega) fun h hl hh => ?_).trans
      (E_gap_le E n0 lam (tot n))
    refine (norm_cexp_sub _ _).trans ?_
    rw [one_mul]
    exact abs_stat_sub_le n0 (b n) lam (tot n) hl hh
  have final := clt.add small
  rw [add_zero] at final
  have e : ((1 : ℝ) ^ 2 * v / 2) = v / 2 := by ring
  rw [e] at final
  refine final.congr fun n => ?_
  rw [add_sub_cancel]
  rfl

end Intercalates.Blocks
