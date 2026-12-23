module

public import ArcMarginals.Realization.System.Statement
public import ArcMarginals.Realization.System.Short
public import ArcMarginals.Realization.System.Reduction
public import ArcMarginals.Realization.Slicing.Correction
public import ArcMarginals.Toolbox.EnergyLoss

@[expose] public section

/-!
# Balanced free weights after removing the landmarks, for one passage
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace Realization.System

open Finset Filter Topology Toolbox Toolbox.Proofs Realization.Slicing

open Classical in
/-- One passage: a doubly stochastic dispersed block with a gap, from which the rows `Ex` and the columns `En`
are removed. -/
lemma passage {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (W : α → β → ℝ) (hW : Bistochastic₂ W) (Ex : Finset α) (En : Finset β)
    (hbal : (univ \ Ex).card = (univ \ En).card)
    {n j d M cD : ℕ} {B D b : ℝ} (hn : 8 ≤ n) (hB : 0 ≤ B) (hD : 1 ≤ D) (b0 : 0 ≤ b)
    (hsize : (Fintype.card α : ℝ) + Fintype.card β ≤ 2 * Real.exp ((n : ℝ) ^ D))
    (hd : ∀ u, (univ.filter fun v => symW W s(u, v) ≠ 0).card ≤ d) (d1 : 1 ≤ d)
    (hdn : (d : ℝ) ≤ (n : ℝ) ^ D)
    (loc : ∀ S T : Finset (α ⊕ β), S.card ≤ M → T.card ≤ M →
      LocalNormLE (fun u v => symW W s(u, v)) S T b)
    (hM : d ^ j ≤ M) (entry : ∀ x y, W x y ≤ b)
    (lossx : ∀ x, ((En.filter fun y => W x y ≠ 0).card) ≤ cD)
    (lossy : ∀ y, ((Ex.filter fun x => W x y ≠ 0).card) ≤ cD)
    (near : ∀ v : α ⊕ β, ((univ.filter fun r : α ⊕ β =>
      (Sum.elim (fun x => x ∈ Ex) (fun y => y ∈ En) r) ∧ r ∈ (nb fun u v => symW W s(u, v))^[j + 1] {v}).card)
        ≤ 2 * cD)
    (hgap : HasGap (symW W) ((n : ℝ) ^ (-B)))
    {F0 H' η : ℝ} (hF0 : F0 = cD * b) (F0half : F0 ≤ 1 / 2)
    (hH' : H' = b ^ j * Real.sqrt (2 * cD * (n : ℝ) ^ D) * F0)
    (hloss : 8 * (j : ℝ) ^ 2 * F0 + 4 * (n : ℝ) ^ B * H' ≤ 1 / 2)
    (hη : 2 * ((j : ℝ) * (2 * F0) + 6 * (2 : ℝ) ^ (B / D + 2) * (n : ℝ) ^ (B + 2 * D) *
      (2 ^ j * (b ^ j * Real.sqrt (2 * cD * (n : ℝ) ^ D) * (2 * F0)))) ≤ η) (ηhalf : η ≤ 1 / 2) :
    ∃ Z : α → β → ℝ, (∀ x y, 0 ≤ Z x y) ∧ (∀ x y, Z x y ≠ 0 → x ∉ Ex ∧ y ∉ En) ∧
      (∀ x, x ∉ Ex → ∑ y, Z x y = 1) ∧ (∀ y, y ∉ En → ∑ x, Z x y = 1) ∧
      (∀ x y, x ∉ Ex → y ∉ En → |Z x y - W x y| ≤ η * W x y) ∧
      HasBlockGap Z (univ \ Ex) (univ \ En) ((n : ℝ) ^ (-(B + 1))) := by
  classical
  have nR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have F00 : 0 ≤ F0 := hF0 ▸ mul_nonneg (Nat.cast_nonneg _) b0
  set Q : α ⊕ β → α ⊕ β → ℝ := fun u v => symW W s(u, v) with hQ
  -- the full and the restricted weights
  set Z0 : α → β → ℝ := fun x y => if x ∉ Ex ∧ y ∉ En then W x y else 0 with hZ0
  have Z00 : ∀ x y, 0 ≤ Z0 x y := fun x y => by
    simp only [hZ0]; split_ifs; exacts [hW.nonneg x y, le_rfl]
  have Z0le : ∀ x y, Z0 x y ≤ W x y := fun x y => by
    simp only [hZ0]; split_ifs; exacts [le_rfl, hW.nonneg x y]
  set E : Finset (Sym2 (α ⊕ β)) := univ.image fun p : α × β => s(Sum.inl p.1, Sum.inr p.2) with hE
  have weight : ∀ V : α → β → ℝ, (∀ x y, 0 ≤ V x y) → IsWeight E (symW V) := by
    intro V V0
    refine ⟨fun e => ?_, fun e he => ?_⟩
    · induction e using Sym2.ind with
      | h u v => rcases u with x | y <;> rcases v with x' | y' <;> simp [V0]
    · induction e using Sym2.ind with
      | h u v =>
        rcases u with x | y <;> rcases v with x' | y'
        · simp
        · refine absurd ?_ he
          exact mem_image.2 ⟨(x, y'), mem_univ _, rfl⟩
        · refine absurd ?_ he
          exact mem_image.2 ⟨(x', y), mem_univ _, Sym2.eq_swap⟩
        · simp
  have Yw := weight W hW.nonneg
  have Y'w := weight Z0 Z00
  have Q0 : ∀ u v, 0 ≤ Q u v := fun u v => Yw.nonneg _
  have deg1 : ∀ v, wdeg (symW W) v = 1 := by
    rintro (x | y)
    · rw [wdeg_inl]; exact hW.row x
    · rw [wdeg_inr]; exact hW.col y
  have walkY : walkOf (symW W) = Q := by
    funext u v; unfold walkOf; rw [deg1, div_one]
  set S : Finset (α ⊕ β) := univ.filter fun r => Sum.elim (fun x => x ∈ Ex) (fun y => y ∈ En) r with hS
  have Sl : ∀ x : α, Sum.inl x ∈ S ↔ x ∈ Ex := fun x => by simp [hS]
  have Sr : ∀ y : β, Sum.inr y ∈ S ↔ y ∈ En := fun y => by simp [hS]
  -- degrees of the restricted weight
  have degS : ∀ v ∈ S, wdeg (symW Z0) v = 0 := by
    rintro (x | y) hv
    · rw [wdeg_inl]
      refine sum_eq_zero fun y _ => if_neg fun c => c.1 ((Sl x).1 hv)
    · rw [wdeg_inr]
      refine sum_eq_zero fun x _ => if_neg fun c => c.2 ((Sr y).1 hv)
  set h : α ⊕ β → ℝ := fun v => if v ∈ S then 0 else 1 - wdeg (symW Z0) v with hh
  have lossl : ∀ x, x ∉ Ex → 1 - wdeg (symW Z0) (Sum.inl x) = ∑ y ∈ En, W x y := by
    intro x hx
    rw [wdeg_inl, ← hW.row x, ← sum_sub_distrib]
    have e : ∀ y, W x y - Z0 x y = if y ∈ En then W x y else 0 := fun y => by
      by_cases hy : y ∈ En <;> simp [hZ0, hx, hy]
    simp only [e]
    rw [sum_ite_mem, univ_inter]
  have lossr : ∀ y, y ∉ En → 1 - wdeg (symW Z0) (Sum.inr y) = ∑ x ∈ Ex, W x y := by
    intro y hy
    rw [wdeg_inr, ← hW.col y, ← sum_sub_distrib]
    have e : ∀ x, W x y - Z0 x y = if x ∈ Ex then W x y else 0 := fun x => by
      by_cases hx : x ∈ Ex <;> simp [hZ0, hx, hy]
    simp only [e]
    rw [sum_ite_mem, univ_inter]
  have small : ∀ {κ : Type} [DecidableEq κ] (T : Finset κ) (g : κ → ℝ), (∀ k, 0 ≤ g k) → (∀ k, g k ≤ b) →
      (T.filter fun k => g k ≠ 0).card ≤ cD → 0 ≤ ∑ k ∈ T, g k ∧ ∑ k ∈ T, g k ≤ F0 := by
    intro κ _ T g g0 gb hc
    refine ⟨sum_nonneg fun k _ => g0 k, ?_⟩
    rw [← sum_filter_ne_zero, hF0]
    refine (sum_le_sum fun k _ => gb k).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) b0
  have hh0 : ∀ v, 0 ≤ h v ∧ h v ≤ F0 := by
    intro v
    by_cases hv : v ∈ S
    · simp only [hh, if_pos hv]; exact ⟨le_rfl, F00⟩
    simp only [hh, if_neg hv]
    rcases v with x | y
    · have hx : x ∉ Ex := fun c => hv ((Sl x).2 c)
      rw [lossl x hx]
      exact small En _ (fun y => hW.nonneg x y) (fun y => entry x y) (lossx x)
    · have hy : y ∉ En := fun c => hv ((Sr y).2 c)
      rw [lossr y hy]
      exact small Ex _ (fun x => hW.nonneg x y) (fun x => entry x y) (lossy y)
  have degF : ∀ v, v ∉ S → 1 / 2 ≤ wdeg (symW Z0) v := by
    intro v hv
    have := (hh0 v).2
    simp only [hh, if_neg hv] at this
    linarith
  -- points with a positive loss have a removed neighbour
  have hsupp : ∀ v, h v ≠ 0 → ∃ r ∈ S, Q v r ≠ 0 := by
    intro v hv
    by_cases hvS : v ∈ S
    · simp [hh, hvS] at hv
    simp only [hh, if_neg hvS] at hv
    rcases v with x | y
    · have hx : x ∉ Ex := fun c => hvS ((Sl x).2 c)
      rw [lossl x hx] at hv
      obtain ⟨y, hy, hne⟩ := exists_ne_zero_of_sum_ne_zero hv
      exact ⟨Sum.inr y, (Sr y).2 hy, hne⟩
    · have hy : y ∉ En := fun c => hvS ((Sr y).2 c)
      rw [lossr y hy] at hv
      obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hv
      exact ⟨Sum.inl x, (Sl x).2 hx, hne⟩
  have Qsymm : ∀ u v, Q u v = Q v u := fun u v => by simp only [hQ, Sym2.eq_swap]
  -- the short-product bound
  have short : ∀ (g : α ⊕ β → ℝ) (F : ℝ), 0 ≤ F → (∀ v, |g v| ≤ F) → (∀ v, g v ≠ 0 → h v ≠ 0) →
      ∀ v, |iterP Q j g v| ≤ b ^ j * Real.sqrt (2 * cD * (n : ℝ) ^ D) * F := by
    intro g F F0' gF gs v
    have h1 := short_point hd d1 loc g j v hM
    have count : ((((nb Q)^[j] {v}).filter fun w => g w ≠ 0).card) ≤ 2 * cD * d := by
      set T := univ.filter fun r : α ⊕ β =>
        (Sum.elim (fun x => x ∈ Ex) (fun y => y ∈ En) r) ∧ r ∈ (nb Q)^[j + 1] {v} with hT
      have sub : (((nb Q)^[j] {v}).filter fun w => g w ≠ 0) ⊆ nb Q T := by
        intro w hw
        rw [mem_filter] at hw
        obtain ⟨r, hr, hne⟩ := hsupp w (gs w hw.2)
        refine mem_nb.2 ⟨r, ?_, Qsymm w r ▸ hne⟩
        rw [hT, mem_filter]
        refine ⟨mem_univ _, (mem_filter.1 hr).2, ?_⟩
        rw [Function.iterate_succ_apply']
        exact mem_nb.2 ⟨w, hw.1, hne⟩
      exact (card_le_card sub).trans ((nb_card Q hd T).trans (Nat.mul_le_mul_right _ (near v)))
    have sumg : ∑ w ∈ (nb Q)^[j] {v}, g w ^ 2 ≤ 2 * cD * (n : ℝ) ^ D * F ^ 2 := by
      have e : ∑ w ∈ (nb Q)^[j] {v}, g w ^ 2 =
          ∑ w ∈ ((nb Q)^[j] {v}).filter (fun w => g w ≠ 0), g w ^ 2 := by
        refine (sum_filter_of_ne (p := fun w => g w ≠ 0) fun w _ hw => ?_).symm
        intro c
        exact hw (by rw [c]; ring)
      rw [e]
      refine (sum_le_sum (g := fun _ => F ^ 2) fun w _ => ?_).trans ?_
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (gF w) 2
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have c' : ((((nb Q)^[j] {v}).filter fun w => g w ≠ 0).card : ℝ) ≤ 2 * cD * d := by
        exact_mod_cast count
      exact c'.trans (mul_le_mul_of_nonneg_left hdn (by positivity))
    have h2 := h1.trans (mul_le_mul_of_nonneg_left sumg (pow_nonneg (sq_nonneg b) j))
    have nD : 0 ≤ 2 * (cD : ℝ) * (n : ℝ) ^ D := mul_nonneg (by positivity) (Real.rpow_nonneg n0.le _)
    refine abs_le_of_sq_le_sq (h2.trans_eq ?_) (mul_nonneg (mul_nonneg (pow_nonneg b0 _)
      (Real.sqrt_nonneg _)) F0')
    rw [mul_pow, mul_pow, Real.sq_sqrt nD, ← pow_mul, ← pow_mul, Nat.mul_comm 2 j]
    ring
  -- energy loss
  set l : ℝ := (n : ℝ) ^ (-B) with hl
  have l0 : 0 < l := Real.rpow_pos_of_pos n0 _
  have H'0 : 0 ≤ H' := hH' ▸ mul_nonneg (mul_nonneg (pow_nonneg b0 _) (Real.sqrt_nonneg _)) F00
  have lf : ∀ v, lossFrac (symW W) (symW Z0) S v = h v := fun v => by
    unfold lossFrac
    rw [deg1, div_one]
  have gap' : HasGap (symW Z0) (l / 2) := by
    have hle : ∀ e, symW Z0 e ≤ symW W e := fun e => by
      induction e using Sym2.ind with
      | h u v => rcases u with x | y <;> rcases v with x' | y' <;> simp [Z0le]
    have hzero : ∀ e, (∃ v ∈ e, v ∈ S) → symW Z0 e = 0 := by
      intro e
      induction e using Sym2.ind with
      | h u v =>
        rintro ⟨w, hw, hwS⟩
        have : wdeg (symW Z0) w = 0 := degS w hwS
        have z : symW Z0 s(u, v) ≤ 0 := by
          rcases Sym2.mem_iff.1 hw with rfl | rfl
          · exact this ▸ single_le_sum (f := fun z => symW Z0 s(w, z)) (fun _ _ => Y'w.nonneg _)
              (mem_univ v)
          · rw [Sym2.eq_swap]
            exact this ▸ single_le_sum (f := fun z => symW Z0 s(w, z)) (fun _ _ => Y'w.nonneg _)
              (mem_univ u)
        exact le_antisymm z (Y'w.nonneg _)
    have key := energy_loss (Y' := symW Z0) Yw Y'w.nonneg hle S hzero l0 hgap j (H := F0) (H' := H')
      (fun v => (lf v).trans_le (hh0 v).2) (fun v => by
        have e : lossFrac (symW W) (symW Z0) S = h := funext lf
        rw [walkY, e, hH']
        exact (le_abs_self _).trans (short h F0 F00 (fun v => by
          rw [abs_of_nonneg (hh0 v).1]; exact (hh0 v).2) (fun _ c => c) v))
    have big : l / 2 ≤ (1 - 8 * (j : ℝ) ^ 2 * F0 - 4 / l * H') * l := by
      have e : 4 / l * H' = 4 * (n : ℝ) ^ B * H' := by
        rw [hl, Real.rpow_neg n0.le, div_inv_eq_mul]
      rw [e]
      have := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) / 2 ≤ 1 - 8 * (j : ℝ) ^ 2 * F0 - 4 * (n : ℝ) ^ B * H' by linarith) l0.le
      linarith
    intro g
    obtain ⟨m, hm⟩ := key g
    exact ⟨m, le_trans (mul_le_mul_of_nonneg_right big (sum_nonneg fun v _ =>
      mul_nonneg (Y'w.wdeg_nonneg v) (sq_nonneg _))) hm⟩
  -- correction by diffusion
  set N : ℕ := ⌈(n : ℝ) ^ D⌉₊ with hN
  have nD1 : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow n1 (by linarith)
  have nDn : (n : ℝ) ≤ (n : ℝ) ^ D := by
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le n1 hD
  have NnD : (n : ℝ) ^ D ≤ N := Nat.le_ceil _
  have N2 : (N : ℝ) ≤ 2 * (n : ℝ) ^ D := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ D by linarith)
    rw [← hN] at this; linarith
  have N1 : (1 : ℝ) ≤ N := nD1.trans NnD
  have N0 : (0 : ℝ) < N := by linarith
  set B' : ℝ := B / D + 1 with hB'
  have D0 : 0 < D := by linarith
  have B'0 : 0 ≤ B' := by
    have := div_nonneg hB D0.le
    linarith
  have gapN : HasGap (symW Z0) ((N : ℝ) ^ (-B')) := by
    have le : (N : ℝ) ^ (-B') ≤ l / 2 := by
      have h1 : (N : ℝ) ^ (-B') ≤ ((n : ℝ) ^ D) ^ (-B') :=
        Real.rpow_le_rpow_of_nonpos (by linarith) NnD (by linarith)
      have e : D * -B' = -B + -D := by rw [hB']; field_simp; ring
      rw [← Real.rpow_mul n0.le, e, Real.rpow_add n0, ← hl, Real.rpow_neg n0.le D] at h1
      refine h1.trans ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ two_pos (by linarith)) l0.le
    intro g
    obtain ⟨m, hm⟩ := gap' g
    exact ⟨m, le_trans (mul_le_mul_of_nonneg_right le (sum_nonneg fun v _ =>
      mul_nonneg (Y'w.wdeg_nonneg v) (sq_nonneg _))) hm⟩
  set σ : α ⊕ β → ℝ := Sum.elim (fun _ => 1) (fun _ => -1) with hσ
  have σabs : ∀ v, |σ v| = 1 := by rintro (x | y) <;> simp [hσ]
  have h0S : ∀ v, wdeg (symW Z0) v = 0 → h v = 0 := fun v hv => by
    by_cases c : v ∈ S
    · simp [hh, c]
    · have := degF v c
      rw [hv] at this; norm_num at this
  have hmass : ∀ v, 0 < wdeg (symW Z0) v →
      ∑ u, wdeg (symW Z0) u ≤ Real.exp (3 * N) * wdeg (symW Z0) v := by
    intro v hv
    have vS : v ∉ S := fun c => hv.ne' (degS v c)
    have le1 : ∀ u, wdeg (symW Z0) u ≤ 1 := fun u => by
      rw [← deg1 u]
      refine sum_le_sum fun z _ => ?_
      rcases u with x | y <;> rcases z with x' | y' <;> simp [Z0le]
    have tot : ∑ u, wdeg (symW Z0) u ≤ 2 * Real.exp ((n : ℝ) ^ D) := by
      refine (sum_le_sum fun u _ => le1 u).trans ?_
      rw [sum_const, card_univ, Fintype.card_sum, nsmul_eq_mul, mul_one, Nat.cast_add]
      exact hsize
    have e2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    have big : 4 * Real.exp ((n : ℝ) ^ D) ≤ Real.exp (3 * N) := by
      refine (mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have := mul_le_mul_of_nonneg_left (degF v vS) (Real.exp_pos (3 * N)).le
    linarith
  have hbal' : ∑ v, σ v * h v = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [hσ, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, sum_neg_distrib]
    have el : ∑ x, h (Sum.inl x) = ((univ \ Ex).card : ℝ) - ∑ x, ∑ y, Z0 x y := by
      have e : ∀ x, h (Sum.inl x) = (if x ∈ univ \ Ex then 1 else 0) - ∑ y, Z0 x y := fun x => by
        by_cases hx : x ∈ Ex
        · have z : ∑ y, Z0 x y = 0 := by rw [← wdeg_inl]; exact degS _ ((Sl x).2 hx)
          simp [hh, (Sl x).2 hx, hx, z]
        · simp [hh, mt (Sl x).1 hx, hx, wdeg_inl]
      simp only [e]
      rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    have er : ∑ y, h (Sum.inr y) = ((univ \ En).card : ℝ) - ∑ y, ∑ x, Z0 x y := by
      have e : ∀ y, h (Sum.inr y) = (if y ∈ univ \ En then 1 else 0) - ∑ x, Z0 x y := fun y => by
        by_cases hy : y ∈ En
        · have z : ∑ x, Z0 x y = 0 := by rw [← wdeg_inr]; exact degS _ ((Sr y).2 hy)
          simp [hh, (Sr y).2 hy, hy, z]
        · simp [hh, mt (Sr y).1 hy, hy, wdeg_inr]
      simp only [e]
      rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    rw [el, er, hbal, sum_comm]
    ring
  have N1' : 1 ≤ N := by exact_mod_cast N1
  obtain ⟨L, L0, Ldeg, Lb⟩ := diffusion_core (n := N) N1' B'0 (by norm_num : (0 : ℝ) ≤ 3) Y'w
    (σ := σ) (z := h) (fun v => by rcases v with x | y <;> simp [hσ])
    (fun u v huv => by
      obtain ⟨p, -, hp⟩ := mem_image.1 huv
      rcases Sym2.eq_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hσ])
    h0S gapN hmass hbal' j
  set f : α ⊕ β → ℝ := fun w => σ w * h w / wdeg (symW Z0) w with hf
  have fb : ∀ v, |f v| ≤ 2 * F0 := by
    intro v
    by_cases c : v ∈ S
    · simp only [hf, hh, if_pos c, mul_zero, zero_div, abs_zero]; linarith
    have dv := degF v c
    have dv0 : 0 < wdeg (symW Z0) v := by linarith
    simp only [hf]
    rw [abs_div, abs_mul, σabs, one_mul, abs_of_nonneg (hh0 v).1, abs_of_pos dv0, div_le_iff₀ dv0]
    have := mul_le_mul_of_nonneg_left dv (show 0 ≤ 2 * F0 by linarith)
    have := (hh0 v).2
    linarith
  set mj : ℝ := 2 ^ j * (b ^ j * Real.sqrt (2 * cD * (n : ℝ) ^ D) * (2 * F0)) with hmj
  have mj0 : 0 ≤ mj := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg b0 _)
    (Real.sqrt_nonneg _)) (by linarith))
  set m : ℕ → ℝ := fun i => if i < j then 2 * F0 else mj with hm
  have m0 : ∀ i ≤ j, 0 ≤ m i := fun i _ => by
    simp only [hm]; split_ifs; exacts [by linarith, mj0]
  have walkle : ∀ u v, walkOf (symW Z0) u v ≤ 2 * Q u v := by
    intro u v
    have le : symW Z0 s(u, v) ≤ Q u v := by
      rcases u with x | y <;> rcases v with x' | y' <;> simp [hQ, Z0le]
    by_cases c : u ∈ S
    · unfold walkOf; rw [degS u c, div_zero]; linarith [Q0 u v]
    have du := degF u c
    unfold walkOf
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left du (show 0 ≤ 2 * Q u v by linarith [Q0 u v])
    linarith
  have walk0 := walkOf_nonneg Y'w
  have mb : ∀ i ≤ j, ∀ v, |iterP (walkOf (symW Z0)) i f v| ≤ m i := by
    intro i hi v
    by_cases c : i < j
    · simp only [hm, if_pos c]
      exact abs_iterP_le walk0 (sum_walkOf_le Y'w) (by linarith) fb i v
    have : i = j := by omega
    subst this
    simp only [hm, if_neg c]
    have abs1 : ∀ (k : ℕ) (w), |iterP (walkOf (symW Z0)) k f w| ≤
        iterP (walkOf (symW Z0)) k (fun z => |f z|) w := by
      intro k
      induction k with
      | zero => intro w; exact le_rfl
      | succ k ih =>
        intro w
        change |∑ z, walkOf (symW Z0) w z * iterP (walkOf (symW Z0)) k f z| ≤
          ∑ z, walkOf (symW Z0) w z * iterP (walkOf (symW Z0)) k (fun z => |f z|) z
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
        rw [abs_mul, abs_of_nonneg (walk0 _ _)]
        exact mul_le_mul_of_nonneg_left (ih z) (walk0 _ _)
    have sc := (iterP_scale' two_pos.le walk0 walkle (fun z => abs_nonneg (f z)) i v).2
    have sh := short (fun z => |f z|) (2 * F0) (by linarith) (fun z => by rw [abs_abs]; exact fb z)
      (fun z hz c => hz (by simp [hf, c])) v
    exact (abs1 i v).trans (sc.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans sh)
      (by positivity)))
  have Lb' := Lb m m0 mb
  have coef : 2 * (∑ i ∈ range j, m i + (3 + 3) * (N : ℝ) ^ (B' + 1) * m j) ≤ η := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) two_pos.le) hη
    · have e : ∑ i ∈ range j, m i = (j : ℝ) * (2 * F0) := by
        rw [sum_congr rfl fun i hi => show m i = 2 * F0 by simp only [hm, if_pos (mem_range.1 hi)],
          sum_const, card_range, nsmul_eq_mul]
      exact e.le
    have e : m j = mj := by simp [hm]
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ mj0
    have h1 : (N : ℝ) ^ (B' + 1) ≤ (2 * (n : ℝ) ^ D) ^ (B' + 1) :=
      Real.rpow_le_rpow N0.le N2 (by linarith)
    have e2 : B' + 1 = B / D + 2 := by rw [hB']; ring
    have e3 : D * (B / D + 2) = B + 2 * D := by field_simp
    rw [Real.mul_rpow two_pos.le (by linarith), ← Real.rpow_mul n0.le, e2, e3] at h1
    rw [e2]
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 6 by norm_num)
    linarith
  have Lη : ∀ e, |L e| ≤ η * symW Z0 e := fun e => by
    refine (Lb' e).trans ?_
    have := mul_le_mul_of_nonneg_left coef (Y'w.nonneg e)
    linarith
  set Z : α → β → ℝ := fun x y => Z0 x y + L s(Sum.inl x, Sum.inr y) with hZ
  have Zb : ∀ x y, |Z x y - Z0 x y| ≤ η * Z0 x y := fun x y => by
    have := Lη s(Sum.inl x, Sum.inr y)
    simpa [hZ] using this
  have Zlo : ∀ x y, Z0 x y / 2 ≤ Z x y := fun x y => by
    have h1 := (abs_le.1 (Zb x y)).1
    have := mul_le_mul_of_nonneg_right ηhalf (Z00 x y)
    linarith
  have Lll : ∀ x x', L s(Sum.inl x, Sum.inl x') = 0 := fun x x' => L0 _ (by simp)
  have Lrr : ∀ y y', L s(Sum.inr y, Sum.inr y') = 0 := fun y y' => L0 _ (by simp)
  refine ⟨Z, fun x y => le_trans (by have := Z00 x y; linarith) (Zlo x y), fun x y hz => ?_,
    fun x hx => ?_, fun y hy => ?_, fun x y hx hy => ?_, fun f g => ?_⟩
  · by_contra c
    have z0 : Z0 x y = 0 := if_neg c
    have := Zb x y
    rw [z0, mul_zero, sub_zero] at this
    exact hz (abs_nonpos_iff.1 this)
  · have d := Ldeg (Sum.inl x)
    rw [Fintype.sum_sum_type] at d
    simp only [Lll, sum_const_zero, zero_add] at d
    have c : Sum.inl x ∉ S := mt (Sl x).1 hx
    have e : h (Sum.inl x) = 1 - ∑ y, Z0 x y := by simp only [hh, if_neg c, wdeg_inl]
    simp only [hZ, sum_add_distrib]
    rw [d, e]; ring
  · have d := Ldeg (Sum.inr y)
    rw [Fintype.sum_sum_type] at d
    simp only [Lrr, sum_const_zero, add_zero] at d
    have c : Sum.inr y ∉ S := mt (Sr y).1 hy
    have e : h (Sum.inr y) = 1 - ∑ x, Z0 x y := by simp only [hh, if_neg c, wdeg_inr]
    have sw : ∑ x, L s(Sum.inl x, Sum.inr y) = ∑ x, L s(Sum.inr y, Sum.inl x) :=
      sum_congr rfl fun x _ => by rw [Sym2.eq_swap]
    simp only [hZ, sum_add_distrib]
    rw [sw, d, e]; ring
  · have e : Z0 x y = W x y := if_pos ⟨hx, hy⟩
    have := Zb x y
    rwa [e] at this
  · obtain ⟨c, hc⟩ := gap' (Sum.elim f g)
    refine ⟨c, ?_⟩
    rw [energy_symW Z0 Y'w, Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr] at hc
    have lhs : 1 / 2 * (∑ x ∈ univ \ Ex, (f x - c) ^ 2 + ∑ y ∈ univ \ En, (g y - c) ^ 2) ≤
        ∑ x, wdeg (symW Z0) (Sum.inl x) * (f x - c) ^ 2 +
          ∑ y, wdeg (symW Z0) (Sum.inr y) * (g y - c) ^ 2 := by
      rw [mul_add, mul_sum, mul_sum]
      refine add_le_add ?_ ?_
      · refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ Ex))
          fun x _ _ => mul_nonneg (Y'w.wdeg_nonneg _) (sq_nonneg _))
        exact mul_le_mul_of_nonneg_right (degF _ (mt (Sl x).1 (mem_sdiff.1 hx).2)) (sq_nonneg _)
      · refine le_trans (sum_le_sum fun y hy => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ En))
          fun y _ _ => mul_nonneg (Y'w.wdeg_nonneg _) (sq_nonneg _))
        exact mul_le_mul_of_nonneg_right (degF _ (mt (Sr y).1 (mem_sdiff.1 hy).2)) (sq_nonneg _)
    have rhs : ∑ x, ∑ y, Z0 x y * (f x - g y) ^ 2 ≤
        2 * ∑ x ∈ univ \ Ex, ∑ y ∈ univ \ En, Z x y * (f x - g y) ^ 2 := by
      have e : ∑ x, ∑ y, Z0 x y * (f x - g y) ^ 2 =
          ∑ x ∈ univ \ Ex, ∑ y ∈ univ \ En, Z0 x y * (f x - g y) ^ 2 := by
        symm
        refine (sum_congr rfl fun x _ => sum_subset (subset_univ _) fun y _ hy => ?_).trans
          (sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun y _ => ?_)
        · have : Z0 x y = 0 := if_neg fun c => hy (mem_sdiff.2 ⟨mem_univ _, c.2⟩)
          rw [this, zero_mul]
        · have : Z0 x y = 0 := if_neg fun c => hx (mem_sdiff.2 ⟨mem_univ _, c.1⟩)
          rw [this, zero_mul]
      rw [e, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [Zlo x y]) (sq_nonneg _)
    have gapB : (n : ℝ) ^ (-(B + 1)) ≤ l / 8 := by
      rw [show -(B + 1) = -B + -1 by ring, Real.rpow_add n0, ← hl, Real.rpow_neg_one, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) nR) l0.le
    have T0 : 0 ≤ ∑ x ∈ univ \ Ex, (f x - c) ^ 2 + ∑ y ∈ univ \ En, (g y - c) ^ 2 :=
      add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right gapB T0
    have h2 := mul_le_mul_of_nonneg_left lhs (show 0 ≤ l / 2 by linarith)
    linarith

end Realization.System
