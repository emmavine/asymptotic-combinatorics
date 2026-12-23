module

public import RuskeySavage.Selection.RevealingBits

@[expose] public section

/-!
# Concentration by revealing bits, for sums of terms on disjoint sets of bits

`reveal_terms` extends `reveal`: `H j` reads only the bits of `B j`, oscillates by at most one, and revealing a
bit outside `B j` moves its mean by at most the total decrease of the means of the bits of `B j`.
The variation property `VarOK` is proved in `Selection/Lists/Products.lean` for a product of two functions of two bits
(`var_prod`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

variable {V Ω ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Mean of `f` under the weight `W`. -/
noncomputable def wmean (s : Finset Ω) (W f : Ω → ℝ) : ℝ := (∑ x ∈ s, W x * f x) / ∑ x ∈ s, W x

lemma wmean_const {s : Finset Ω} {W f : Ω → ℝ} {c : ℝ} (hZ : 0 < ∑ x ∈ s, W x)
    (h : ∀ x ∈ s, W x ≠ 0 → f x = c) : wmean s W f = c := by
  have : ∑ x ∈ s, W x * f x = (∑ x ∈ s, W x) * c := by
    rw [sum_mul]
    refine sum_congr rfl fun y hy => ?_
    rcases eq_or_ne (W y) 0 with q | q
    · rw [q, zero_mul, zero_mul]
    · rw [h y hy q]
  unfold wmean
  rw [this, mul_div_cancel_left₀ _ hZ.ne']

lemma wmean_le {s : Finset Ω} {W f : Ω → ℝ} {c : ℝ} (hW : ∀ x ∈ s, 0 ≤ W x) (hZ : 0 < ∑ x ∈ s, W x)
    (h : ∀ x ∈ s, W x ≠ 0 → f x ≤ c) : wmean s W f ≤ c := by
  unfold wmean
  rw [div_le_iff₀ hZ, mul_sum]
  refine sum_le_sum fun y hy => ?_
  rcases eq_or_ne (W y) 0 with q | q
  · rw [q, zero_mul, mul_zero]
  · rw [mul_comm c]; exact mul_le_mul_of_nonneg_left (h y hy q) (hW y hy)

lemma le_wmean {s : Finset Ω} {W f : Ω → ℝ} {c : ℝ} (hW : ∀ x ∈ s, 0 ≤ W x) (hZ : 0 < ∑ x ∈ s, W x)
    (h : ∀ x ∈ s, W x ≠ 0 → c ≤ f x) : c ≤ wmean s W f := by
  unfold wmean
  rw [le_div_iff₀ hZ, mul_sum]
  refine sum_le_sum fun y hy => ?_
  rcases eq_or_ne (W y) 0 with q | q
  · rw [q, zero_mul, mul_zero]
  · rw [mul_comm c]; exact mul_le_mul_of_nonneg_left (h y hy q) (hW y hy)

/-- Means of two weights differ by at most one if `f` oscillates by at most one. -/
lemma wmean_osc {s : Finset Ω} {W0 W1 f : Ω → ℝ} (hW0 : ∀ x ∈ s, 0 ≤ W0 x) (hW1 : ∀ x ∈ s, 0 ≤ W1 x)
    (hZ0 : 0 < ∑ x ∈ s, W0 x) (hZ1 : 0 < ∑ x ∈ s, W1 x)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x - f y ≤ 1) : wmean s W1 f - wmean s W0 f ≤ 1 := by
  have a : ∀ x ∈ s, f x - 1 ≤ wmean s W0 f := fun x hx =>
    le_wmean hW0 hZ0 fun y hy _ => by have := h x hx y hy; linarith
  have b : wmean s W1 f ≤ wmean s W0 f + 1 :=
    wmean_le hW1 hZ1 fun x hx _ => by have := a x hx; linarith
  linarith

/-- The hypothesis on the variation of one term. -/
def VarOK (s : Finset Ω) (w : Ω → ℝ) (X : V → Ω → ℝ) (B : Finset V) (H : Ω → ℝ) : Prop :=
  ∀ (U : Finset V) (β : V → ℝ) (v : V), v ∈ U → v ∉ B →
    0 < ∑ x ∈ s, cw w X (U.erase v) (Function.update β v 0) x →
    0 < ∑ x ∈ s, cw w X (U.erase v) (Function.update β v 1) x →
    |wmean s (cw w X (U.erase v) (Function.update β v 1)) H -
        wmean s (cw w X (U.erase v) (Function.update β v 0)) H| ≤
      ∑ u ∈ B, (wmean s (cw w X (U.erase v) (Function.update β v 0)) (X u) -
        wmean s (cw w X (U.erase v) (Function.update β v 1)) (X u))

section Basic

variable {s : Finset Ω} {w : Ω → ℝ} {X : V → Ω → ℝ}

lemma cw_nonneg (hw : ∀ x ∈ s, 0 ≤ w x) (U : Finset V) (β : V → ℝ) : ∀ x ∈ s, 0 ≤ cw w X U β x := by
  intro x hx
  unfold cw
  split_ifs
  exacts [hw x hx, le_rfl]

/-- A point of the support of `cw` has the fixed bits. -/
lemma cw_ne {U : Finset V} {β : V → ℝ} {x : Ω} (h : cw w X U β x ≠ 0) :
    w x ≠ 0 ∧ ∀ u ∉ U, X u x = β u := by
  unfold cw at h
  split_ifs at h with c
  · exact ⟨h, c⟩
  · exact absurd rfl h

/-- Splitting a weight along one unfixed bit. -/
lemma cw_split {U : Finset V} {v : V} (hv : v ∈ U) (β : V → ℝ) (b : ℝ) (x : Ω) :
    cw w X (U.erase v) (Function.update β v b) x = if X v x = b then cw w X U β x else 0 := by
  have vU' : v ∉ U.erase v := notMem_erase _ _
  have iff : (∀ u ∉ U.erase v, X u x = Function.update β v b u) ↔ X v x = b ∧ ∀ u ∉ U, X u x = β u := by
    constructor
    · intro h
      refine ⟨by simpa using h v vU', fun u hu => ?_⟩
      have huv : u ≠ v := fun q => hu (q ▸ hv)
      have := h u fun q => hu (mem_of_mem_erase q)
      rwa [Function.update_of_ne huv] at this
    · rintro ⟨h1, h2⟩ u hu
      rcases eq_or_ne u v with rfl | huv
      · simpa using h1
      rw [Function.update_of_ne huv]
      exact h2 u fun q => hu (mem_erase.2 ⟨huv, q⟩)
  simp only [cw, iff, ite_and]

end Basic

theorem reveal_terms {s : Finset Ω} {w : Ω → ℝ} {X : V → Ω → ℝ} {K : ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    (hbit : ∀ u, ∀ x ∈ s, X u x = 0 ∨ X u x = 1) (hsum : ∀ x ∈ s, w x ≠ 0 → ∑ u, X u x = K)
    (hnc : ∀ (U : Finset V) (β : V → ℝ) (u v : V), u ≠ v → wcov s (cw w X U β) (X u) (X v) ≤ 0)
    (B : ι → Finset V) (hB : Set.PairwiseDisjoint (Set.univ : Set ι) B) (H : ι → Ω → ℝ)
    (hloc : ∀ j, ∀ x ∈ s, ∀ y ∈ s, (∀ u ∈ B j, X u x = X u y) → H j x = H j y)
    (hosc : ∀ j, ∀ x ∈ s, ∀ y ∈ s, H j x - H j y ≤ 1)
    (hvar : ∀ j, VarOK s w X (B j) (H j)) (a : ι → ℝ) :
    ∑ x ∈ s, w x * Real.exp (∑ j, a j * (H j x - wmean s w (H j))) ≤
      (∑ x ∈ s, w x) * Real.exp (∑ j, ((B j).card : ℝ) * a j ^ 2 / 2) := by
  classical
  suffices M : ∀ (U : Finset V) (β : V → ℝ),
      ∑ x ∈ s, cw w X U β x * Real.exp (∑ j, a j * (H j x - wmean s (cw w X U β) (H j))) ≤
        (∑ x ∈ s, cw w X U β x) * Real.exp (∑ j, ((B j ∩ U).card : ℝ) * a j ^ 2 / 2) by
    have e : cw w X univ 0 = w := by
      funext x
      exact if_pos fun u hu => absurd (mem_univ u) hu
    simpa only [e, inter_univ] using M univ 0
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro β
    set W := cw w X U β with hW
    have W0 : ∀ x ∈ s, 0 ≤ W x := cw_nonneg hw U β
    rcases (sum_nonneg W0).eq_or_lt with hZ | hZ
    · have z : ∀ x ∈ s, W x = 0 := (sum_eq_zero_iff_of_nonneg W0).1 hZ.symm
      rw [sum_eq_zero fun x hx => by rw [z x hx, zero_mul]]
      exact mul_nonneg (sum_nonneg W0) (Real.exp_pos _).le
    -- a term whose bits are all fixed is constant
    have fixed : ∀ (j : ι), B j ∩ U = ∅ → ∀ x ∈ s, ∀ y ∈ s, (∀ u ∉ U, X u x = β u) →
        (∀ u ∉ U, X u y = β u) → H j x = H j y := by
      intro j hj x hx y hy ax ay
      refine hloc j x hx y hy fun u hu => ?_
      have : u ∉ U := fun c => notMem_empty u (hj ▸ mem_inter.2 ⟨hu, c⟩)
      rw [ax u this, ay u this]
    have cen : ∀ (j : ι), B j ∩ U = ∅ → ∀ x ∈ s, W x ≠ 0 → H j x - wmean s W (H j) = 0 := by
      intro j hj x hx hx0
      rw [wmean_const hZ (c := H j x) fun y hy hy0 =>
        fixed j hj y hy x hx (cw_ne hy0).2 (cw_ne hx0).2, sub_self]
    set T := univ.filter fun j => (B j ∩ U).Nonempty with hT
    rcases T.eq_empty_or_nonempty with hTe | hne
    · have all : ∀ j, B j ∩ U = ∅ := by
        intro j
        rw [← not_nonempty_iff_eq_empty]
        intro c
        have : j ∈ T := mem_filter.2 ⟨mem_univ _, c⟩
        rw [hTe] at this
        exact notMem_empty _ this
      have l : ∀ x ∈ s, W x * Real.exp (∑ j, a j * (H j x - wmean s W (H j))) = W x := by
        intro x hx
        rcases eq_or_ne (W x) 0 with q | q
        · rw [q, zero_mul]
        rw [sum_eq_zero fun j _ => by rw [cen j (all j) x hx q, mul_zero], Real.exp_zero, mul_one]
      rw [sum_congr rfl l]
      refine le_mul_of_one_le_right hZ.le (Real.one_le_exp ?_)
      exact sum_nonneg fun j _ => by positivity
    obtain ⟨j0, hj0, hmax⟩ := exists_max_image T (fun j => |a j|) hne
    obtain ⟨v, hv0⟩ := (mem_filter.1 hj0).2
    have hvB : v ∈ B j0 := (mem_inter.1 hv0).1
    have hv : v ∈ U := (mem_inter.1 hv0).2
    set U' := U.erase v with hU'
    set Wb : ℝ → Ω → ℝ := fun b => cw w X U' (Function.update β v b) with hWb
    have Wbv : ∀ b x, Wb b x = if X v x = b then W x else 0 := fun b x => cw_split hv β b x
    have split : ∀ x ∈ s, W x = Wb 0 x + Wb 1 x := by
      intro x hx
      rw [Wbv, Wbv]
      rcases hbit v x hx with h | h <;> simp [h]
    have Wb0 : ∀ b, ∀ x ∈ s, 0 ≤ Wb b x := fun b => cw_nonneg hw _ _
    have ssplit : ∀ f : Ω → ℝ, ∑ x ∈ s, W x * f x =
        ∑ x ∈ s, Wb 0 x * f x + ∑ x ∈ s, Wb 1 x * f x := by
      intro f
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => by rw [split x hx, add_mul]
    set Z0 := ∑ x ∈ s, Wb 0 x with hZ0
    set Z1 := ∑ x ∈ s, Wb 1 x with hZ1
    have Z01 : ∑ x ∈ s, W x = Z0 + Z1 := by
      rw [hZ0, hZ1, ← sum_add_distrib]; exact sum_congr rfl split
    have cardle : ∀ j, ((B j ∩ U').card : ℝ) ≤ (B j ∩ U).card := fun j => by
      exact_mod_cast card_le_card (inter_subset_inter_left (erase_subset _ _))
    have expU' : Real.exp (∑ j, ((B j ∩ U').card : ℝ) * a j ^ 2 / 2) ≤
        Real.exp (∑ j, ((B j ∩ U).card : ℝ) * a j ^ 2 / 2) :=
      Real.exp_le_exp.2 (sum_le_sum fun j _ => by
        have := mul_le_mul_of_nonneg_right (cardle j) (sq_nonneg (a j))
        linarith)
    have const : ∀ b : ℝ, (∀ x ∈ s, W x = Wb b x) →
        ∑ x ∈ s, W x * Real.exp (∑ j, a j * (H j x - wmean s W (H j))) ≤
          (∑ x ∈ s, W x) * Real.exp (∑ j, ((B j ∩ U).card : ℝ) * a j ^ 2 / 2) := by
      intro b h
      have eZ : ∑ y ∈ s, W y = ∑ y ∈ s, Wb b y := sum_congr rfl h
      have em : ∀ j, wmean s W (H j) = wmean s (Wb b) (H j) := fun j => by
        unfold wmean
        rw [eZ]
        congr 1
        exact sum_congr rfl fun y hy => by rw [h y hy]
      have := ih U' (erase_ssubset hv) (Function.update β v b)
      change ∑ x ∈ s, Wb b x * Real.exp (∑ j, a j * (H j x - wmean s (Wb b) (H j))) ≤
        (∑ x ∈ s, Wb b x) * Real.exp (∑ j, ((B j ∩ U').card : ℝ) * a j ^ 2 / 2) at this
      refine le_trans (le_of_eq ?_) (this.trans ?_)
      · refine sum_congr rfl fun x hx => ?_
        rw [← h x hx]
        congr 2
        exact sum_congr rfl fun j _ => by rw [em]
      · rw [eZ]
        exact mul_le_mul_of_nonneg_left expU' (sum_nonneg (Wb0 b))
    rcases (sum_nonneg (Wb0 0)).eq_or_lt with z0 | z0
    · have z := (sum_eq_zero_iff_of_nonneg (Wb0 0)).1 z0.symm
      exact const 1 fun x hx => by rw [split x hx, z x hx, zero_add]
    rcases (sum_nonneg (Wb0 1)).eq_or_lt with z1 | z1
    · have z := (sum_eq_zero_iff_of_nonneg (Wb0 1)).1 z1.symm
      exact const 0 fun x hx => by rw [split x hx, z x hx, add_zero]
    rw [← hZ0] at z0
    rw [← hZ1] at z1
    set p := Z1 / (Z0 + Z1) with hp
    have hZp : 0 < Z0 + Z1 := add_pos z0 z1
    have p0 : 0 ≤ p := div_nonneg z1.le hZp.le
    have p1 : p ≤ 1 := (div_le_one hZp).2 (by linarith)
    have mm : ∀ f : Ω → ℝ, wmean s W f = (1 - p) * wmean s (Wb 0) f + p * wmean s (Wb 1) f := by
      intro f
      have S0 : ∑ y ∈ s, Wb 0 y * f y = Z0 * wmean s (Wb 0) f := by
        unfold wmean; rw [← hZ0, mul_div_cancel₀ _ z0.ne']
      have S1 : ∑ y ∈ s, Wb 1 y * f y = Z1 * wmean s (Wb 1) f := by
        unfold wmean; rw [← hZ1, mul_div_cancel₀ _ z1.ne']
      conv_lhs => unfold wmean
      rw [ssplit, S0, S1, Z01, hp]
      field_simp
      ring
    have mv0 : wmean s (Wb 0) (X v) = 0 := by
      refine wmean_const (by rw [← hZ0]; exact z0) fun x _ q => (cw_ne q).2 v (notMem_erase _ _) |>.trans ?_
      simp
    have mv1 : wmean s (Wb 1) (X v) = 1 := by
      refine wmean_const (by rw [← hZ1]; exact z1) fun x _ q => (cw_ne q).2 v (notMem_erase _ _) |>.trans ?_
      simp
    set δ : V → ℝ := fun u => wmean s (Wb 0) (X u) - wmean s (Wb 1) (X u) with hδ
    have dec : ∀ u, u ≠ v → 0 ≤ δ u := by
      intro u huv
      have c := hnc U β v u huv.symm
      rw [← hW] at c
      unfold wcov at c
      have prodv : ∑ y ∈ s, W y * (X v y * X u y) = ∑ y ∈ s, Wb 1 y * X u y := by
        refine sum_congr rfl fun y hy => ?_
        rw [Wbv]
        rcases hbit v y hy with q | q <;> simp [q]
      have Sv : ∑ y ∈ s, W y * X v y = Z1 := by
        have : ∑ y ∈ s, W y * X v y = ∑ y ∈ s, Wb 1 y := by
          refine sum_congr rfl fun y hy => ?_
          rw [Wbv]
          rcases hbit v y hy with q | q <;> simp [q]
        rw [this]
      have S0 : ∑ y ∈ s, Wb 0 y * X u y = Z0 * wmean s (Wb 0) (X u) := by
        unfold wmean; rw [← hZ0, mul_div_cancel₀ _ z0.ne']
      have S1 : ∑ y ∈ s, Wb 1 y * X u y = Z1 * wmean s (Wb 1) (X u) := by
        unfold wmean; rw [← hZ1, mul_div_cancel₀ _ z1.ne']
      rw [prodv, Sv, ssplit (X u), S0, S1, Z01] at c
      have : Z0 * Z1 * (-δ u) ≤ 0 := by
        refine le_trans (le_of_eq ?_) c
        simp only [hδ]; ring
      have := nonpos_of_mul_nonpos_right this (mul_pos z0 z1)
      linarith
    have mfix : ∀ (b : ℝ), 0 < ∑ x ∈ s, Wb b x → ∑ u, wmean s (Wb b) (X u) = K := by
      intro b hb
      have key : ∑ y ∈ s, Wb b y * ∑ u, X u y = (∑ x ∈ s, Wb b x) * K := by
        rw [sum_mul]
        refine sum_congr rfl fun y hy => ?_
        rcases eq_or_ne (Wb b y) 0 with q | q
        · rw [q, zero_mul, zero_mul]
        rw [hsum y hy (cw_ne q).1]
      unfold wmean
      rw [← sum_div, sum_comm]
      simp_rw [← mul_sum]
      rw [key, mul_div_cancel_left₀ _ hb.ne']
    have total : ∑ u ∈ univ.erase v, δ u = 1 := by
      have all : ∑ u, δ u = 0 := by
        simp only [hδ]
        rw [sum_sub_distrib, mfix 0 (by rw [← hZ0]; exact z0), mfix 1 (by rw [← hZ1]; exact z1), sub_self]
      rw [← add_sum_erase univ δ (mem_univ v)] at all
      have : δ v = -1 := by simp only [hδ]; rw [mv0, mv1]; ring
      linarith
    set d := ∑ j, a j * (wmean s (Wb 1) (H j) - wmean s (Wb 0) (H j)) with hd
    have dbound : d ^ 2 / 8 ≤ a j0 ^ 2 / 2 := by
      have own : |a j0 * (wmean s (Wb 1) (H j0) - wmean s (Wb 0) (H j0))| ≤ |a j0| := by
        rw [abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
        · have := wmean_osc (f := H j0) (Wb0 1) (Wb0 0) (by rw [← hZ1]; exact z1)
            (by rw [← hZ0]; exact z0) (hosc j0)
          linarith
        · exact wmean_osc (Wb0 0) (Wb0 1) (by rw [← hZ0]; exact z0) (by rw [← hZ1]; exact z1) (hosc j0)
      have other : ∀ j ∈ univ.erase j0, |a j * (wmean s (Wb 1) (H j) - wmean s (Wb 0) (H j))| ≤
          |a j0| * ∑ u ∈ B j, δ u := by
        intro j hj
        have jne : j ≠ j0 := (mem_erase.1 hj).1
        have vB : v ∉ B j := fun c =>
          disjoint_left.1 (hB (Set.mem_univ j) (Set.mem_univ j0) jne) c hvB
        have δ0 : 0 ≤ ∑ u ∈ B j, δ u := sum_nonneg fun u hu => dec u fun c => vB (c ▸ hu)
        rw [abs_mul]
        by_cases hjU : (B j ∩ U).Nonempty
        · refine mul_le_mul (hmax j (mem_filter.2 ⟨mem_univ _, hjU⟩)) ?_ (abs_nonneg _) (abs_nonneg _)
          exact hvar j U β v hv vB (by rw [← hZ0] at *; exact z0) (by rw [← hZ1] at *; exact z1)
        · rw [not_nonempty_iff_eq_empty] at hjU
          have ex : ∀ b, 0 < ∑ x ∈ s, Wb b x → ∃ x ∈ s, Wb b x ≠ 0 := fun b hb =>
            exists_ne_zero_of_sum_ne_zero hb.ne'
          have agree : ∀ b x, Wb b x ≠ 0 → ∀ u ∉ U, X u x = β u := by
            intro b x q u hu
            have huv : u ≠ v := fun c => hu (c ▸ hv)
            have := (cw_ne q).2 u fun c => hu (mem_of_mem_erase c)
            rwa [Function.update_of_ne huv] at this
          obtain ⟨x0, hx0, q0⟩ := ex 0 (by rw [← hZ0]; exact z0)
          have c : ∀ b, 0 < ∑ x ∈ s, Wb b x → wmean s (Wb b) (H j) = H j x0 := fun b hb =>
            wmean_const hb fun y hy qy => fixed j hjU y hy x0 hx0 (agree b y qy) (agree 0 x0 q0)
          rw [c 1 (by rw [← hZ1]; exact z1), c 0 (by rw [← hZ0]; exact z0), sub_self, abs_zero, mul_zero]
          exact mul_nonneg (abs_nonneg _) δ0
      have rest : ∑ j ∈ univ.erase j0, ∑ u ∈ B j, δ u ≤ 1 := by
        rw [← sum_biUnion (hB.subset (Set.subset_univ _)), ← total]
        refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u hu _ => dec u (mem_erase.1 hu).1
        obtain ⟨j, hj, hu⟩ := mem_biUnion.1 hu
        refine mem_erase.2 ⟨fun c => ?_, mem_univ _⟩
        exact disjoint_left.1 (hB (Set.mem_univ j) (Set.mem_univ j0) (mem_erase.1 hj).1) (c ▸ hu) hvB
      have h2 : |d| ≤ 2 * |a j0| := by
        rw [hd, ← add_sum_erase univ _ (mem_univ j0), two_mul]
        refine (abs_add_le _ _).trans (add_le_add own ?_)
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum other).trans ?_)
        rw [← mul_sum]
        exact mul_le_of_le_one_right (abs_nonneg _) rest
      have h3 := pow_le_pow_left₀ (abs_nonneg d) h2 2
      rw [sq_abs, mul_pow, sq_abs] at h3
      linarith
    have branch : ∀ (b c Z : ℝ), Z = ∑ x ∈ s, Wb b x →
        (∑ j, a j * (wmean s (Wb b) (H j) - wmean s W (H j)) = c) →
        ∑ x ∈ s, Wb b x * Real.exp (∑ j, a j * (H j x - wmean s W (H j))) ≤
          Z * Real.exp c * Real.exp (∑ j, ((B j ∩ U').card : ℝ) * a j ^ 2 / 2) := by
      intro b c Z hZe h
      have e : ∑ x ∈ s, Wb b x * Real.exp (∑ j, a j * (H j x - wmean s W (H j))) =
          Real.exp c * ∑ x ∈ s, Wb b x * Real.exp (∑ j, a j * (H j x - wmean s (Wb b) (H j))) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have : ∑ j, a j * (H j x - wmean s W (H j)) =
            c + ∑ j, a j * (H j x - wmean s (Wb b) (H j)) := by
          rw [← h, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
        rw [this, Real.exp_add]; ring
      have := ih U' (erase_ssubset hv) (Function.update β v b)
      change ∑ x ∈ s, Wb b x * Real.exp (∑ j, a j * (H j x - wmean s (Wb b) (H j))) ≤
        (∑ x ∈ s, Wb b x) * Real.exp (∑ j, ((B j ∩ U').card : ℝ) * a j ^ 2 / 2) at this
      rw [← hZe] at this
      rw [e, mul_comm Z, mul_assoc]
      exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    have c1 : ∑ j, a j * (wmean s (Wb 1) (H j) - wmean s W (H j)) = (1 - p) * d := by
      rw [hd, mul_sum]
      exact sum_congr rfl fun j _ => by rw [mm (H j)]; ring
    have c0 : ∑ j, a j * (wmean s (Wb 0) (H j) - wmean s W (H j)) = -p * d := by
      rw [hd, mul_sum]
      exact sum_congr rfl fun j _ => by rw [mm (H j)]; ring
    have B0 := branch 0 (-p * d) Z0 hZ0 c0
    have B1 := branch 1 ((1 - p) * d) Z1 hZ1 c1
    have gain : (∑ j, ((B j ∩ U').card : ℝ) * a j ^ 2 / 2) + a j0 ^ 2 / 2 ≤
        ∑ j, ((B j ∩ U).card : ℝ) * a j ^ 2 / 2 := by
      rw [← add_sum_erase univ _ (mem_univ j0), ← add_sum_erase univ (fun j =>
        ((B j ∩ U).card : ℝ) * a j ^ 2 / 2) (mem_univ j0)]
      have c : (B j0 ∩ U').card + 1 = (B j0 ∩ U).card := by
        rw [hU', inter_erase, card_erase_add_one hv0]
      have c' : ((B j0 ∩ U').card : ℝ) + 1 = (B j0 ∩ U).card := by exact_mod_cast c
      have r : ∑ j ∈ univ.erase j0, ((B j ∩ U').card : ℝ) * a j ^ 2 / 2 ≤
          ∑ j ∈ univ.erase j0, ((B j ∩ U).card : ℝ) * a j ^ 2 / 2 :=
        sum_le_sum fun j _ => by
          have := mul_le_mul_of_nonneg_right (cardle j) (sq_nonneg (a j))
          linarith
      rw [← c']
      nlinarith
    change ∑ x ∈ s, W x * Real.exp (∑ j, a j * (H j x - wmean s W (H j))) ≤
      (∑ x ∈ s, W x) * Real.exp (∑ j, ((B j ∩ U).card : ℝ) * a j ^ 2 / 2)
    rw [ssplit, Z01]
    refine (add_le_add B0 B1).trans ?_
    have e0 : Z0 = (Z0 + Z1) * (1 - p) := by rw [hp]; field_simp; ring
    have e1 : Z1 = (Z0 + Z1) * p := by rw [hp]; field_simp
    have tp := two_point p d p0 p1
    set E' := ∑ j, ((B j ∩ U').card : ℝ) * a j ^ 2 / 2 with hE'
    have fin : Real.exp (d ^ 2 / 8) * Real.exp E' ≤
        Real.exp (∑ j, ((B j ∩ U).card : ℝ) * a j ^ 2 / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc Z0 * Real.exp (-p * d) * Real.exp E' + Z1 * Real.exp ((1 - p) * d) * Real.exp E'
        = (Z0 + Z1) * (((1 - p) * Real.exp (-p * d) + p * Real.exp ((1 - p) * d)) * Real.exp E') := by
          linear_combination (Real.exp (-p * d) * Real.exp E') * e0 +
            (Real.exp ((1 - p) * d) * Real.exp E') * e1
      _ ≤ (Z0 + Z1) * (Real.exp (d ^ 2 / 8) * Real.exp E') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tp (Real.exp_pos _).le) hZp.le
      _ ≤ (Z0 + Z1) * Real.exp (∑ j, ((B j ∩ U).card : ℝ) * a j ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left fin hZp.le

end Combined.Draw
