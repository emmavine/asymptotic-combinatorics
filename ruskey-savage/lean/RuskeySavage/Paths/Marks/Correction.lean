module

public import RuskeySavage.Tools.Choice.Correction
public import RuskeySavage.Tools.Removal
public import RuskeySavage.Grid.OneStep

@[expose] public section

/-!
# The marking proposition, correction of a small dispersed defect

`defect_correct`: a weight `W` on the free edges, a defect `ρ` with `|ρ_v| ≤ e d_v`, balanced on the cube and
almost balanced on each region, whose normalized form is small after `j` steps of the horizontal walk of
each region. Then `ρ` is the degree of a variation of `W` of small relative size (the balance lemma, then
the diffusion lemma in each region).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- The positions whose region has index `b`. -/
def cls (o : Option (Fin n)) (b : Bool) : Finset (V n) := univ.filter fun v => regBit o v = b

lemma mem_cls {o : Option (Fin n)} {b : Bool} {v : V n} : v ∈ cls o b ↔ regBit o v = b := by
  simp [cls]

lemma cls_some (s : Fin n) (b : Bool) : cls (some s) b = region (some s) b := by
  ext v; rw [mem_cls, mem_region_some]; rfl

/-- Weight inside the region `b`. -/
noncomputable def inner (o : Option (Fin n)) (W : Sym2 (V n) → ℝ) (b : Bool) : Sym2 (V n) → ℝ :=
  restrictTo W (cls o b)

/-- The normalized defect in the region `b`. -/
noncomputable def normDef (o : Option (Fin n)) (W : Sym2 (V n) → ℝ) (ρ : V n → ℝ) (b : Bool) (v : V n) : ℝ :=
  if regBit o v = b then sgn v * ρ v / wdeg (inner o W b) v else 0

section Basic

variable {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {W : Sym2 (V n) → ℝ} {a : ℝ}
  (hW : IsWeight (freeE M) W) (hd2 : ∀ v, wdeg W v ≤ 2) (hq : QuotLe W ((n : ℝ) ^ (-a)))
  (hhalf : 2 * (n : ℝ) ^ (-a) ≤ 1 / 2)

include hW

lemma inner_weight (b : Bool) : IsWeight (freeE M) (inner o W b) := isWeight_restrictTo hW _

lemma inner_mk (b : Bool) (u v : V n) :
    inner o W b s(u, v) = if regBit o u = b ∧ regBit o v = b then W s(u, v) else 0 := by
  unfold inner; rw [restrictTo_mk]; simp only [mem_cls]

lemma inner_le (b : Bool) (e : Sym2 (V n)) : inner o W b e ≤ W e := by
  unfold inner restrictTo; split_ifs <;> [exact le_rfl; exact hW.nonneg e]

lemma wdeg_inner_le (b : Bool) (v : V n) : wdeg (inner o W b) v ≤ wdeg W v :=
  sum_le_sum fun _ _ => inner_le hW b _

lemma wdeg_inner_off {b : Bool} {v : V n} (h : regBit o v ≠ b) : wdeg (inner o W b) v = 0 :=
  sum_eq_zero fun u _ => by rw [inner_mk hW, if_neg fun h' => h h'.1]

/-- A crossing neighbour is the vertical one. -/
lemma cross_nbr {v u : V n} (hne : W s(v, u) ≠ 0) (hr : regBit o u ≠ regBit o v) :
    ∃ s, o = some s ∧ u = fl s v := by
  obtain ⟨i, hi⟩ := adj_iff_flip.1 (freeE_adj (hW.mem_of_ne hne))
  have hi' : u = fl i v := hi
  cases o with
  | none => exact absurd rfl hr
  | some s =>
    refine ⟨s, rfl, ?_⟩
    have : i = s := by
      by_contra h3
      refine hr ?_
      simp only [regBit]
      rw [hi', fl_other (Ne.symm h3)]
    rw [hi', this]

include hd2 hq

lemma quot_two (u v : V n) : W s(u, v) ≤ 2 * (n : ℝ) ^ (-a) * wdeg W u := by
  have h1 : 0 ≤ (n : ℝ) ^ (-a) * wdeg W u := mul_nonneg (by positivity) (hW.wdeg_nonneg u)
  calc W s(u, v) ≤ (n : ℝ) ^ (-a) * (wdeg W u * wdeg W v) := hq u v
    _ = (n : ℝ) ^ (-a) * wdeg W u * wdeg W v := by ring
    _ ≤ (n : ℝ) ^ (-a) * wdeg W u * 2 := mul_le_mul_of_nonneg_left (hd2 v) h1
    _ = _ := by ring

include hhalf

lemma crossDeg_le_half (v : V n) :
    ∑ u ∈ univ.filter (fun u => regBit o u ≠ regBit o v), W s(v, u) ≤ wdeg W v / 2 := by
  cases ho : o with
  | none =>
    have : (univ.filter fun u : V n => regBit (none : Option (Fin n)) u ≠ regBit none v) = ∅ :=
      filter_eq_empty_iff.2 fun u _ h => h rfl
    rw [this, sum_empty]; linarith [hW.wdeg_nonneg v]
  | some s =>
    have h1 : ∑ u ∈ univ.filter (fun u => regBit (some s) u ≠ regBit (some s) v), W s(v, u) ≤
        W s(v, fl s v) := by
      calc _ ≤ ∑ u, (if u = fl s v then W s(v, u) else 0) := by
            rw [sum_filter]
            refine sum_le_sum fun u _ => ?_
            by_cases hne : W s(v, u) = 0
            · rw [hne]; split_ifs <;> exact le_rfl
            · by_cases h2 : regBit (some s) u ≠ regBit (some s) v
              · obtain ⟨s', hs', hu⟩ := cross_nbr (o := some s) hW hne h2
                obtain rfl := Option.some.inj hs'
                rw [if_pos h2, if_pos hu]
              · rw [if_neg h2]; split_ifs <;> [exact hW.nonneg _; exact le_rfl]
        _ = W s(v, fl s v) := by rw [sum_ite_eq', if_pos (mem_univ _)]
    have h2 := quot_two hW hd2 hq v (fl s v)
    have h3 := mul_le_mul_of_nonneg_right hhalf (hW.wdeg_nonneg v)
    linarith

lemma inner_deg_low (v : V n) : wdeg W v / 2 ≤ wdeg (inner o W (regBit o v)) v := by
  have h1 := sum_filter_add_sum_filter_not univ (fun u => regBit o u = regBit o v) fun u => W s(v, u)
  have h2 := crossDeg_le_half (o := o) hW hd2 hq hhalf v
  have h3 : ∑ u, W s(v, u) = wdeg W v := rfl
  have h4 : wdeg (inner o W (regBit o v)) v =
      ∑ u ∈ univ.filter (fun u => regBit o u = regBit o v), W s(v, u) := by
    unfold wdeg; rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    rw [inner_mk hW]; simp only [true_and]
  rw [h3] at h1
  rw [h4]; linarith

end Basic

/-- `|sgn v| = 1`. -/
lemma abs_sgn (v : V n) : |sgn v| = 1 := by rcases sgn_eq v with h | h <;> rw [h] <;> norm_num

/-- **Correction of a small dispersed defect.** -/
theorem defect_correct {a B ν p e mJ : ℝ} {j : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {W : Sym2 (V n) → ℝ} {ρ : V n → ℝ} (hn : 604 ≤ n) (hM : ∀ v, deg M v ≤ 1) (hc : InCase M o)
    (hW : IsWeight (freeE M) W) (hν : 0 < ν) (hdlow : ∀ v, ν ≤ wdeg W v) (hd2 : ∀ v, wdeg W v ≤ 2)
    (hfloor : ∀ e ∈ freeE M, (n : ℝ) ^ (-B) ≤ W e) (hq : QuotLe W ((n : ℝ) ^ (-a)))
    (hhalf : 2 * (n : ℝ) ^ (-a) ≤ 1 / 2) (hmass : 2 * 2 ^ n ≤ Real.exp n * (ν / 2)) (hB : 0 ≤ B)
    (he : 0 ≤ e) (hmJ : 0 ≤ mJ) (hρ : ∀ v, |ρ v| ≤ e * wdeg W v) (hbal : ∑ v, sgn v * ρ v = 0)
    (hreg : ∀ s, o = some s →
      |∑ v ∈ region (some s) false, sgn v * ρ v| ≤ freeDir M s * (n : ℝ) ^ (-p))
    (hfar : ∀ b v, |iterP (walkOf (inner o W b)) j (normDef o W ρ b) v| ≤ mJ) :
    ∃ L : Sym2 (V n) → ℝ, (∀ v, ∑ u, L s(v, u) = ρ v) ∧ ∀ x, |L x| ≤ ((n : ℝ) ^ (B - p) +
      2 * (j * (2 * e + (n : ℝ) ^ (B - p)) + 4 * (n : ℝ) ^ (B + 2) * (mJ + (n : ℝ) ^ (B - p)))) * W x := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hσE : ∀ u v, s(u, v) ∈ freeE M → sgn u = -sgn v := fun u v he => sgn_adj (freeE_adj he)
  have hW0 := hW.nonneg
  set lab : V n → Unit × Bool := fun v => ((), regBit o v) with hlab
  have hlabv : ∀ v b, lab v = ((), b) ↔ regBit o v = b := fun v b => by
    simp only [hlab, Prod.mk.injEq, true_and]
  have hfil : ∀ b, (univ.filter fun v => lab v = ((), b)) = cls o b := fun b => by
    ext v; rw [mem_filter, hlabv, mem_cls]; simp
  set d := wdeg W with hd
  have hd0 : ∀ v, 0 < d v := fun v => hν.trans_le (hdlow v)
  have hcrossdeg : ∀ v, crossDeg W lab v ≤ d v / 2 := fun v => by
    refine le_trans (le_of_eq ?_) (crossDeg_le_half (o := o) hW hd2 hq hhalf v)
    unfold crossDeg
    refine sum_congr (filter_congr fun u _ => ?_) fun _ _ => rfl
    rw [Ne, Ne, hlabv]
  -- crossing correction
  set β : ℝ := ∑ v ∈ univ.filter (fun v => lab v = ((), false)), sgn v * ρ v with hβ
  set κ : ℝ := (n : ℝ) ^ (B - p) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hcm0 : 0 ≤ crossMass W lab () := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hW0 _
  have hβb : |β| ≤ κ * crossMass W lab () := by
    rw [hβ, hfil]
    cases ho : o with
    | none =>
      have h1 : cls (none : Option (Fin n)) false = univ :=
        filter_true_of_mem fun v _ => rfl
      rw [h1, hbal, abs_zero]; exact mul_nonneg hκ0 hcm0
    | some s =>
      rw [cls_some]
      refine (hreg s ho).trans ?_
      have h2 : (freeDir M s : ℝ) * (n : ℝ) ^ (-B) ≤ crossMass W lab () := by
        unfold crossMass
        rw [hfil, hfil, ho, cls_some, cls_some, ← sum_product']
        have h3 : freeDir M s ≤ ((region (some s) false ×ˢ region (some s) true).filter
            fun q => s(q.1, q.2) ∈ freeE M).card := by
          unfold freeDir Wcount
          refine card_le_card_of_surjOn (fun q => s(q.1, q.2)) fun e he => ?_
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at he
          obtain ⟨hf, v, rfl⟩ := he
          cases hv : v s
          · exact ⟨(v, fl s v), mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_region_some.2 hv,
              mem_region_some.2 (by change fl s v s = _; rw [fl_same, hv]; rfl)⟩, mem_freeE.2 hf⟩), rfl⟩
          · exact ⟨(fl s v, v), mem_coe.2 (mem_filter.2 ⟨mem_product.2
              ⟨mem_region_some.2 (by change fl s v s = _; rw [fl_same, hv]; rfl), mem_region_some.2 hv⟩, by
                rw [Sym2.eq_swap]; exact mem_freeE.2 hf⟩), Sym2.eq_swap⟩
        calc (freeDir M s : ℝ) * (n : ℝ) ^ (-B)
            ≤ ((region (some s) false ×ˢ region (some s) true).filter
                fun q => s(q.1, q.2) ∈ freeE M).card * (n : ℝ) ^ (-B) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by positivity)
          _ = ∑ _q ∈ (region (some s) false ×ˢ region (some s) true).filter
                (fun q => s(q.1, q.2) ∈ freeE M), (n : ℝ) ^ (-B) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ q ∈ (region (some s) false ×ˢ region (some s) true).filter
                (fun q => s(q.1, q.2) ∈ freeE M), W s(q.1, q.2) :=
              sum_le_sum fun q hq => hfloor _ (mem_filter.1 hq).2
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => hW0 _
      calc (freeDir M s : ℝ) * (n : ℝ) ^ (-p) = κ * (freeDir M s * (n : ℝ) ^ (-B)) := by
            have : (n : ℝ) ^ (-p) = κ * (n : ℝ) ^ (-B) := by
              rw [hκ, ← Real.rpow_add hn0]; congr 1; ring
            rw [this]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hκ0
  set θ : Unit → ℝ := fun _ => β / crossMass W lab () with hθ
  have hθeq : ∀ γ : Unit, θ γ * crossMass W lab γ = (fun _ => β) γ := fun ⟨⟩ => by
    change β / crossMass W lab () * crossMass W lab () = β
    by_cases h1 : crossMass W lab () = 0
    · rw [h1, mul_zero] at hβb ⊢
      exact (abs_nonpos_iff.1 hβb).symm
    · exact div_mul_cancel₀ _ h1
  have hθb : ∀ γ : Unit, |θ γ| ≤ κ := fun ⟨⟩ => by
    change |β / crossMass W lab ()| ≤ κ
    rcases hcm0.eq_or_lt with h1 | h1
    · rw [← h1, div_zero, abs_zero]; exact hκ0
    · rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]; exact hβb
  obtain ⟨L₁, hL₁, hL₁d, hL₁b⟩ := cross_correction hW sgn_eq hσE (lab := lab)
    (fun _ _ _ => rfl) (fun _ => β) θ hθeq hθb
  set Δ : V n → ℝ := fun v => ∑ u, L₁ s(v, u) with hΔ
  have htotal : ∑ v ∈ cls o false, sgn v * ρ v + ∑ v ∈ cls o true, sgn v * ρ v = 0 := by
    rw [← hbal]; unfold cls
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    cases regBit o v <;> simp
  have hbal' : ∀ b, ∑ v ∈ cls o b, sgn v * (ρ v - Δ v) = 0 := by
    intro b
    simp only [mul_sub, sum_sub_distrib]
    rw [← hfil]
    cases b
    · rw [(hL₁b ()).1, sub_eq_zero]
    · rw [(hL₁b ()).2, hβ, hfil, hfil]; linarith
  -- correction inside each class
  have hXlow : ∀ b v, regBit o v = b → d v / 2 ≤ wdeg (inner o W b) v := fun b v hv => by
    subst hv; exact inner_deg_low hW hd2 hq hhalf v
  have hXle : ∀ b v, wdeg (inner o W b) v ≤ 2 := fun b v => (wdeg_inner_le hW b v).trans (hd2 v)
  have hgap : ∀ b, HasGap (inner o W b) ((n : ℝ) ^ (-(B + 1))) := by
    have hreg : ∀ i, HasGap (restrictTo W (region o i)) ((n : ℝ) ^ (-(B + 1))) := fun i => by
      have h1 := gap_region hn1 hM hc i hW (B := B)
        (fun e he _ => hfloor e (mem_filter.1 he).1) (K := 2) fun v => by
          refine le_trans (sum_le_sum fun u _ => ?_) (hd2 v)
          rw [restrictTo_mk]; split_ifs <;> [exact le_rfl; exact hW0 _]
      refine h1.mono ?_ (isWeight_restrictTo hW _).wdeg_nonneg
      have h2 : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
      rw [h2, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
    intro b
    unfold inner
    cases ho : o with
    | some s => rw [cls_some, ← ho]; exact hreg b
    | none =>
      cases b
      · have h1 : cls (none : Option (Fin n)) false = region none false := by
          rw [region_none]; exact filter_true_of_mem fun v _ => rfl
        rw [h1, ← ho]; exact hreg false
      · have h1 : cls (none : Option (Fin n)) true = ∅ :=
          filter_eq_empty_iff.2 fun v _ hv => by simp [regBit] at hv
        rw [h1]
        exact hasGap_of_subsingleton (isWeight_restrictTo hW ∅)
          (fun u v hu _ => absurd (wdeg_restrictTo_of_notMem _ (notMem_empty u)) hu) _
  have hclass : ∀ b, ∃ L : Sym2 (V n) → ℝ,
      (∀ v, ∑ u, L s(v, u) = if regBit o v = b then ρ v - Δ v else 0) ∧
      ∀ x, |L x| ≤ 2 * (j * (2 * e + κ) + 4 * (n : ℝ) ^ (B + 2) * (mJ + κ)) * inner o W b x := by
    intro b
    have hXw := inner_weight (o := o) hW b
    obtain ⟨L, -, hLd, hLb⟩ := diffusion_core (n := n) (B := B + 1) (C₂ := 1) hn1 (by linarith)
      zero_le_one hXw (σ := sgn) (z := fun v => if regBit o v = b then ρ v - Δ v else 0) sgn_eq hσE
      (fun v hv => by
        by_cases h1 : regBit o v = b
        · have := hXlow b v h1; rw [hv] at this; linarith [hd0 v]
        · exact if_neg h1) (hgap b) (fun v hv => by
        have h1 : regBit o v = b := by
          by_contra hne; rw [wdeg_inner_off hW hne] at hv; exact lt_irrefl _ hv
        have h2 := hXlow b v h1
        have h3 := hdlow v
        rw [one_mul]
        calc ∑ u, wdeg (inner o W b) u ≤ ∑ _u : V n, (2 : ℝ) := sum_le_sum fun u _ => hXle b u
          _ = 2 * 2 ^ n := by
              rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast; ring
          _ ≤ Real.exp n * (ν / 2) := hmass
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) (by
        simp only [mul_ite, mul_zero]; rw [← sum_filter]; exact hbal' b) j
    refine ⟨L, hLd, fun x => ?_⟩
    set f₁ : V n → ℝ := normDef o W ρ b with hf₁
    set f₂ : V n → ℝ := normDef o W Δ b with hf₂
    have hfeq : (fun v => sgn v * (if regBit o v = b then ρ v - Δ v else 0) / wdeg (inner o W b) v) =
        fun v => f₁ v - f₂ v := by
      funext v; simp only [hf₁, hf₂, normDef]; split_ifs <;> ring
    have hf₁b : ∀ v, |f₁ v| ≤ 2 * e := fun v => by
      simp only [hf₁, normDef]
      split_ifs with h1
      · have h2 := hXlow b v h1
        have h4 : 0 < wdeg (inner o W b) v := by linarith [hd0 v]
        rw [abs_div, abs_mul, abs_sgn, one_mul, abs_of_pos h4, div_le_iff₀ h4]
        calc |ρ v| ≤ e * d v := hρ v
          _ = 2 * e * (d v / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
      · rw [abs_zero]; linarith
    have hf₂b : ∀ v, |f₂ v| ≤ κ := fun v => by
      simp only [hf₂, normDef]
      split_ifs with h1
      · have h2 := hXlow b v h1
        have h4 : 0 < wdeg (inner o W b) v := by linarith [hd0 v]
        rw [abs_div, abs_mul, abs_sgn, one_mul, abs_of_pos h4, div_le_iff₀ h4]
        exact (hL₁d v).trans (mul_le_mul_of_nonneg_left ((hcrossdeg v).trans h2) hκ0)
      · rw [abs_zero]; exact hκ0
    have hP0 := walkOf_nonneg hXw
    have hP1 := sum_walkOf_le hXw
    have h1 := hLb (fun i => if i < j then 2 * e + κ else mJ + κ) (fun i _ => by split_ifs <;> positivity)
      (fun i hi v => by
        rw [hfeq, iterP_sub]
        refine (abs_sub _ _).trans ?_
        have hb₂ := abs_iterP_le hP0 hP1 hκ0 hf₂b i v
        split_ifs with hij
        · exact add_le_add (abs_iterP_le hP0 hP1 (by linarith) hf₁b i v) hb₂
        · obtain rfl : i = j := by omega
          exact add_le_add (hfar b v) hb₂) x
    have h2 : ∑ i ∈ range j, (if i < j then 2 * e + κ else mJ + κ) = j * (2 * e + κ) := by
      rw [sum_congr rfl fun i hi => if_pos (mem_range.1 hi), sum_const, card_range, nsmul_eq_mul]
    rw [h2, if_neg (lt_irrefl j), show B + 1 + 1 = B + 2 by ring] at h1
    exact h1.trans_eq (by ring)
  choose L₂ hL₂d hL₂ using hclass
  set c₂ : ℝ := 2 * (j * (2 * e + κ) + 4 * (n : ℝ) ^ (B + 2) * (mJ + κ)) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  refine ⟨fun x => L₁ x + (L₂ false x + L₂ true x), fun v => ?_, fun x => ?_⟩
  · rw [sum_add_distrib, sum_add_distrib, hL₂d, hL₂d]
    change Δ v + _ = _
    cases regBit o v <;> simp
  · have h1 : inner o W false x + inner o W true x ≤ W x := by
      induction x using Sym2.ind with
      | h u v =>
        rw [inner_mk hW, inner_mk hW]
        have := hW0 s(u, v)
        cases regBit o u <;> cases regBit o v <;> simp [this]
    calc |L₁ x + (L₂ false x + L₂ true x)| ≤ |L₁ x| + (|L₂ false x| + |L₂ true x|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ κ * W x + (c₂ * inner o W false x + c₂ * inner o W true x) :=
          add_le_add (hL₁ x) (add_le_add (hL₂ false x) (hL₂ true x))
      _ = κ * W x + c₂ * (inner o W false x + inner o W true x) := by ring
      _ ≤ κ * W x + c₂ * W x := by have := mul_le_mul_of_nonneg_left h1 hc₂0; linarith
      _ = (κ + c₂) * W x := by ring

end Combined.Proofs.Mk
