module

public import RuskeySavage.Tools.Choice.Correction
public import RuskeySavage.Tools.Removal
public import RuskeySavage.Crossing.SmallChange
public import RuskeySavage.Grid.OneStep
public import RuskeySavage.Tools.StarNeighbors

@[expose] public section

/-!
# The proposition on added degrees: supplements of degrees on stars

A weight `W` on the free edges receives supplements `t_v ∈ [0, 2]` at dispersed centers. Each `t_v` is spread
over at least `n / 4` allowed neighbors (the lemma on the neighbors of dispersed centers); the quantities received
elsewhere are removed from
`W` by the balance lemma and the diffusion lemma with `j` steps. `stars_correct` is the form used by the opening
lemma: the
allowed edges are all the horizontal free edges.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- Data of the proposition on added degrees for the opening lemma. `ν` is the lower bound of the degrees. -/
structure StarData (a B C ν p : ℝ) (H : ℕ) (M : Finset (Sym2 (V n))) (o : Option (Fin n))
    (W : Sym2 (V n) → ℝ) (t : V n → ℝ) : Prop where
  matching : ∀ v, deg M v ≤ 1
  case : InCase M o
  weight : IsWeight (freeE M) W
  deg_low : ∀ v, ν ≤ wdeg W v
  deg_high : ∀ v, wdeg W v ≤ 2
  floor : ∀ e ∈ freeE M, (n : ℝ) ^ (-B) ≤ W e
  quot : QuotLe W ((n : ℝ) ^ (-a))
  t_nonneg : ∀ v, 0 ≤ t v
  t_le : ∀ v, t v ≤ 2
  centers : ∀ x, (((univ.filter fun v => t v ≠ 0) ∩ ball x H).card : ℝ) ≤ (n : ℝ) ^ C
  balance : ∑ v, sgn v * t v = 0
  region : ∀ s, o = some s →
    |∑ v ∈ region (some s) false, sgn v * t v| ≤ freeDir M s * (n : ℝ) ^ (-p)

/-- Numerical conditions. -/
structure StarNum (a B C ν p : ℝ) (j n : ℕ) : Prop where
  large : 604 ≤ n
  half : 2 * (n : ℝ) ^ (-a) ≤ 1 / 2
  steps : (8 * j * 8) ^ ((j : ℝ) / 2) ≤ (n : ℝ)
  nu_pos : 0 < ν
  mass : 2 * 2 ^ n ≤ Real.exp n * (ν / 2)
  small : 16 * (n : ℝ) ^ (-(7 / 8 : ℝ)) / ν ≤ 1
  cost : (n : ℝ) ^ (B - p) + 2 * (j * (16 * (n : ℝ) ^ (-(7 / 8 : ℝ)) / ν + (n : ℝ) ^ (B - p)) +
    (1 + 3) * (n : ℝ) ^ (B + 1 + 1) *
      ((n : ℝ) ^ (-(B + C + 4)) * 1 * ((n : ℝ) ^ C * n) + (n : ℝ) ^ (B - p))) ≤
    (n : ℝ) ^ (-(1 / 2 : ℝ))

/-- **The proposition on added degrees**, for the horizontal free edges. -/
theorem stars_correct {a B C ν p : ℝ} {H j : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {W : Sym2 (V n) → ℝ} {t : V n → ℝ} (hD : StarData a B C ν p H M o W t)
    (hN : StarNum a B C ν p j n) (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hj : j = ⌊2 * ((B + C + 4) + 1) / a⌋₊ + 1) (hjH : j + 1 ≤ H)
    (hstars : ∃ At : V n → Finset (V n),
      (∀ v ∈ univ.filter (fun v => t v ≠ 0), At v ⊆ ((univ.filter fun i => i ∈ hdirs o ∧
        s(v, fl i v) ∈ freeE M).image fun i => fl i v) ∧ 1 / 2 * (n : ℝ) / 2 ≤ (At v).card) ∧
      ∀ u, (((univ.filter fun v => t v ≠ 0).filter fun v => u ∈ At v).card : ℝ) <
        (n : ℝ) ^ (1 / 8 : ℝ)) :
    ∃ W₁ Z : Sym2 (V n) → ℝ, IsWeight (freeE M) W₁ ∧ IsWeight (freeE M) Z ∧
      (∀ e, |W₁ e - W e| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * W e) ∧ (∀ e, Z e ≤ 16 / n) ∧
      ∀ v, wdeg W₁ v + wdeg Z v = wdeg W v + t v := by
  classical
  have hn1 : 1 ≤ n := by have := hN.large; omega
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast hN.large
  have hn0 : (0 : ℝ) < n := by linarith
  have hν := hN.nu_pos
  obtain ⟨At, hAt, hmult⟩ := hstars
  set S := univ.filter fun v => t v ≠ 0 with hS
  have hσE : ∀ u v, s(u, v) ∈ freeE M → sgn u = -sgn v := fun u v he => sgn_adj (freeE_adj he)
  have hAt4 : ∀ v ∈ S, (n : ℝ) / 4 ≤ (At v).card := fun v hv => by linarith [(hAt v hv).2]
  have hAtE : ∀ v ∈ S, ∀ u ∈ At v, s(v, u) ∈ freeE M ∧ regBit o u = regBit o v := fun v hv u hu => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ((hAt v hv).1 hu)
    obtain ⟨hih, hif⟩ := (mem_filter.1 hi).2
    exact ⟨hif, regBit_fl hih v⟩
  -- the stars
  set φ : V n → V n → ℝ := fun v u => if v ∈ S ∧ u ∈ At v then t v / (At v).card else 0 with hφ
  have hφ0 : ∀ v u, 0 ≤ φ v u := fun v u => by
    simp only [hφ]; split_ifs <;> [exact div_nonneg (hD.t_nonneg v) (Nat.cast_nonneg _); exact le_rfl]
  have hφle : ∀ v u, φ v u ≤ 8 / n := fun v u => by
    simp only [hφ]
    split_ifs with h
    · have h1 := hAt4 v h.1
      rw [div_le_div_iff₀ (by linarith) hn0]
      nlinarith [hD.t_le v, hD.t_nonneg v]
    · positivity
  have hφE : ∀ v u, φ v u ≠ 0 → s(v, u) ∈ freeE M ∧ regBit o u = regBit o v ∧ v ∈ S ∧ u ∈ At v :=
    fun v u h => by
      simp only [hφ] at h
      split_ifs at h with h1
      · exact ⟨(hAtE v h1.1 u h1.2).1, (hAtE v h1.1 u h1.2).2, h1⟩
      · exact absurd rfl h
  let Z : Sym2 (V n) → ℝ := Sym2.lift ⟨fun v u => φ v u + φ u v, fun v u => add_comm _ _⟩
  have hZmk : ∀ v u, Z s(v, u) = φ v u + φ u v := fun _ _ => rfl
  have hZw : IsWeight (freeE M) Z := by
    refine ⟨fun e => ?_, fun e he => ?_⟩
    · induction e using Sym2.ind with | h v u => rw [hZmk]; exact add_nonneg (hφ0 _ _) (hφ0 _ _)
    · induction e using Sym2.ind with
      | h v u =>
        have h1 : φ v u = 0 := by by_contra hne; exact he (hφE v u hne).1
        have h2 : φ u v = 0 := by
          by_contra hne; exact he (by rw [Sym2.eq_swap]; exact (hφE u v hne).1)
        rw [hZmk, h1, h2, add_zero]
  have hZle : ∀ e, Z e ≤ 16 / n := fun e => by
    induction e using Sym2.ind with
    | h v u =>
      rw [hZmk]
      calc _ ≤ 8 / (n : ℝ) + 8 / n := add_le_add (hφle _ _) (hφle _ _)
        _ = _ := by ring
  have hφsum : ∀ v, ∑ u, φ v u = t v := fun v => by
    by_cases hv : v ∈ S
    · have h1 : ∀ u, φ v u = if u ∈ At v then t v / (At v).card else 0 := fun u => by
        simp only [hφ, hv, true_and]
      simp only [h1]
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      have h2 : ((At v).card : ℝ) ≠ 0 := by have := hAt4 v hv; exact ne_of_gt (by linarith)
      field_simp
    · have h1 : t v = 0 := by by_contra hne; exact hv (mem_filter.2 ⟨mem_univ _, hne⟩)
      rw [h1]; exact sum_eq_zero fun u _ => by simp only [hφ, hv, false_and, if_false]
  -- quantities received
  set r : V n → ℝ := fun v => ∑ u, φ u v with hr
  have hZd : ∀ v, wdeg Z v = t v + r v := fun v => by
    unfold wdeg; simp only [hZmk]; rw [sum_add_distrib, hφsum]
  have hr0 : ∀ v, 0 ≤ r v := fun v => sum_nonneg fun u _ => hφ0 u v
  have h78 : (n : ℝ) ^ (1 / 8 : ℝ) * (8 / n) = 8 * (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
    have : (n : ℝ) ^ (-(7 / 8 : ℝ)) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; norm_num
    rw [this]; ring
  have hrle : ∀ v, r v ≤ 8 * (n : ℝ) ^ (-(7 / 8 : ℝ)) := fun v => by
    rw [← h78]
    calc r v ≤ ∑ u, (if u ∈ S.filter (fun x => v ∈ At x) then 8 / (n : ℝ) else 0) := by
          refine sum_le_sum fun u _ => ?_
          by_cases h : φ u v = 0
          · rw [h]; split_ifs <;> positivity
          · obtain ⟨-, -, h1, h2⟩ := hφE u v h
            rw [if_pos (mem_filter.2 ⟨h1, h2⟩)]; exact hφle u v
      _ = (S.filter fun x => v ∈ At x).card * (8 / (n : ℝ)) := by
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmult v).le (by positivity)
  have hrsupp : ∀ v, r v ≠ 0 → ∃ x ∈ S, v ∈ At x := fun v hv => by
    obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero hv
    exact ⟨u, (hφE u v hu).2.2⟩
  -- classes
  set lab : V n → Unit × Bool := fun v => ((), regBit o v) with hlab
  have hlabv : ∀ v b, lab v = ((), b) ↔ regBit o v = b := fun v b => by
    simp only [hlab, Prod.mk.injEq, true_and]
  set d := wdeg W with hd
  have hd0 : ∀ v, 0 < d v := fun v => hν.trans_le (hD.deg_low v)
  have hW0 := hD.weight.nonneg
  have hcrossdeg : ∀ v, crossDeg W lab v ≤ d v / 2 := by
    intro v
    unfold crossDeg
    cases ho : o with
    | none =>
      have : (univ.filter fun u => lab u ≠ lab v) = ∅ := filter_eq_empty_iff.2 fun u _ h =>
        h (by simp only [hlab, ho]; rfl)
      rw [this, sum_empty]; linarith [hd0 v]
    | some s =>
      have h1 : ∑ u ∈ univ.filter (fun u => lab u ≠ lab v), W s(v, u) ≤ W s(v, fl s v) := by
        calc _ ≤ ∑ u, (if u = fl s v then W s(v, u) else 0) := by
              rw [sum_filter]
              refine sum_le_sum fun u _ => ?_
              by_cases hne : W s(v, u) = 0
              · rw [hne]; split_ifs <;> exact le_rfl
              · by_cases h2 : lab u ≠ lab v
                · obtain ⟨i, hi⟩ := adj_iff_flip.1 (freeE_adj (hD.weight.mem_of_ne hne))
                  have hi' : u = fl i v := hi
                  have : i = s := by
                    by_contra h3
                    refine h2 ?_
                    simp only [hlab, ho, regBit]
                    rw [hi', fl_other (Ne.symm h3)]
                  rw [if_pos h2, if_pos (by rw [hi', this])]
                · rw [if_neg h2]; split_ifs <;> [exact hW0 _; exact le_rfl]
          _ = W s(v, fl s v) := by rw [sum_ite_eq', if_pos (mem_univ _)]
      have h2 := hD.quot v (fl s v)
      have h3 := hD.deg_high (fl s v)
      have h5 : (n : ℝ) ^ (-a) * (d v * wdeg W (fl s v)) ≤ (2 * (n : ℝ) ^ (-a)) * d v := by
        have := mul_le_mul_of_nonneg_left h3
          (mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ (-a) by positivity) (hd0 v).le)
        calc _ = (n : ℝ) ^ (-a) * d v * wdeg W (fl s v) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have h6 := mul_le_mul_of_nonneg_right hN.half (hd0 v).le
      linarith
  have hhor : ∀ v, d v / 2 ≤ ∑ u ∈ univ.filter (fun u => lab u = lab v), W s(v, u) := fun v => by
    have h1 := sum_filter_add_sum_filter_not univ (fun u => lab u = lab v) fun u => W s(v, u)
    have h2 := hcrossdeg v
    unfold crossDeg at h2
    have h3 : ∑ u, W s(v, u) = d v := rfl
    rw [h3] at h1
    linarith [hd0 v]
  -- the defect `ρ = - r` and its balances
  set ρ : V n → ℝ := fun v => -r v with hρ
  have hZoff : ∀ e ∉ freeE M, Z e = 0 := hZw.off
  have hZin : ∀ b, ∀ v, regBit o v = b → ∀ u, regBit o u ≠ b → Z s(v, u) = 0 := fun b v hv u hu => by
    have h1 : φ v u = 0 := by
      by_contra hne; exact hu ((hφE v u hne).2.1.trans hv)
    have h2 : φ u v = 0 := by
      by_contra hne; exact hu ((hφE u v hne).2.1.symm.trans hv)
    rw [hZmk, h1, h2, add_zero]
  have hbalb : ∀ b, ∑ v ∈ univ.filter (fun v => lab v = ((), b)), sgn v * ρ v =
      ∑ v ∈ univ.filter (fun v => lab v = ((), b)), sgn v * t v := fun b => by
    have h1 := sum_signed_inner hZoff hσE (univ.filter fun v => lab v = ((), b))
    have h2 : ∀ v ∈ univ.filter (fun v => lab v = ((), b)),
        sgn v * ∑ u ∈ univ.filter (fun u => lab u = ((), b)), Z s(v, u) =
          sgn v * t v - sgn v * ρ v := fun v hv => by
      have h3 : ∑ u ∈ univ.filter (fun u => lab u = ((), b)), Z s(v, u) = wdeg Z v :=
        sum_subset (subset_univ _) fun u _ hu => hZin b v ((hlabv v b).1 (mem_filter.1 hv).2) u
          fun h => hu (mem_filter.2 ⟨mem_univ _, (hlabv u b).2 h⟩)
      rw [h3, hZd]; simp only [hρ]; ring
    rw [sum_congr rfl h2, sum_sub_distrib] at h1
    linarith
  set β : ℝ := ∑ v ∈ univ.filter (fun v => lab v = ((), false)), sgn v * ρ v with hβ
  set κ : ℝ := (n : ℝ) ^ (B - p) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hcm0 : 0 ≤ crossMass W lab () := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hW0 _
  have hβb : |β| ≤ κ * crossMass W lab () := by
    rw [hβ, hbalb]
    cases ho : o with
    | none =>
      have h1 : (univ.filter fun v => lab v = ((), false)) = univ :=
        filter_true_of_mem fun v _ => by rw [hlabv, ho]; rfl
      rw [h1, hD.balance, abs_zero]; exact mul_nonneg hκ0 hcm0
    | some s =>
      have h1 : ∀ b, (univ.filter fun v => lab v = ((), b)) = region (some s) b := fun b => by
        ext v; rw [mem_filter, hlabv, ho, mem_region_some]; simp [regBit]
      rw [h1]
      refine (hD.region s ho).trans ?_
      -- each vertical free edge weighs at least `n^{-B}`
      have h2 : (freeDir M s : ℝ) * (n : ℝ) ^ (-B) ≤ crossMass W lab () := by
        unfold crossMass
        rw [h1, h1, ← sum_product']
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
              sum_le_sum fun q hq => hD.floor _ (mem_filter.1 hq).2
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
  obtain ⟨L₁, hL₁, hL₁d, hL₁b⟩ := cross_correction hD.weight sgn_eq hσE (lab := lab)
    (fun _ _ _ => rfl) (fun _ => β) θ hθeq hθb
  set Δ : V n → ℝ := fun v => ∑ u, L₁ s(v, u) with hΔ
  -- balance of `ρ - Δ` on every class
  have htotal : ∑ v ∈ univ.filter (fun v => lab v = ((), false)), sgn v * ρ v +
      ∑ v ∈ univ.filter (fun v => lab v = ((), true)), sgn v * ρ v = 0 := by
    rw [hbalb, hbalb, ← hD.balance, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [hlabv]
    cases regBit o v <;> simp
  have hbal' : ∀ l, ∑ v ∈ univ.filter (fun v => lab v = l), sgn v * (ρ v - Δ v) = 0 := by
    rintro ⟨⟨⟩, b⟩
    simp only [mul_sub, sum_sub_distrib]
    cases b
    · rw [(hL₁b ()).1, sub_eq_zero]
    · rw [(hL₁b ()).2]; linarith
  -- correction inside each class
  set X : Unit × Bool → Sym2 (V n) → ℝ := fun l =>
    restrictTo W (univ.filter fun v => lab v = l) with hX
  have hXw : ∀ l, IsWeight (freeE M) (X l) := fun l => isWeight_restrictTo hD.weight _
  have hXd : ∀ l v, wdeg (X l) v =
      if lab v = l then ∑ u ∈ univ.filter (fun u => lab u = lab v), W s(v, u) else 0 := fun l v => by
    unfold wdeg
    simp only [hX, restrictTo_mk, mem_filter, mem_univ, true_and]
    by_cases hv : lab v = l
    · rw [if_pos hv, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : lab u = lab v
      · rw [if_pos hu, if_pos ⟨hv, hu.trans hv⟩]
      · rw [if_neg hu, if_neg fun h => hu (h.2.trans hv.symm)]
    · rw [if_neg hv]; exact sum_eq_zero fun u _ => if_neg fun h => hv h.1
  have hXle : ∀ l v, wdeg (X l) v ≤ 2 := fun l v => by
    rw [hXd]; split_ifs
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => hW0 _).trans
        (hD.deg_high v)
    · norm_num
  have hXlow : ∀ l v, lab v = l → d v / 2 ≤ wdeg (X l) v := fun l v hv => by
    rw [hXd, if_pos hv]; exact hhor v
  have hXzero : ∀ l v, lab v ≠ l → wdeg (X l) v = 0 := fun l v hv => by rw [hXd, if_neg hv]
  have hgap : ∀ l, HasGap (X l) ((n : ℝ) ^ (-(B + 1))) := by
    rintro ⟨⟨⟩, b⟩
    have hreg : ∀ i, HasGap (restrictTo W (region o i)) ((n : ℝ) ^ (-(B + 1))) := fun i => by
      have h1 := gap_region hn1 hD.matching hD.case i hD.weight (B := B)
        (fun e he _ => hD.floor e (mem_filter.1 he).1) (K := 2) fun v => by
          refine le_trans (sum_le_sum fun u _ => ?_) (hD.deg_high v)
          rw [restrictTo_mk]; split_ifs <;> [exact le_rfl; exact hW0 _]
      refine h1.mono ?_ (isWeight_restrictTo hD.weight _).wdeg_nonneg
      have h2 : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
      rw [h2, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
    simp only [hX]
    cases ho : o with
    | some s =>
      have h1 : (univ.filter fun v => lab v = ((), b)) = region (some s) b := by
        ext v; rw [mem_filter, hlabv, ho, mem_region_some]; simp [regBit]
      rw [h1, ← ho]; exact hreg b
    | none =>
      cases b
      · have h1 : (univ.filter fun v => lab v = ((), false)) = region none false := by
          ext v; rw [mem_filter, hlabv, ho, region_none]; simp [regBit]
        rw [h1, ← ho]; exact hreg false
      · have h1 : (univ.filter fun v => lab v = ((), true)) = ∅ :=
          filter_eq_empty_iff.2 fun v _ hv => by rw [hlabv, ho] at hv; simp [regBit] at hv
        rw [h1]
        exact hasGap_of_subsingleton (isWeight_restrictTo hD.weight ∅)
          (fun u v hu _ => absurd (wdeg_restrictTo_of_notMem _ (notMem_empty u)) hu) _
  set e₁ : ℝ := 16 * (n : ℝ) ^ (-(7 / 8 : ℝ)) / ν with he₁
  have he₁0 : 0 ≤ e₁ := by positivity
  set mJ : ℝ := (n : ℝ) ^ (-(B + C + 4)) * 1 * ((n : ℝ) ^ C * n) + κ with hmJ
  have hmJ0 : 0 ≤ mJ := by positivity
  have hclass : ∀ l, ∃ L : Sym2 (V n) → ℝ,
      (∀ v, ∑ u, L s(v, u) = if lab v = l then ρ v - Δ v else 0) ∧
      ∀ e, |L e| ≤ 2 * (j * (e₁ + κ) + (1 + 3) * (n : ℝ) ^ (B + 1 + 1) * mJ) * X l e := by
    intro l
    obtain ⟨L, -, hLd, hLb⟩ := diffusion_core (n := n) (B := B + 1) (C₂ := 1) hn1 (by linarith)
      zero_le_one (hXw l) (σ := sgn) (z := fun v => if lab v = l then ρ v - Δ v else 0) sgn_eq hσE
      (fun v hv => by
        by_cases h1 : lab v = l
        · have := hXlow l v h1; rw [hv] at this; linarith [hd0 v]
        · exact if_neg h1) (hgap l) (fun v hv => by
        have h1 : lab v = l := by
          by_contra hne; rw [hXzero l v hne] at hv; exact lt_irrefl _ hv
        have h2 := hXlow l v h1
        have h3 := hD.deg_low v
        rw [one_mul]
        calc ∑ u, wdeg (X l) u ≤ ∑ _u : V n, (2 : ℝ) := sum_le_sum fun u _ => hXle l u
          _ = 2 * 2 ^ n := by
              rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast; ring
          _ ≤ Real.exp n * (ν / 2) := hN.mass
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) (by
        simp only [mul_ite, mul_zero]; rw [← sum_filter]; exact hbal' l) j
    refine ⟨L, hLd, fun e => ?_⟩
    -- `f = f₁ - f₂`: received quantities, and crossing correction
    set f₁ : V n → ℝ := fun v => if lab v = l then sgn v * ρ v / wdeg (X l) v else 0 with hf₁
    set f₂ : V n → ℝ := fun v => if lab v = l then sgn v * Δ v / wdeg (X l) v else 0 with hf₂
    have hfeq : (fun v => sgn v * (if lab v = l then ρ v - Δ v else 0) / wdeg (X l) v) =
        fun v => f₁ v - f₂ v := by
      funext v; simp only [hf₁, hf₂]; split_ifs <;> ring
    have hsabs : ∀ v : V n, |sgn v| = 1 := fun v => by
      rcases sgn_eq v with h | h <;> rw [h] <;> norm_num
    have hf₁b : ∀ v, |f₁ v| ≤ e₁ := fun v => by
      simp only [hf₁]
      split_ifs with h1
      · have h2 := hXlow l v h1
        have h3 := hD.deg_low v
        have h4 : 0 < wdeg (X l) v := by linarith [hd0 v]
        rw [abs_div, abs_mul, hsabs, one_mul, abs_of_pos h4, div_le_iff₀ h4]
        simp only [hρ]
        rw [abs_neg, abs_of_nonneg (hr0 v)]
        calc r v ≤ 8 * (n : ℝ) ^ (-(7 / 8 : ℝ)) := hrle v
          _ = e₁ * (ν / 2) := by rw [he₁]; field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) he₁0
      · rw [abs_zero]; exact he₁0
    have hf₂b : ∀ v, |f₂ v| ≤ κ := fun v => by
      simp only [hf₂]
      split_ifs with h1
      · have h2 := hXlow l v h1
        have h4 : 0 < wdeg (X l) v := by linarith [hd0 v]
        rw [abs_div, abs_mul, hsabs, one_mul, abs_of_pos h4, div_le_iff₀ h4]
        exact (hL₁d v).trans (mul_le_mul_of_nonneg_left ((hcrossdeg v).trans h2) hκ0)
      · rw [abs_zero]; exact hκ0
    have hP0 := walkOf_nonneg (hXw l)
    have hP1 := sum_walkOf_le (hXw l)
    have hadj : ∀ u v, walkOf (X l) u v ≠ 0 → (Q n).Adj u v := fun u v huv =>
      freeE_adj ((hXw l).mem_of_ne fun h0 => huv (by unfold walkOf; rw [h0, zero_div]))
    -- after `j` steps
    have hfar : ∀ v, |iterP (walkOf (X l)) j f₁ v| ≤
        (n : ℝ) ^ (-(B + C + 4)) * 1 * ((n : ℝ) ^ C * n) := fun v => by
      set N := (S ∩ ball v H).biUnion At with hNdef
      have hNc : (N.card : ℝ) ≤ (n : ℝ) ^ C * n := by
        calc (N.card : ℝ) ≤ ∑ x ∈ S ∩ ball v H, ((At x).card : ℝ) := by
              exact_mod_cast card_biUnion_le
          _ ≤ ∑ _x ∈ S ∩ ball v H, (n : ℝ) := sum_le_sum fun x hx => by
              have h1 : (At x).card ≤ n := by
                refine (card_le_card (hAt x (mem_inter.1 hx).1).1).trans (card_image_le.trans ?_)
                exact (card_le_univ _).trans_eq (Fintype.card_fin n)
              exact_mod_cast h1
          _ = (S ∩ ball v H).card * (n : ℝ) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hD.centers v) hn0.le
      refine (abs_iterP_sparse_le hP0 (m := (n : ℝ) ^ (-(B + C + 4))) (c := 1) (fun w => ?_)
        (fun w => (hf₁b w).trans hN.small) N fun w hw hKw => ?_).trans ?_
      · have := dispersion_explicit (n := n) (pos := fun v : V n => v) (P := walkOf (X l)) (c₀ := 8)
          ha (show 0 < B + C + 4 by linarith) (by norm_num) hj hN.steps hP0 hP1 hadj (fun u x => by
            rw [filter_eq' univ x, if_pos (mem_univ x), sum_singleton]
            unfold walkOf
            by_cases h1 : lab u = l
            · have h2 := hXlow l u h1
              have h4 : 0 < wdeg (X l) u := by linarith [hd0 u]
              rw [div_le_iff₀ h4]
              have h5 : X l s(u, x) ≤ W s(u, x) := by
                simp only [hX, restrictTo_mk]; split_ifs <;> [exact le_rfl; exact hW0 _]
              have h6 := hD.quot u x
              have h7 := hD.deg_high x
              have h8 : (0 : ℝ) ≤ (n : ℝ) ^ (-a) := by positivity
              calc X l s(u, x) ≤ (n : ℝ) ^ (-a) * (d u * wdeg W x) := h5.trans h6
                _ ≤ (n : ℝ) ^ (-a) * (d u * 2) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (hd0 u).le) h8
                _ = 4 * (n : ℝ) ^ (-a) * (d u / 2) := by ring
                _ ≤ 8 * (n : ℝ) ^ (-a) * (d u / 2) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by linarith [hd0 u]); linarith
                _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
            · rw [hXzero l u h1, div_zero]; positivity) le_rfl v w
        convert this
      · obtain ⟨q, hq⟩ := exists_walk_of_iterP hadj w j v hKw
        have h1 := (hammingDist_le_length q).trans hq.le
        have h2 : r w ≠ 0 := fun h0 => hw (by
          simp only [hf₁, hρ]; rw [h0]; simp)
        obtain ⟨x, hx, hwx⟩ := hrsupp w h2
        refine mem_biUnion.2 ⟨x, mem_inter.2 ⟨hx, mem_filter.2 ⟨mem_univ _, ?_⟩⟩, hwx⟩
        have h3 : hammingDist w x = 1 := by
          rw [hammingDist_comm]; exact freeE_adj (hAtE x hx w hwx).1
        have h4 := hammingDist_triangle v w x
        omega
      · exact mul_le_mul_of_nonneg_left hNc (by positivity)
    have h1 := hLb (fun i => if i < j then e₁ + κ else mJ) (fun i _ => by split_ifs <;> positivity)
      (fun i hi v => by
        rw [hfeq, iterP_sub]
        refine (abs_sub _ _).trans ?_
        have hb₂ := abs_iterP_le hP0 hP1 hκ0 hf₂b i v
        split_ifs with hij
        · exact add_le_add (abs_iterP_le hP0 hP1 he₁0 hf₁b i v) hb₂
        · obtain rfl : i = j := by omega
          exact add_le_add (hfar v) hb₂) e
    have h2 : ∑ i ∈ range j, (if i < j then e₁ + κ else mJ) = j * (e₁ + κ) := by
      rw [sum_congr rfl fun i hi => if_pos (mem_range.1 hi), sum_const, card_range, nsmul_eq_mul]
    rw [h2, if_neg (lt_irrefl j)] at h1
    exact h1.trans_eq (by ring)
  choose L₂ hL₂d hL₂ using hclass
  -- total correction
  set η : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hη
  set c₂ : ℝ := 2 * (j * (e₁ + κ) + (1 + 3) * (n : ℝ) ^ (B + 1 + 1) * mJ) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hcost : κ + c₂ ≤ η := hN.cost
  set L : Sym2 (V n) → ℝ := fun e => L₁ e + ∑ l, L₂ l e with hL
  have hLe : ∀ e, |L e| ≤ η * W e := fun e => by
    have h1 : ∑ l, X l e ≤ W e := by
      induction e using Sym2.ind with
      | h u v =>
        simp only [hX, restrictTo_mk, mem_filter, mem_univ, true_and]
        by_cases huv : lab u = lab v
        · rw [sum_eq_single (lab u) (fun l _ hl => if_neg fun h => hl h.1.symm)
            fun h => absurd (mem_univ _) h, if_pos ⟨rfl, huv.symm⟩]
        · rw [sum_eq_zero fun l _ => if_neg fun h => huv (h.1.trans h.2.symm)]
          exact hW0 _
    calc |L e| ≤ |L₁ e| + ∑ l, |L₂ l e| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
      _ ≤ κ * W e + ∑ l, c₂ * X l e := add_le_add (hL₁ e) (sum_le_sum fun l _ => hL₂ l e)
      _ = κ * W e + c₂ * ∑ l, X l e := by rw [mul_sum]
      _ ≤ κ * W e + c₂ * W e := by have := mul_le_mul_of_nonneg_left h1 hc₂0; linarith
      _ = (κ + c₂) * W e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcost (hW0 e)
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  refine ⟨fun e => W e + L e, Z, ⟨fun e => ?_, fun e he => ?_⟩, hZw, fun e => ?_, hZle, fun v => ?_⟩
  · have h1 := (abs_le.1 (hLe e)).1
    have h2 := mul_le_mul_of_nonneg_right hη1 (hW0 e)
    linarith
  · have h1 := hLe e
    rw [hD.weight.off e he, mul_zero] at h1
    change W e + L e = 0
    rw [hD.weight.off e he, abs_nonpos_iff.1 h1, add_zero]
  · change |W e + L e - W e| ≤ _
    rw [add_sub_cancel_left]; exact hLe e
  · have h1 : wdeg (fun e => W e + L e) v = d v + ρ v := by
      unfold wdeg
      rw [sum_add_distrib]
      simp only [hL]
      rw [sum_add_distrib, sum_comm]
      simp only [hL₂d]
      rw [sum_ite_eq, if_pos (mem_univ _)]
      change d v + (Δ v + (ρ v - Δ v)) = _
      ring
    rw [h1, hZd]; simp only [hρ]; ring

end Combined.Proofs
