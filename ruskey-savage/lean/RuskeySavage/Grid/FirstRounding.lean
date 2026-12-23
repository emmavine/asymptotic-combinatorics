module

public import RuskeySavage.Grid.OneStep
public import RuskeySavage.Tools.Rounding

@[expose] public section

/-!
# The grid theorem: the first rounding

`x = f / w` is rounded to a fine mesh `h₀` by the rounding lemma, then `Y` is corrected for the new demands
by the balance lemma and the diffusion lemma (`final_correction`). The variation of `x` on a crossing edge is at most
`h₀ n^B Y`, so the number of crossing edges plays no role here.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- Numerical cost of the first correction. -/
lemma start_cost {A B ε h₀ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 604 ≤ n) (hε : (n : ℝ) ^ (-A) ≤ ε)
    (hh₀ : h₀ ≤ (n : ℝ) ^ (-(3 * B + A + 6))) :
    h₀ * (n : ℝ) ^ B + 8 * (n : ℝ) ^ (B + 1 + 1) * (4 * h₀ / (2 * ε) + 8 * (h₀ * (n : ℝ) ^ B)) ≤
      (n : ℝ) ^ (-(2 : ℝ)) := by
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hε0 : 0 < ε := (Real.rpow_pos_of_pos hn0 _).trans_le hε
  set y := (n : ℝ) ^ (-(4 : ℝ)) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hn0 _
  have hle : ∀ q : ℝ, q ≤ -4 → (n : ℝ) ^ q ≤ y := fun q hq =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) hq
  have h1 : h₀ * (n : ℝ) ^ B ≤ y := by
    calc _ ≤ (n : ℝ) ^ (-(3 * B + A + 6)) * (n : ℝ) ^ B := mul_le_mul_of_nonneg_right hh₀ (by positivity)
      _ = (n : ℝ) ^ (-(3 * B + A + 6) + B) := by rw [← Real.rpow_add hn0]
      _ ≤ y := hle _ (by linarith)
  have h2 : (n : ℝ) ^ (B + 1 + 1) * (h₀ / ε) ≤ y := by
    have h3 : h₀ / ε ≤ (n : ℝ) ^ (-(3 * B + A + 6)) * (n : ℝ) ^ A := by
      rw [div_le_iff₀ hε0]
      have h4 : 1 ≤ (n : ℝ) ^ A * ε := by
        calc (1 : ℝ) = (n : ℝ) ^ A * (n : ℝ) ^ (-A) := by
              rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left hε (by positivity)
      calc h₀ ≤ (n : ℝ) ^ (-(3 * B + A + 6)) := hh₀
        _ ≤ (n : ℝ) ^ (-(3 * B + A + 6)) * ((n : ℝ) ^ A * ε) :=
            le_mul_of_one_le_right (by positivity) h4
        _ = _ := by ring
    calc _ ≤ (n : ℝ) ^ (B + 1 + 1) * ((n : ℝ) ^ (-(3 * B + A + 6)) * (n : ℝ) ^ A) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (n : ℝ) ^ (B + 1 + 1 + (-(3 * B + A + 6) + A)) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      _ ≤ y := hle _ (by linarith)
  have h3 : (n : ℝ) ^ (B + 1 + 1) * (h₀ * (n : ℝ) ^ B) ≤ y := by
    calc _ ≤ (n : ℝ) ^ (B + 1 + 1) * ((n : ℝ) ^ (-(3 * B + A + 6)) * (n : ℝ) ^ B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh₀ (by positivity)) (by positivity)
      _ = (n : ℝ) ^ (B + 1 + 1 + (-(3 * B + A + 6) + B)) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      _ ≤ y := hle _ (by linarith)
  have h4 : 81 * y ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
    have h5 : (n : ℝ) ^ (-(2 : ℝ)) = y * (n : ℝ) ^ (2 : ℝ) := by
      rw [hy, ← Real.rpow_add hn0]; congr 1; ring
    have h6 : (81 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
      have : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 2
      rw [this]; nlinarith
    rw [h5]; nlinarith
  calc _ = h₀ * (n : ℝ) ^ B + 16 * ((n : ℝ) ^ (B + 1 + 1) * (h₀ / ε)) +
        64 * ((n : ℝ) ^ (B + 1 + 1) * (h₀ * (n : ℝ) ^ B)) := by field_simp; ring
    _ ≤ 81 * y := by linarith
    _ ≤ _ := h4

/-- **First rounding** of the grid theorem. -/
theorem grid_start {a A B ε q h₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {f Y : Sym2 (V n) → ℝ} {S : Finset (V n)} (hD : GridData a A B ε q M o f Y S) (hn : 604 ≤ n)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 2 * (n : ℝ) ^ (-a) ≤ 1 / 2)
    (hmass : 8 * 2 ^ n ≤ Real.exp n * (n : ℝ) ^ (-A)) (hh : 0 < h₀)
    (hh₀ : h₀ ≤ (n : ℝ) ^ (-(3 * B + A + 6))) (hcg : ∀ v, ∃ k : ℕ, gcap M S q v = k * h₀) :
    ∃ x W : Sym2 (V n) → ℝ, GridState ε q M f Y S h₀ (1 / 2) (1 + 8 * (n : ℝ) ^ (-(2 : ℝ))) x W := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hε := hD.eps_pos
  have hε1 := hD.eps_lt
  set w : ℝ := 1 - ε with hw
  have hw0 : 0 < w := by linarith
  have hσE : ∀ u v, s(u, v) ∈ freeE M → sgn u = -sgn v := fun u v he => sgn_adj (freeE_adj he)
  have hr0 : ∀ v, 0 < wdeg Y v := fun v => by linarith [hD.low v]
  have hr2 := Ydeg_le hD
  have hY0 := hD.Y_weight.nonneg
  -- rounding of `f / w`
  set x₀ : Sym2 (V n) → ℝ := fun e => f e / w with hx₀
  have hx₀w : IsWeight (freeE M) x₀ :=
    ⟨fun e => div_nonneg (hD.f_weight.nonneg e) hw0.le, fun e he => by
      simp only [hx₀]; rw [hD.f_weight.off e he, zero_div]⟩
  obtain ⟨x, hxw, hxe, hxd⟩ := Combined.Flow.toolRounding (V n) inferInstance inferInstance (freeE M)
    IsEvenV x₀ h₀ (fun u v he => CubeParity.even_of_adj (freeE_adj he).symm) hx₀w hh
  have hx₀d : ∀ v, w * wdeg x₀ v = wdeg f v := fun v => by
    unfold wdeg; rw [mul_sum]
    exact sum_congr rfl fun u _ => by simp only [hx₀]; field_simp
  have hx₀cap : ∀ v, wdeg x₀ v ≤ gcap M S q v := fun v => by
    have h1 := hx₀d v
    refine le_of_mul_le_mul_left ?_ hw0
    rw [h1]
    unfold gcap
    by_cases hS : v ∈ S
    · rw [if_pos hS]; exact (hD.special v hS).2
    · rw [if_neg hS]
      by_cases hv : v ∈ holes M
      · rw [if_pos hv]; exact hD.holes_le v hv
      · rw [if_neg hv]
        have h2 := hD.total v
        rw [bdem_covered hD hv] at h2
        linarith [hD.low v]
  have hxgrid : ∀ e, ∃ k : ℕ, x e = k * h₀ := fun e => by
    obtain ⟨⟨j, hj⟩, -, -⟩ := hxe e
    have h1 : 0 ≤ j := by
      by_contra hneg
      have h2 : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      have h3 := hxw.nonneg e
      rw [hj] at h3; nlinarith
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    exact ⟨k, by rw [hj]; simp⟩
  have hxcap : ∀ v, wdeg x v ≤ gcap M S q v := fun v => by
    choose k hk using hxgrid
    obtain ⟨m, hm⟩ := hcg v
    have h1 : wdeg x v = ((∑ u, k s(v, u) : ℕ) : ℝ) * h₀ := by
      unfold wdeg; push_cast; rw [sum_mul]; exact sum_congr rfl fun u _ => hk _
    have h2 := (abs_lt.1 (hxd v).1).2
    have h3 := hx₀cap v
    rw [hm] at h3 ⊢
    rw [h1] at h2 ⊢
    have h4 : ((∑ u, k s(v, u) : ℕ) : ℝ) < m + 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hh.le
      linarith
    have h5 : (∑ u, k s(v, u)) ≤ m := by
      have : (∑ u, k s(v, u)) < m + 1 := by exact_mod_cast h4
      omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) hh.le
  have hxsupp : ∀ e, f e = 0 → x e = 0 := fun e he => by
    have h1 : x₀ e = 0 := by simp only [hx₀]; rw [he, zero_div]
    rw [(hxe e).2.2 ⟨0, by rw [h1]; simp⟩, h1]
  -- the defect
  set ρ : V n → ℝ := fun v => bdem M v - w * wdeg x v - wdeg Y v with hρ
  have hρeq : ∀ v, ρ v = w * (wdeg x₀ v - wdeg x v) := fun v => by
    simp only [hρ]; rw [← hD.total v, ← hx₀d v]; ring
  have hρb : ∀ v, |ρ v| ≤ h₀ := fun v => by
    rw [hρeq, abs_mul, abs_of_pos hw0, abs_sub_comm]
    have h1 := (hxd v).1.le
    have h2 := abs_nonneg (wdeg x v - wdeg x₀ v)
    nlinarith
  set T : Sym2 (V n) → ℝ := fun e => w * (x₀ e - x e) with hT
  have hTd : ∀ v, ρ v = ∑ u, T s(v, u) := fun v => by
    rw [hρeq]; simp only [hT]; rw [← mul_sum, sum_sub_distrib]; rfl
  have hToff : ∀ e ∉ freeE M, T e = 0 := fun e he => by
    simp only [hT]; rw [hx₀w.off e he, hxw.off e he]; ring
  set κ : ℝ := h₀ * (n : ℝ) ^ B with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hTb : ∀ e, |T e| ≤ κ * Y e := fun e => by
    by_cases he : e ∈ freeE M
    · have h1 := (hxe e).2.1.le
      have h2 := hD.floor e he
      have h3 : (n : ℝ) ^ B * (n : ℝ) ^ (-B) = 1 := by
        rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
      simp only [hT]
      rw [abs_mul, abs_of_pos hw0, abs_sub_comm]
      calc w * |x e - x₀ e| ≤ 1 * h₀ := mul_le_mul (by linarith) h1 (abs_nonneg _) zero_le_one
        _ = h₀ * ((n : ℝ) ^ B * (n : ℝ) ^ (-B)) := by rw [h3]; ring
        _ = κ * (n : ℝ) ^ (-B) := by rw [hκ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hκ0
    · rw [hToff e he, abs_zero]; exact mul_nonneg hκ0 (hY0 e)
  -- classes: one graph, the regions of `o`
  set lab : V n → Unit × Bool := fun v => ((), regBit o v) with hlab
  have hlabv : ∀ v b, lab v = ((), b) ↔ regBit o v = b := fun v b => by
    simp only [hlab, Prod.mk.injEq, true_and]
  have hcrossdeg : ∀ v, ∑ u ∈ univ.filter (fun u => lab u ≠ lab v), Y s(v, u) ≤ wdeg Y v / 2 := by
    intro v
    cases ho : o with
    | none =>
      have : (univ.filter fun u => lab u ≠ lab v) = ∅ := filter_eq_empty_iff.2 fun u _ h =>
        h (by simp only [hlab, ho]; rfl)
      rw [this, sum_empty]; linarith [hr0 v]
    | some s =>
      have h1 : ∑ u ∈ univ.filter (fun u => lab u ≠ lab v), Y s(v, u) ≤ Y s(v, fl s v) := by
        calc _ ≤ ∑ u, (if u = fl s v then Y s(v, u) else 0) := by
              rw [sum_filter]
              refine sum_le_sum fun u _ => ?_
              by_cases hne : Y s(v, u) = 0
              · rw [hne]; split_ifs <;> exact le_rfl
              · by_cases h2 : lab u ≠ lab v
                · obtain ⟨i, hi⟩ := adj_iff_flip.1 (freeE_adj (hD.Y_weight.mem_of_ne hne))
                  have hi' : u = fl i v := hi
                  have : i = s := by
                    by_contra h3
                    refine h2 ?_
                    simp only [hlab, ho, regBit]
                    rw [hi', fl_other (Ne.symm h3)]
                  rw [if_pos h2, if_pos (by rw [hi', this])]
                · rw [if_neg h2]; split_ifs <;> [exact hY0 _; exact le_rfl]
          _ = Y s(v, fl s v) := by rw [sum_ite_eq', if_pos (mem_univ _)]
      have h2 := hD.quot v (fl s v)
      have h3 := hr2 (fl s v)
      have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (-a) := by positivity
      have h5 : (n : ℝ) ^ (-a) * (wdeg Y v * wdeg Y (fl s v)) ≤ (2 * (n : ℝ) ^ (-a)) * wdeg Y v := by
        have := mul_le_mul_of_nonneg_left h3 (mul_nonneg h4 (hr0 v).le)
        calc _ = (n : ℝ) ^ (-a) * wdeg Y v * wdeg Y (fl s v) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have h6 := mul_le_mul_of_nonneg_right ha (hr0 v).le
      linarith
  have hhor : ∀ v, wdeg Y v / 4 ≤ ∑ u ∈ univ.filter (fun u => lab u = lab v), Y s(v, u) := fun v => by
    have h1 := sum_filter_add_sum_filter_not univ (fun u => lab u = lab v) fun u => Y s(v, u)
    have h2 := hcrossdeg v
    have h3 : ∑ u, Y s(v, u) = wdeg Y v := rfl
    rw [h3] at h1
    linarith [hr0 v]
  have hgap : ∀ l, HasGap (restrictTo Y (univ.filter fun v => lab v = l)) ((n : ℝ) ^ (-(B + 1))) := by
    rintro ⟨⟨⟩, b⟩
    have hreg : ∀ j, HasGap (restrictTo Y (region o j)) ((n : ℝ) ^ (-(B + 1))) := fun j => by
      have h1 := gap_region hn1 hD.matching hD.case j hD.Y_weight (B := B)
        (fun e he _ => hD.floor e (mem_filter.1 he).1) (K := 2) fun v => by
          refine le_trans (sum_le_sum fun u _ => ?_) (hr2 v)
          rw [restrictTo_mk]; split_ifs <;> [exact le_rfl; exact hY0 _]
      refine h1.mono ?_ (isWeight_restrictTo hD.Y_weight _).wdeg_nonneg
      have h2 : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
      rw [h2, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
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
        exact hasGap_of_subsingleton (isWeight_restrictTo hD.Y_weight ∅)
          (fun u v hu _ => absurd (wdeg_restrictTo_of_notMem _ (notMem_empty u)) hu) _
  have htot : ∑ v, 2 * wdeg Y v ≤ Real.exp n * (2 * ε / 4) := by
    calc ∑ v, 2 * wdeg Y v ≤ ∑ _v : V n, (4 : ℝ) := sum_le_sum fun v _ => by linarith [hr2 v]
      _ = 4 * 2 ^ n := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
      _ ≤ Real.exp n * (n : ℝ) ^ (-A) / 2 := by linarith
      _ ≤ Real.exp n * ε / 2 := by
          have := mul_le_mul_of_nonneg_left hD.eps_low (Real.exp_pos (n : ℝ)).le
          linarith
      _ = _ := by ring
  have hbalρ : ∀ γ : Unit, ∑ v ∈ univ.filter (fun v => (lab v).1 = γ), sgn v * ρ v = 0 := fun γ => by
    have h1 : (univ.filter fun v => (lab v).1 = γ) = univ := filter_true_of_mem fun _ _ => rfl
    rw [h1]
    simp only [hTd]
    exact sum_signed_inner hToff hσE univ
  -- the balance of the region `false` is small compared with the crossing mass
  set β : ℝ := ∑ v ∈ univ.filter (fun v => lab v = ((), false)), sgn v * ρ v with hβ
  have hβb : |β| ≤ κ * crossMass Y lab () := by
    have h1 : ∀ v ∈ univ.filter (fun v => lab v = ((), false)), ∑ u, T s(v, u) =
        ∑ u ∈ univ.filter (fun u => lab u = ((), false)), T s(v, u) +
          ∑ u ∈ univ.filter (fun u => lab u = ((), true)), T s(v, u) := fun v _ => by
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      simp only [hlabv]
      cases regBit o u <;> simp
    have h2 : β = ∑ v ∈ univ.filter (fun v => lab v = ((), false)),
        sgn v * ∑ u ∈ univ.filter (fun u => lab u = ((), true)), T s(v, u) := by
      have h3 := sum_signed_inner hToff hσE (univ.filter fun v => lab v = ((), false))
      rw [hβ, ← sub_zero (∑ v ∈ _, sgn v * ρ v), ← h3, ← sum_sub_distrib]
      refine sum_congr rfl fun v hv => ?_
      rw [hTd, h1 v hv]; ring
    rw [h2]
    unfold crossMass
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    have h4 : |sgn v| = 1 := by rcases sgn_eq v with h | h <;> rw [h] <;> norm_num
    rw [abs_mul, h4, one_mul, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => hTb _)
  have hcm0 : 0 ≤ crossMass Y lab () := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hY0 _
  set θ : Unit → ℝ := fun _ => β / crossMass Y lab () with hθ
  have hθeq : ∀ γ : Unit, θ γ * crossMass Y lab γ =
      ∑ v ∈ univ.filter (fun v => lab v = (γ, false)), sgn v * ρ v := fun ⟨⟩ => by
    change β / crossMass Y lab () * crossMass Y lab () = β
    by_cases h1 : crossMass Y lab () = 0
    · rw [h1, mul_zero] at hβb ⊢
      exact (abs_nonpos_iff.1 hβb).symm
    · exact div_mul_cancel₀ _ h1
  have hθb : ∀ γ : Unit, |θ γ| ≤ κ := fun ⟨⟩ => by
    change |β / crossMass Y lab ()| ≤ κ
    rcases hcm0.eq_or_lt with h1 | h1
    · rw [← h1, div_zero, abs_zero]; exact hκ0
    · rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]; exact hβb
  obtain ⟨L, hLd, hLb⟩ := final_correction hD.Y_weight sgn_eq hσE (lab := lab) (fun _ _ _ => rfl) hn1
    (B := B + 1) (by linarith) (D := wdeg Y) (ρ := ρ) (fun v => (hr0 v).le) (d₀ := 2 * ε)
    (by linarith) (fun v => Or.inr (hD.low v)) (fun v => by linarith [hr0 v]) hhor htot hgap
    (r₀ := h₀) hh.le hρb (fun v hv => absurd hv (hr0 v).ne') hbalρ θ hθeq hκ0 hθb
  set η : ℝ := (n : ℝ) ^ (-(2 : ℝ)) with hη
  have hcost := start_cost hA hB hn hD.eps_low hh₀
  have hη0 : 0 < η := Real.rpow_pos_of_pos hn0 _
  have hη1 : η ≤ 1 / 16 := by
    have h1 : (n : ℝ) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : (n : ℝ)⁻¹ ≤ 1 / 16 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hLe : ∀ e, |L e| ≤ η * Y e := fun e =>
    (hLb e).trans (mul_le_mul_of_nonneg_right hcost (hY0 e))
  -- the corrected weight
  set W : Sym2 (V n) → ℝ := fun e => Y e + L e with hW
  have hWlo : ∀ e, (1 - η) * Y e ≤ W e := fun e => by
    have := (abs_le.1 (hLe e)).1; simp only [hW]; linarith
  have hWhi : ∀ e, W e ≤ (1 + η) * Y e := fun e => by
    have := (abs_le.1 (hLe e)).2; simp only [hW]; linarith
  have hWw : IsWeight (freeE M) W := by
    refine ⟨fun e => (mul_nonneg (by linarith) (hY0 e)).trans (hWlo e), fun e he => ?_⟩
    have h1 := hWlo e
    have h2 := hWhi e
    rw [hD.Y_weight.off e he, mul_zero] at h1 h2
    exact le_antisymm h2 h1
  have hWd : ∀ v, wdeg W v = bdem M v - (1 - ε) * wdeg x v := fun v => by
    have h1 : wdeg W v = wdeg Y v + ρ v := by
      unfold wdeg; simp only [hW]; rw [sum_add_distrib, hLd]
    rw [h1]; simp only [hρ]; ring
  have hdlo : ∀ v, (1 - η) * wdeg Y v ≤ wdeg W v := fun v => by
    unfold wdeg; rw [mul_sum]; exact sum_le_sum fun u _ => hWlo _
  have hdhi : ∀ v, wdeg W v ≤ (1 + η) * wdeg Y v := fun v => by
    unfold wdeg; rw [mul_sum]; exact sum_le_sum fun u _ => hWhi _
  refine ⟨x, W, hxw, hxsupp, hxgrid, hxcap, hWw, hWd, fun u v => ?_, fun u v => ?_⟩
  · have h1 : wdeg W u * wdeg W v ≤ (1 + η) * wdeg Y u * ((1 + η) * wdeg Y v) :=
      mul_le_mul (hdhi u) (hdhi v) (hWw.wdeg_nonneg v) (mul_nonneg (by linarith) (hr0 u).le)
    have h2 := mul_pos (hr0 u) (hr0 v)
    have h3 := hY0 s(u, v)
    have h4 : 1 / 2 * (1 + η) ^ 2 ≤ 1 - η := by nlinarith
    calc 1 / 2 * Y s(u, v) * (wdeg W u * wdeg W v)
        ≤ 1 / 2 * Y s(u, v) * ((1 + η) * wdeg Y u * ((1 + η) * wdeg Y v)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 * (1 + η) ^ 2 * (Y s(u, v) * (wdeg Y u * wdeg Y v)) := by ring
      _ ≤ (1 - η) * (Y s(u, v) * (wdeg Y u * wdeg Y v)) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg h3 h2.le)
      _ = (1 - η) * Y s(u, v) * (wdeg Y u * wdeg Y v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hWlo _) h2.le
  · have h1 : (1 - η) * wdeg Y u * ((1 - η) * wdeg Y v) ≤ wdeg W u * wdeg W v :=
      mul_le_mul (hdlo u) (hdlo v) (mul_nonneg (by linarith) (hr0 v).le) (hWw.wdeg_nonneg u)
    have h2 := mul_pos (hr0 u) (hr0 v)
    have h3 := hY0 s(u, v)
    have h4 : 1 + η ≤ (1 + 8 * η) * (1 - η) ^ 2 := by nlinarith [mul_pos hη0 hη0]
    calc W s(u, v) * (wdeg Y u * wdeg Y v) ≤ (1 + η) * Y s(u, v) * (wdeg Y u * wdeg Y v) :=
          mul_le_mul_of_nonneg_right (hWhi _) h2.le
      _ = (1 + η) * (Y s(u, v) * (wdeg Y u * wdeg Y v)) := by ring
      _ ≤ (1 + 8 * η) * (1 - η) ^ 2 * (Y s(u, v) * (wdeg Y u * wdeg Y v)) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg h3 h2.le)
      _ = (1 + 8 * η) * Y s(u, v) * ((1 - η) * wdeg Y u * ((1 - η) * wdeg Y v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end Combined.Proofs
