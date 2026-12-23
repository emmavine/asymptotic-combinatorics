module

public import RuskeySavage.Grid.OneStep

@[expose] public section

/-!
# The grid theorem: doubling the mesh

`grid_step`: one application of the choice theorem, with one coin per path. The multiplier of an end `v` is
`ℓ_v = d'_v / d_v = 1 ± ξ_v`; two adjacent ends of the same path move together, so
`c_{uv} = 1 + ξ_u ξ_v ∈ [1, 2]`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- Expectation of a product of two affine functions of coins. -/
lemma expect_affine {I : Type} [Fintype I] [DecidableEq I] (i j : I) (s t : ℝ) :
    (coins I).expect (fun ω => (1 - s * coinSgn i ω) * (1 - t * coinSgn j ω)) =
      if i = j then 1 + s * t else 1 := by
  have h1 : ∀ k (r : ℝ), (coins I).expect (fun ω => 1 - r * coinSgn k ω) = 1 := fun k r => by
    rw [expect_sub, (coins I).expect_const, expect_smul, expect_coinSgn, mul_zero, sub_zero]
  split_ifs with hij
  · subst hij
    have h2 : ∀ ω, (1 - s * coinSgn i ω) * (1 - t * coinSgn i ω) =
        1 + s * t - (s + t) * coinSgn i ω := fun ω => by
      have := coinSgn_sq i ω
      linear_combination (s * t) * this
    rw [(coins I).expect_congr h2, expect_sub, (coins I).expect_const, expect_smul, expect_coinSgn,
      mul_zero, sub_zero]
  · have hdep : ∀ k (r : ℝ), (coins I).DependsOn (fun ω => 1 - r * coinSgn k ω)
        (({k} : Finset (coins I).ι) : Set (coins I).ι) := fun k r ω η h => by
      simp only
      rw [coinSgn_dep (h k (mem_coe.2 (mem_singleton_self (α := (coins I).ι) k)))]
    rw [(coins I).expect_independent (hdep i s) (hdep j t) (disjoint_singleton.2 hij), h1, h1,
      one_mul]

theorem grid_step {a A B B' C₀ K₁ ε q h lo hi : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {f Y : Sym2 (V n) → ℝ} {S : Finset (V n)} (hD : GridData a A B ε q M o f Y S) (hn : 604 ≤ n)
    (hC₀ : 4 ≤ C₀) (hB'C : B' ≤ C₀)
    (hch : ChoiceAt (a / 2) A (B' + 1) C₀ K₁ n) (hK₁ : 0 < K₁)
    (hκ : K₁ * (n : ℝ) ^ (-(a / 2 / 4)) ≤ 1 / 3)
    (ha : 2 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2))) (hh : 0 < h) (hlo : 0 < lo) (hhi : hi ≤ 2)
    (hfl : (n : ℝ) ^ (-B') ≤ lo * (n : ℝ) ^ (-B) * ε ^ 2 / 8)
    (hcg : ∀ v, ∃ k : ℕ, gcap M S q v = k * (2 * h)) {x W : Sym2 (V n) → ℝ}
    (st : GridState ε q M f Y S h lo hi x W) :
    ∃ x' W' : Sym2 (V n) → ℝ, GridState ε q M f Y S (2 * h) (lo / 3)
      ((1 + K₁ * (n : ℝ) ^ (-(a / 2 / 4))) * hi) x' W' := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hε := hD.eps_pos
  set w : ℝ := 1 - ε with hw
  have hw0 : 0 < w := by linarith [hD.eps_lt]
  have hσE : ∀ u v, s(u, v) ∈ freeE M → sgn u = -sgn v := fun u v he => sgn_adj (freeE_adj he)
  -- the odd edges and their paths
  have hOx : ∀ e ∈ oddEdges x h, x e ≠ 0 := fun e he h0 => by
    obtain ⟨k, hodd, hk⟩ := (mem_filter.1 he).2
    rw [h0] at hk
    rcases mul_eq_zero.1 hk.symm with h1 | h1
    · have : k = 0 := by exact_mod_cast h1
      rw [this] at hodd; simp at hodd
    · exact hh.ne' h1
  have hOE : oddEdges x h ⊆ freeE M := fun e he => st.x_weight.mem_of_ne (hOx e he)
  have hloop : IsLoopless (oddEdges x h) := fun e he hdiag => by
    have h1 := (mem_freeE.1 (hOE he)).1
    induction e using Sym2.ind with
    | h u v => exact ((Q n).mem_edgeSet.1 h1).ne (Sym2.mk_isDiag_iff.1 hdiag)
  have hac : IsAcyc (oddEdges x h) := fun T hT => hD.forest T (hT.trans fun e he =>
    mem_wsupp.2 fun h0 => hOx e he (st.x_supp e h0))
  obtain ⟨ι, _, _, p, p', P, τ, hF⟩ := path_decomposition (oddEdges x h) hloop hac
  have hPoff : ∀ i, ∀ e ∉ oddEdges x h, P i e = 0 := fun i e he => by
    have h1 := hF.cover e
    rw [if_neg he] at h1
    exact abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h1 i (mem_univ i))
  -- new values and new demands
  set X : (coins (ι ⊕ V n)).Outcome → Sym2 (V n) → ℝ := fun ω => newX x h P ω with hX
  have hXw : ∀ ω, IsWeight (freeE M) (X ω) := fun ω => by
    refine ⟨fun e => ?_, fun e he => newX_supp hF hh st.x_grid ω (st.x_weight.off e he)⟩
    obtain ⟨k, hk⟩ := newX_grid hF hh st.x_grid ω e
    rw [hX]; simp only; rw [hk]; positivity
  have hXcap : ∀ ω v, wdeg (X ω) v ≤ gcap M S q v :=
    newX_cap hF hh st.x_grid st.x_cap hcg (abs_signed_deg_le hF)
  set d : V n → ℝ := wdeg W with hd
  have hdb : ∀ v, ε ≤ d v ∧ d v ≤ 2 := fun v => by
    rw [hd, st.W_deg]; exact demand_bounds hD st.x_weight st.x_cap v
  have hd0 : ∀ v, 0 < d v := fun v => hε.trans_le (hdb v).1
  set dn : (coins (ι ⊕ V n)).Outcome → V n → ℝ := fun ω v => bdem M v - w * wdeg (X ω) v with hdn
  have hdnb : ∀ ω v, ε ≤ dn ω v ∧ dn ω v ≤ 2 := fun ω v => demand_bounds hD (hXw ω) (hXcap ω) v
  set jx : V n → ι ⊕ V n := endIx p p' with hjx
  set dir : V n → ℝ := endDir P with hdir
  have hdn_eq : ∀ ω v, dn ω v = d v - w * h * dir v * coinSgn (jx v) ω := fun ω v => by
    simp only [hdn, hX, hd]
    rw [st.W_deg, wdeg_newX, signed_deg hF]; ring
  -- multipliers `ℓ_v = 1 - ξ_v ε_v`
  set ξ : V n → ℝ := fun v => w * h * dir v / d v with hξ
  set el : V n → (coins (ι ⊕ V n)).Outcome → ℝ := fun v ω => 1 - ξ v * coinSgn (jx v) ω with hel
  have hdel : ∀ v ω, d v * el v ω = dn ω v := fun v ω => by
    rw [hdn_eq]; simp only [hel, hξ]
    have := (hd0 v).ne'
    field_simp
  have hel0 : ∀ v ω, 0 < el v ω := fun v ω => by
    have h1 := hdel v ω
    have h2 : 0 < d v * el v ω := by rw [h1]; exact hε.trans_le (hdnb ω v).1
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (hd0 v).le (not_lt.1 hc)
    linarith
  have hξ1 : ∀ v, |ξ v| ≤ 1 := fun v => by
    obtain ⟨ω₁, h1⟩ := exists_coinSgn (I := ι ⊕ V n) 1 (Or.inl rfl)
    obtain ⟨ω₂, h2⟩ := exists_coinSgn (I := ι ⊕ V n) (-1) (Or.inr rfl)
    have h3 := hel0 v ω₁
    have h4 := hel0 v ω₂
    simp only [hel, h1, h2] at h3 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hel2 : ∀ v ω, el v ω ≤ 2 := fun v ω => by
    have h1 := abs_le.1 (hξ1 v)
    simp only [hel]
    rcases coinSgn_eq (jx v) ω with h2 | h2 <;> rw [h2] <;> linarith
  -- the correlations
  set cf : V n → V n → ℝ := fun u v => if jx u = jx v then 1 + ξ u * ξ v else 1 with hcf
  have hcfE : ∀ u v, (coins (ι ⊕ V n)).expect (fun ω => el u ω * el v ω) = cf u v := fun u v =>
    expect_affine (jx u) (jx v) (ξ u) (ξ v)
  have hcfsymm : ∀ u v, cf u v = cf v u := fun u v => by
    simp only [hcf]
    by_cases h1 : jx u = jx v
    · rw [if_pos h1, if_pos h1.symm, mul_comm (ξ u)]
    · rw [if_neg h1, if_neg (Ne.symm h1)]
  have hcf1 : ∀ u v, s(u, v) ∈ freeE M → 1 ≤ cf u v := fun u v he => by
    simp only [hcf]
    split_ifs with h1
    · have h2 := endDir_mul hF sgn_eq (fun u v he => hσE u v (hOE he)) (hσE u v he) h1
      have h3 : ξ u * ξ v = (w * h) ^ 2 * (dir u * dir v) / (d u * d v) := by
        simp only [hξ]
        have := (hd0 u).ne'
        have := (hd0 v).ne'
        field_simp
      have h4 : 0 ≤ ξ u * ξ v := by
        rw [h3]; exact div_nonneg (mul_nonneg (sq_nonneg _) h2) (mul_pos (hd0 u) (hd0 v)).le
      linarith
    · exact le_rfl
  have hcf2 : ∀ u v, cf u v ≤ 2 := fun u v => by
    simp only [hcf]
    split_ifs
    · have h1 : |ξ u * ξ v| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (hξ1 u) (abs_nonneg _) (hξ1 v)
      linarith [(abs_le.1 h1).2]
    · norm_num
  let cc : Sym2 (V n) → ℝ := fun e =>
    if W e = 0 then 1 else Sym2.lift ⟨cf, hcfsymm⟩ e
  have hccmk : ∀ u v, W s(u, v) ≠ 0 → cc s(u, v) = cf u v := fun u v h1 => if_neg h1
  -- the provisional weight
  set Z : (coins (ι ⊕ V n)).Outcome → Sym2 (V n) → ℝ := fun ω => choiceZ W el cc ω with hZ
  have hY0 := hD.Y_weight.nonneg
  have hr0 : ∀ v, 0 < wdeg Y v := fun v => by linarith [hD.low v]
  have hrr0 : ∀ u v, 0 < wdeg Y u * wdeg Y v := fun u v => mul_pos (hr0 u) (hr0 v)
  have hZform : ∀ ω u v, Z ω s(u, v) * (wdeg Y u * wdeg Y v) * (if W s(u, v) = 0 then 1 else cf u v) =
      W s(u, v) * (wdeg Y u * wdeg Y v) * (el u ω * el v ω) := fun ω u v => by
    simp only [hZ, choiceZ_mk]
    by_cases h1 : W s(u, v) = 0
    · rw [if_pos h1, h1]; ring
    · rw [if_neg h1, hccmk u v h1]
      have : cf u v ≠ 0 := by
        have := hcf1 u v (st.W_weight.mem_of_ne h1)
        exact ne_of_gt (by linarith)
      field_simp
  have hdd : ∀ ω u v, wdeg W u * wdeg W v * (el u ω * el v ω) = dn ω u * dn ω v := fun ω u v => by
    rw [← hdel u ω, ← hdel v ω]; ring
  have hZ0 : ∀ ω u v, 0 ≤ Z ω s(u, v) := fun ω u v => by
    simp only [hZ, choiceZ_mk]
    by_cases h1 : W s(u, v) = 0
    · rw [h1]; simp
    · rw [hccmk u v h1]
      exact div_nonneg (mul_nonneg (st.W_weight.nonneg _) (mul_pos (hel0 u ω) (hel0 v ω)).le)
        (by linarith [hcf1 u v (st.W_weight.mem_of_ne h1)])
  have hZup : ∀ ω u v, Z ω s(u, v) * (wdeg Y u * wdeg Y v) ≤
      hi * Y s(u, v) * (dn ω u * dn ω v) := fun ω u v => by
    have h1 := hZform ω u v
    have h2 : (1 : ℝ) ≤ if W s(u, v) = 0 then 1 else cf u v := by
      split_ifs with h3
      · exact le_rfl
      · exact hcf1 u v (st.W_weight.mem_of_ne h3)
    have h3 := mul_nonneg (hZ0 ω u v) (hrr0 u v).le
    calc _ ≤ Z ω s(u, v) * (wdeg Y u * wdeg Y v) * (if W s(u, v) = 0 then 1 else cf u v) :=
          le_mul_of_one_le_right h3 h2
      _ = W s(u, v) * (wdeg Y u * wdeg Y v) * (el u ω * el v ω) := h1
      _ ≤ hi * Y s(u, v) * (wdeg W u * wdeg W v) * (el u ω * el v ω) :=
          mul_le_mul_of_nonneg_right (st.upper u v) (mul_pos (hel0 u ω) (hel0 v ω)).le
      _ = _ := by rw [mul_assoc, hdd]
  have hZlo : ∀ ω u v, lo * Y s(u, v) * (dn ω u * dn ω v) ≤
      2 * (Z ω s(u, v) * (wdeg Y u * wdeg Y v)) := fun ω u v => by
    have h1 := hZform ω u v
    have h2 : (if W s(u, v) = 0 then 1 else cf u v) ≤ (2 : ℝ) := by
      split_ifs <;> [norm_num; exact hcf2 u v]
    have h3 := mul_nonneg (hZ0 ω u v) (hrr0 u v).le
    calc lo * Y s(u, v) * (dn ω u * dn ω v)
        = lo * Y s(u, v) * (wdeg W u * wdeg W v) * (el u ω * el v ω) := by rw [mul_assoc _ (_ * _), hdd]
      _ ≤ W s(u, v) * (wdeg Y u * wdeg Y v) * (el u ω * el v ω) :=
          mul_le_mul_of_nonneg_right (st.lower u v) (mul_pos (hel0 u ω) (hel0 v ω)).le
      _ = _ := h1.symm
      _ ≤ Z ω s(u, v) * (wdeg Y u * wdeg Y v) * 2 := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring
  -- floor of `Z`
  have hZfl : ∀ ω, ∀ e ∈ freeE M, (n : ℝ) ^ (-B') ≤ Z ω e := fun ω e he => by
    induction e using Sym2.ind with
    | h u v =>
      have h1 := hZlo ω u v
      have h2 := hD.floor _ he
      have h3 : ε * ε ≤ dn ω u * dn ω v :=
        mul_le_mul (hdnb ω u).1 (hdnb ω v).1 hε.le (hε.le.trans (hdnb ω u).1)
      have h4 : wdeg Y u * wdeg Y v ≤ 2 * 2 :=
        mul_le_mul (Ydeg_le hD u) (Ydeg_le hD v) (hr0 v).le (by norm_num)
      have h5 : lo * (n : ℝ) ^ (-B) * (ε * ε) ≤ lo * Y s(u, v) * (dn ω u * dn ω v) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hlo.le) h3 (by positivity)
          (mul_nonneg hlo.le (hY0 _))
      have h6 := mul_le_mul_of_nonneg_left h4 (hZ0 ω u v)
      have h7 : lo * (n : ℝ) ^ (-B) * ε ^ 2 = lo * (n : ℝ) ^ (-B) * (ε * ε) := by ring
      rw [h7] at hfl
      linarith
  have hZw : ∀ ω, IsWeight (freeE M) (Z ω) := fun ω => by
    refine ⟨fun e => ?_, fun e he => ?_⟩
    · induction e using Sym2.ind with | h u v => exact hZ0 ω u v
    · simp only [hZ, choiceZ]; rw [st.W_weight.off e he, zero_mul, zero_div]
  -- the crossing free edges
  have hcross : ∀ s, o = some s → ∀ F : Finset (Sym2 (V n)),
      (∀ e, e ∈ F ↔ e ∈ freeE M ∧ ∃ u v, e = s(u, v) ∧ u s ≠ v s) → F.card = freeDir M s := by
    intro s _ F hFe
    rw [← crossing_eq hD s]
    congr 1; ext e; rw [hFe, mem_filter]
  set mm : ℝ := o.elim 0 fun s => (freeDir M s : ℝ) with hmm
  have hmms : ∀ s, o = some s → mm = freeDir M s := fun s hs => by simp only [hmm, hs, Option.elim]
  have hpowC : 1 ≤ (n : ℝ) ^ C₀ := Real.one_le_rpow (by linarith) (by linarith)
  have hnC : (n : ℝ) ≤ (n : ℝ) ^ C₀ := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hC2 : (2 : ℝ) ≤ C₀ := by linarith
  have hfib : ∀ i : ι ⊕ V n, ((univ.filter fun v => jx v = i).card : ℝ) ≤ 2 := fun i => by
    exact_mod_cast card_endIx_le hF i
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hpl : (1 : ℝ) ≤ (1 + Real.log n) ^ C₀ := Real.one_le_rpow (by linarith) (by linarith)
  have hvar : ∀ (i : ι ⊕ V n) (ω : (coins (ι ⊕ V n)).Outcome),
      ∑ v ∈ univ.filter (fun v => jx v = i), wdeg W v * el v ω ≤ C₀ * (1 + Real.log n) ^ C₀ := by
    intro i ω
    have h1 : ∑ v ∈ univ.filter (fun v => jx v = i), wdeg W v * el v ω ≤
        (univ.filter fun v => jx v = i).card * 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun v _ => ?_
      change d v * el v ω ≤ 2
      rw [hdel]; exact (hdnb ω v).2
    have h2 := hfib i
    have h3 : C₀ ≤ C₀ * (1 + Real.log n) ^ C₀ := le_mul_of_one_le_right (by linarith) hpl
    linarith
  have hdata : ChoiceData (a / 2) A C₀ (fun v : V n => v) (freeE M) W (coins (ι ⊕ V n)) jx el cc := by
    constructor
    · intro _ _; change (0 : ℝ) < 1 / 2; norm_num
    · exact fun u v he => freeE_adj he
    · intro v
      have h1 : deg (freeE M) v ≤ n := by
        have h2 : (freeE M).filter (fun e => v ∈ e) ⊆ univ.image fun k : Fin n => s(v, fl k v) := by
          intro e he
          obtain ⟨he, hv⟩ := mem_filter.1 he
          obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
          obtain ⟨k, hk⟩ := adj_iff_flip.1 (freeE_adj he)
          exact mem_image.2 ⟨k, mem_univ _, by rw [hk]⟩
        exact (card_le_card h2).trans (card_image_le.trans_eq (by simp))
      exact (by exact_mod_cast h1 : (deg (freeE M) v : ℝ) ≤ n).trans hnC
    · intro y
      rw [filter_eq' univ y, if_pos (mem_univ y), card_singleton]; push_cast; exact hpowC
    · exact st.W_weight
    · exact fun v => hD.eps_low.trans (hdb v).1
    · intro u v
      have h1 := st.upper u v
      have h2 := hD.quot u v
      have h3 : 0 ≤ d u * d v := (mul_pos (hd0 u) (hd0 v)).le
      have h4 : W s(u, v) * (wdeg Y u * wdeg Y v) ≤
          ((n : ℝ) ^ (-(a / 2)) * (d u * d v)) * (wdeg Y u * wdeg Y v) := by
        calc _ ≤ hi * Y s(u, v) * (d u * d v) := h1
          _ ≤ 2 * ((n : ℝ) ^ (-a) * (wdeg Y u * wdeg Y v)) * (d u * d v) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hhi h2 (hY0 _) (by norm_num)) h3
          _ = (2 * (n : ℝ) ^ (-a)) * ((wdeg Y u * wdeg Y v) * (d u * d v)) := by ring
          _ ≤ (n : ℝ) ^ (-(a / 2)) * ((wdeg Y u * wdeg Y v) * (d u * d v)) :=
              mul_le_mul_of_nonneg_right ha (mul_nonneg (hrr0 u v).le h3)
          _ = _ := by ring
      exact le_of_mul_le_mul_right h4 (hrr0 u v)
    · intro v ω η he
      simp only [hel]
      rw [coinSgn_dep (he (jx v) rfl)]
    · exact fun v ω => (hel0 v ω).le
    · intro v
      simp only [hel]
      rw [expect_sub, (coins (ι ⊕ V n)).expect_const, expect_smul, expect_coinSgn, mul_zero, sub_zero]
    · intro v ω; right
      change (n : ℝ) ^ (-A) ≤ d v * el v ω
      rw [hdel]; exact hD.eps_low.trans (hdnb ω v).1
    · intro y ω
      rw [filter_eq' univ y, if_pos (mem_univ y), sum_singleton]
      change d y * el y ω ≤ C₀
      rw [hdel]; linarith [(hdnb ω y).2]
    · exact fun i ω => le_trans (le_of_eq (by congr!)) (hvar i ω)
    · intro i
      refine le_trans (le_of_eq (by congr!)) ((hfib i).trans ?_)
      linarith
    · intro u v h1
      refine ⟨by rw [hccmk u v h1, ← hcfE], ?_⟩
      rw [hccmk u v h1]; exact hcf1 u v (st.W_weight.mem_of_ne h1)
    · exact fun e he => if_pos he
    · intro u v h1
      by_contra hne
      refine h1 ?_
      by_cases h2 : W s(u, v) = 0
      · exact if_pos h2
      · rw [hccmk u v h2]; exact if_neg hne
  -- balance in every state
  have hbal : ∀ ω, ∑ v, sgn v * (wdeg W v * el v ω) = 0 := fun ω => by
    have h1 : ∀ v, sgn v * (wdeg W v * el v ω) =
        sgn v * bdem M v - w * (sgn v * wdeg (X ω) v) := fun v => by
      change sgn v * (d v * el v ω) = _
      rw [hdel]; simp only [hdn]; ring
    simp only [h1]
    rw [sum_sub_distrib, ← mul_sum, sum_sgn_bdem hD, signed_sum_wdeg (hXw ω) hσE, mul_zero, sub_zero]
  have hgood : ∀ ω, (∀ v, wdeg (Z ω) v ≤ 2 * (wdeg W v * el v ω)) →
      (∀ j, HasGap (restrictTo (Z ω) (region o j)) ((n : ℝ) ^ (-(B' + 1)))) ∧
      ∀ s, o = some s → ∀ F : Finset (Sym2 (V n)),
        (∀ e, e ∈ F ↔ e ∈ freeE M ∧ ∃ u v, e = s(u, v) ∧ u s ≠ v s) →
        mm * (n : ℝ) ^ (-C₀) ≤ ∑ e ∈ F, Z ω e := by
    intro ω hdeg
    refine ⟨fun j => ?_, fun s hs F hFe => ?_⟩
    · have h1 := gap_region hn1 hD.matching hD.case j (hZw ω) (B := B')
        (fun e he _ => hZfl ω e (mem_filter.1 he).1) (K := 4) fun v => by
          have h2 : wdeg (restrictTo (Z ω) (region o j)) v ≤ wdeg (Z ω) v := by
            unfold wdeg
            refine sum_le_sum fun u _ => ?_
            rw [restrictTo_mk]; split_ifs <;> [exact le_rfl; exact hZ0 ω v u]
          have h3 := hdeg v
          change _ ≤ 2 * (d v * el v ω) at h3
          rw [hdel] at h3
          linarith [(hdnb ω v).2]
      refine h1.mono ?_ (isWeight_restrictTo (hZw ω) _).wdeg_nonneg
      have h2 : (n : ℝ) ^ (-(B' + 1)) = (n : ℝ) ^ (-B') * (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
      rw [h2, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
    · rw [hmms s hs]
      calc (freeDir M s : ℝ) * (n : ℝ) ^ (-C₀) ≤ F.card * (n : ℝ) ^ (-B') := by
            rw [hcross s hs F hFe]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (Nat.cast_nonneg _)
        _ = ∑ _e ∈ F, (n : ℝ) ^ (-B') := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun e he => hZfl ω e ((hFe e).1 he).1
  -- the balance of a region reads the paths that cross
  have hreads : ∀ s, o = some s → (∀ F : Finset (Sym2 (V n)),
        (∀ e, e ∈ F ↔ e ∈ freeE M ∧ ∃ u v, e = s(u, v) ∧ u s ≠ v s) →
          (F.card : ℝ) ≤ mm * (n : ℝ) ^ C₀) ∧
      ∃ I : Finset (coins (ι ⊕ V n)).ι, (I.card : ℝ) ≤ mm * (n : ℝ) ^ C₀ ∧
        (coins (ι ⊕ V n)).DependsOn (fun ω =>
          ∑ v ∈ region (some s) false, sgn v * (wdeg W v * el v ω)) I := by
    intro s hs
    have hm0 : (0 : ℝ) ≤ freeDir M s := Nat.cast_nonneg _
    refine ⟨fun F hFe => ?_, ?_⟩
    · rw [hcross s hs F hFe, hmms s hs]; exact le_mul_of_one_le_right hm0 hpowC
    set F₀ := (freeE M).filter fun e => ∃ u v, e = s(u, v) ∧ u s ≠ v s with hF₀
    have hF₀c : F₀.card = freeDir M s := crossing_eq hD s
    set J : Finset ι := univ.filter fun i => ∃ e ∈ F₀, P i e ≠ 0 with hJ
    have hJc : J.card ≤ F₀.card := by
      choose! g hg using fun i (hi : i ∈ J) => (mem_filter.1 hi).2
      refine card_le_card_of_injOn g (fun i hi => (hg i hi).1) fun i hi j hj hij => ?_
      by_contra hne
      have h1 := hF.cover (g i)
      have h2 : ∀ k, |P k (g i)| = 0 ∨ |P k (g i)| = 1 := fun k => by
        rcases hF.val k (g i) with h | h | h <;> rw [h] <;> norm_num
      have h3 : |P i (g i)| = 1 := (h2 i).resolve_left (by simpa using (hg i hi).2)
      have h4 : |P j (g i)| = 1 := (h2 j).resolve_left (by rw [hij]; simpa using (hg j hj).2)
      have h5 : |P i (g i)| + |P j (g i)| ≤ ∑ k, |P k (g i)| := by
        rw [← sum_pair (f := fun k => |P k (g i)|) hne]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
      rw [h1, h3, h4] at h5
      split_ifs at h5 <;> norm_num at h5
    let I : Finset (ι ⊕ V n) := J.image Sum.inl
    refine ⟨I, ?_, fun ω η he => ?_⟩
    · rw [hmms s hs]
      have h1 : I.card ≤ freeDir M s := card_image_le.trans (hJc.trans_eq hF₀c)
      exact (by exact_mod_cast h1 : (I.card : ℝ) ≤ freeDir M s).trans
        (le_mul_of_one_le_right hm0 hpowC)
    · -- a path without crossing edge has no balance on the region
      have hzero : ∀ i ∉ J, ∑ v ∈ region (some s) false, sgn v * wdeg (P i) v = 0 := by
        intro i hi
        have h1 : ∀ e ∈ F₀, P i e = 0 := fun e he => by
          by_contra hne; exact hi (mem_filter.2 ⟨mem_univ _, e, he, hne⟩)
        have hPE : ∀ e ∉ freeE M, P i e = 0 := fun e he => hPoff i e fun h => he (hOE h)
        rw [← sum_signed_inner hPE hσE (region (some s) false)]
        refine sum_congr rfl fun v hv => ?_
        congr 1
        refine (sum_subset (subset_univ _) fun u _ hu => ?_).symm
        by_cases hE : s(v, u) ∈ freeE M
        · refine h1 _ (mem_filter.2 ⟨hE, v, u, rfl, ?_⟩)
          rw [mem_region_some] at hv hu
          rw [hv]; exact fun h => hu h.symm
        · exact hPE _ hE
      have hval : ∀ ω, ∑ v ∈ region (some s) false, sgn v * (wdeg W v * el v ω) =
          ∑ v ∈ region (some s) false, sgn v * wdeg W v -
            w * h * ∑ i ∈ J, coinSgn (Sum.inl i : ι ⊕ V n) ω *
              ∑ v ∈ region (some s) false, sgn v * wdeg (P i) v := fun ω => by
        have h1 : ∀ v, sgn v * (wdeg W v * el v ω) = sgn v * wdeg W v -
            w * h * ∑ i, coinSgn (Sum.inl i : ι ⊕ V n) ω * (sgn v * wdeg (P i) v) := fun v => by
          change sgn v * (d v * el v ω) = sgn v * d v - _
          rw [hdel, hdn_eq]
          have h2 := signed_deg hF ω v
          have h3 : ∑ i, coinSgn (Sum.inl i : ι ⊕ V n) ω * (sgn v * wdeg (P i) v) =
              sgn v * (coinSgn (jx v) ω * dir v) := by
            rw [← h2, mul_sum]; exact sum_congr rfl fun i _ => by ring
          rw [h3]; ring
        simp only [h1]
        rw [sum_sub_distrib, ← mul_sum, sum_comm]
        congr 2
        rw [← sum_subset (subset_univ J) fun i _ hi => by
          rw [← mul_sum, hzero i hi, mul_zero]]
        exact sum_congr rfl fun i _ => by rw [mul_sum]
      simp only [hval]
      congr 2
      refine sum_congr rfl fun i hi => ?_
      rw [coinSgn_dep (he (Sum.inl i) (mem_coe.2 (mem_image_of_mem _ hi)))]
  -- apply the choice theorem
  obtain ⟨ω, W', hW'w, hW'd, hW'e⟩ := hch o mm (freeE M) W (coins (ι ⊕ V n)) jx el cc hdata
    (fun ho => by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 ho
      have := hD.case
      rw [hs] at this
      rw [hmms s hs]; exact this.1) hbal hgood hreads
  set κ := K₁ * (n : ℝ) ^ (-(a / 2 / 4)) with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  have hW'dn : ∀ v, wdeg W' v = dn ω v := fun v => by rw [hW'd]; exact hdel v ω
  refine ⟨X ω, W', ⟨hXw ω, fun e he => newX_supp hF hh st.x_grid ω (st.x_supp e he),
    newX_grid hF hh st.x_grid ω, hXcap ω, hW'w, hW'dn, fun u v => ?_, fun u v => ?_⟩⟩
  · have h1 := (abs_le.1 (hW'e s(u, v))).1
    have h2 := hZlo ω u v
    have h3 : (1 - κ) * Z ω s(u, v) ≤ W' s(u, v) := by
      change -(κ * Z ω s(u, v)) ≤ W' s(u, v) - Z ω s(u, v) at h1; linarith
    have h4 := mul_nonneg (hZ0 ω u v) (hrr0 u v).le
    rw [hW'dn, hW'dn]
    calc lo / 3 * Y s(u, v) * (dn ω u * dn ω v)
        = 1 / 3 * (lo * Y s(u, v) * (dn ω u * dn ω v)) := by ring
      _ ≤ 1 / 3 * (2 * (Z ω s(u, v) * (wdeg Y u * wdeg Y v))) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ (1 - κ) * Z ω s(u, v) * (wdeg Y u * wdeg Y v) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (hrr0 u v).le
  · have h1 := (abs_le.1 (hW'e s(u, v))).2
    have h2 := hZup ω u v
    have h3 : W' s(u, v) ≤ (1 + κ) * Z ω s(u, v) := by
      change W' s(u, v) - Z ω s(u, v) ≤ κ * Z ω s(u, v) at h1; linarith
    rw [hW'dn, hW'dn]
    calc W' s(u, v) * (wdeg Y u * wdeg Y v)
        ≤ (1 + κ) * Z ω s(u, v) * (wdeg Y u * wdeg Y v) :=
          mul_le_mul_of_nonneg_right h3 (hrr0 u v).le
      _ = (1 + κ) * (Z ω s(u, v) * (wdeg Y u * wdeg Y v)) := by ring
      _ ≤ (1 + κ) * (hi * Y s(u, v) * (dn ω u * dn ω v)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring

end Combined.Proofs
