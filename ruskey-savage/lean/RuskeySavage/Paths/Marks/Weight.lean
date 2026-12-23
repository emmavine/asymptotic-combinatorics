module

public import RuskeySavage.Paths.Marks.SpreadingWalk
public import RuskeySavage.Paths.Opening

@[expose] public section

/-!
# The marking proposition, the new weight in a good state

`mark_weight`: deterministic part of the marking proposition. `F'` is what remains of `F`; the change of the demands is
`Δ`. If the quantities received are small, dispersed and balanced, there is a weight `Y'` with the
new demands, the floor, the quotient and the bound on the terminal chords.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- Numerical conditions of the deterministic part, `ε = 10 δ`. -/
structure MarkNum (a B : ℝ) (j n : ℕ) : Prop where
  large : 604 ≤ n
  log : 64 ≤ Real.log n
  eps : 10 * deltaP n ≤ 1 / 10
  qa : 30000 * (n : ℝ) ^ (-a) ≤ 1
  quot : 16 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2))
  mass : 2 * 2 ^ n ≤ Real.exp n * (10 * deltaP n / 2)
  cost : (n : ℝ) ^ (B - (2 * B + 3)) + 2 * (j * (2 * (1 / (100 * (j + 1))) + (n : ℝ) ^ (B - (2 * B + 3))) +
    4 * (n : ℝ) ^ (B + 2) * ((n : ℝ) ^ (-(B + 3)) + (n : ℝ) ^ (B - (2 * B + 3)))) ≤ 1 / 2

/-- Change of the demand, `d'_v - d_v`. -/
noncomputable def chg (F F' : Finset (Sym2 (V n))) (v : V n) : ℝ :=
  (1 - 10 * deltaP n) * deg F v - (1 - epsCut n) * deg F' v

/-- Elementary bounds on `ε'` and `1 - ε'`. -/
lemma epsCut_bounds (h1 : 0 < 10 * deltaP n) (h2 : 10 * deltaP n ≤ 1 / 10) (h3 : 64 ≤ Real.log n) :
    1 - 10 * deltaP n ≤ 1 - epsCut n ∧ 1 - epsCut n ≤ 1 - 10 * deltaP n + 10 * deltaP n / 64 := by
  set ε := 10 * deltaP n with hε
  set π := ε / Real.log n with hπ
  have hπ0 : 0 < π := div_pos h1 (by linarith)
  have hπ1 : π ≤ ε / 64 := div_le_div_of_nonneg_left h1.le (by norm_num) h3
  have h4 : 1 - epsCut n = (1 - ε) / (1 - π) := by unfold epsCut; rw [← hε, ← hπ]; ring
  rw [h4]
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

section Main

variable {a B : ℝ} {j : ℕ} {M F F' : Finset (Sym2 (V n))} {o : Option (Fin n)} {Y : Sym2 (V n) → ℝ}

/-- The marking proposition, deterministic part. -/
theorem mark_weight (hN : MarkNum a B j n) (hB : 0 ≤ B) (hM : IsMatchingOf (Q n) M) (hc : InCase M o)
    (hF : ForestState a B (10 * deltaP n) (1 / 1000) M F Y) (hFF : F' ⊆ F)
    (hE : ∀ v, |recv o M F Y (chg F F') v| ≤ 1 / (100 * (j + 1)) * wdeg Y v)
    (hreg : ∀ s, o = some s → |∑ v ∈ region (some s) false, sgn v * chg F F' v| ≤
      freeDir M s * (n : ℝ) ^ (-(2 * B + 3)))
    (hfar : ∀ b v, |iterP (walkOf (inner o Y b)) j
      (normDef o Y (fun v => -recv o M F Y (chg F F') v) b) v| ≤ (n : ℝ) ^ (-(B + 3))) :
    ∃ Y', ForestState (a / 2) (B + 1) (epsCut n) (1 / 500) M F' Y' := by
  classical
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast hN.large
  have hn0 : (0 : ℝ) < n := by linarith
  set ε : ℝ := 10 * deltaP n with hε
  have hε0 : 0 < ε := by have := deltaP_pos (n := n) (by have := hN.large; omega); positivity
  have hε1 : ε ≤ 1 / 10 := hN.eps
  obtain ⟨hw1, hw2⟩ := epsCut_bounds hε0 hε1 hN.log
  set w' : ℝ := 1 - epsCut n with hw'
  have hε'lo : ε * (63 / 64) ≤ epsCut n := by linarith
  set η : ℝ := (n : ℝ) ^ (-a) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hn0 _
  have hηq := hN.qa
  -- degrees
  have hF'E : F' ⊆ freeE M := hFF.trans hF.F_free
  have hdegF : ∀ x, deg (M ∪ F) x = deg M x + deg F x := deg_union_free hF.F_free
  have hdegF' : ∀ x, deg (M ∪ F') x = deg M x + deg F' x := deg_union_free hF'E
  have hF'F : ∀ x, deg F' x ≤ deg F x := deg_le_of_subset hFF
  have h2 := hF.forest.2.1
  have hb : ∀ v, bdem M v + deg M v = 2 ∧ 1 ≤ bdem M v ∧ deg F v ≤ bdem M v := fun v => by
    have h1 := hM.2 v
    have h3 := h2 v
    rw [hdegF] at h3
    unfold bdem; omega
  have hbR : ∀ v, (1 : ℝ) ≤ bdem M v ∧ (bdem M v : ℝ) ≤ 2 ∧ (deg F v : ℝ) ≤ bdem M v := fun v => by
    obtain ⟨h1, h3, h4⟩ := hb v
    exact ⟨by exact_mod_cast h3, by exact_mod_cast (by omega : bdem M v ≤ 2), by exact_mod_cast h4⟩
  set d := wdeg Y with hd
  have hdeq : ∀ v, d v = bdem M v - (1 - ε) * deg F v := hF.deg_eq
  have hdlow : ∀ v, ε ≤ d v := fun v => by
    rw [hdeq]; obtain ⟨h1, h3, h4⟩ := hbR v
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - ε by linarith)
    have h6 := mul_le_mul_of_nonneg_left h1 hε0.le
    linarith
  have hd2 : ∀ v, d v ≤ 2 := fun v => by
    rw [hdeq]
    have : 0 ≤ (1 - ε) * (deg F v : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith [(hbR v).2.1]
  have hpos : ∀ v, 0 < d v := fun v => hε0.trans_le (hdlow v)
  have hY := hF.weight
  have hY0 := hY.nonneg
  have hsm : 12 * (n : ℝ) ^ (-a) ≤ 1 := by linarith
  -- the change
  set Δ : V n → ℝ := chg F F' with hΔ
  have hΔeq : ∀ v, Δ v = (1 - ε) * deg F v - w' * deg F' v := fun v => rfl
  have hw'0 : 0 < w' := by linarith
  have hw'1 : w' ≤ 1 := by linarith
  have hΔlo : ∀ v, -(ε / 32) ≤ Δ v := fun v => by
    rw [hΔeq]
    have h3 : (deg F' v : ℝ) ≤ deg F v := by exact_mod_cast hF'F v
    have h4 := mul_le_mul_of_nonneg_left h3 hw'0.le
    have h5 : (deg F v : ℝ) ≤ 2 := (hbR v).2.2.trans (hbR v).2.1
    have h6 : (w' - (1 - ε)) * deg F v ≤ ε / 64 * 2 :=
      mul_le_mul (by linarith) h5 (Nat.cast_nonneg _) (by linarith)
    linarith
  have hΔhi : ∀ v, Δ v ≤ 2 := fun v => by
    rw [hΔeq]
    have h3 : 0 ≤ w' * (deg F' v : ℝ) := by positivity
    have h5 : (deg F v : ℝ) ≤ 2 := (hbR v).2.2.trans (hbR v).2.1
    have h6 : (1 - ε) * (deg F v : ℝ) ≤ 1 * 2 :=
      mul_le_mul (by linarith) h5 (Nat.cast_nonneg _) (by norm_num)
    linarith
  have hΔsame : ∀ v, deg F' v = deg F v → Δ v ≤ 0 := fun v h => by
    rw [hΔeq, h]
    have : (1 - ε) * (deg F v : ℝ) ≤ w' * deg F v := mul_le_mul_of_nonneg_right hw1 (Nat.cast_nonneg _)
    linarith
  -- new demands
  set d' : V n → ℝ := fun v => d v + Δ v with hd'
  have hd'eq : ∀ v, d' v = bdem M v - w' * deg F' v := fun v => by
    simp only [hd']; rw [hdeq, hΔeq]; ring
  have hd'lo : ∀ v, 31 / 32 * d v ≤ d' v := fun v => by
    simp only [hd']; linarith [hΔlo v, hdlow v]
  have hd'0 : ∀ v, 0 < d' v := fun v => by linarith [hd'lo v, hpos v]
  -- shares
  have hs0 := spr_nonneg (o := o) hF.forest hY hpos hd2 hF.quot hsm
  have hs1 := spr_le (o := o) hF.forest hY hpos hd2 hF.quot hsm
  have hs2 := spr_le' (o := o) hF.forest hY hpos hd2 hF.quot hsm
  -- the correction
  have hσE : ∀ u v, s(u, v) ∈ freeE M → sgn u = -sgn v := fun u v he => sgn_adj (freeE_adj he)
  have hdegbal : ∀ G ⊆ freeE M, ∑ v, sgn v * (deg G v : ℝ) = 0 := fun G hG => by
    have h1 := sum_signed_inner (H := indic G) (E := freeE M) (fun e he => if_neg fun h => he (hG h))
      hσE univ
    simp only [← wdeg_indic]; exact h1
  have hΔbal : ∑ v, sgn v * Δ v = 0 := by
    have h3 : ∀ v, sgn v * Δ v = (1 - ε) * (sgn v * deg F v) - w' * (sgn v * deg F' v) := fun v => by
      rw [hΔeq]; ring
    simp only [h3]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hdegbal F hF.F_free, hdegbal F' hF'E]; ring
  obtain ⟨L, hLd, hLb⟩ := defect_correct (p := 2 * B + 3) (e := 1 / (100 * (j + 1)))
    (mJ := (n : ℝ) ^ (-(B + 3))) (j := j) (ρ := fun v => -recv o M F Y Δ v) hN.large hM.2 hc hY hε0 hdlow
    hd2 hF.floor hF.quot (by linarith) hN.mass hB (by positivity) (by positivity)
    (fun v => by rw [abs_neg]; exact hE v) (by
      simp only [mul_neg, sum_neg_distrib]
      rw [sum_recv hF.forest hY hpos hd2 hF.quot hsm Δ univ (fun _ _ _ => by simp), hΔbal]; ring)
    (fun s hs => by
      simp only [mul_neg, sum_neg_distrib]
      rw [sum_recv hF.forest hY hpos hd2 hF.quot hsm Δ (region (some s) false) (fun u v huv => by
        rw [hs] at huv; rw [mem_region_some, mem_region_some]; simp only [regBit] at huv; rw [huv]),
        neg_neg]
      exact hreg s hs) hfar
  have hLb' : ∀ e, |L e| ≤ 1 / 2 * Y e := fun e =>
    (hLb e).trans (mul_le_mul_of_nonneg_right hN.cost (hY0 e))
  -- directed terms
  have hTlo : ∀ u v, -(1 / 16 * Y s(u, v)) ≤ Δ u * spr o M F Y u v := fun u v => by
    have h3 : spr o M F Y u v * ε ≤ 2 * Y s(u, v) := by
      have h4 := hs1 u v
      rw [le_div_iff₀ (hpos u)] at h4
      exact (mul_le_mul_of_nonneg_left (hdlow u) (hs0 u v)).trans h4
    have h5 := mul_le_mul_of_nonneg_right (hΔlo u) (hs0 u v)
    linarith
  have hThi : ∀ u v, Δ u * spr o M F Y u v ≤ 4 * η * (d' u * d' v) := fun u v => by
    have h3 : 0 ≤ d' u * d' v := (mul_pos (hd'0 u) (hd'0 v)).le
    rcases le_total (Δ u) 0 with h4 | h4
    · exact (mul_nonpos_of_nonpos_of_nonneg h4 (hs0 u v)).trans (by positivity)
    · have h5 : Δ u ≤ d' u := by simp only [hd']; linarith [hpos u]
      calc Δ u * spr o M F Y u v ≤ d' u * (2 * η * d v) :=
            mul_le_mul h5 (hs2 u v) (hs0 u v) (hd'0 u).le
        _ ≤ d' u * (2 * η * (2 * d' v)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hd'0 u).le
            linarith [hd'lo v, hpos v]
        _ = _ := by ring
  set Y' : Sym2 (V n) → ℝ := fun e => Y e + (addW o M F Y Δ e + L e) with hY'
  have hY'mk : ∀ u v, Y' s(u, v) = Y s(u, v) + (Δ u * spr o M F Y u v + Δ v * spr o M F Y v u) +
      L s(u, v) := fun u v => by simp only [hY', addW_mk]; ring
  have hY'lo : ∀ e, 1 / 4 * Y e ≤ Y' e := fun e => by
    induction e using Sym2.ind with
    | h u v =>
      have h3 := hTlo u v
      have h4 := hTlo v u
      rw [Sym2.eq_swap] at h4
      have h5 := (abs_le.1 (hLb' s(u, v))).1
      have h6 := hY0 s(u, v)
      rw [hY'mk]; linarith
  have hY'hi : ∀ u v, Y' s(u, v) ≤ 3 / 2 * Y s(u, v) + (Δ u * spr o M F Y u v + Δ v * spr o M F Y v u) :=
    fun u v => by
      have h5 := (abs_le.1 (hLb' s(u, v))).2
      rw [hY'mk]; linarith
  have hY'd : ∀ v, wdeg Y' v = d' v := fun v => by
    have h3 : wdeg Y' v = d v + (wdeg (addW o M F Y Δ) v + ∑ u, L s(v, u)) := by
      unfold wdeg; simp only [hY']; rw [sum_add_distrib, sum_add_distrib]; rfl
    rw [h3, hLd, wdeg_addW hF.forest hY hpos hd2 hF.quot hsm]; simp only [hd']; ring
  have hYquot : ∀ u v, Y s(u, v) ≤ 4 * η * (d' u * d' v) := fun u v => by
    calc Y s(u, v) ≤ η * (d u * d v) := hF.quot u v
      _ ≤ η * ((2 * d' u) * (2 * d' v)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (hpos v).le (by linarith [hd'0 u])) hη0.le
          · linarith [hd'lo u, hpos u]
          · linarith [hd'lo v, hpos v]
      _ = _ := by ring
  refine ⟨Y', hF'E, ?_, ⟨fun e => (mul_nonneg (by norm_num) (hY0 e)).trans (hY'lo e), fun e he => ?_⟩,
    fun v => ?_, fun e he => ?_, fun u v => ?_, fun u v huv => ?_⟩
  · have hsub : M ∪ F' ⊆ M ∪ F := union_subset_union_right hFF
    exact ⟨hF.forest.1.mono hsub, fun v => (deg_le_of_subset hsub v).trans (h2 v),
      hF.forest.2.2.mono hsub⟩
  · have h3 := hLb' e
    rw [hY.off e he, mul_zero] at h3
    simp only [hY']
    rw [hY.off e he, addW_off hY Δ e he, abs_nonpos_iff.1 h3]; ring
  · rw [hY'd, hd'eq]
  · -- floor
    have h1 : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
    have h2 : (n : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h3 := hF.floor e he
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (-B) := by positivity
    calc (n : ℝ) ^ (-(B + 1)) ≤ (n : ℝ) ^ (-B) * (1 / 4) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 h4
      _ ≤ 1 / 4 * Y e := by linarith
      _ ≤ _ := hY'lo e
  · -- quotient
    rw [hY'd, hY'd]
    have h3 : 0 ≤ d' u * d' v := (mul_pos (hd'0 u) (hd'0 v)).le
    have h4 := hThi u v
    have h5 := hThi v u
    rw [mul_comm (d' v)] at h5
    have h6 := hYquot u v
    calc Y' s(u, v) ≤ 16 * η * (d' u * d' v) := by
          have := hY'hi u v
          have : 0 ≤ η * (d' u * d' v) := by positivity
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hN.quot h3
  · -- terminal chords
    obtain ⟨hfree, a', b', heq, ⟨hne, ha1, hb1, hr⟩, ⟨g₀, hg₀, x₀, hx₀, hxr⟩, -⟩ := mem_chords.1 huv
    have hsub : M ∪ F' ⊆ M ∪ F := union_subset_union_right hFF
    have hmonoR : ∀ x y, Reach (M ∪ F') x y → Reach (M ∪ F) x y := fun x y h =>
      Reachable.mono (fromEdgeSet_mono (by exact_mod_cast hsub)) h
    have hone : ∀ x, deg (M ∪ F') x = 1 → 1 ≤ d' x := fun x hx => by
      rw [hdegF'] at hx
      have h3 := hb x
      rw [hd'eq]
      rcases Nat.eq_zero_or_pos (deg M x) with h4 | h4
      · have h5 : deg F' x = 1 := by omega
        have h6 : bdem M x = 2 := by omega
        rw [h5, h6]; push_cast; linarith
      · have h5 : deg F' x = 0 := by omega
        have h6 : bdem M x = 1 := by omega
        rw [h5, h6]; push_cast; linarith
    have hold : ∀ x, deg (M ∪ F') x = 1 → deg (M ∪ F) x = 1 → Δ x ≤ 0 := fun x hx hx' => by
      refine hΔsame x ?_
      rw [hdegF'] at hx; rw [hdegF] at hx'; omega
    have htwo : ∀ x, deg (M ∪ F) x = 2 → d x ≤ 2 * ε := fun x hx => by
      rw [hdegF] at hx
      have h3 := hb x
      have h4 : deg F x = bdem M x := by omega
      rw [hdeq, h4]
      have := (hbR x).2.1
      have h5 := mul_le_mul_of_nonneg_left this hε0.le
      linarith
    have hge : ∀ x, deg (M ∪ F') x = 1 → deg (M ∪ F) x = 1 ∨ deg (M ∪ F) x = 2 := fun x hx => by
      have := deg_le_of_subset hsub x; have := h2 x; omega
    have hεη : 22 * (ε * η) ≤ epsCut n * (1 / 500) := by
      have h3 := mul_le_mul_of_nonneg_left hηq hε0.le
      nlinarith
    have hdir : ∀ x y, deg (M ∪ F') x = 1 → deg (M ∪ F') y = 1 → Reach (M ∪ F) x y →
        Δ x * spr o M F Y x y ≤ 8 * (ε * η) := fun x y hx hy hxy => by
      have h3 : 0 ≤ 8 * (ε * η) := by positivity
      rcases hge x hx with h4 | h4
      · exact (mul_nonpos_of_nonpos_of_nonneg (hold x hx h4) (hs0 x y)).trans h3
      · rcases hge y hy with h5 | h5
        · have h6 : spr o M F Y x y = 0 := by
            by_contra hne'
            exact (spr_ne hY hne').2.2 ⟨h4, h5.le, hxy⟩
          rw [h6, mul_zero]; exact h3
        · calc Δ x * spr o M F Y x y ≤ 2 * (2 * η * (2 * ε)) := by
                refine mul_le_mul (hΔhi x) ((hs2 x y).trans ?_) (hs0 x y) two_pos.le
                exact mul_le_mul_of_nonneg_left (htwo y h5) (by positivity)
            _ = _ := by ring
    have hfin : Y' s(a', b') ≤ epsCut n * (1 / 500) * (d' a' * d' b') := by
      have hprod1 : 1 ≤ d' a' * d' b' := one_le_mul_of_one_le_of_one_le (hone a' ha1) (hone b' hb1)
      have hε'0 : 0 < epsCut n := by linarith
      rcases hge a' ha1 with h3 | h3 <;> rcases hge b' hb1 with h4 | h4
      · -- untouched component
        have hch : s(a', b') ∈ chords M F ∅ := by
          refine mem_chords.2 ⟨by rw [← heq]; exact hfree, a', b', rfl, ⟨hne, h3, h4, hmonoR _ _ hr⟩,
            ⟨g₀, hFF hg₀, x₀, hx₀, hmonoR _ _ hxr⟩, by simp⟩
        have h5 := hF.chord a' b' hch
        have h6 := hY'hi a' b'
        have h7 := mul_nonpos_of_nonpos_of_nonneg (hold a' ha1 h3) (hs0 a' b')
        have h8 := mul_nonpos_of_nonpos_of_nonneg (hold b' hb1 h4) (hs0 b' a')
        have h9 : (31 / 32 * d a') * (31 / 32 * d b') ≤ d' a' * d' b' :=
          mul_le_mul (hd'lo a') (hd'lo b') (by linarith [hpos b']) (hd'0 a').le
        have h10 : 0 < d a' * d b' := mul_pos (hpos a') (hpos b')
        change Y s(a', b') ≤ ε * (1 / 1000) * (d a' * d b') at h5
        calc Y' s(a', b') ≤ 3 / 2 * (ε * (1 / 1000) * (d a' * d b')) := by linarith
          _ ≤ ε * (63 / 64) * (1 / 500) * ((31 / 32 * d a') * (31 / 32 * d b')) := by
              have : 0 < ε * (d a' * d b') := mul_pos hε0 h10
              linarith
          _ ≤ epsCut n * (1 / 500) * (d' a' * d' b') := by
              refine mul_le_mul ?_ h9 (by nlinarith [hpos a', hpos b']) (by positivity)
              linarith
      all_goals
        have h5 := hdir a' b' ha1 hb1 (hmonoR _ _ hr)
        have h6 := hdir b' a' hb1 ha1 (Reach.symm' (hmonoR _ _ hr))
        have h7 : Y s(a', b') ≤ 4 * (ε * η) := by
          refine (hF.quot a' b').trans ?_
          have h8 : d a' * d b' ≤ 4 * ε := by
            first
              | (have := mul_le_mul (htwo a' h3) (hd2 b') (hpos b').le (by linarith)
                 linarith)
              | (have := mul_le_mul (hd2 a') (htwo b' h4) (hpos b').le (by norm_num)
                 linarith)
          have := mul_le_mul_of_nonneg_left h8 hη0.le
          linarith
        have h8 := hY'hi a' b'
        calc Y' s(a', b') ≤ 22 * (ε * η) := by linarith
          _ ≤ epsCut n * (1 / 500) * 1 := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hprod1 (by positivity)
    rw [hY'd, hY'd]
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfin
    · rw [Sym2.eq_swap, mul_comm (d' u)]; exact hfin

end Main

end Combined.Proofs.Mk
