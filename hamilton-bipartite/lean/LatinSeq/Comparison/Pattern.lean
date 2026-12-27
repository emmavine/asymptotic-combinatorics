module

public import LatinSeq.Comparison.Cycle

@[expose] public section

/-!
# The comparison of the two averages of the Taylor polynomial

Origin. The comparison of `log Z` for some rows of a Latin square and for a random regular graph, through cyclic words
in which every row is repeated, is that of Mira, preprint hexagon:2612.02237v1, Section 2.2 and Lemma 2.1.
-/

namespace LatinSeq.Compare

open Finset Filter Equiv
open OneFactorizations.Sequential (Del Del_le_pow sum_inv_sq)
open scoped Classical Topology

noncomputable section

variable {n v w : ℕ}

/-- The comparison of the two averages of the Taylor polynomial. -/
def TaylorComparison : Prop :=
  ∀ L : ℕ, ∃ (U : Finset Word) (C : ℝ), (∀ W ∈ U, W.Admissible) ∧ 0 ≤ C ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ T ∈ facts n n,
      ∑ j ∈ Ioc (bsize n) n, (avgSub j T (Ptaylor L n j) - Emu n j (Ptaylor L n j)) ≤
        ε + C / bsize n * ∑ W ∈ U, Xw W T

variable (H : Pat v w)

/-- The admissible words attached to the patterns of the cycle `γ`. -/
def Uw (γ : Cyc H) : Finset Word :=
  ((range (H.card - 1)).biUnion fun ν => (univ : Finset (H → Fin ν)).image (word γ)).filter Word.Admissible

def npat : ℕ := ∑ ν ∈ range (H.card - 1), Fintype.card (H → Fin ν)

lemma two_le_card (γ : Cyc H) : 2 ≤ H.card := by
  have h0 : 0 < γ.m := by have := γ.hm; omega
  have hne : ((γ.x ⟨0, h0⟩, γ.y ⟨0, h0⟩) : Fin v × Fin w) ≠ (γ.x (finRotate γ.m ⟨0, h0⟩), γ.y ⟨0, h0⟩) := by
    intro h
    exact rot_ne γ ⟨0, h0⟩ (γ.x.injective (congrArg Prod.fst h)).symm
  exact one_lt_card.2 ⟨_, γ.up ⟨0, h0⟩, _, γ.dn ⟨0, h0⟩, hne⟩

set_option maxHeartbeats 1000000 in
lemma per_pattern (γ : Cyc H) (hF : v + w + 1 ≤ H.card + comps H) (inc : InclusionExpansion) {C0 : ℝ}
    (hC0 : 0 ≤ C0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ T ∈ facts n n, ∀ c : ℝ,
        |c| * (n : ℝ) ^ comps H * (j : ℝ) ^ H.card ≤ C0 * n →
        |c| * |avgSub j T (inj H) - Emu n j (inj H)| ≤
          D * (((j : ℝ) ^ 2)⁻¹ * (1 + ∑ W ∈ Uw H γ, Xw W T)) := by
  obtain ⟨CI, hI⟩ := inc v w H
  have he2 := two_le_card H γ
  set e := H.card with he
  set χ := comps H with hχ
  have he1 : 1 ≤ e := by omega
  have hχ1 : 1 ≤ χ := by
    have : Nonempty H.graph.ConnectedComponent :=
      ⟨H.graph.connectedComponentMk (Sum.inl (γ.x ⟨0, by have := γ.hm; omega⟩))⟩
    exact Nat.card_pos
  set A : ℝ := C0 * (29 * (e : ℝ) ^ 6 + max CI 0) with hA
  set B : ℝ := C0 * (1 + (e : ℝ) ^ 2) * (2 * npat H + npat H) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B, by positivity, ?_⟩
  filter_upwards [hI, tendsto_bsize.eventually_ge_atTop (2 * e + 4), eventually_gt_atTop 0] with n hn hb hn0
  intro j hbj hjd T hT c hc
  have hTp : IsPartial T := mem_facts.1 hT
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fac n, Φ.T = T := ⟨⟨T, hTp⟩, rfl⟩
  have : NeZero n := ⟨hn0.ne'⟩
  set N : ℝ := (n : ℝ) with hNdef
  set p : ℝ := (j : ℝ) / n with hp
  have hje : 2 * e + 4 ≤ j := by omega
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hj0 : (0 : ℝ) < j := by linarith
  have hN0 : (0 : ℝ) < N := by rw [hNdef]; exact_mod_cast hn0
  have hN1 : 1 ≤ N := by rw [hNdef]; exact_mod_cast hn0
  have hp0 : 0 < p := div_pos hj0 hN0
  have hpN : p * N = j := div_mul_cancel₀ _ hN0.ne'
  have hpd : pdens n j = p := rfl
  have hιD : ((Dpairs H).card : ℝ) / 2 + (cherries H : ℝ) = (e.choose 2 : ℝ) := by
    have h := card_Dpairs H
    rw [Nat.cast_choose_two, he]
    linarith
  set ι : ℝ := (cherries H : ℝ) with hι
  set cnt : ℝ := (Fintype.card (Em v w n) : ℝ) with hcnt
  have hcntN : cnt ≤ N ^ (v + w) := by
    rw [hcnt, hNdef, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, pow_add]
    exact_mod_cast Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.descFactorial_le_pow _ _)
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  set err : ℝ := ((j : ℝ) ^ 2)⁻¹ with herr
  have herr0 : 0 ≤ err := by positivity
  -- the two sides
  set M : ℝ := Del n j e + ((Dpairs H).card : ℝ) / 2 / ((n : ℝ) - 1) * (Del n j (e - 1) - Del n j e) with hM
  have h1 : avgSub j T (inj H) = cnt * M + ∑ f : Em v w n, brk Φ H j f := by
    have h := avgSub_inj_decomp Φ H hjd (by omega)
    rw [hΦ] at h
    exact h
  have h2 : |cnt * M - cnt * (p ^ e * (1 - ι * (1 / j - 1 / n)))| ≤ cnt * (29 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * p ^ e) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hcnt0]
    refine mul_le_mul_of_nonneg_left ?_ hcnt0
    have hDle : ((Dpairs H).card : ℝ) / 2 ≤ (e : ℝ) ^ 2 := by
      have : (Dpairs H).card ≤ e * e := by
        refine (card_filter_le _ _).trans ?_
        rw [offDiag_card, ← he]; omega
      have h' : ((Dpairs H).card : ℝ) ≤ (e : ℝ) ^ 2 := by rw [sq]; exact_mod_cast this
      linarith [sq_nonneg (e : ℝ)]
    exact main_terms he1 hje hjd (by positivity) hDle hιD
  have h3 : |Emu n j (inj H) - cnt * (p ^ e * (1 - ι * (1 / j - 1 / n)))| ≤ cnt * (max CI 0 * err * p ^ e) := by
    have e1 : cnt * (p ^ e * (1 - ι * (1 / j - 1 / n))) =
        ∑ _f : Em v w n, p ^ e * (1 - ι * (1 / j - 1 / n)) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [Emu_inj, e1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e2 : cnt * (max CI 0 * err * p ^ e) = ∑ _f : Em v w n, max CI 0 * err * p ^ e := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [e2]
    refine sum_le_sum fun f _ => ?_
    have h := hn j (by omega) hjd f.1 f.2
    rw [hpd] at h
    have hpe := pow_pos hp0 e
    set E := Emu n j (fun G => if IsCopy H f.1 f.2 G then 1 else 0) with hE
    have e3 : E - p ^ e * (1 - ι * (1 / j - 1 / n)) = (E / p ^ e - (1 - ι * (1 / j - 1 / n))) * p ^ e := by
      rw [sub_mul, div_mul_cancel₀ _ hpe.ne', mul_comm (p ^ e)]
    rw [e3, abs_mul, abs_of_pos hpe]
    refine mul_le_mul_of_nonneg_right (h.trans ?_) hpe.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) herr0
  -- the bracket
  set SX : ℝ := ∑ W ∈ Uw H γ, Xw W T with hSX
  have hSX0 : 0 ≤ SX := sum_nonneg fun W _ => Xw_nonneg _ _
  have h4 : |∑ f : Em v w n, brk Φ H j f| ≤
      (1 + (e : ℝ) ^ 2) * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2) * ((2 * npat H + npat H) * (1 + SX))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h5 : ∑ f : Em v w n, |brk Φ H j f| ≤ (1 + (e : ℝ) ^ 2) *
        ∑ ν ∈ range (e - 1), ((univ.filter fun f : Em v w n => (used Φ H f).card = ν).card : ℝ) * p ^ ν := by
      rw [mul_sum]
      have e1 : ∀ ν, (1 + (e : ℝ) ^ 2) *
          (((univ.filter fun f : Em v w n => (used Φ H f).card = ν).card : ℝ) * p ^ ν) =
          ∑ f : Em v w n, if (used Φ H f).card = ν then (1 + (e : ℝ) ^ 2) * p ^ ν else 0 := by
        intro ν
        rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
      simp only [e1]
      rw [sum_comm]
      refine sum_le_sum fun f _ => ?_
      rw [sum_ite_eq (range (e - 1))]
      refine (abs_brk_le Φ H hjd hn0 f).trans ?_
      rw [← he]
      by_cases h : (used Φ H f).card + 2 ≤ e
      · rw [if_pos h, if_pos (mem_range.2 (by omega))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Del_le_pow hjd hn0 _ ?_
        exact (card_le_univ _).trans_eq (Fintype.card_fin _)
      · rw [if_neg h, if_neg (fun h' => h (by rw [mem_range] at h'; omega))]
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h6 : ∀ ν ∈ range (e - 1), ((univ.filter fun f : Em v w n => (used Φ H f).card = ν).card : ℝ) * p ^ ν ≤
        N ^ (χ - 1) * (j : ℝ) ^ (e - 2) * ((Fintype.card (H → Fin ν) : ℝ) * (2 + SX)) := by
      intro ν hν
      rw [mem_range] at hν
      have h7 := card_used_le (ν := ν) γ Φ
      rw [← hχ, ← hNdef, hΦ] at h7
      have h8 : ∑ π ∈ univ.filter (fun π : H → Fin ν => Proper γ π), Xw (word γ π) T ≤
          (Fintype.card (H → Fin ν) : ℝ) * (2 + SX) := by
        have h9 : ∀ π ∈ univ.filter (fun π : H → Fin ν => Proper γ π), Xw (word γ π) T ≤ 2 + SX := by
          intro π hπ
          have hpr := (mem_filter.1 hπ).2
          by_cases ha : (word γ π).Admissible
          · have : Xw (word γ π) T ≤ SX := by
              refine single_le_sum (f := fun W => Xw W T) (fun W _ => Xw_nonneg _ _) ?_
              refine mem_filter.2 ⟨mem_biUnion.2 ⟨ν, mem_range.2 (by rw [← he]; omega),
                mem_image_of_mem _ (mem_univ π)⟩, ha⟩
            exact le_add_of_nonneg_of_le zero_le_two this
          · have hl := word_letters_le γ π
            have := Xw_le_two hTp (word γ π) γ.hm (word_ud γ π hpr) (word_du γ π hpr) (word_surj γ π) ha (by omega)
            exact le_add_of_le_of_nonneg this hSX0
        refine (sum_le_card_nsmul _ _ _ h9).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_filter_le _ _
      have h10 : N ^ ν * p ^ ν = (j : ℝ) ^ ν := by rw [← mul_pow, mul_comm, hpN]
      have h11 : (j : ℝ) ^ ν ≤ (j : ℝ) ^ (e - 2) := pow_le_pow_right₀ hjr (by omega)
      refine (mul_le_mul_of_nonneg_right (h7.trans (mul_le_mul_of_nonneg_left h8 (by positivity)))
        (pow_nonneg hp0.le ν)).trans ?_
      have e1 : N ^ ν * N ^ (χ - 1) * ((Fintype.card (H → Fin ν) : ℝ) * (2 + SX)) * p ^ ν =
          N ^ (χ - 1) * (j : ℝ) ^ ν * ((Fintype.card (H → Fin ν) : ℝ) * (2 + SX)) := by
        rw [← h10]; ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11 (by positivity)) (by positivity)
    refine (sum_le_sum h6).trans ?_
    rw [← mul_sum, ← sum_mul]
    have e1 : ∑ ν ∈ range (e - 1), (Fintype.card (H → Fin ν) : ℝ) = (npat H : ℝ) := by
      unfold npat; rw [Nat.cast_sum]
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (0 : ℝ) ≤ npat H := Nat.cast_nonneg _
    nlinarith [mul_nonneg this hSX0]
  -- collect
  have h12 : |avgSub j T (inj H) - Emu n j (inj H)| ≤ cnt * p ^ e * ((29 * (e : ℝ) ^ 6 + max CI 0) * err) +
      (1 + (e : ℝ) ^ 2) * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2) * ((2 * npat H + npat H) * (1 + SX))) := by
    have h13 : cnt * (29 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * p ^ e) + cnt * (max CI 0 * err * p ^ e) =
        cnt * p ^ e * ((29 * (e : ℝ) ^ 6 + max CI 0) * err) := by
      rw [herr, div_eq_mul_inv]; ring
    rw [h1]
    rw [abs_le] at h2 h3 h4 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  -- the coefficient
  have hNχ : N ^ χ = N ^ (χ - 1) * N := by rw [← pow_succ, Nat.sub_add_cancel hχ1]
  have hc'' : |c| * (N ^ (χ - 1) * (j : ℝ) ^ e) ≤ C0 := by
    rw [hNχ] at hc
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) hc) hN0
    ring
  have h16 : |c| * (cnt * p ^ e) ≤ C0 := by
    have h18 : N ^ (v + w) ≤ N ^ (χ - 1) * N ^ e := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hN1 (by omega)
    have h19 : cnt * p ^ e ≤ N ^ (χ - 1) * (j : ℝ) ^ e := by
      refine (mul_le_mul_of_nonneg_right (hcntN.trans h18) (pow_nonneg hp0.le e)).trans_eq ?_
      rw [← hpN, mul_pow]; ring
    exact (mul_le_mul_of_nonneg_left h19 (abs_nonneg c)).trans hc''
  have h20 : |c| * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2)) ≤ C0 * err := by
    have e2 : (j : ℝ) ^ (e - 2) = (j : ℝ) ^ e * ((j : ℝ) ^ 2)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, Nat.sub_add_cancel he2]
    rw [e2, ← mul_assoc (N ^ (χ - 1)), ← mul_assoc |c|]
    exact mul_le_mul_of_nonneg_right hc'' (by positivity)
  refine (mul_le_mul_of_nonneg_left h12 (abs_nonneg c)).trans ?_
  have h21 : |c| * (cnt * p ^ e * ((29 * (e : ℝ) ^ 6 + max CI 0) * err)) ≤ A * err := by
    have := mul_le_mul_of_nonneg_right h16 (show 0 ≤ (29 * (e : ℝ) ^ 6 + max CI 0) * err by positivity)
    rw [hA]
    linarith
  have h22 : |c| * ((1 + (e : ℝ) ^ 2) * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2) *
      ((2 * npat H + npat H) * (1 + SX)))) ≤ B * (err * (1 + SX)) := by
    have := mul_le_mul_of_nonneg_right h20
      (show 0 ≤ (1 + (e : ℝ) ^ 2) * ((2 * npat H + npat H) * (1 + SX)) by positivity)
    rw [hB]
    linarith
  rw [mul_add]
  refine (add_le_add h21 h22).trans ?_
  have h25 := mul_nonneg hA0 (mul_nonneg herr0 hSX0)
  nlinarith

/-! ## All the patterns, summed over the degrees -/

theorem taylorComparison (inc : InclusionExpansion) (tpl : Templates) : TaylorComparison := by
  intro L
  obtain ⟨K, v, w, H, hcyc, hF, C0, hC⟩ := tpl L
  have γ : ∀ i, Cyc (H i) := fun i => by
    have h := hcyc i
    have hx := h.choose_spec
    have hx1 := hx.2.choose_spec
    have hx2 := hx1.choose_spec
    exact ⟨h.choose, hx.1, hx.2.choose, hx1.choose, fun t => (hx2 t).1, fun t => (hx2 t).2⟩
  have hpg := fun i => per_pattern (H i) (γ i) (hF i) inc (le_max_right C0 0)
  choose D hD0 hD using hpg
  set U : Finset Word := univ.biUnion fun i => Uw (H i) (γ i) with hU
  set C : ℝ := ∑ i, D i with hCdef
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => hD0 i
  refine ⟨U, C, ?_, hC0, ?_⟩
  · intro W hW
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hW
    exact (mem_filter.1 hi).2
  intro ε hε
  have hsmall : Tendsto (fun n => C / (bsize n : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_bsize).const_div_atTop _
  filter_upwards [hC, eventually_all.2 hD, hsmall.eventually_le_const hε,
    tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hn hDn hsm hb hn0
  intro T hT
  have hTp : IsPartial T := mem_facts.1 hT
  set b := bsize n with hbdef
  set X : ℝ := ∑ W ∈ U, Xw W T with hX
  have hX0 : 0 ≤ X := sum_nonneg fun W _ => Xw_nonneg _ _
  have hbd : b ≤ n := bsize_le hn0
  have hstep : ∀ j ∈ Ioc b n, avgSub j T (Ptaylor L n j) - Emu n j (Ptaylor L n j) ≤
      C * (((j : ℝ) ^ 2)⁻¹ * (1 + X)) := by
    intro j hj
    rw [mem_Ioc] at hj
    obtain ⟨κ, c, hc, hP⟩ := hn j hj.1.le hj.2
    have hcard : (0 : ℝ) < (powersetCard j (univ : Finset (Fin n))).card := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_pos hj.2
    have hR : (0 : ℝ) < (regs n j).card := by exact_mod_cast card_pos.2 (regs_nonempty hj.2)
    have h1 : avgSub j T (Ptaylor L n j) = κ + ∑ i, c i * avgSub j T (inj (H i)) := by
      have h : ∀ S ∈ powersetCard j (univ : Finset (Fin n)),
          Ptaylor L n j (colourGraphOn T S) = κ + ∑ i, c i * inj (H i) (colourGraphOn T S) := by
        intro S hS
        have hm := colourGraphOn_mem_regs hTp S
        rw [(mem_powersetCard.1 hS).2] at hm
        exact hP _ hm
      unfold avgSub
      rw [sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hcard.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    have h2 : Emu n j (Ptaylor L n j) = κ + ∑ i, c i * Emu n j (inj (H i)) := by
      unfold Emu
      rw [sum_congr rfl hP, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hR.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    rw [h1, h2, add_sub_add_left_eq_sub, ← sum_sub_distrib, hCdef, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hci : |c i| * (n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card ≤ max C0 0 * n :=
      (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    have h3 := hDn i j hj.1.le hj.2 T hT (c i) hci
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) (by positivity)) (hD0 i))
    refine sum_le_sum_of_subset_of_nonneg ?_ fun W _ _ => Xw_nonneg _ _
    exact subset_biUnion_of_mem (fun i => Uw (H i) (γ i)) (mem_univ i)
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum, ← sum_mul]
  have h4 := sum_inv_sq (b := b) (d := n) (by omega) hbd
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 1 + X)) hC0
  refine h7.trans ?_
  have e1 : C * ((b : ℝ)⁻¹ * (1 + X)) = C / (b : ℝ) + C / b * X := by ring
  rw [e1]
  exact add_le_add hsm le_rfl

end

end LatinSeq.Compare
