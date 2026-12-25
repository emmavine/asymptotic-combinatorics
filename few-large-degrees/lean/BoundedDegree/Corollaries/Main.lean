module

public import BoundedDegree.Defs
public import BoundedDegree.LargeColours.Main

@[expose] public section

/-!
# Corollaries C and D

`CorollaryC` and `CorollaryCSharp` follow from `TheoremB` (which contains theorem A). `CorollaryD` needs the local
estimate itself (degrees `j` and `j - a` of the two other factors are arbitrary), and the configuration count of
section 4 for `j < b`.
-/

namespace BoundedDegree

open Finset Filter Topology
open scoped Classical

noncomputable section

/-- `|ρ e^t - 1| ≤ 2 |ρ - 1| + 2 |t|` for `|t| ≤ 1/2`. -/
lemma abs_mul_exp_sub_one_le {ρ t : ℝ} (ht : |t| ≤ 1 / 2) :
    |ρ * Real.exp t - 1| ≤ 2 * |ρ - 1| + 2 * |t| := by
  have h1 := Real.abs_exp_sub_one_le (ht.trans (by norm_num))
  have h2 : Real.exp t ≤ 2 := by
    have := (abs_le.1 h1).2
    linarith
  have e : ρ * Real.exp t - 1 = (ρ - 1) * Real.exp t + (Real.exp t - 1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ h1)
  rw [abs_mul, abs_of_pos (Real.exp_pos t), mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

lemma sum_uu_bounds {N r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) :
    -((r : ℝ) / N / 4) ≤ (∑ i, uu (d i)) / N ∧ (∑ i, uu (d i)) / N ≤ -((r : ℝ) / N / 6) := by
  have h : ∀ i, -(1 / 4 : ℝ) ≤ uu (d i) ∧ uu (d i) ≤ -(1 / 6) := by
    intro i
    have h1 : (1 : ℝ) ≤ d i := by exact_mod_cast hd i
    have h2 : 1 / (12 * (d i : ℝ)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h3 : 0 ≤ 1 / (12 * (d i : ℝ)) := by positivity
    unfold uu
    constructor <;> linarith
  have l : -((r : ℝ) / 4) ≤ ∑ i, uu (d i) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => (h i).1)
    simp; ring
  have u : ∑ i, uu (d i) ≤ -((r : ℝ) / 6) := by
    refine (sum_le_sum fun i _ => (h i).2).trans (le_of_eq ?_)
    simp; ring
  constructor
  · have := div_le_div_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) N)
    refine le_trans (le_of_eq ?_) this
    ring
  · have := div_le_div_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) N)
    refine this.trans (le_of_eq ?_)
    ring

lemma ratio_Phi {N r : ℕ} (d : Fin r → ℕ) :
    (numFact N d : ℝ) / Phi N d = (numFact N d : ℝ) / mainTerm N d * Real.exp ((∑ i, uu (d i)) / N) := by
  unfold mainTerm
  have := (Phi_pos N d).ne'
  have := Real.exp_ne_zero ((∑ i, uu (d i)) / N)
  field_simp

/-- **Corollary C**, first part, from theorem B. -/
theorem corollaryC_of_theoremB (hB : TheoremB) : CorollaryC := by
  intro Δ eps heps ε hε
  obtain ⟨N1, h1⟩ := hB Δ (min ε 1 / 4) (div_pos (lt_min hε one_pos) (by norm_num))
  have ev : ∀ᶠ N : ℕ in atTop, N1 ≤ N ∧ 4 ≤ N ∧ (N : ℝ) ^ ((1 : ℝ) / 200) ≤ (N : ℝ) / 4 ∧
      eps N ≤ min (1 / (2 * (Δ : ℝ) + 2)) (min ε 1) := by
    have a : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 200) ≤ (N : ℝ) / 4 := by
      have h : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(199 / 200 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)), eventually_gt_atTop 0]
        with N hN hN0
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
      have e : (N : ℝ) ^ ((1 : ℝ) / 200) = (N : ℝ) ^ (-(199 / 200 : ℝ)) * N := by
        conv_rhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNR]; norm_num
      rw [e]
      have := mul_le_mul_of_nonneg_right hN hNR.le
      linarith
    have c : ∀ᶠ N : ℕ in atTop, eps N ≤ min (1 / (2 * (Δ : ℝ) + 2)) (min ε 1) :=
      heps.eventually (ge_mem_nhds (lt_min (by positivity) (lt_min hε one_pos)))
    filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop 4, a, c] with N b1 b2 b3 b4
    exact ⟨b1, b2, b3, b4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  refine ⟨N₀, fun N hN r d hd hr L hL hbig hsmall htwo => ?_⟩
  obtain ⟨hN1, hN4, hroot, heN⟩ := hN₀ N hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN4R : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hlarge : ∀ i ∈ L, (N : ℝ) ^ ((1 : ℝ) / 200) ≤ d i := by
    intro i hi
    rcases eq_or_lt_of_le hL with h2 | h2
    · exact htwo h2 i hi
    have h1c : L.card = 1 := by
      have := card_pos.2 ⟨i, hi⟩
      omega
    have hsum : d i + ∑ k ∈ univ.erase i, d k = N - 1 := by
      rw [← hd.sum]; exact add_sum_erase univ d (mem_univ i)
    have hrest : ∑ k ∈ univ.erase i, d k ≤ Δ * r := by
      have hle : ∀ k ∈ univ.erase i, d k ≤ Δ := by
        intro k hk
        refine hsmall k fun hkL => ?_
        obtain ⟨x, hx⟩ := card_eq_one.1 h1c
        rw [hx, mem_singleton] at hi hkL
        exact (mem_erase.1 hk).1 (hkL.trans hi.symm)
      refine (sum_le_sum hle).trans ?_
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ ((card_le_univ _).trans (by simp))
    have hΔr : (Δ : ℝ) * r ≤ N / 2 := by
      have h3 : eps N ≤ 1 / (2 * (Δ : ℝ) + 2) := heN.trans (min_le_left _ _)
      have h4 : (r : ℝ) ≤ 1 / (2 * (Δ : ℝ) + 2) * N := hr.trans (mul_le_mul_of_nonneg_right h3 hNR.le)
      have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 * (Δ : ℝ) + 2 by positivity)
      have e : (2 * (Δ : ℝ) + 2) * (1 / (2 * (Δ : ℝ) + 2) * N) = N := by
        field_simp
      rw [e] at h5
      have := Nat.cast_nonneg (α := ℝ) r
      nlinarith
    have hR : (N : ℝ) - 1 ≤ d i + (Δ : ℝ) * r := by
      have h : N - 1 ≤ d i + Δ * r := by omega
      have h' : ((N - 1 : ℕ) : ℝ) ≤ ((d i + Δ * r : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub (by omega)] at h'
      push_cast at h'
      exact h'
    linarith
  have h := h1 N hN1 r d hd L hL hlarge hsmall
  rw [ratio_Phi]
  have hu := sum_uu_bounds (N := N) hd.pos
  have hrN : (r : ℝ) / N ≤ eps N := (div_le_iff₀ hNR).2 hr
  have hrN0 : (0 : ℝ) ≤ (r : ℝ) / N := by positivity
  have ht : |(∑ i, uu (d i)) / N| ≤ (r : ℝ) / N / 4 := by
    rw [abs_le]; exact ⟨hu.1, by linarith [hu.2]⟩
  have hmin1 : min ε 1 ≤ 1 := min_le_right _ _
  have hminε : min ε 1 ≤ ε := min_le_left _ _
  have hm : eps N ≤ min ε 1 := heN.trans (min_le_right _ _)
  refine (abs_mul_exp_sub_one_le (by linarith)).trans ?_
  linarith

/-- **Corollary C**, second part, from theorem B. -/
theorem corollaryCSharp_of_theoremB (hB : TheoremB) : CorollaryCSharp := by
  intro Δ N r d hN hd hL
  set t : ℕ → ℝ := fun n => (∑ i, uu (d n i)) / (N n) with ht
  set ρ : ℕ → ℝ := fun n => (numFact (N n) (d n) : ℝ) / mainTerm (N n) (d n) with hρ
  have hρ1 : Tendsto ρ atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N0, h⟩ := hB Δ (ε / 2) (by positivity)
    filter_upwards [hN.eventually_ge_atTop N0] with n hn
    obtain ⟨L, h1, h2, h3⟩ := hL n
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h (N n) hn (r n) (d n) (hd n) L h1 h2 h3) (by linarith)
  have hR : (fun n => (numFact (N n) (d n) : ℝ) / Phi (N n) (d n)) = fun n => ρ n * Real.exp (t n) :=
    funext fun n => ratio_Phi (d n)
  rw [hR]
  have hu := fun n => sum_uu_bounds (N := N n) (hd n).pos
  constructor
  · intro h
    have h1 : Tendsto (fun n => Real.exp (t n)) atTop (𝓝 1) := by
      have h2 := h.div hρ1 one_ne_zero
      rw [div_one] at h2
      refine h2.congr' ?_
      filter_upwards [hρ1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
      simp only [Pi.div_apply]
      rw [mul_div_cancel_left₀ _ hn.ne']
    have h3 : Tendsto t atTop (𝓝 0) := by
      have h4 := h1.log one_ne_zero
      simpa only [Real.log_exp, Real.log_one] using h4
    have h5 : Tendsto (fun n => -6 * t n) atTop (𝓝 0) := by
      simpa using h3.const_mul (-6)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun n => by positivity) (fun n => ?_)
    have := (hu n).2
    simp only [ht]
    linarith
  · intro h
    have h3 : Tendsto t atTop (𝓝 0) := by
      have l : Tendsto (fun n => -((r n : ℝ) / N n / 4)) atTop (𝓝 0) := by
        simpa using (h.div_const 4).neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun n => (hu n).1) (fun n => ?_)
      have := (hu n).2
      have : (0 : ℝ) ≤ (r n : ℝ) / N n / 6 := by positivity
      simp only [ht]
      linarith
    have h4 := hρ1.mul h3.rexp
    rwa [Real.exp_zero, mul_one] at h4

/-! ## Corollary D -/

/-- The pairs (`j`-regular graph, `a`-factor) are the lists of two factors of degrees `a` and `j - a`. -/
lemma card_lists_pair {N a j : ℕ} (haj : a ≤ j) :
    (lists N ![a, j - a] univ).card = ∑ G ∈ regs N j, Zf G a := by
  have hs : sdeg ![a, j - a] univ = j := by
    simp [sdeg, Fin.sum_univ_two]; omega
  rw [card_lists_eq_sum_Tn, hs]
  refine sum_congr rfl fun H hH => ?_
  rw [mem_regs] at hH
  have hu : ∀ F : Fin 2 → SimpleGraph (Fin N), unionG univ F = F 0 ⊔ F 1 := by
    intro F
    have e : (univ : Finset (Fin 2)) = insert 0 {1} := by decide
    unfold unionG
    rw [e, sup_insert, sup_singleton]
  unfold Tn Zf
  refine card_bij' (fun F _ => F 0) (fun F _ => ![F, H \ F]) ?_ ?_ ?_ ?_
  · intro F hF
    rw [decs, mem_filter, mem_lists] at hF
    rw [mem_factorsOf, ← hF.2, hu]
    exact ⟨le_sup_left, hF.1.1 0 (mem_univ _)⟩
  · intro F hF
    rw [mem_factorsOf] at hF
    rw [decs, mem_filter, mem_lists]
    refine ⟨⟨fun i _ => ?_, fun i hi => absurd (mem_univ i) hi, fun x _ y _ hxy => ?_⟩, ?_⟩
    · fin_cases i
      · exact hF.2
      · exact hH.sdiff hF.2 hF.1
    · fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · exact disjoint_sdiff_self_right
      · exact disjoint_sdiff_self_left
      · exact absurd rfl hxy
    · rw [hu]
      exact sup_sdiff_cancel_right hF.1
  · intro F hF
    rw [decs, mem_filter, mem_lists] at hF
    have hd : Disjoint (F 0) (F 1) := hF.1.2.2 0 (mem_univ _) 1 (mem_univ _) (by decide)
    have h1 : H \ F 0 = F 1 := by
      rw [← hF.2, hu, sup_sdiff_left_self, sdiff_eq_left.2 hd.symm]
    funext i
    fin_cases i
    · rfl
    · exact h1
  · intro F _
    rfl

lemma numFact_three {N a j : ℕ} (haj : a ≤ j) (hj : j ≤ N - 1) :
    numFact N ![a, j - a, N - 1 - j] = ∑ G ∈ regs N j, Zf G a := by
  set d : Fin 3 → ℕ := ![a, j - a, N - 1 - j] with hd
  set J : Finset (Fin 3) := univ.map (Fin.castSuccEmb (n := 2)) with hJ
  have hJ2 : J ∪ {2} = univ := by rw [hJ]; decide
  have hdis : Disjoint J {2} := by rw [hJ]; decide
  have hcomp : d ∘ Fin.castSuccEmb (n := 2) = ![a, j - a] := by
    funext i; fin_cases i <;> rfl
  have hsJ : sdeg d J = j := by
    rw [sdeg, hJ, sum_map, Fin.sum_univ_two]
    change a + (j - a) = j
    omega
  have h := Tn_union (N := N) d J {2} hdis ⊤
  rw [hJ2, ← numFact_eq_Tn, filter_true_of_mem fun F _ => le_top] at h
  rw [h, ← card_lists_pair haj, ← hcomp, ← card_lists_map, ← hJ, card_eq_sum_ones]
  refine sum_congr rfl fun F hF => Tn_single (2 : Fin 3) ?_
  have h1 := (mem_regs.1 (unionG_mem_regs hF)).compl
  rw [hsJ] at h1
  rw [top_sdiff]
  exact h1

/-- **Corollary D**, first statement, conditional on the local estimate. -/
theorem corollaryDMean_of_local (hloc : LocalEstimate) : CorollaryDMean := by
  intro Δ ε hε
  have hR := regularCount_of_local hloc
  obtain ⟨C, ω, e, N1, hC, he, heω, hest⟩ := hloc Δ
  have hω : 0 < ω := he.trans heω
  set η : ℝ := min ε 1 / 10 with hηdef
  have hηpos : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have hη : η ≤ 1 / 10 := by
    have := min_le_right ε 1
    rw [hηdef]; linarith
  have hηε : 4 * η ≤ ε := by
    have := min_le_left ε 1
    have : (0 : ℝ) ≤ min ε 1 := (lt_min hε one_pos).le
    rw [hηdef]; linarith
  clear hηdef
  clear_value η
  obtain ⟨N2, h2⟩ := hR η hηpos
  have ev : ∀ᶠ N : ℕ in atTop, (N1 ≤ N ∧ N2 ≤ N ∧ 4 ≤ N) ∧ C * (bN N : ℝ) ^ (-(1 + ω)) ≤ η ∧
      1 ≤ bN N ∧ ((bN N : ℝ) + 1) ^ 4 / N ≤ min (η / 100) (1 / 168) ∧ (1 : ℝ) / N ≤ η := by
    have a3 : ∀ᶠ N : ℕ in atTop, C * (bN N : ℝ) ^ (-(1 + ω)) ≤ η := by
      have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 + ω by linarith)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_bN)).const_mul C
      rw [mul_zero] at h
      exact h.eventually (ge_mem_nhds hηpos)
    have a7 : ∀ᶠ N : ℕ in atTop, ((bN N : ℝ) + 1) ^ 4 / N ≤ min (η / 100) (1 / 168) :=
      tendsto_bN_pow.eventually (ge_mem_nhds (lt_min (by positivity) (by positivity)))
    have a8 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) / N ≤ η :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).eventually (ge_mem_nhds hηpos)
    filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, eventually_ge_atTop 4, a3,
      tendsto_bN.eventually_ge_atTop 1, a7, a8] with N b1 b2 b3 c1 c2 c3 c4
    exact ⟨⟨b1, b2, b3⟩, c1, c2, c3, c4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  refine ⟨N₀, fun N hN a j ha haΔ haj hj hea hej => ?_⟩
  obtain ⟨⟨hN1, hN2, hN4⟩, hsm, hb1, hpow, hinv⟩ := hN₀ N hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hBja := Bf_pos N j a
  have hcount : j ≤ N - 2 → |((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) j - 1| ≤ η :=
    fun h => h2 N hN2 j (by omega) h hej
  have hpos : j ≤ N - 2 → (0 : ℝ) < (regs N j : Finset (SimpleGraph (Fin N))).card := by
    intro h
    have h1 := (abs_le.1 (hcount h)).1
    have hB := Bf_pos N (N - 1) j
    have h3 : (0 : ℝ) < ((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) j := by
      linarith
    have h4 := mul_pos h3 hB
    rwa [div_mul_cancel₀ _ hB.ne'] at h4
  have hne : (regs N j : Finset (SimpleGraph (Fin N))).Nonempty := by
    by_cases h : j ≤ N - 2
    · exact card_pos.1 (by exact_mod_cast hpos h)
    · have e : j = N - 1 := by omega
      exact ⟨⊤, mem_regs.2 (e ▸ isRegular_top)⟩
  by_cases hjb : bN N ≤ j
  · have hX := (hest N hN1 j a hjb hj ha haΔ hej hea).1
    have hXb : C * (j : ℝ) ^ (-(1 + ω)) ≤ η := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hsm
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < bN N by omega))
        (by exact_mod_cast hjb) (by linarith)
    have hm : |avg (regs N j) (Xv j a) - 1| ≤ η := (abs_avg_sub_one_le hne _).trans (hX.trans hXb)
    have e1 : avg (regs N j) (fun G => (Zf G a : ℝ)) / Bf N j a
        = avg (regs N j) (Xv j a) * Real.exp (uu a / N) := by
      have h : ∑ G ∈ regs N j, (Zf G a : ℝ)
          = Bf N j a * Real.exp (uu a / N) * ∑ G ∈ regs N j, Xv j a G := by
        rw [mul_sum]
        exact sum_congr rfl fun G _ => Zf_eq_mul_Xv j a G
      unfold avg
      rw [h]
      field_simp
    have ht : |uu a / N| ≤ η := by
      have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have h3 : 1 / (12 * (a : ℝ)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h4 : 0 ≤ 1 / (12 * (a : ℝ)) := by positivity
      have h5 : |uu a| ≤ 1 := by
        unfold uu
        rw [abs_le]; constructor <;> linarith
      rw [abs_div, abs_of_pos hNR]
      exact (div_le_div_of_nonneg_right h5 hNR.le).trans hinv
    rw [e1]
    refine (abs_mul_exp_sub_one_le (ht.trans (by linarith))).trans ?_
    linarith
  · have hjb' : j ≤ bN N := by omega
    have hj2 : j ≤ N - 2 := by
      have h1 := hpow.trans (min_le_right _ _)
      rw [div_le_div_iff₀ hNR (by norm_num), one_mul] at h1
      have h2 : ((bN N : ℝ) + 1) ≤ ((bN N : ℝ) + 1) ^ 4 :=
        le_self_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (bN N); linarith) (by norm_num)
      have h3 : ((bN N + 2 : ℕ) : ℝ) ≤ N := by
        push_cast
        have := Nat.cast_nonneg (α := ℝ) (bN N)
        linarith
      have h4 : bN N + 2 ≤ N := by exact_mod_cast h3
      omega
    have hjR : (j : ℝ) ≤ (bN N : ℝ) + 1 := by
      have : (j : ℝ) ≤ bN N := by exact_mod_cast hjb'
      linarith
    have hj4 : (j : ℝ) ^ 4 ≤ ((bN N : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hjR 4
    have hsum : ∑ i, ![a, j - a] i = j := by
      simp [Fin.sum_univ_two]; omega
    have hbig : 168 * j ^ 2 ≤ N := by
      have h1 := hpow.trans (min_le_right _ _)
      rw [div_le_div_iff₀ hNR (by norm_num), one_mul] at h1
      have h2 : j ^ 2 ≤ j ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 4 := by exact_mod_cast h2
      have h4 : ((168 * j ^ 2 : ℕ) : ℝ) ≤ N := by
        push_cast
        linarith
      exact_mod_cast h4
    have hl := Small.lists_estimate (N := N) (a := ![a, j - a])
      (fun i => by fin_cases i <;> simp <;> omega) (by norm_num)
      (fun i => by
        fin_cases i
        · exact hea
        · change Even (N * (j - a))
          rw [Nat.mul_sub]
          exact (Nat.even_sub (Nat.mul_le_mul_left _ haj.le)).2 (iff_of_true hej hea))
      (by rw [hsum]; exact hbig) hN4
    rw [hsum] at hl
    obtain ⟨hlpos, hlog⟩ := hl
    have hphi : phiJ N ![a, j - a] univ = Bf N j a := by
      have hs : sdeg ![a, j - a] univ = j := hsum
      unfold phiJ Bf
      rw [hs, Fin.prod_univ_two, card_univ, Fintype.card_fin]
      simp
    rw [hphi] at hlog
    set L : ℝ := ((lists N ![a, j - a] univ).card : ℝ) with hL
    have hLpos : 0 < L := by rw [hL]; exact_mod_cast hlpos
    have hBD := Bf_pos N (N - 1) j
    set q : ℝ := L / (Bf N (N - 1) j * Bf N j a) with hq
    have hq0 : 0 < q := div_pos hLpos (mul_pos hBD hBja)
    have hqlog : |Real.log q| ≤ η := by
      rw [hq, Real.log_div hLpos.ne' (mul_pos hBD hBja).ne']
      refine hlog.trans ?_
      have h1 := hpow.trans (min_le_left _ _)
      rw [div_le_div_iff₀ hNR (by norm_num)] at h1
      rw [div_le_iff₀ hNR]
      linarith
    have hq1 : |q - 1| ≤ 2 * η := by
      have h := Real.abs_exp_sub_one_le (hqlog.trans (by linarith))
      rw [Real.exp_log hq0] at h
      linarith
    set p : ℝ := ((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) j with hp
    have hp1 : |p - 1| ≤ η := hcount hj2
    have hp0 : 0 < p := div_pos (hpos hj2) hBD
    have e1 : avg (regs N j) (fun G => (Zf G a : ℝ)) / Bf N j a = q / p := by
      have h : ∑ G ∈ regs N j, (Zf G a : ℝ) = L := by
        rw [hL, card_lists_pair haj.le]; push_cast; rfl
      have := (hpos hj2).ne'
      unfold avg
      rw [h, hq, hp]
      field_simp
    rw [e1, div_sub_one hp0.ne', abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
    have h1 := abs_le.1 hq1
    have h2 := abs_le.1 hp1
    have h3 : |q - p| ≤ 3 * η := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : 3 * η ≤ 4 * η * p := by
      have h5 : (3 : ℝ) / 4 ≤ p := by linarith [h2.1]
      have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 4 * η by linarith)
      linarith
    exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right hηε hp0.le))

/-- **Corollary D**, second statement, conditional on the local estimate. -/
theorem corollaryDCount_of_local (hloc : LocalEstimate) : CorollaryDCount := by
  intro Δ ε hε
  set η : ℝ := min ε 1 / 10 with hηdef
  have hηpos : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have hη : η ≤ 1 / 10 := by
    have := min_le_right ε 1
    rw [hηdef]; linarith
  have hηε : 10 * η ≤ ε := by
    have := min_le_left ε 1
    rw [hηdef]; linarith
  clear hηdef
  clear_value η
  obtain ⟨N1, h1⟩ := corollaryDMean_of_local hloc Δ η hηpos
  obtain ⟨N2, h2⟩ := regularCount_of_local hloc η hηpos
  have ev : ∀ᶠ N : ℕ in atTop, N1 ≤ N ∧ N2 ≤ N ∧ (1 : ℝ) / N ≤ η := by
    have a8 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) / N ≤ η :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).eventually (ge_mem_nhds hηpos)
    filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, a8] with N b1 b2 b3
    exact ⟨b1, b2, b3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  refine ⟨N₀, fun N hN a j ha haΔ haj hj hea hej => ?_⟩
  obtain ⟨hN1, hN2, hinv⟩ := hN₀ N hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set d : Fin 3 → ℕ := ![a, j - a, N - 1 - j] with hd
  have hdpos : ∀ i, 0 < d i := by
    intro i
    rw [hd]
    fin_cases i <;> simp <;> omega
  have hm := h1 N hN1 a j ha haΔ haj (by omega) hea hej
  have hp := h2 N hN2 j (by omega) (by omega) hej
  set p : ℝ := ((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) j with hpdef
  set m : ℝ := avg (regs N j) (fun G => (Zf G a : ℝ)) / Bf N j a with hmdef
  have hBD := Bf_pos N (N - 1) j
  have hBja := Bf_pos N j a
  have hcardpos : (0 : ℝ) < (regs N j : Finset (SimpleGraph (Fin N))).card := by
    have h3 : (0 : ℝ) < p := by linarith [(abs_le.1 hp).1]
    have h4 := mul_pos h3 hBD
    rwa [hpdef, div_mul_cancel₀ _ hBD.ne'] at h4
  have hPhi : Phi N d = Bf N (N - 1) j * Bf N j a := by
    unfold Phi Bf
    rw [Fin.prod_univ_three]
    change cc ^ 2 * W N (N - 1) / (W N a * W N (j - a) * W N (N - 1 - j)) = _
    have := W_ne N j
    have := W_ne N a
    have := W_ne N (j - a)
    have := W_ne N (N - 1 - j)
    field_simp
  have hratio : (numFact N d : ℝ) / Phi N d = p * m := by
    have h : (numFact N d : ℝ) = ∑ G ∈ regs N j, (Zf G a : ℝ) := by
      rw [hd, numFact_three haj.le (by omega)]; push_cast; rfl
    have := hcardpos.ne'
    rw [h, hPhi, hpdef, hmdef]
    unfold avg
    field_simp
  have hpm : |p * m - 1| ≤ 3 * η := by
    have h3 := abs_le.1 hp
    have h4 := abs_le.1 hm
    have e : p * m - 1 = (p - 1) * m + (m - 1) := by ring
    have hm0 : |m| ≤ 2 := by rw [abs_le]; constructor <;> linarith [h4.1, h4.2]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h5 := mul_le_mul hp hm0 (abs_nonneg _) hηpos.le
    linarith
  refine ⟨by rw [hratio]; linarith, ?_⟩
  have ht : |(∑ i, uu (d i)) / N| ≤ η := by
    have h := sum_uu_bounds (N := N) hdpos
    have h3 : |(∑ i, uu (d i)) / N| ≤ (1 : ℝ) / N := by
      have e : ((3 : ℕ) : ℝ) / N / 4 ≤ 1 / N := by
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right (by norm_num) hNR.le
      have e0 : (0 : ℝ) ≤ ((3 : ℕ) : ℝ) / N / 6 := by positivity
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
    exact h3.trans hinv
  have e : (numFact N d : ℝ) / mainTerm N d = p * m * Real.exp (-((∑ i, uu (d i)) / N)) := by
    rw [← hratio, ratio_Phi d, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [e]
  refine (abs_mul_exp_sub_one_le (by rw [abs_neg]; linarith)).trans ?_
  rw [abs_neg]
  linarith

/-- Corollaries C and D from the local estimate only. -/
theorem corollaries_of_local (hloc : LocalEstimate) :
    CorollaryC ∧ CorollaryCSharp ∧ CorollaryDMean ∧ CorollaryDCount :=
  ⟨corollaryC_of_theoremB (theoremB_of_local hloc), corollaryCSharp_of_theoremB (theoremB_of_local hloc),
    corollaryDMean_of_local hloc, corollaryDCount_of_local hloc⟩

end

end BoundedDegree
