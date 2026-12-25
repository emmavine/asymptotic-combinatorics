module

public import ArcMarginals.Blocks.Direct.Theorem

@[expose] public section

/-!
# The criterion for direct arcs: the average over `F` and the passage to exact marginals
-/

set_option maxHeartbeats 800000

namespace Blocks.Direct

open Finset Filter Topology Realization Blocks

theorem direct_theorem : DirectTheorem := by
  intro a a' B D ha ha1 ha' haa hB hD nn
  obtain ⟨C₀, hm⟩ := Realization.realization (a / 2) (B + 2) (D + 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨n₁, εm, hεm, hm⟩ := hm nn
  set j : ℕ := ⌈((B + 1) + 3 * (D + 1)) / a⌉₊ with hj
  have aj : (B + 1) + 3 * (D + 1) ≤ a * j := by
    have := Nat.le_ceil (((B + 1) + 3 * (D + 1)) / a)
    rw [← hj, div_le_iff₀ ha] at this
    linarith
  set ρ : ℕ → ℝ := fun n => (n : ℝ) ^ (a' - a) with hρ
  set η : ℕ → ℝ := fun n => eta a a' B D j n with hη
  set δ : ℕ → ℝ := fun n => 3 * (η n + 2 * ρ n) + 1 / n with hδ
  set ε : ℕ → ℝ := fun n => |εm n| + η n + δ n + D * (ρ n * Real.log n) with hε
  -- limits
  have ρt : Tendsto ρ atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < a - a' by linarith)).comp tendsto_natCast_atTop_atTop
    refine this.congr fun n => ?_
    simp only [hρ, Function.comp, neg_sub]
  have est := fun n (hn : 1 ≤ n) => estimates a a' B D j n hn ha' haa ha1 hD aj
  have F0t : Tendsto (fun n => F0 a a' n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using ρt.const_mul 3)
    · filter_upwards [eventually_ge_atTop 1] with n hn using (est n hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn using (est n hn).2.1
  set K : ℝ := 8 * (j : ℝ) ^ 2 + 8 * (3 / 2) ^ j with hK
  set K' : ℝ := 4 * j + 48 * (2 : ℝ) ^ ((B + 1) / (D + 1) + 2) * 2 ^ j * (3 / 2) ^ j with hK'
  have ηt : Tendsto η atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using F0t.const_mul K')
    · filter_upwards [eventually_ge_atTop 1] with n hn using (est n hn).2.2.2.1
    · filter_upwards [eventually_ge_atTop 1] with n hn using (est n hn).2.2.2.2
  have δt : Tendsto δ atTop (𝓝 0) := by
    have := ((ηt.add (ρt.const_mul 2)).const_mul 3).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [hδ] using this
  have logt : Tendsto (fun n : ℕ => ρ n * Real.log n) atTop (𝓝 0) := by
    have := ((isLittleO_log_rpow_atTop (show 0 < a - a' by linarith)).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [hρ, Function.comp]
    rw [show a' - a = -(a - a') by ring, Real.rpow_neg n0.le, div_eq_mul_inv, mul_comm]
  have εt : Tendsto ε atTop (𝓝 0) := by
    have := ((hεm.abs.add ηt).add δt).add (logt.const_mul D)
    simpa [hε] using this
  -- the rank
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have ev : ∀ᶠ n : ℕ in atTop, Large a a' B D nn j n ∧ δ n ≤ 1 / 2 ∧ n₁ ≤ n := by
    have normt : ∀ᶠ n : ℕ in atTop, (9 / 4 : ℝ) ≤ (n : ℝ) ^ (a / 2) :=
      ((tendsto_rpow_atTop (by linarith : 0 < a / 2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have losst : ∀ᶠ n : ℕ in atTop, K * F0 a a' n ≤ 1 / 2 :=
      (by simpa using F0t.const_mul K : Tendsto (fun n => K * F0 a a' n) atTop (𝓝 0)).eventually_le_const half
    filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (nn 0),
      eventually_ge_atTop (nn ⌈(D + 1) * j⌉₊), F0t.eventually_le_const half, losst,
      ηt.eventually_le_const half, normt, δt.eventually_le_const half, eventually_ge_atTop n₁]
      with n h8 h0 hC hF hl he hnorm hd h1
    refine ⟨⟨h8, h0, hC, hF, (est n (by omega)).2.2.1.trans hl, he, ?_⟩, hd, h1⟩
    have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have e : (n : ℝ) ^ (-(a / 2)) = (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (-a) := by
      rw [← Real.rpow_add n0]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg n0.le _)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨n₀, ε, εt, fun n hn V S _ _ _ _ row col W hsys => ?_⟩
  obtain ⟨hL, hδ2, hn1'⟩ := hn₀ n hn
  have h := hsys.toAnalytic
  have hn8 := hL.eight
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have n0 : (0 : ℝ) < n := by linarith
  have hmain : MainAt (a / 2) (B + 2) (D + 2) C₀ (εm n) nn n := fun U _ _ W r cls hU =>
    hm n hn1' U W r cls hU
  have W0 := h.nonneg
  have η0 : 0 ≤ η n := (est n (by omega)).2.2.2.1
  have η2 : η n ≤ 1 / 2 := hL.etahalf
  have ρ0 : 0 ≤ ρ n := Real.rpow_nonneg n0.le _
  have δ0 : 0 ≤ δ n := by positivity
  -- sufficiency, with the entropy
  have suff : DirectCondition row col W → ∃ ν : Equiv.Perm V → ℝ, CircuitLaw W ν ∧
      (∀ x y, marg ν x y = W x y) ∧
      matEntropy W - Fintype.card V - ε n * Fintype.card V ≤ entropy ν := by
    rintro ⟨νF, ν0, ν1, νimp, νm⟩
    classical
    have hFW : ∀ F, νF F ≠ 0 → ∀ p ∈ F, W p.1 p.2 ≠ 0 := by
      intro F hF p hp
      have hd := (νimp F hF).direct p.1 p.2 hp
      have hpos : 0 < νF F := lt_of_le_of_ne (ν0 F) (Ne.symm hF)
      have hle : νF F ≤ W p.1 p.2 := by
        rw [← νm p.1 p.2 hd.1 hd.2.1]
        exact single_le_sum (fun G _ => ν0 G) (mem_filter.2 ⟨mem_univ _, hp⟩)
      exact (hpos.trans_le hle).ne'
    set L : ℝ := -((Fintype.card V : ℝ) * (1 + ε n)) with hLdef
    set Good : Equiv.Perm V → Prop := fun σ => IsCircuit σ ∧ OnSupport W σ with hGood
    set P : Set (Equiv.Perm V → ℝ) :=
      {π | π ∈ stdSimplex ℝ (Equiv.Perm V) ∧ (∀ σ, ¬ Good σ → π σ = 0) ∧ L ≤ gent W π} with hP
    -- the probability that `F` governs a given row or column
    have ρrow : ∀ x, ∑ F ∈ univ.filter (fun F : Finset (V × V) => x ∈ F.image Prod.fst), νF F ≤ ρ n := by
      intro x
      set T := univ.filter fun y => col x ≠ row x ∧ row y ≠ col y ∧ row x = col y with hT
      have h1 : ∑ F ∈ univ.filter (fun F : Finset (V × V) => x ∈ F.image Prod.fst), νF F
          ≤ ∑ y ∈ T, ∑ F ∈ univ.filter (fun F => (x, y) ∈ F), νF F := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun F _ => ?_
        have h0 : 0 ≤ ∑ y ∈ T, if (x, y) ∈ F then νF F else 0 :=
          sum_nonneg fun y _ => by split_ifs; exacts [ν0 F, le_rfl]
        split_ifs with hx
        · by_cases hF : νF F = 0
          · rw [hF]; simp
          obtain ⟨y, hy⟩ := mem_dom.1 hx
          have hd := (νimp F hF).direct x y hy
          have hy' : (x, y) ∈ F := hy
          refine le_trans ?_ (single_le_sum (f := fun y => if (x, y) ∈ F then νF F else 0)
            (fun y _ => by split_ifs; exacts [ν0 F, le_rfl]) (mem_filter.2 ⟨mem_univ y, hd⟩ : y ∈ T))
          rw [if_pos hy']
        · exact h0
      refine h1.trans ?_
      have h2 : ∑ y ∈ T, ∑ F ∈ univ.filter (fun F => (x, y) ∈ F), νF F ≤ T.card * (n : ℝ) ^ (-a) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun y hy => ?_
        obtain ⟨-, h3, h4, -⟩ := mem_filter.1 hy
        rw [νm x y h3 h4]
        exact entry_le h hL.nn0 x y
      have h5 : (T.card : ℝ) ≤ (n : ℝ) ^ a' := by
        refine le_trans (Nat.cast_le.2 (card_le_card (t := univ.filter fun y => col y = row x ∧ row y ≠ col y)
          fun y hy => ?_)) ?_
        · obtain ⟨-, -, h4, h6⟩ := mem_filter.1 hy
          exact mem_filter.2 ⟨mem_univ _, h6.symm, h4⟩
        rw [passage_card h (row x)]
        exact hsys.passages _
      refine h2.trans ((mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg n0.le _)).trans_eq ?_)
      rw [← Real.rpow_add n0, ← sub_eq_add_neg]
    have ρcol : ∀ y, ∑ F ∈ univ.filter (fun F : Finset (V × V) => y ∈ F.image Prod.snd), νF F ≤ ρ n := by
      intro y
      set T := univ.filter fun x => col x ≠ row x ∧ row y ≠ col y ∧ row x = col y with hT
      have h1 : ∑ F ∈ univ.filter (fun F : Finset (V × V) => y ∈ F.image Prod.snd), νF F
          ≤ ∑ x ∈ T, ∑ F ∈ univ.filter (fun F => (x, y) ∈ F), νF F := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun F _ => ?_
        have h0 : 0 ≤ ∑ x ∈ T, if (x, y) ∈ F then νF F else 0 :=
          sum_nonneg fun x _ => by split_ifs; exacts [ν0 F, le_rfl]
        split_ifs with hy
        · by_cases hF : νF F = 0
          · rw [hF]; simp
          obtain ⟨x, hx⟩ := mem_img.1 hy
          have hd := (νimp F hF).direct x y hx
          have hx' : (x, y) ∈ F := hx
          refine le_trans ?_ (single_le_sum (f := fun x => if (x, y) ∈ F then νF F else 0)
            (fun x _ => by split_ifs; exacts [ν0 F, le_rfl]) (mem_filter.2 ⟨mem_univ x, hd⟩ : x ∈ T))
          rw [if_pos hx']
        · exact h0
      refine h1.trans ?_
      have h2 : ∑ x ∈ T, ∑ F ∈ univ.filter (fun F => (x, y) ∈ F), νF F ≤ T.card * (n : ℝ) ^ (-a) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun x hx => ?_
        obtain ⟨-, h3, h4, -⟩ := mem_filter.1 hx
        rw [νm x y h3 h4]
        exact entry_le h hL.nn0 x y
      have h5 : (T.card : ℝ) ≤ (n : ℝ) ^ a' := by
        refine le_trans (Nat.cast_le.2 (card_le_card (t := univ.filter fun x => row x = col y ∧ col x ≠ row x)
          fun x hx => ?_)) (hsys.passages _)
        obtain ⟨-, h3, -, h6⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_univ _, h6, h3⟩
      refine h2.trans ((mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg n0.le _)).trans_eq ?_)
      rw [← Real.rpow_add n0, ← sub_eq_add_neg]
    -- few arcs in `F`
    have cardF : ∀ F, Imposable row col F → (F.card : ℝ) ≤ Fintype.card V * ρ n := by
      intro F hF
      have h1 : (F.image Prod.fst).card = F.card := card_image_of_injOn fun p hp q hq e =>
        Prod.ext e ((hF.matching p hp q hq).1 e)
      have h2 : ((F.image Prod.fst).card : ℝ) ≤ Fintype.card S * (n : ℝ) ^ a' := by
        have sub : F.image Prod.fst ⊆ univ.biUnion fun s => univ.filter fun x => row x = s ∧ col x ≠ row x := by
          intro x hx
          obtain ⟨y, hy⟩ := mem_dom.1 hx
          exact mem_biUnion.2 ⟨row x, mem_univ _, mem_filter.2 ⟨mem_univ _, rfl, (hF.direct x y hy).1⟩⟩
        refine le_trans (Nat.cast_le.2 ((card_le_card sub).trans card_biUnion_le)) ?_
        rw [Nat.cast_sum, ← card_univ, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun s _ => hsys.passages s
      have h3 : (Fintype.card S : ℝ) * (n : ℝ) ^ a ≤ Fintype.card V := by
        have e : Fintype.card V = ∑ s : S, (univ.filter fun x => row x = s).card := by
          rw [← card_univ]
          exact card_eq_sum_card_fiberwise fun _ _ => mem_univ _
        rw [e, Nat.cast_sum, ← card_univ, ← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun s _ => ?_
        obtain ⟨x, hx⟩ := hsys.nonempty s
        rw [← hx]
        exact block_large h hL.nn0 (by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 ρ0
      have e : (Fintype.card S : ℝ) * (n : ℝ) ^ a * ρ n = Fintype.card S * (n : ℝ) ^ a' := by
        rw [mul_assoc]
        congr 1
        show (n : ℝ) ^ a * (n : ℝ) ^ (a' - a) = (n : ℝ) ^ a'
        rw [← Real.rpow_add n0]; congr 1; ring
      rw [← h1]
      exact h2.trans (e ▸ h4)
    -- approximate realization of the matrices near `W`
    have happ : ∀ U, Nbhd W U (δ n) → (∀ x y, (col x ≠ row x ∧ row y ≠ col y) → U x y = W x y) →
        ∃ π ∈ P, (∀ x y, |marg π x y - U x y| ≤ (η n + 2 * ρ n) * U x y) ∧
          ∀ x y, (col x ≠ row x ∧ row y ≠ col y) → marg π x y = U x y := by
      intro U hU hUfix
      have one : ∀ F, νF F ≠ 0 → ∃ (π : Equiv.Perm V → ℝ) (Z : V → V → ℝ), CircuitLaw W π ∧
          (∀ x y, marg π x y = (if (x, y) ∈ F then 1 else 0) + Z x y) ∧
          (∀ x y, col x ≠ row x → row y ≠ col y → Z x y = 0) ∧
          (∀ x y, x ∈ F.image Prod.fst ∨ y ∈ F.image Prod.snd → Z x y = 0) ∧
          (∀ x y, ¬ (col x ≠ row x ∧ row y ≠ col y) → x ∉ F.image Prod.fst → y ∉ F.image Prod.snd →
            |Z x y - U x y| ≤ η n * U x y) ∧
          -((Fintype.card V : ℝ) * (1 + |εm n| + η n + δ n)) - F.card * (D * Real.log n) ≤ gent W π :=
        fun F hF => imposed_law hsys hmain hU δ0 hδ2 hL hB hD ha' haa ha1 aj (νimp F hF) (hFW F hF)
      choose πF ZF hlaw hmarg hdir hdom hclose hgent using one
      set π' : Finset (V × V) → Equiv.Perm V → ℝ := fun F => if hF : νF F ≠ 0 then πF F hF else 0 with hπ'
      have π'eq : ∀ F (hF : νF F ≠ 0), π' F = πF F hF := fun F hF => dif_pos hF
      set I : Finset (Finset (V × V)) := univ.filter fun F => νF F ≠ 0 with hI
      have Imem : ∀ F ∈ I, νF F ≠ 0 := fun F hF => (mem_filter.1 hF).2
      have I1 : ∑ F ∈ I, νF F = 1 := by rw [hI, sum_filter_ne_zero]; exact ν1
      set π : Equiv.Perm V → ℝ := ∑ F ∈ I, νF F • π' F with hπ
      have πapp : ∀ σ, π σ = ∑ F ∈ I, νF F * π' F σ := fun σ => by
        simp [hπ, Finset.sum_apply]
      have simp' : ∀ F ∈ I, π' F ∈ stdSimplex ℝ (Equiv.Perm V) := fun F hF => by
        rw [π'eq F (Imem F hF)]
        exact ⟨(hlaw F (Imem F hF)).nonneg, (hlaw F (Imem F hF)).sum_one⟩
      have πsimp : π ∈ stdSimplex ℝ (Equiv.Perm V) :=
        (convex_stdSimplex ℝ _).sum_mem (fun F _ => ν0 F) I1 simp'
      have πgood : ∀ σ, ¬ Good σ → π σ = 0 := by
        intro σ hσ
        rw [πapp]
        refine sum_eq_zero fun F hF => ?_
        rw [π'eq F (Imem F hF)]
        by_contra c
        exact hσ ((hlaw F (Imem F hF)).supp σ (right_ne_zero_of_mul c))
      have πgent : L ≤ gent W π := by
        have hc := (gent_concave W).le_map_sum (t := I) (w := νF) (p := π') (fun F _ => ν0 F) I1 simp'
        rw [← hπ] at hc
        refine le_trans ?_ hc
        have e : L = ∑ F ∈ I, νF F • L := by
          simp only [smul_eq_mul]; rw [← sum_mul, I1, one_mul]
        rw [e]
        refine sum_le_sum fun F hF => ?_
        simp only [smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (ν0 F)
        have hF' := Imem F hF
        rw [π'eq F hF']
        refine le_trans ?_ (hgent F hF')
        have h1 := cardF F (νimp F hF')
        have h2 : 0 ≤ D * Real.log n := mul_nonneg (by linarith) (Real.log_nonneg n1)
        have h3 := mul_le_mul_of_nonneg_right h1 h2
        have e : L = -((Fintype.card V : ℝ) * (1 + |εm n| + η n + δ n))
            - Fintype.card V * ρ n * (D * Real.log n) := by
          rw [hLdef]; simp only [hε]; ring
        rw [e]
        linarith
      set Zm : V → V → ℝ := fun x y => ∑ F ∈ I, νF F * (if hF : νF F ≠ 0 then ZF F hF x y else 0) with hZm
      have πmarg : ∀ x y, marg π x y
          = (∑ F ∈ univ.filter (fun F => (x, y) ∈ F), νF F) + Zm x y := by
        intro x y
        have e1 : marg π x y = ∑ F ∈ I, νF F * marg (π' F) x y := by
          rw [← margL_apply, hπ, map_sum]
          simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, margL_apply]
        have e2 : ∑ F ∈ univ.filter (fun F => (x, y) ∈ F), νF F
            = ∑ F ∈ I, νF F * (if (x, y) ∈ F then 1 else 0) := by
          rw [hI, sum_filter, sum_filter]
          refine sum_congr rfl fun F _ => ?_
          by_cases hF : νF F = 0 <;> simp [hF]
        rw [e1, e2, hZm, ← sum_add_distrib]
        refine sum_congr rfl fun F hF => ?_
        rw [π'eq F (Imem F hF), hmarg F (Imem F hF), dif_pos (Imem F hF), mul_add]
      have πdir : ∀ x y, (col x ≠ row x ∧ row y ≠ col y) → marg π x y = U x y := by
        intro x y hxy
        have z : Zm x y = 0 := sum_eq_zero fun F hF => by
          rw [dif_pos (Imem F hF), hdir F (Imem F hF) x y hxy.1 hxy.2, mul_zero]
        rw [πmarg, z, add_zero, νm x y hxy.1 hxy.2, hUfix x y hxy]
      refine ⟨π, ⟨πsimp, πgood, πgent⟩, fun x y => ?_, πdir⟩
      have U0 := hU.bisto.nonneg x y
      by_cases hxy : col x ≠ row x ∧ row y ≠ col y
      · rw [πdir x y hxy, sub_self, abs_zero]
        positivity
      have noF : ∑ F ∈ univ.filter (fun F => (x, y) ∈ F), νF F = 0 := by
        refine sum_eq_zero fun F hF => ?_
        by_contra c
        have := (νimp F c).direct x y (mem_filter.1 hF).2
        exact hxy ⟨this.1, this.2.1⟩
      rw [πmarg, noF, zero_add]
      set good : Finset (V × V) → Prop := fun F => x ∉ F.image Prod.fst ∧ y ∉ F.image Prod.snd with hgood
      have up : Zm x y ≤ (1 + η n) * U x y := by
        have e : (1 + η n) * U x y = ∑ F ∈ I, νF F * ((1 + η n) * U x y) := by rw [← sum_mul, I1, one_mul]
        rw [e]
        refine sum_le_sum fun F hF => mul_le_mul_of_nonneg_left ?_ (ν0 F)
        have hF' := Imem F hF
        rw [dif_pos hF']
        by_cases hg : good F
        · have := (abs_le.1 (hclose F hF' x y hxy hg.1 hg.2)).2
          linarith
        · rw [hdom F hF' x y (by
            simp only [hgood, not_and_or, not_not] at hg
            exact hg)]
          exact mul_nonneg (by linarith) U0
      have mass : 1 - 2 * ρ n ≤ ∑ F ∈ I.filter good, νF F := by
        have h1 := sum_filter_add_sum_filter_not I good νF
        have h2 : ∑ F ∈ I.filter (fun F => ¬ good F), νF F ≤ ρ n + ρ n := by
          refine le_trans ?_ (add_le_add (ρrow x) (ρcol y))
          simp only [hI, sum_filter]
          rw [← sum_add_distrib]
          refine sum_le_sum fun F _ => ?_
          have := ν0 F
          by_cases h3 : x ∈ F.image Prod.fst <;> by_cases h4 : y ∈ F.image Prod.snd <;>
            simp only [hgood, h3, h4, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
              if_true, if_false, ne_eq, ite_self] <;> (try split_ifs) <;> linarith
        linarith [I1]
      have low : (1 - η n) * U x y * (1 - 2 * ρ n) ≤ Zm x y := by
        have c0 : 0 ≤ (1 - η n) * U x y := mul_nonneg (by linarith) U0
        refine (mul_le_mul_of_nonneg_left mass c0).trans ?_
        rw [mul_sum, sum_filter]
        refine sum_le_sum fun F hF => ?_
        have hF' := Imem F hF
        rw [dif_pos hF']
        split_ifs with hg
        · have := (abs_le.1 (hclose F hF' x y hxy hg.1 hg.2)).1
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith) (ν0 F)
        · rw [hdom F hF' x y (by
            simp only [hgood, not_and_or, not_not] at hg
            exact hg), mul_zero]
      rw [abs_le]
      have p1 := mul_nonneg (mul_nonneg η0 ρ0) U0
      have p2 := mul_nonneg ρ0 U0
      constructor
      · nlinarith
      · nlinarith
    -- exactness
    have hbi : Bistochastic W := ⟨h.nonneg, h.row_sum, h.col_sum⟩
    have hεδ : (η n + 2 * ρ n) * (1 + δ n) < δ n := by
      have h1 : (η n + 2 * ρ n) * (1 + δ n) ≤ (η n + 2 * ρ n) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (0 : ℝ) < 1 / n := by positivity
      have e : δ n = 3 * (η n + 2 * ρ n) + 1 / n := rfl
      linarith
    obtain ⟨ν, hν, hmargν⟩ := convex_exact_fix (fun x y => col x ≠ row x ∧ row y ≠ col y) W hbi (δ n)
      (η n + 2 * ρ n) δ0 (by linarith) (by linarith) hεδ P (fun π hπ => hπ.1) happ
    have hconv : Convex ℝ P := by
      intro π hπ π' hπ' s t hs ht hst
      have hg := (gent_concave W).convex_ge L ⟨hπ.1, hπ.2.2⟩ ⟨hπ'.1, hπ'.2.2⟩ hs ht hst
      refine ⟨hg.1, fun σ hσ => ?_, hg.2⟩
      simp [hπ.2.1 σ hσ, hπ'.2.1 σ hσ]
    have hclosed : IsClosed P := by
      have e : P = stdSimplex ℝ (Equiv.Perm V) ∩ (⋂ σ, {π : Equiv.Perm V → ℝ | ¬ Good σ → π σ = 0})
          ∩ {π | L ≤ gent W π} := by
        ext π
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, Set.mem_iInter.2 h2⟩, h3⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, Set.mem_iInter.1 h2, h3⟩⟩
      rw [e]
      refine ((isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun σ => ?_)).inter
        (isClosed_le continuous_const (gent_continuous W))
      by_cases hg : Good σ
      · simp [hg]
      · simp only [hg, not_false_eq_true, true_implies]
        exact isClosed_eq (continuous_apply σ) continuous_const
    have hνP : ν ∈ P := closure_minimal (convexHull_min subset_rfl hconv) hclosed hν
    refine ⟨ν, ⟨hνP.1.1, hνP.1.2, fun σ hσ => ?_⟩, hmargν, ?_⟩
    · by_contra c
      exact hσ (hνP.2.1 σ c)
    have hg := hνP.2.2
    have e : gent W ν = entropy ν - matEntropy W := by
      unfold gent entropy matEntropy
      rw [sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [margL_apply, hmargν]
      unfold Real.negMulLog
      ring
    rw [e, hLdef] at hg
    linarith
  refine ⟨⟨fun hW => necessity hsys haa hL.nn0 (by omega) hW, fun hc => ?_⟩, suff⟩
  obtain ⟨ν, h1, h2, -⟩ := suff hc
  exact ⟨ν, h1, h2⟩

end Blocks.Direct
