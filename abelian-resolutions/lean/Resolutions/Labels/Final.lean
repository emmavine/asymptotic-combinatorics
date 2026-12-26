module

public import Resolutions.Labels.Main

/-!
# `StepLabels`
-/

@[expose] public section

namespace Resolutions.Lab

open Finset Filter
open Groups (Rect Model abModel Signs Forbidden Small qq Lr uses)
open Groups.Labels
open scoped Classical

/-- The inequalities for `D = |ι|`. -/
theorem large_D (a Cw C : ℝ) (a0 : 0 < a) (a1 : a ≤ 1 / 100) (n₀ : ℕ) : ∃ N0 : ℕ, ∀ D ≥ N0, n₀ ≤ D ∧
    Large (32 / 33 * a) C D ∧ 3 ≤ (D : ℝ) ^ (a / 100) ∧
    7 * C ^ 2 * Real.log D ^ 3 * (D : ℝ) ^ (1 - 32 / 33 * a / 12) ≤ (D : ℝ) ^ (1 - a / 13) := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have pw : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ≤ (n : ℝ) ^ (a / 100) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < a / 100 by positivity)).comp cast).eventually_ge_atTop 3
  obtain ⟨N0, h⟩ := eventually_atTop.1 ((eventually_ge_atTop n₀).and ((Groups.Labels.large (32 / 33 * a) C (by positivity)).and
    (pw.and (log_pow_mul_le (7 * C ^ 2) 3 (x := 1 - 32 / 33 * a / 12) (y := 1 - a / 13) (by linarith)))))
  exact ⟨N0, fun D hD => h D hD⟩

theorem stepLabels : StepLabels := by
  intro wide AL CL a ha
  have a0 := ha.1
  have a1 : a ≤ 1 / 100 := le_trans ha.2 (by norm_num)
  set a' : ℝ := 32 / 33 * a with ha'
  have a'0 : 0 < a' := by rw [ha']; positivity
  have a'1 : a' ≤ 1 := by rw [ha']; linarith
  obtain ⟨Cw, nw, Hw⟩ := wide (97 / 100 * a) (by positivity) (by linarith)
  obtain ⟨C₂, c2, n₂, H₂⟩ := blockLists Reuse.rect (α := a' / 4) (by positivity) (by linarith)
  obtain ⟨C₃, HA⟩ := AL
  obtain ⟨C₄, HC⟩ := CL
  set C₁ := max Cw 1 with hC₁
  have c1 : 0 ≤ C₁ := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨C, C1, c1', c2', c3', c4', c12⟩ : ∃ C, 1 ≤ C ∧ C₁ ≤ C ∧ C₂ ≤ C ∧ 2 * |C₃| ≤ C ∧ C₄ ≤ C ∧
      C₁ + (1 + C₂) ≤ 3 * C := by
    have b3 := abs_nonneg C₃
    have b4 := abs_nonneg C₄
    exact ⟨1 + C₁ + C₂ + 2 * |C₃| + |C₄|, by linarith, by linarith, by linarith, by linarith,
      by linarith [le_abs_self C₄], by linarith⟩
  refine ⟨3 * C, fun K => ?_⟩
  obtain ⟨N0, big⟩ := large_D a C₁ C a0 a1 (max nw n₂)
  refine ⟨3 * C, 2 * N0 + 100 * K + 100, fun W _ _ _ ι _ _ V E U sg Φ hn S supp hs hf => ?_⟩
  set n := Fintype.card W with hn'
  set D := Fintype.card ι with hD
  -- the sizes
  have Vne : V.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro q
    have := S.sys.points
    rw [q, compl_empty, card_univ] at this
    omega
  obtain ⟨v0, hv0⟩ := Vne
  have D2 := Wts.card_ge S hv0
  have Dn : D ≤ n := by
    have h1 := Wts.card_sub_deg S hv0
    have h2 := Wts.card_adj S v0
    have h3 := card_le_univ (Wts.adj E v0)
    omega
  have DKn : D + 2 * K < n := by
    have h1 := Wts.card_sub_deg S hv0
    have h2 := Wts.card_adj S v0
    have h3 := card_le_card (Wts.adj_sub S v0)
    rw [card_erase_of_mem hv0] at h3
    have h4 := card_le_univ V
    omega
  have cV : V.card + Vᶜ.card = n := card_add_card_compl V
  have VK := S.sys.points
  obtain ⟨hn2, lg, pw3, last⟩ := big D (by omega)
  have hnw : nw ≤ D := le_trans (le_max_left _ _) hn2
  have hn₂ : n₂ ≤ D := le_trans (le_max_right _ _) hn2
  rw [← ha'] at lg last
  have D0 : (0 : ℝ) < D := by exact_mod_cast lg.n1
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast lg.n1
  obtain ⟨ℓ1, u1, -, uCu⟩ := num_u a'0 a'1 C1 lg
  set ℓ := Real.log D with hℓ
  set u := (D : ℝ) ^ (1 - 33 / 100 * a') with hu
  set v := (D : ℝ) ^ (1 - a' / 12) with hv
  have uv : u ≤ v := Real.rpow_le_rpow_of_exponent_le D1 (by rw [ha']; linarith)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have n0 : (0 : ℝ) < n := by linarith
  -- the bound of the signs, in terms of `D`
  have n3D : (n : ℝ) ≤ 3 * D := by exact_mod_cast (show n ≤ 3 * D by omega)
  have x97 : (n : ℝ) ^ (1 - 98 / 100 * a) ≤ (D : ℝ) ^ (1 - 97 / 100 * a) := by
    have h1 : (n : ℝ) ^ (1 - 98 / 100 * a) ≤ (3 * D : ℝ) ^ (1 - 98 / 100 * a) :=
      Real.rpow_le_rpow n0.le n3D (by linarith)
    rw [Real.mul_rpow (by norm_num) D0.le] at h1
    have h2 : (3 : ℝ) ^ (1 - 98 / 100 * a) ≤ 3 := by
      conv_rhs => rw [← Real.rpow_one 3]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine h1.trans ((mul_le_mul_of_nonneg_right (h2.trans pw3) (by positivity)).trans (le_of_eq ?_))
    rw [← Real.rpow_add D0]; congr 1; ring
  have x96 : (D : ℝ) ^ (1 - 97 / 100 * a) ≤ (D : ℝ) ^ (1 - 99 / 100 * a') :=
    Real.rpow_le_rpow_of_exponent_le D1 (by rw [ha']; linarith)
  have x32 : (D : ℝ) ^ (1 - 99 / 100 * a') ≤ u := Real.rpow_le_rpow_of_exponent_le D1 (by rw [ha']; linarith)
  have xs : (n : ℝ) ^ (1 - 98 / 100 * a) ≤ (D : ℝ) ^ (1 - 99 / 100 * a') := x97.trans x96
  have s3 : Signs (sg3 sg) ((D : ℝ) ^ (1 - 99 / 100 * a')) := by
    refine ⟨fun p => ?_, fun i => ?_, fun w => ?_⟩
    · unfold sg3; split_ifs
      exacts [hs.val _, Or.inr (Or.inl rfl)]
    · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Prod.snd (fun x hx => ?_) fun x hx y hy e => ?_))
        ((hs.row i).trans xs)
      · have h := (mem_filter.1 (mem_coe.1 hx)).2
        unfold sg3 at h
        split_ifs at h
        exacts [mem_coe.2 (mem_filter.2 ⟨mem_univ _, h⟩), absurd rfl h]
      · have k0 : ∀ z : Fin 3 × W, sg3 sg (i, z) ≠ 0 → z.1 = 0 := fun z h => by
          unfold sg3 at h
          split_ifs at h with q
          exacts [q, absurd rfl h]
        exact Prod.ext ((k0 x (mem_filter.1 (mem_coe.1 hx)).2).trans (k0 y (mem_filter.1 (mem_coe.1 hy)).2).symm) e
    · obtain ⟨k, w⟩ := w
      by_cases h : k = 0
      · subst h
        simp only [sg3, if_pos]
        exact (hs.col w).trans xs
      · have e : (univ.filter fun i => sg3 sg (i, (k, w)) ≠ 0) = ∅ :=
          filter_eq_empty_iff.2 fun i _ => by simp [sg3, h]
        rw [e, card_empty, Nat.cast_zero]; positivity
  have f3 : Forbidden (sg3 sg) (ph3 Φ) ((D : ℝ) ^ (1 - 99 / 100 * a')) := by
    refine ⟨fun p hp => ?_, fun i => ?_, fun w => ?_⟩
    · obtain ⟨i, k, w⟩ := p
      obtain ⟨rfl, h⟩ := mem_ph3.1 hp
      simp only [sg3, if_pos]
      exact hf.out _ h
    · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Prod.snd (fun x hx => ?_) fun x hx y hy e => ?_))
        ((hf.row i).trans xs)
      · have h := mem_ph3.1 (mem_filter.1 (mem_coe.1 hx)).2
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h.2⟩)
      · exact Prod.ext ((mem_ph3.1 (mem_filter.1 (mem_coe.1 hx)).2).1.trans
          (mem_ph3.1 (mem_filter.1 (mem_coe.1 hy)).2).1.symm) e
    · obtain ⟨k, w⟩ := w
      refine le_trans (Nat.cast_le.2 (card_le_card fun i hi => ?_)) ((hf.col w).trans xs)
      exact mem_filter.2 ⟨mem_univ _, (mem_ph3.1 (mem_filter.1 hi).2).2⟩
  -- the rectangles on the names
  obtain ⟨lA, hA, BA⟩ : ∃ lA : Finset (Rect ι (Fin 3 × W)),
      BlockList (sg3 sg) (ph3 Φ) C₁ (C₁ * (u * ℓ ^ 2)) lA ∧ ∀ r ∈ lA, GoodN V r.1.2 ∧ GoodN V r.2.2 := by
    have m0 : 0 ≤ C₁ * (u * ℓ ^ 2) := mul_nonneg c1 (by positivity)
    by_cases ne : ∃ p, sg p ≠ 0
    swap
    · push Not at ne
      exact ⟨∅, blockList_empty ne Φ c1 m0, fun r hr => absurd hr (notMem_empty _)⟩
    have cX : Fintype.card {w // w ∈ V} = V.card := Fintype.card_coe V
    have X4 : Fintype.card {w // w ∈ V} ≤ 4 * D := by omega
    have DX : (D : ℝ) ≤ Fintype.card {w // w ∈ V} * ℓ ^ 2 := by
      have h : D ≤ Fintype.card {w // w ∈ V} := by
        have h1 := Wts.card_adj S v0
        have h2 := card_le_card (Wts.adj_sub S v0)
        have h3 := Wts.card_sub_deg S hv0
        rw [card_erase_of_mem hv0] at h2
        omega
      have h' : (D : ℝ) ≤ Fintype.card {w // w ∈ V} := by exact_mod_cast h
      exact h'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ℓ1))
    have sv : Signs (fun p : ι × {w // w ∈ V} => sg (p.1, p.2.1)) ((D : ℝ) ^ (1 - 97 / 100 * a)) := by
      refine ⟨fun p => hs.val _, fun i => ?_, fun x => ?_⟩
      · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Subtype.val (fun x hx => ?_)
          Subtype.val_injective.injOn)) ((hs.row i).trans x97)
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hx)).2⟩)
      · exact (hs.col x.1).trans x97
    have fv : Forbidden (fun p : ι × {w // w ∈ V} => sg (p.1, p.2.1))
        (univ.filter fun p : ι × {w // w ∈ V} => (p.1, p.2.1) ∈ Φ) ((D : ℝ) ^ (1 - 97 / 100 * a)) := by
      refine ⟨fun p hp => hf.out _ (mem_filter.1 hp).2, fun i => ?_, fun x => ?_⟩
      · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Subtype.val (fun x hx => ?_)
          Subtype.val_injective.injOn)) ((hf.row i).trans x97)
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 (mem_coe.1 hx)).2).2⟩)
      · refine le_trans (Nat.cast_le.2 (card_le_card fun i hi => ?_)) ((hf.col x.1).trans x97)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hi).2).2⟩
    obtain ⟨l, h1, h2, h3, h4, h5, h6, h7⟩ := Hw ι {w // w ∈ V} _ _ hnw X4 DX sv fv
    have mw : (D : ℝ) ^ (1 - 33 / 100 * (97 / 100 * a)) ≤ C₁ * (u * ℓ ^ 2) := by
      have e : (D : ℝ) ^ (1 - 33 / 100 * (97 / 100 * a)) ≤ u :=
        Real.rpow_le_rpow_of_exponent_le D1 (by rw [ha']; linarith)
      exact e.trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ ℓ1)).trans
        (le_mul_of_one_le_left (by positivity) (le_max_right _ _)))
    refine ⟨_, blockList_push supp ne c1 m0 h1 h2 (fun r hr p => ?_) (fun p => (h4 p).trans (le_max_left _ _)) h5
      (fun i => (h6 i).trans mw) (fun x => (h7 x).trans mw), fun r hr => ?_⟩
    · obtain ⟨d, e⟩ := h3 r hr p
      exact ⟨fun c => ⟨(d c).1, fun z => (d c).2 (mem_filter.2 ⟨mem_univ _, z⟩)⟩,
        fun c => ⟨(e c).1, fun z => (e c).2 (mem_filter.2 ⟨mem_univ _, z⟩)⟩⟩
    · obtain ⟨r0, -, rfl⟩ := mem_image.1 hr
      exact ⟨⟨rfl, r0.1.2.2⟩, ⟨rfl, r0.2.2.2⟩⟩
  -- the alphabet
  obtain ⟨Sd, _, _, val, dig, rel, co, s1, s2, s3', s4, s5, s6, s7⟩ := HA W
  have lH : Real.log n ≤ 2 * ℓ := by
    have h : (n : ℝ) ≤ (D : ℝ) ^ (2 : ℕ) := by
      have h' : 3 * D ≤ D ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast (show n ≤ D ^ 2 by omega)
    have := Real.log_le_log n0 h
    rw [Real.log_pow] at this
    exact_mod_cast this
  have lH0 : 0 ≤ Real.log n := Real.log_nonneg n1
  have hlogH : C₃ * Real.log n ≤ C * ℓ := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self C₃) lH0
    have h2 := mul_le_mul_of_nonneg_left lH (abs_nonneg C₃)
    have h3 := mul_le_mul_of_nonneg_right c3' (show 0 ≤ ℓ by linarith)
    linarith
  have hcs : (Fintype.card Sd : ℝ) ≤ C * ℓ := s1.trans hlogH
  obtain ⟨R, hR', hrel⟩ : ∃ R : ℕ, (R : ℝ) ≤ C * ℓ ∧ ∀ r, ∑ s, (rel r s).natAbs ≤ R := by
    have p : 0 ≤ C * ℓ := mul_nonneg (by linarith) (by linarith)
    refine ⟨⌊C * ℓ⌋₊, Nat.floor_le p, fun r => Nat.le_floor (le_trans (le_of_eq ?_) ((s5 r).trans hlogH))⟩
    push_cast
    exact sum_congr rfl fun s _ => by rw [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨L₀, hL₀, hrow⟩ : ∃ L₀ : ℕ, (L₀ : ℝ) ≤ 4 * C ^ 2 * ℓ ^ 2 * u ∧ ∀ i, Groups.rowUses lA i ≤ L₀ := by
    refine ⟨_, num_L a'0 a'1 C1 lg c1 c1', fun i => ?_⟩
    have h := rowUses_le c1 hA i
    rw [Fintype.card_fin] at h
    push_cast at h
    exact Nat.cast_le.1 (h.trans (Nat.le_ceil _))
  obtain ⟨A, _, _, s, t, t1, t2, t3⟩ := HC ι (5 * L₀)
  obtain ⟨d, hd, hdeg⟩ : ∃ d : ℕ, (d : ℝ) ≤ 64 * C ^ 3 * ℓ ^ 3 * u ∧
      ∀ i, (univ.filter fun e => s e = i ∨ t e = i).card ≤ d := by
    have p : 0 ≤ 64 * C ^ 3 * ℓ ^ 3 * u := by
      have : 0 ≤ C := by linarith
      have : 0 ≤ ℓ := by linarith
      positivity
    refine ⟨_, Nat.floor_le p, fun i => Nat.le_floor ((t2 i).trans ?_)⟩
    exact num_d a'0 a'1 C1 lg hL₀ c4'
  -- the places which are already used
  obtain ⟨G, hG, hout, rowG, colG⟩ := used_G (M := abModel W) s3 f3 hA
  have Cu : (D : ℝ) ^ (1 - 99 / 100 * a') ≤ C * (u * ℓ ^ 2) := x32.trans uCu
  have m1 : C₁ * (u * ℓ ^ 2) ≤ C * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_right c1' (by positivity)
  have uℓ0 : 0 ≤ C * (u * ℓ ^ 2) := le_trans (by positivity) Cu
  obtain ⟨gr, hgr, rowG'⟩ : ∃ gr : ℕ, (gr : ℝ) ≤ 5 * C * ℓ ^ 2 * u ∧ ∀ i, (univ.filter fun v => (i, v) ∈ G).card ≤ gr := by
    have e : 5 * C * ℓ ^ 2 * u = 5 * (C * (u * ℓ ^ 2)) := by ring
    refine ⟨_, Nat.floor_le (by rw [e]; linarith), fun i => Nat.le_floor ((rowG i).trans ?_)⟩
    linarith
  obtain ⟨gc, hgc, colG'⟩ : ∃ gc : ℕ, (gc : ℝ) ≤ 3 * C * ℓ ^ 2 * u ∧ ∀ v, (univ.filter fun i => (i, v) ∈ G).card ≤ gc := by
    have e : 3 * C * ℓ ^ 2 * u = 3 * (C * (u * ℓ ^ 2)) := by ring
    refine ⟨_, Nat.floor_le (by rw [e]; linarith), fun i => Nat.le_floor ((colG i).trans ?_)⟩
    linarith
  -- the numbers, the pairs, and the base
  have bud := budget a'0 a'1 C1 lg hcs hR' hL₀ hd hgr hgc
  generalize L₀ * Fintype.card Sd + Fintype.card Sd * d * R = L₁ at bud
  generalize D / (8 * (Fintype.card Sd + 1)) = N at bud
  generalize ⌈64 * C * Real.log D * ((L₁ : ℕ) : ℝ)⌉₊ + 1 = cap at bud
  obtain ⟨zp, zm, inj, zval, zV⟩ := exists_pairs (V := V) val s2 N K VK
    (show 2 * K + 4 * (Fintype.card Sd * N) < n by have := bud.pairs; omega)
  let B : Base (abModel W) ι := mk (M := abModel W) s3' inj zval (sg := sg3 sg) (fun i x => by simp [sg3]) hA s4 t1
  have ht : ∀ i, (touch B i).card ≤ L₁ := fun i =>
    (touch_le B (L₀ := L₀) (σ := Fintype.card Sd) (d := Fintype.card Sd * d) (R := R) hrow le_rfl
      (fun w => hrel w.1) (fun i => mk_deg hdeg i) i).trans bud.l1
  have Cℓ : 1 ≤ C * ℓ := one_le_mul_of_one_le_of_one_le C1 ℓ1
  have k2 : 1 + C * ℓ ≤ 3 * C * ℓ := by linarith
  have HB : ∀ (sg : ι × (Sd × Fin N) → ℤ) (Φ : Finset (ι × (Sd × Fin N))),
      (∀ k, Signs (fun p : ι × Fin N => sg (p.1, (k, p.2))) ((D : ℝ) ^ (1 - a' / 4))) →
      (∀ k, Forbidden (fun p : ι × Fin N => sg (p.1, (k, p.2))) (univ.filter fun p : ι × Fin N => (p.1, (k, p.2)) ∈ Φ)
        ((D : ℝ) ^ (1 - a' / 4))) →
        ∃ l, BlockList sg Φ C₂ (C₂ * (v * ℓ ^ 2)) l := by
    intro sg Φ h1 h2
    have := H₂ ι Sd (Fin N) sg Φ hn₂ (by rw [Fintype.card_fin]; exact bud.N_le)
      (by rw [Fintype.card_fin]; exact bud.le_N) h1 h2
    have e : Lr (a' / 4) D = v * ℓ ^ 2 := by
      unfold Groups.Lr; rw [hv]; congr 2; ring
    rwa [← hD, e] at this
  have hk : ∀ ω, ((1 + ∑ x, (B.f ω x).natAbs : ℕ) : ℝ) ≤ 3 * C * ℓ := by
    intro ω
    refine le_trans ?_ k2
    have key : ∑ x, (B.f ω x).natAbs ≤ max (Fintype.card Sd) R := by
      rcases ω with r | w
      · refine le_trans ?_ (le_max_left _ _)
        rw [← card_univ, card_eq_sum_ones]
        refine sum_le_sum fun s _ => ?_
        unfold Base.f; dsimp only; split_ifs <;> simp
      · exact (hrel w.1).trans (le_max_right _ _)
    have : ((∑ x, (B.f ω x).natAbs : ℕ) : ℝ) ≤ C * ℓ := by
      refine (Nat.cast_le.2 key).trans ?_
      rw [Nat.cast_max]
      exact max_le hcs hR'
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have m20 : 0 ≤ C₂ * (v * ℓ ^ 2) := mul_nonneg c2 (by positivity)
  obtain ⟨l, l1, l2, l3, l4, l5, l6, l7, l8⟩ := finishV (V := V) B BA zV (k := 3 * C * ℓ) hA c1 c2 m20 hrow
    (fun w w1 w2 w3 => mk_carry s6 s7 (by push_cast; exact le_rfl) t3 w w1 w2 w3) G hG hout ht rowG' colG'
    bud.assign bud.r1 bud.r2 bud.r3 bud.r4 HB hk (by linarith)
  -- the bounds of the used places
  have qn : qq a n * n = (n : ℝ) ^ (1 - a / 13) := by
    unfold Groups.qq
    rw [← Real.rpow_add_one n0.ne']; congr 1; ring
  have fin : 7 * C ^ 2 * ℓ ^ 3 * v ≤ qq a n * n := by
    rw [qn]
    exact last.trans (Real.rpow_le_rpow D0.le (by exact_mod_cast Dn) (by linarith))
  have r1v : (D : ℝ) ^ (1 - a' / 4) ≤ v := Real.rpow_le_rpow_of_exponent_le D1 (by linarith)
  have v0 : 0 ≤ v := by positivity
  have C0 : 0 ≤ C := by linarith
  have ℓ0 : 0 ≤ ℓ := by linarith
  have P : v ≤ C ^ 2 * ℓ ^ 3 * v :=
    le_mul_of_one_le_left v0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ C1) (one_le_pow₀ ℓ1))
  have Q1 : C₁ * (u * ℓ ^ 2) ≤ C ^ 2 * ℓ ^ 3 * v := by
    have h1 : C ≤ C ^ 2 := le_self_pow₀ C1 two_ne_zero
    have h2 : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ ℓ1 (by norm_num)
    have h3 := mul_le_mul (c1'.trans h1) (mul_le_mul uv h2 (by positivity) v0) (by positivity) (by positivity)
    refine h3.trans (le_of_eq (by ring))
  have Q2 : C₂ * (v * ℓ ^ 2) ≤ C * (v * ℓ ^ 2) := mul_le_mul_of_nonneg_right c2' (by positivity)
  have Q3 : (Fintype.card Sd : ℝ) * (C₂ * (v * ℓ ^ 2)) ≤ C ^ 2 * ℓ ^ 3 * v :=
    (mul_le_mul hcs Q2 m20 (by positivity)).trans (le_of_eq (by ring))
  have Q4 : C * (v * ℓ ^ 2) ≤ C ^ 2 * ℓ ^ 3 * v := by
    have h1 : C ≤ C ^ 2 := le_self_pow₀ C1 two_ne_zero
    have h2 : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ ℓ1 (by norm_num)
    have h3 := mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 v0) (by positivity) (by positivity)
    refine h3.trans (le_of_eq (by ring))
  have e7 : 7 * C ^ 2 * ℓ ^ 3 * v = 7 * (C ^ 2 * ℓ ^ 3 * v) := by ring
  have P0 : 0 ≤ C ^ 2 * ℓ ^ 3 * v := le_trans v0 P
  have L1v : (L₁ : ℝ) ≤ C ^ 2 * ℓ ^ 3 * v := bud.r1.trans (r1v.trans P)
  have capv : ((2 * cap : ℕ) : ℝ) ≤ C ^ 2 * ℓ ^ 3 * v := bud.r2.trans (r1v.trans P)
  have Cn : Real.log D ≤ Real.log n := Real.log_le_log D0 (by exact_mod_cast Dn)
  refine transfer (V := V) (sg := sg) (Φ := Φ) l8 l1 l2 l3 (fun p => (l4 p).trans c12) l5 l6 l7
    (mul_le_mul_of_nonneg_left Cn (by positivity)) ?_ ?_
  · refine le_trans ?_ fin
    change 3 * (C₁ * (u * ℓ ^ 2)) + 2 * ((L₁ : ℝ) + Fintype.card Sd * (C₂ * (v * ℓ ^ 2))) ≤ _
    linarith
  · refine le_trans ?_ fin
    have e : (2 : ℝ) * (cap : ℝ) = ((2 * cap : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    linarith [Q2.trans Q4]

end Resolutions.Lab
