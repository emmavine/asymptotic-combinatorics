module

public import Groups.Closing.First

/-!
# Random bits, conflicts and Hall's condition (`HallPart`)
-/

@[expose] public section

namespace Groups.ClosingProof

open Finset Filter
open scoped Classical

/-! ## Counting bit patterns -/

/-- Functions with prescribed zeros `Z` and non-zeros `W`. -/
theorem count_pattern {P : Type} [Fintype P] [DecidableEq P] (m : ℕ) [NeZero m] (Z W : Finset P) (d : Disjoint Z W) :
    (univ.filter fun ω : P → Fin m => (∀ p ∈ Z, ω p = 0) ∧ ∀ p ∈ W, ω p ≠ 0).card =
      (m - 1) ^ W.card * m ^ (Fintype.card P - Z.card - W.card) := by
  set A : P → Finset (Fin m) := fun p => if p ∈ Z then {0} else if p ∈ W then univ.erase 0 else univ with hA
  have e : (univ.filter fun ω : P → Fin m => (∀ p ∈ Z, ω p = 0) ∧ ∀ p ∈ W, ω p ≠ 0) = Fintype.piFinset A := by
    ext ω
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, a, b⟩ p
      simp only [hA]
      split_ifs with h h'
      · exact mem_singleton.2 (a p h)
      · exact mem_erase.2 ⟨b p h', mem_univ _⟩
      · exact mem_univ _
    · intro h
      refine ⟨mem_univ _, fun p hp => ?_, fun p hp => ?_⟩
      · have := h p
        simp only [hA, if_pos hp] at this
        exact mem_singleton.1 this
      · have := h p
        have q : p ∉ Z := fun q => disjoint_left.1 d q hp
        simp only [hA, if_neg q, if_pos hp] at this
        exact (mem_erase.1 this).1
  rw [e, Fintype.card_piFinset]
  have c : ∀ p, (A p).card = if p ∈ Z then 1 else if p ∈ W then m - 1 else m := by
    intro p
    simp only [hA]
    split_ifs
    · exact card_singleton _
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · rw [card_univ, Fintype.card_fin]
  simp only [c]
  rw [prod_ite, prod_const_one, one_mul, prod_ite, prod_const, prod_const]
  have a : (univ.filter fun p => p ∉ Z).filter (fun p => p ∈ W) = W := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun q => disjoint_left.1 d q h, h⟩⟩
  have b : ((univ.filter fun p => p ∉ Z).filter fun p => p ∉ W) = univ \ (Z ∪ W) := by
    ext p
    simp [mem_sdiff, mem_union, not_or]
  rw [a, b, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint d, card_univ, ← Nat.sub_sub]

/-- **Conflicts.** `G'` are the pairs of one test; `N x p` are the pairs which create a conflict for `p` on the side `x`,
outside `G'` and disjoint for different `p`. -/
theorem bad_count {P : Type} [Fintype P] [DecidableEq P] (m : ℕ) [NeZero m] (G' : Finset P) (N : Fin 2 → P → Finset P)
    (out : ∀ x, ∀ p ∈ G', Disjoint (N x p) G') (sep : ∀ x, ∀ p ∈ G', ∀ q ∈ G', p ≠ q → Disjoint (N x p) (N x q))
    (deg : ∀ x, ∀ p ∈ G', 16 * (N x p).card ≤ m) :
    ((univ.filter fun ω : P → Fin m => ∀ p ∈ G', ω p = 0 → ∃ x, ∃ c ∈ N x p, ω c = 0).card : ℝ) ≤
      2 * (m : ℝ) ^ Fintype.card P * (1 - 1 / (2 * m)) ^ G'.card := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have m1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  set Np := Fintype.card P with hNp
  set g := G'.card with hg
  have gN : g ≤ Np := card_le_univ _
  -- fixed pattern on `G'`, fixed side, fixed subset
  have one : ∀ S ⊆ G', ∀ x : Fin 2, ∀ T ⊆ S,
      ((univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧ (∀ p ∈ G' \ S, ω p ≠ 0) ∧
        ∀ p ∈ T, ∃ c ∈ N x p, ω c = 0).card : ℝ) ≤
        ((m : ℝ) - 1) ^ (g - S.card) * (m : ℝ) ^ (Np - g) * (1 / 16) ^ T.card := by
    intro S SG x T TS
    have TG : T ⊆ G' := TS.trans SG
    set ch := T.pi (fun p => N x p) with hch
    set Z : (∀ p ∈ T, P) → Finset P := fun c => S ∪ T.attach.image (fun p => c p.1 p.2) with hZ
    have cover : (univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧ (∀ p ∈ G' \ S, ω p ≠ 0) ∧
        ∀ p ∈ T, ∃ c ∈ N x p, ω c = 0) ⊆
        ch.biUnion fun c => univ.filter fun ω : P → Fin m => (∀ p ∈ Z c, ω p = 0) ∧ ∀ p ∈ G' \ S, ω p ≠ 0 := by
      intro ω hω
      obtain ⟨a, b, d⟩ := (mem_filter.1 hω).2
      choose c cN c0 using d
      refine mem_biUnion.2 ⟨c, mem_pi.2 fun p hp => cN p hp, mem_filter.2 ⟨mem_univ _, fun p hp => ?_, b⟩⟩
      rcases mem_union.1 hp with h | h
      · exact a p h
      · obtain ⟨q, -, rfl⟩ := mem_image.1 h
        exact c0 q.1 q.2
    have each : ∀ c ∈ ch, ((univ.filter fun ω : P → Fin m => (∀ p ∈ Z c, ω p = 0) ∧ ∀ p ∈ G' \ S, ω p ≠ 0).card : ℝ) =
        ((m : ℝ) - 1) ^ (g - S.card) * (m : ℝ) ^ (Np - g) * (1 / m) ^ T.card := by
      intro c hc
      have cN := mem_pi.1 hc
      have inj : Function.Injective fun p : T => c p.1 p.2 := by
        intro p q h
        by_contra ne
        have ne' : p.1 ≠ q.1 := fun e => ne (Subtype.ext e)
        have a := cN p.1 p.2
        have b := cN q.1 q.2
        have h : c p.1 p.2 = c q.1 q.2 := h
        rw [h] at a
        exact disjoint_left.1 (sep x _ (TG p.2) _ (TG q.2) ne') a b
      have imG : Disjoint (T.attach.image fun p => c p.1 p.2) G' := by
        refine disjoint_left.2 fun y hy => ?_
        obtain ⟨p, -, rfl⟩ := mem_image.1 hy
        exact disjoint_left.1 (out x _ (TG p.2)) (cN p.1 p.2)
      have d1 : Disjoint S (T.attach.image fun p => c p.1 p.2) := (imG.mono_right SG).symm
      have d2 : Disjoint (Z c) (G' \ S) := by
        rw [hZ]
        exact disjoint_union_left.2 ⟨disjoint_sdiff, imG.mono_right sdiff_subset⟩
      have cZ : (Z c).card = S.card + T.card := by
        simp only [hZ]
        rw [card_union_of_disjoint d1, attach_eq_univ, card_image_of_injective _ inj, card_univ, Fintype.card_coe]
      have cW : (G' \ S).card = g - S.card := card_sdiff_of_subset SG
      have le : g + T.card ≤ Np := by
        have : (G' ∪ T.attach.image fun p => c p.1 p.2).card = g + T.card := by
          rw [card_union_of_disjoint imG.symm, attach_eq_univ, card_image_of_injective _ inj, card_univ,
            Fintype.card_coe]
        rw [← this]; exact card_le_univ _
      have sg : S.card ≤ g := card_le_card SG
      rw [count_pattern m _ _ d2, cZ, cW, ← hNp]
      have e : Np - (S.card + T.card) - (g - S.card) = (Np - g) - T.card := by omega
      rw [e]
      push_cast [Nat.cast_sub m1]
      have p : (m : ℝ) ^ (Np - g) = (m : ℝ) ^ (Np - g - T.card) * (m : ℝ) ^ T.card := by
        rw [← pow_add]; congr 1; omega
      rw [p, div_pow, one_pow]
      have := pow_ne_zero T.card m0.ne'
      field_simp
    have h := (card_le_card cover).trans card_biUnion_le
    have h' : ((univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧ (∀ p ∈ G' \ S, ω p ≠ 0) ∧
        ∀ p ∈ T, ∃ c ∈ N x p, ω c = 0).card : ℝ) ≤
        ∑ c ∈ ch, ((univ.filter fun ω : P → Fin m => (∀ p ∈ Z c, ω p = 0) ∧ ∀ p ∈ G' \ S, ω p ≠ 0).card : ℝ) := by
      exact_mod_cast h
    rw [sum_congr rfl each, sum_const, nsmul_eq_mul, hch, card_pi] at h'
    have m1R : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast m1
      linarith
    refine h'.trans ?_
    have q : ((∏ p ∈ T, (N x p).card : ℕ) : ℝ) * (1 / m) ^ T.card ≤ (1 / 16) ^ T.card := by
      rw [Nat.cast_prod, ← prod_const, ← prod_const, ← prod_mul_distrib]
      refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
      have a : (16 : ℝ) * (N x p).card ≤ m := by exact_mod_cast deg x p (TG hp)
      rw [mul_one_div, div_le_div_iff₀ m0 (by norm_num)]
      linarith
    have b : (0 : ℝ) ≤ ((m : ℝ) - 1) ^ (g - S.card) * (m : ℝ) ^ (Np - g) :=
      mul_nonneg (pow_nonneg m1R _) (pow_nonneg m0.le _)
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left q b)
  -- fixed pattern
  have pat : ∀ S ⊆ G', ((univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧ (∀ p ∈ G' \ S, ω p ≠ 0) ∧
      ∀ p ∈ S, ∃ x, ∃ c ∈ N x p, ω c = 0).card : ℝ) ≤
      ((m : ℝ) - 1) ^ (g - S.card) * (m : ℝ) ^ (Np - g) * (2 * (1 / 2) ^ S.card) := by
    intro S SG
    set big := S.powerset.filter (fun T => S.card ≤ 2 * T.card) with hbig
    have cover : (univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧ (∀ p ∈ G' \ S, ω p ≠ 0) ∧
        ∀ p ∈ S, ∃ x, ∃ c ∈ N x p, ω c = 0) ⊆
        (univ : Finset (Fin 2)).biUnion fun x => big.biUnion fun T =>
          univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧ (∀ p ∈ G' \ S, ω p ≠ 0) ∧
            ∀ p ∈ T, ∃ c ∈ N x p, ω c = 0 := by
      intro ω hω
      obtain ⟨a, b, d⟩ := (mem_filter.1 hω).2
      set T : Fin 2 → Finset P := fun x => S.filter fun p => ∃ c ∈ N x p, ω c = 0 with hT
      have un : S ⊆ T 0 ∪ T 1 := by
        intro p hp
        obtain ⟨x, h⟩ := d p hp
        rw [mem_union]
        fin_cases x
        · exact Or.inl (mem_filter.2 ⟨hp, h⟩)
        · exact Or.inr (mem_filter.2 ⟨hp, h⟩)
      have half : ∃ x, S.card ≤ 2 * (T x).card := by
        have := (card_le_card un).trans (card_union_le _ _)
        rcases le_or_gt S.card (2 * (T 0).card) with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, by omega⟩
      obtain ⟨x, hx⟩ := half
      refine mem_biUnion.2 ⟨x, mem_univ _, mem_biUnion.2 ⟨T x, mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), hx⟩,
        mem_filter.2 ⟨mem_univ _, a, b, fun p hp => (mem_filter.1 hp).2⟩⟩⟩
    have m1R : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast m1
      linarith
    set C : ℝ := ((m : ℝ) - 1) ^ (g - S.card) * (m : ℝ) ^ (Np - g) with hC
    have C0 : 0 ≤ C := mul_nonneg (pow_nonneg m1R _) (pow_nonneg m0.le _)
    have h := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun x _ => card_biUnion_le))
    have h' : ((univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧ (∀ p ∈ G' \ S, ω p ≠ 0) ∧
        ∀ p ∈ S, ∃ x, ∃ c ∈ N x p, ω c = 0).card : ℝ) ≤
        ∑ x : Fin 2, ∑ T ∈ big, ((univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧ (∀ p ∈ G' \ S, ω p ≠ 0) ∧
          ∀ p ∈ T, ∃ c ∈ N x p, ω c = 0).card : ℝ) := by exact_mod_cast h
    have each : ∀ x : Fin 2, ∀ T ∈ big, ((univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧
        (∀ p ∈ G' \ S, ω p ≠ 0) ∧ ∀ p ∈ T, ∃ c ∈ N x p, ω c = 0).card : ℝ) ≤ C * (1 / 4) ^ S.card := by
      intro x T hT
      obtain ⟨TS, half⟩ := mem_filter.1 hT
      refine (one S SG x T (mem_powerset.1 TS)).trans (mul_le_mul_of_nonneg_left ?_ C0)
      have e : (1 / 16 : ℝ) ^ T.card = (1 / 4) ^ (2 * T.card) := by rw [pow_mul]; norm_num
      rw [e]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) half
    have s := h'.trans (sum_le_sum fun x _ => sum_le_sum (each x))
    rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at s
    have bc : (big.card : ℝ) ≤ 2 ^ S.card := by
      have : big.card ≤ 2 ^ S.card := (card_filter_le _ _).trans_eq (card_powerset _)
      exact_mod_cast this
    refine s.trans ?_
    have e : C * (2 * (1 / 2) ^ S.card) = ((2 : ℕ) : ℝ) * ((2 : ℝ) ^ S.card * (C * (1 / 4) ^ S.card)) := by
      have : (1 / 2 : ℝ) ^ S.card = 2 ^ S.card * (1 / 4) ^ S.card := by rw [← mul_pow]; norm_num
      rw [this]; push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bc (mul_nonneg C0 (by positivity))) (by positivity)
  -- sum over the patterns
  have cover : (univ.filter fun ω : P → Fin m => ∀ p ∈ G', ω p = 0 → ∃ x, ∃ c ∈ N x p, ω c = 0) ⊆
      G'.powerset.biUnion fun S => univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧ (∀ p ∈ G' \ S, ω p ≠ 0) ∧
        ∀ p ∈ S, ∃ x, ∃ c ∈ N x p, ω c = 0 := by
    intro ω hω
    have h := (mem_filter.1 hω).2
    refine mem_biUnion.2 ⟨G'.filter fun p => ω p = 0, mem_powerset.2 (filter_subset _ _),
      mem_filter.2 ⟨mem_univ _, fun p hp => (mem_filter.1 hp).2, fun p hp q => ?_,
        fun p hp => h p (mem_filter.1 hp).1 (mem_filter.1 hp).2⟩⟩
    obtain ⟨a, b⟩ := mem_sdiff.1 hp
    exact b (mem_filter.2 ⟨a, q⟩)
  have h := (card_le_card cover).trans card_biUnion_le
  have h' : ((univ.filter fun ω : P → Fin m => ∀ p ∈ G', ω p = 0 → ∃ x, ∃ c ∈ N x p, ω c = 0).card : ℝ) ≤
      ∑ S ∈ G'.powerset, ((univ.filter fun ω : P → Fin m => (∀ p ∈ S, ω p = 0) ∧ (∀ p ∈ G' \ S, ω p ≠ 0) ∧
        ∀ p ∈ S, ∃ x, ∃ c ∈ N x p, ω c = 0).card : ℝ) := by exact_mod_cast h
  refine h'.trans ((sum_le_sum fun S hS => pat S (mem_powerset.1 hS)).trans (le_of_eq ?_))
  have binom : ∑ S ∈ G'.powerset, (1 / 2 : ℝ) ^ S.card * ((m : ℝ) - 1) ^ (g - S.card) = ((m : ℝ) - 1 / 2) ^ g := by
    rw [sum_pow_mul_eq_add_pow, ← hg]
    congr 1; ring
  have e : ∀ S ∈ G'.powerset, ((m : ℝ) - 1) ^ (g - S.card) * (m : ℝ) ^ (Np - g) * (2 * (1 / 2) ^ S.card) =
      (2 * (m : ℝ) ^ (Np - g)) * ((1 / 2 : ℝ) ^ S.card * ((m : ℝ) - 1) ^ (g - S.card)) := fun S _ => by ring
  rw [sum_congr rfl e, ← mul_sum, binom]
  have f : (m : ℝ) - 1 / 2 = m * (1 - 1 / (2 * m)) := by
    have := m0.ne'
    field_simp
  have p : (m : ℝ) ^ Np = (m : ℝ) ^ (Np - g) * (m : ℝ) ^ g := by rw [← pow_add, Nat.sub_add_cancel gN]
  rw [f, mul_pow, p]
  ring

/-! ## The estimates for large `n` -/

theorem large2 (a : ℝ) (ha : Small a) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    2 ≤ n ∧ 1 ≤ pp a n ^ 2 * rr a n * n ∧ (s0 a n : ℝ) ≤ ss a n * pp a n * n / 20 ∧
    6 * Real.log n ≤ rr a n / (10880 * pp a n) := by
  obtain ⟨a0, a1⟩ := ha
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have t0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (nhds 0) := (tendsto_rpow_neg_atTop a0).comp cast
  have big : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 9 * a)) atTop atTop := (tendsto_rpow_atTop (by linarith)).comp cast
  have big2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp cast
  have lq : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (1 / 70000) * (n : ℝ) ^ (3 * a) := by
    have h := (isLittleO_log_rpow_atTop (show 0 < 3 * a by linarith)).def (show (0 : ℝ) < 1 / 70000 by norm_num)
    filter_upwards [cast.eventually h, eventually_ge_atTop 1] with n hn n1
    have e : (0 : ℝ) ≤ (n : ℝ) ^ (3 * a) := by positivity
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg e] at hn
    exact hn
  have l8 : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).def (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [cast.eventually h] with n hn
    have e : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg e, one_mul] at hn
    exact hn
  obtain ⟨n1, h1⟩ := eventually_atTop.1 ((t0.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).and
    ((big.eventually_ge_atTop 1).and ((big2.eventually_ge_atTop 100000).and (lq.and (l8.and (eventually_ge_atTop 2))))))
  refine ⟨n1, fun n hn => ?_⟩
  obtain ⟨small, b1, b2, l1, l2, n2⟩ := h1 n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set t := tt a n with ht
  have tp : 0 < t := Real.rpow_pos_of_pos n0 _
  have t1 : t ≤ 1 := by
    have : t < 1 / 2 := small
    linarith
  have ep : pp a n = t ^ 4 := rfl
  have er : rr a n = t + t ^ 4 := rfl
  have rt : t ≤ rr a n := by rw [er]; linarith [pow_pos tp 4]
  have r0 : 0 < rr a n := lt_of_lt_of_le tp rt
  have tpow : ∀ k : ℕ, t ^ k = (n : ℝ) ^ (-a * k) := by
    intro k
    rw [ht]; unfold tt
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]
  have times : ∀ k : ℕ, t ^ k * n = (n : ℝ) ^ (1 - k * a) := by
    intro k
    have e : (1 : ℝ) - k * a = -a * k + 1 := by ring
    rw [tpow, e, Real.rpow_add n0, Real.rpow_one]
  refine ⟨n2, ?_, ?_, ?_⟩
  · have q : t ^ 9 ≤ pp a n ^ 2 * rr a n := by
      have e : t ^ 9 = (t ^ 4) ^ 2 * t := by rw [← pow_mul, ← pow_succ]
      rw [e, ep]
      exact mul_le_mul_of_nonneg_left rt (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right q n0.le)
    rw [times]
    have : (1 : ℝ) - ((9 : ℕ) : ℝ) * a = 1 - 9 * a := by norm_num
    rw [this]; exact b1
  · have sl : t ^ 2 / 16 ≤ ss a n := by
      unfold ss
      have := pow_le_pow_left₀ tp.le rt 2
      linarith
    have s0' : 0 < ss a n := lt_of_lt_of_le (by positivity) sl
    have up : (s0 a n : ℝ) ≤ Real.log n ^ 2 / ss a n ^ 2 + 1 := by
      unfold s0
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have a1' : Real.log n ^ 2 / ss a n ^ 2 ≤ 256 * (n : ℝ) ^ (1 / 4 + 4 * a) := by
      have l : Real.log n ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h := pow_le_pow_left₀ (Real.log_natCast_nonneg n) l2 2
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)), ← Real.rpow_mul n0.le] at h
        norm_num at h ⊢
        exact h
      have s2 : t ^ 4 / 256 ≤ ss a n ^ 2 := by
        have h := pow_le_pow_left₀ (show 0 ≤ t ^ 2 / 16 by positivity) sl 2
        have e : (t ^ 2 / 16) ^ 2 = t ^ 4 / 256 := by ring
        rwa [e] at h
      have e : 256 * (n : ℝ) ^ (1 / 4 + 4 * a) = (n : ℝ) ^ (1 / 4 : ℝ) / (t ^ 4 / 256) := by
        have u : (-a * ((4 : ℕ) : ℝ)) = -(4 * a) := by push_cast; ring
        rw [tpow, u, Real.rpow_neg n0.le, Real.rpow_add n0]
        have := (Real.rpow_pos_of_pos n0 (4 * a)).ne'
        field_simp
      rw [e]
      exact div_le_div₀ (by positivity) l (by positivity) s2
    have low : (n : ℝ) ^ (1 - 6 * a) / 320 ≤ ss a n * pp a n * n / 20 := by
      have e : (1 : ℝ) - 6 * a = 1 - ((6 : ℕ) : ℝ) * a := by norm_num
      rw [e, ← times]
      have q : t ^ 6 / 16 ≤ ss a n * pp a n := by
        have h := mul_le_mul_of_nonneg_right sl (show 0 ≤ t ^ 4 by positivity)
        have e' : t ^ 2 / 16 * t ^ 4 = t ^ 6 / 16 := by ring
        rw [ep]; linarith
      have := mul_le_mul_of_nonneg_right q n0.le
      linarith
    have one : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 + 4 * a) := Real.one_le_rpow nR (by linarith)
    have cmp : (n : ℝ) ^ (1 / 4 + 4 * a) * 100000 ≤ (n : ℝ) ^ (1 - 6 * a) := by
      have h := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 + 4 * a) by positivity)
      rw [← Real.rpow_add n0] at h
      exact h.trans (Real.rpow_le_rpow_of_exponent_le nR (by linarith))
    linarith
  · have q : (n : ℝ) ^ (3 * a) ≤ rr a n / pp a n := by
      rw [ep, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) rt
      have u : (-a * ((4 : ℕ) : ℝ)) = -(4 * a) := by push_cast; ring
      rw [tpow, u, ← Real.rpow_add n0]
      have e : 3 * a + -(4 * a) = -a := by ring
      rw [e, ht]; rfl
    have e : rr a n / (10880 * pp a n) = rr a n / pp a n / 10880 := by rw [mul_comm, div_div]
    rw [e]
    have : (0 : ℝ) ≤ (n : ℝ) ^ (3 * a) := by positivity
    linarith

/-! ## Hall -/

theorem hallPart : HallPart := by
  intro a ha K
  obtain ⟨n0, big⟩ := large2 a ha
  refine ⟨n0, fun M ι _ _ E U hn set S T Eh Vh rest F0 first => ?_⟩
  obtain ⟨n2, Δ1, hs0, hlog⟩ := big M.n hn
  have npos : 0 < M.n := by omega
  have n0' : (0 : ℝ) < M.n := by exact_mod_cast npos
  set p := pp a M.n with hp
  set r := rr a M.n with hr
  set s := ss a M.n with hsd
  set n := M.n with hnn
  set Δ := p ^ 2 * r * n with hΔ
  have p0 : 0 < p := by
    have : 0 < tt a n := Real.rpow_pos_of_pos n0' _
    rw [hp]; unfold pp; positivity
  have r0 : 0 < r := by
    have : 0 < tt a n := Real.rpow_pos_of_pos n0' _
    rw [hr]; unfold rr pp; positivity
  have s0' : 0 < s := by
    have e : s = (r / 4) ^ 2 := by rw [hsd, hr]; rfl
    rw [e]; positivity
  set m := ⌈16 * Δ⌉₊ with hm
  have mpos : 0 < m := Nat.ceil_pos.2 (by linarith)
  have : NeZero m := ⟨mpos.ne'⟩
  have m16 : 16 * Δ ≤ m := Nat.le_ceil _
  have m17 : (m : ℝ) ≤ 17 * Δ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * Δ by linarith)
    linarith
  have m0 : (0 : ℝ) < m := by exact_mod_cast mpos
  -- the cells and the indices which remain
  set Q : M.α → Finset M.Cell := fun z => Eh.filter fun c => M.na c 2 = z ∧ ∀ i, c ∉ F0 i with hQ
  set J : M.α → Finset ι := fun z => univ.filter fun i => ((2 : Fin 3), z) ∈ Vh i ∧ M.deg (F0 i) (2, z) = 0 with hJ
  have noT : ∀ z, (univ.filter fun i => ((2 : Fin 3), z) ∈ S.draw.T i) = ∅ := by
    intro z
    refine filter_eq_empty_iff.2 fun i _ h => (T.lab_sym i z).1 ?_
    exact (mem_filter.1 h).2
  have inR : ∀ i v, v ∈ S.draw.R i ↔ 2 ≤ S.lab (i, v) := fun i v => by
    show v ∈ univ.filter _ ↔ _
    rw [mem_filter]; simp
  have deg1 : ∀ z i, M.deg (F0 i) (2, z) ≠ 0 → M.deg (F0 i) (2, z) = 1 ∧ ((2 : Fin 3), z) ∈ Vh i := by
    intro z i h
    refine ⟨by have := first.matching i (2, z); omega, ?_⟩
    by_contra c
    exact h (first.inside i _ c)
  have sizes : ∀ z, (Q z).card = (J z).card := by
    intro z
    have ex := rest.exact (2, z)
    rw [noT, card_empty, Nat.cast_zero, sub_zero] at ex
    have ex : M.deg Eh (2, z) = (univ.filter fun i => ((2 : Fin 3), z) ∈ Vh i).card := by exact_mod_cast ex
    have split1 : M.deg Eh (2, z) = (Q z).card + (univ.biUnion fun i => (F0 i).filter fun c => M.na c 2 = z).card := by
      have u : (Eh.filter fun c => M.na c 2 = z) = Q z ∪ univ.biUnion fun i => (F0 i).filter fun c => M.na c 2 = z := by
        ext c
        simp only [hQ, mem_union, mem_filter, mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases q : ∃ i, c ∈ F0 i
          · obtain ⟨i, hi⟩ := q
            exact Or.inr ⟨i, hi, h2⟩
          · exact Or.inl ⟨h1, h2, fun i hi => q ⟨i, hi⟩⟩
        · rintro (⟨h1, h2, -⟩ | ⟨i, h1, h2⟩)
          · exact ⟨h1, h2⟩
          · exact ⟨first.sub i h1, h2⟩
      have d : Disjoint (Q z) (univ.biUnion fun i => (F0 i).filter fun c => M.na c 2 = z) := by
        refine disjoint_left.2 fun c hc h => ?_
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
        exact (mem_filter.1 hc).2.2 i (mem_filter.1 hi).1
      unfold Model.deg
      rw [← card_union_of_disjoint d, ← u]
    have split2 : (univ.biUnion fun i => (F0 i).filter fun c => M.na c 2 = z).card =
        (univ.filter fun i => M.deg (F0 i) (2, z) ≠ 0).card := by
      rw [card_biUnion]
      · rw [card_filter]
        refine sum_congr rfl fun i _ => ?_
        change M.deg (F0 i) (2, z) = _
        split_ifs with h
        · exact (deg1 z i h).1
        · omega
      · intro i _ j _ ij
        exact (first.disj i j ij).mono (filter_subset _ _) (filter_subset _ _)
    have split3 : (univ.filter fun i => ((2 : Fin 3), z) ∈ Vh i).card =
        (J z).card + (univ.filter fun i => M.deg (F0 i) (2, z) ≠ 0).card := by
      have u : (univ.filter fun i => ((2 : Fin 3), z) ∈ Vh i) =
          J z ∪ univ.filter fun i => M.deg (F0 i) (2, z) ≠ 0 := by
        ext i
        simp only [hJ, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h
          by_cases q : M.deg (F0 i) (2, z) = 0
          · exact Or.inl ⟨h, q⟩
          · exact Or.inr q
        · rintro (h | h)
          · exact h.1
          · exact (deg1 z i h).2
      have d : Disjoint (J z) (univ.filter fun i => M.deg (F0 i) (2, z) ≠ 0) := by
        refine disjoint_left.2 fun i hi h => ?_
        exact (mem_filter.1 h).2 (mem_filter.1 hi).2.2
      rw [u, card_union_of_disjoint d]
    omega
  -- the untouched part
  have Estar : ∀ z, (univ.filter fun e : M.Cell => S.cl e = 4 ∧ M.na e 2 = z) ⊆ Q z := by
    intro z c hc
    obtain ⟨cl, col⟩ := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨rest.cells.1 (mem_filter.2 ⟨mem_univ _, by rw [cl]; decide⟩), col,
      fun i hi => first.untouched i c hi cl⟩
  have Istar : ∀ z i, S.lab (i, (2, z)) = 5 → i ∈ J z := fun z i h =>
    mem_filter.2 ⟨mem_univ _, (rest.names i).1 ((inR _ _).2 (by rw [h]; decide)), first.sym i z h⟩
  have JR : ∀ z, ∀ i ∈ J z, 2 ≤ S.lab (i, (2, z)) := by
    intro z i hi
    obtain ⟨-, v, d⟩ := mem_filter.1 hi
    by_contra c
    have := first.exact i _ v (fun h => c ((inR _ _).1 h))
    omega
  have JU : ∀ z, ∀ i ∈ J z, ((2 : Fin 3), z) ∉ U i := fun z i hi =>
    disjoint_left.1 (rest.names i).2 (mem_filter.1 hi).2.1
  have QE : ∀ z, ∀ e ∈ Q z, e ∈ E ∧ M.na e 2 = z ∧ S.cl e ≠ 0 := by
    intro z e he
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 he
    refine ⟨rest.cells.2 h1, h2, fun c => ?_⟩
    obtain ⟨i, hi⟩ := first.cover e h1 c
    exact h3 i hi
  have mz : ∀ z, p * n / 5 ≤ ((J z).card : ℝ) := by
    intro z
    refine (T.f_cell z).trans ?_
    rw [← sizes]
    exact_mod_cast card_le_card (Estar z)
  have mzn : ∀ z, (J z).card ≤ n := fun z => (card_le_univ _).trans_eq set.card
  -- the good pairs
  set G : Finset (ι × M.Cell) := univ.filter fun x => x.1 ∈ J (M.na x.2 2) ∧ x.2 ∈ Q (M.na x.2 2) ∧ S.both 5 x.1 x.2 with hG
  set P := {x // x ∈ G} with hP
  set N : Fin 2 → P → Finset P := fun x q => univ.filter fun c : P =>
    c.1.1 = q.1.1 ∧ c.1.2 ≠ q.1.2 ∧ M.na c.1.2 x.castSucc = M.na q.1.2 x.castSucc with hN
  have vtx : ∀ x : Fin 2, (x.castSucc : Fin 3) ≠ 2 := by decide
  have Ndeg : ∀ x q, 16 * (N x q).card ≤ m := by
    intro x q
    have b := T.b q.1.1 (x.castSucc, M.na q.1.2 x.castSucc) (vtx x)
    have le : (N x q).card ≤ (univ.filter fun e : M.Cell => S.cl e ≠ 0 ∧ M.na e x.castSucc = M.na q.1.2 x.castSucc ∧
        S.lab (q.1.1, (other x.castSucc, M.na e (other x.castSucc))) = 5 ∧ 2 ≤ S.lab (q.1.1, (2, M.na e 2))).card := by
      refine card_le_card_of_injOn (fun c => c.1.2) (fun c hc => ?_) fun c hc c' hc' h => ?_
      · obtain ⟨h1, -, h3⟩ := (mem_filter.1 hc).2
        obtain ⟨cJ, cQ, cb⟩ := (mem_filter.1 c.2).2
        refine mem_filter.2 ⟨mem_univ _, (QE _ _ cQ).2.2, h3, ?_, h1 ▸ JR _ _ cJ⟩
        have o : S.lab (c.1.1, (other x.castSucc, M.na c.1.2 (other x.castSucc))) = 5 := by
          fin_cases x
          · exact cb.2
          · exact cb.1
        rwa [h1] at o
      · have a1 := (mem_filter.1 hc).2.1
        have a2 := (mem_filter.1 hc').2.1
        exact Subtype.ext (Prod.ext (a1.trans a2.symm) h)
    have h : ((N x q).card : ℝ) ≤ Δ := by
      have : ((N x q).card : ℝ) ≤ _ := Nat.cast_le.2 le
      exact this.trans b
    have : (16 : ℝ) * (N x q).card ≤ m := by linarith
    exact_mod_cast this
  -- a test
  set test : M.α → Finset ι × Finset M.Cell → Finset P := fun z t =>
    univ.filter fun c : P => c.1.1 ∈ t.1 ∧ c.1.2 ∈ t.2 with htest
  set tests : M.α → Finset (Finset ι × Finset M.Cell) := fun z =>
    ((J z).powerset ×ˢ (Q z).powerset).filter fun t => t.1.card + t.2.card = (J z).card + 1 with htests
  set surv : (P → Fin m) → P → Prop := fun ω c => ω c = 0 ∧ ¬∃ x, ∃ d ∈ N x c, ω d = 0 with hsurv
  set Bad : M.α → Finset ι × Finset M.Cell → Finset (P → Fin m) := fun z t =>
    univ.filter fun ω => ∀ c ∈ test z t, ω c = 0 → ∃ x, ∃ d ∈ N x c, ω d = 0 with hBad
  set q : ℝ := Real.exp (-(r / (10880 * p))) with hq
  have q0 : 0 < q := Real.exp_pos _
  have nq : (n : ℝ) ^ 2 * q ≤ ((n : ℝ) ^ 4)⁻¹ := by
    have h : q ≤ ((n : ℝ) ^ 6)⁻¹ := by
      have e : Real.exp (-(6 * Real.log n)) = ((n : ℝ) ^ 6)⁻¹ := by
        rw [Real.exp_neg]
        congr 1
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log n0']
      rw [← e, hq]
      exact Real.exp_le_exp.2 (by linarith)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    have := n0'.ne'
    field_simp
  have one : ∀ z, ∀ t ∈ tests z, ((Bad z t).card : ℝ) ≤
      2 * (m : ℝ) ^ Fintype.card P * q ^ (min t.1.card t.2.card) := by
    intro z t ht
    obtain ⟨tp, size⟩ := mem_filter.1 ht
    obtain ⟨tJ, tQ⟩ := mem_product.1 tp
    have tJ := mem_powerset.1 tJ
    have tQ := mem_powerset.1 tQ
    set k := min t.1.card t.2.card with hk
    have col : ∀ c ∈ test z t, M.na c.1.2 2 = z := fun c hc => (QE z _ (tQ (mem_filter.1 hc).2.2)).2.1
    have h := bad_count m (test z t) N (fun x c hc => ?_) (fun x c hc c' hc' ne => ?_) (fun x c _ => Ndeg x c)
    swap
    · refine disjoint_left.2 fun d hd hd' => ?_
      obtain ⟨-, h2, h3⟩ := (mem_filter.1 hd).2
      apply h2
      have two : (M.na d.1.2 x.castSucc, M.na d.1.2 2) = (M.na c.1.2 x.castSucc, M.na c.1.2 2) := by
        rw [h3, col d hd', col c hc]
      exact (WeightsProof.bij M (vtx x)).injective two
    swap
    · refine disjoint_left.2 fun d hd hd' => ?_
      obtain ⟨h1, -, h3⟩ := (mem_filter.1 hd).2
      obtain ⟨h1', -, h3'⟩ := (mem_filter.1 hd').2
      apply ne
      have two : (M.na c.1.2 x.castSucc, M.na c.1.2 2) = (M.na c'.1.2 x.castSucc, M.na c'.1.2 2) := by
        rw [← h3, h3', col c hc, col c' hc']
      exact Subtype.ext (Prod.ext (h1.symm.trans h1') ((WeightsProof.bij M (vtx x)).injective two))
    -- many good pairs
    have many : (k : ℝ) * (s * p * n / 20) ≤ (test z t).card := by
      have img : (test z t).card = ((t.1 ×ˢ t.2).filter fun y => S.both 5 y.1 y.2).card := by
        refine card_bij (fun c _ => c.1) (fun c hc => ?_) (fun a _ b _ h => Subtype.ext h) fun y hy => ?_
        · obtain ⟨h1, h2⟩ := (mem_filter.1 hc).2
          exact mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, ((mem_filter.1 c.2).2).2.2⟩
        · obtain ⟨yp, yb⟩ := mem_filter.1 hy
          obtain ⟨y1, y2⟩ := mem_product.1 yp
          have c2 : M.na y.2 2 = z := (QE z _ (tQ y2)).2.1
          have yG : y ∈ G := mem_filter.2 ⟨mem_univ _, c2.symm ▸ tJ y1, c2.symm ▸ tQ y2, yb⟩
          exact ⟨⟨y, yG⟩, mem_filter.2 ⟨mem_univ _, y1, y2⟩, rfl⟩
      have Jc := card_le_card tJ
      have Qc := card_le_card tQ
      rw [sizes] at Qc
      have spn : 0 ≤ s * p * n := by positivity
      rcases lt_or_ge k (s0 a n) with small | large
      · have ks : (k : ℝ) ≤ s * p * n / 20 :=
          le_trans (by exact_mod_cast small.le) hs0
        rcases le_total t.1.card t.2.card with le | le
        · have kk : k = t.1.card := min_eq_left le
          have each : ∀ i ∈ t.1, s * p * n / 20 ≤ ((t.2.filter fun e => S.both 5 i e).card : ℝ) := by
            intro i hi
            have f := T.f_good_i i z (JU z i (tJ hi))
            have sub : (univ.filter fun e : M.Cell => S.cl e = 4 ∧ M.na e 2 = z ∧ S.both 5 i e) ⊆
                (t.2.filter fun e => S.both 5 i e) ∪ (Q z \ t.2) := by
              intro e he
              obtain ⟨cl, c2, b⟩ := (mem_filter.1 he).2
              have eQ : e ∈ Q z := Estar z (mem_filter.2 ⟨mem_univ _, cl, c2⟩)
              rw [mem_union]
              by_cases q' : e ∈ t.2
              · exact Or.inl (mem_filter.2 ⟨q', b⟩)
              · exact Or.inr (mem_sdiff.2 ⟨eQ, q'⟩)
            have h' := (card_le_card sub).trans (card_union_le _ _)
            rw [card_sdiff_of_subset tQ, sizes] at h'
            have rest' : (J z).card - t.2.card ≤ k := by omega
            have h'' : ((univ.filter fun e : M.Cell => S.cl e = 4 ∧ M.na e 2 = z ∧ S.both 5 i e).card : ℝ) ≤
                (t.2.filter fun e => S.both 5 i e).card + k := by
              exact_mod_cast h'.trans (Nat.add_le_add_left rest' _)
            linarith
          have c : ((t.1 ×ˢ t.2).filter fun y => S.both 5 y.1 y.2).card =
              ∑ i ∈ t.1, (t.2.filter fun e => S.both 5 i e).card := by
            rw [card_filter, sum_product]
            exact sum_congr rfl fun i _ => (card_filter _ _).symm
          rw [img, c, Nat.cast_sum]
          refine le_trans (le_of_eq ?_) (sum_le_sum each)
          rw [sum_const, nsmul_eq_mul, kk]
        · have kk : k = t.2.card := min_eq_right le
          have each : ∀ e ∈ t.2, s * p * n / 20 ≤ ((t.1.filter fun i => S.both 5 i e).card : ℝ) := by
            intro e he
            obtain ⟨eE, c2, -⟩ := QE z e (tQ he)
            have f := T.f_good_e e eE
            rw [c2] at f
            have sub : (univ.filter fun i => S.lab (i, (2, z)) = 5 ∧ S.both 5 i e) ⊆
                (t.1.filter fun i => S.both 5 i e) ∪ (J z \ t.1) := by
              intro i hi
              obtain ⟨l, b⟩ := (mem_filter.1 hi).2
              have iJ := Istar z i l
              rw [mem_union]
              by_cases q' : i ∈ t.1
              · exact Or.inl (mem_filter.2 ⟨q', b⟩)
              · exact Or.inr (mem_sdiff.2 ⟨iJ, q'⟩)
            have h' := (card_le_card sub).trans (card_union_le _ _)
            rw [card_sdiff_of_subset tJ] at h'
            have rest' : (J z).card - t.1.card ≤ k := by omega
            have h'' : ((univ.filter fun i => S.lab (i, (2, z)) = 5 ∧ S.both 5 i e).card : ℝ) ≤
                (t.1.filter fun i => S.both 5 i e).card + k := by
              exact_mod_cast h'.trans (Nat.add_le_add_left rest' _)
            linarith
          have c : ((t.1 ×ˢ t.2).filter fun y => S.both 5 y.1 y.2).card =
              ∑ e ∈ t.2, (t.1.filter fun i => S.both 5 i e).card := by
            rw [card_filter, sum_product, sum_comm]
            exact sum_congr rfl fun e _ => (card_filter _ _).symm
          rw [img, c, Nat.cast_sum]
          refine le_trans (le_of_eq ?_) (sum_le_sum each)
          rw [sum_const, nsmul_eq_mul, kk]
      · have h1 : s0 a n ≤ t.1.card := large.trans (min_le_left _ _)
        have h2 : s0 a n ≤ t.2.card := large.trans (min_le_right _ _)
        have gg := T.g z t.1 t.2 (fun i hi => JU z i (tJ hi)) (fun e he => ⟨(QE z e (tQ he)).1, (QE z e (tQ he)).2.1⟩)
          h1 h2
        rw [img]
        refine le_trans ?_ gg
        have mx : p * n / 10 ≤ ((max t.1.card t.2.card : ℕ) : ℝ) := by
          have h : (J z).card ≤ 2 * max t.1.card t.2.card := by omega
          have h' : ((J z).card : ℝ) ≤ 2 * ((max t.1.card t.2.card : ℕ) : ℝ) := by exact_mod_cast h
          have := mz z
          linarith
        have prod : ((t.1.card : ℝ)) * t.2.card = (k : ℝ) * ((max t.1.card t.2.card : ℕ) : ℝ) := by
          exact_mod_cast (min_mul_max t.1.card t.2.card).symm
        have e : s / 2 * t.1.card * t.2.card = (k : ℝ) * (s / 2 * ((max t.1.card t.2.card : ℕ) : ℝ)) := by
          rw [mul_assoc (s / 2), prod]; ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have := mul_le_mul_of_nonneg_left mx (show 0 ≤ s / 2 by positivity)
        linarith
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have half : (0 : ℝ) ≤ 1 - 1 / (2 * m) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast mpos
      have : 1 / (2 * (m : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have a1 : (1 - 1 / (2 * (m : ℝ))) ^ (test z t).card ≤ Real.exp (-(1 / (2 * m)) * (test z t).card) := by
      have h := Real.add_one_le_exp (-(1 / (2 * (m : ℝ))))
      have h' := pow_le_pow_left₀ half (by linarith : 1 - 1 / (2 * (m : ℝ)) ≤ Real.exp (-(1 / (2 * m)))) (test z t).card
      rw [← Real.exp_nat_mul] at h'
      exact h'.trans_eq (by rw [mul_comm])
    refine a1.trans ?_
    rw [hq, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have key : r / (10880 * p) * (2 * m) ≤ s * p * n / 20 := by
      have es : s = (r / 4) ^ 2 := by rw [hsd, hr]; rfl
      have h := mul_le_mul_of_nonneg_left m17 (show 0 ≤ r / (10880 * p) * 2 by positivity)
      have e : r / (10880 * p) * 2 * (17 * Δ) = s * p * n / 20 := by
        rw [hΔ, es]
        have := p0.ne'
        field_simp
        ring
      rw [e] at h
      linarith
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have f1 := mul_le_mul_of_nonneg_left key k0
    have f2 := f1.trans many
    have f3 : (k : ℝ) * (r / (10880 * p)) ≤ 1 / (2 * m) * (test z t).card := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    linarith
  -- the number of tests of each size
  have total : ∑ z : M.α, ∑ t ∈ tests z, ((Bad z t).card : ℝ) < (m : ℝ) ^ Fintype.card P := by
    have perz : ∀ z : M.α, ∑ t ∈ tests z, ((Bad z t).card : ℝ) ≤
        2 * (m : ℝ) ^ Fintype.card P * ((n : ℝ) * ((n : ℝ) ^ 4)⁻¹) := by
      intro z
      set μ := (J z).card with hμ
      have μn : μ ≤ n := mzn z
      have grp : ∑ t ∈ tests z, q ^ (min t.1.card t.2.card) ≤ (n : ℝ) * ((n : ℝ) ^ 4)⁻¹ := by
        have maps : ∀ t ∈ tests z, t.1.card ∈ Icc 1 μ := by
          intro t ht
          obtain ⟨tp, size⟩ := mem_filter.1 ht
          obtain ⟨tJ, tQ⟩ := mem_product.1 tp
          have a1 := card_le_card (mem_powerset.1 tJ)
          have a2 := card_le_card (mem_powerset.1 tQ)
          rw [sizes] at a2
          exact mem_Icc.2 ⟨by omega, a1⟩
        rw [← sum_fiberwise_of_maps_to maps]
        have each : ∀ k ∈ Icc 1 μ, ∑ t ∈ (tests z).filter (fun t => t.1.card = k), q ^ (min t.1.card t.2.card) ≤
            ((n : ℝ) ^ 4)⁻¹ := by
          intro k hk
          obtain ⟨k1, kμ⟩ := mem_Icc.1 hk
          set l := min k (μ + 1 - k) with hl
          have val : ∀ t ∈ (tests z).filter (fun t => t.1.card = k), q ^ (min t.1.card t.2.card) = q ^ l := by
            intro t ht
            obtain ⟨h1, h2⟩ := mem_filter.1 ht
            have size := (mem_filter.1 h1).2
            rw [hl, h2, show t.2.card = μ + 1 - k by omega]
          have cnt : ((tests z).filter fun t => t.1.card = k).card ≤ μ.choose k * μ.choose (k - 1) := by
            have sub : ((tests z).filter fun t => t.1.card = k) ⊆
                (J z).powersetCard k ×ˢ (Q z).powersetCard (μ + 1 - k) := by
              intro t ht
              obtain ⟨h1, h2⟩ := mem_filter.1 ht
              obtain ⟨tp, size⟩ := mem_filter.1 h1
              obtain ⟨tJ, tQ⟩ := mem_product.1 tp
              exact mem_product.2 ⟨mem_powersetCard.2 ⟨mem_powerset.1 tJ, h2⟩,
                mem_powersetCard.2 ⟨mem_powerset.1 tQ, by omega⟩⟩
            refine (card_le_card sub).trans_eq ?_
            rw [card_product, card_powersetCard, card_powersetCard, sizes, ← hμ,
              show μ + 1 - k = μ - (k - 1) by omega, Nat.choose_symm (by omega)]
          have bnd : μ.choose k * μ.choose (k - 1) ≤ n ^ (2 * l) := by
            have pw : ∀ j, μ.choose j ≤ n ^ j := fun j => (Nat.choose_le_pow μ j).trans (Nat.pow_le_pow_left μn j)
            rcases le_total k (μ + 1 - k) with h | h
            · have e : l = k := min_eq_left h
              refine (Nat.mul_le_mul (pw _) (pw _)).trans ?_
              rw [← pow_add, e]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            · have e : l = μ + 1 - k := min_eq_right h
              have s1 : μ.choose k = μ.choose (μ - k) := (Nat.choose_symm kμ).symm
              have s2 : μ.choose (k - 1) = μ.choose (μ + 1 - k) := by
                rw [← Nat.choose_symm (show k - 1 ≤ μ by omega), show μ - (k - 1) = μ + 1 - k by omega]
              rw [s1, s2]
              refine (Nat.mul_le_mul (pw _) (pw _)).trans ?_
              rw [← pow_add, e]
              exact Nat.pow_le_pow_right (by omega) (by omega)
          rw [sum_congr rfl val, sum_const, nsmul_eq_mul]
          have c : (((tests z).filter fun t => t.1.card = k).card : ℝ) ≤ (n : ℝ) ^ (2 * l) := by
            exact_mod_cast cnt.trans bnd
          refine (mul_le_mul_of_nonneg_right c (pow_nonneg q0.le _)).trans ?_
          rw [pow_mul, ← mul_pow]
          have l1 : 1 ≤ l := le_min k1 (by omega)
          have small : ((n : ℝ) ^ 4)⁻¹ ≤ 1 := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
            exact inv_le_one_of_one_le₀ (one_le_pow₀ this)
          refine (pow_le_pow_left₀ (by positivity) nq l).trans ?_
          have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ ((n : ℝ) ^ 4)⁻¹ by positivity) small l1
          rwa [pow_one] at this
        refine (sum_le_sum each).trans ?_
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast μn) (by positivity)
      refine (sum_le_sum (one z)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left grp (by positivity)
    refine lt_of_le_of_lt (sum_le_sum fun z _ => perz z) ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    change (n : ℝ) * _ < _
    have nR : (2 : ℝ) ≤ n := by exact_mod_cast n2
    have e : (n : ℝ) * (2 * (m : ℝ) ^ Fintype.card P * ((n : ℝ) * ((n : ℝ) ^ 4)⁻¹)) =
        (m : ℝ) ^ Fintype.card P * (2 / (n : ℝ) ^ 2) := by
      have := n0'.ne'
      field_simp
    rw [e]
    have lt : 2 / (n : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) nR 2
      linarith
    have := mul_lt_mul_of_pos_left lt (pow_pos m0 (Fintype.card P))
    rwa [mul_one] at this
  -- a good choice of the bits
  obtain ⟨ω, hω⟩ : ∃ ω : P → Fin m, ∀ z, ∀ t ∈ tests z, ω ∉ Bad z t := by
    by_contra none
    apply lt_irrefl ((m : ℝ) ^ Fintype.card P)
    refine lt_of_le_of_lt ?_ total
    have cover : (univ : Finset (P → Fin m)) ⊆ univ.biUnion fun z => (tests z).biUnion fun t => Bad z t := by
      intro ω _
      by_contra c
      exact none ⟨ω, fun z t ht h => c (mem_biUnion.2 ⟨z, mem_univ _, mem_biUnion.2 ⟨t, ht, h⟩⟩)⟩
    have h := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun z _ => card_biUnion_le))
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
    exact_mod_cast h
  -- Hall
  have match_ : ∀ z, ∃ f : {i // i ∈ J z} → M.Cell, Function.Injective f ∧ (∀ i, f i ∈ Q z) ∧
      ∀ i, ∃ h : (i.1, f i) ∈ G, surv ω ⟨(i.1, f i), h⟩ := by
    intro z
    set nb : {i // i ∈ J z} → Finset M.Cell := fun i =>
      (Q z).filter fun e => ∃ h : (i.1, e) ∈ G, surv ω ⟨(i.1, e), h⟩ with hnb
    have hall : ∀ s' : Finset {i // i ∈ J z}, s'.card ≤ (s'.biUnion nb).card := by
      intro s'
      by_contra c
      set J' := s'.image Subtype.val with hJ'
      have cJ : J'.card = s'.card := card_image_of_injective _ Subtype.val_injective
      have sJ : J' ⊆ J z := by
        intro i hi
        obtain ⟨x, -, rfl⟩ := mem_image.1 hi
        exact x.2
      have sN : s'.biUnion nb ⊆ Q z := biUnion_subset.2 fun i _ => filter_subset _ _
      have c1 := card_le_card sJ
      have c2 : (J z).card + 1 - J'.card ≤ (Q z \ s'.biUnion nb).card := by
        rw [card_sdiff_of_subset sN, sizes, cJ]
        have := card_le_card sN
        rw [sizes] at this
        omega
      obtain ⟨Q', sQ, cQ⟩ := exists_subset_card_eq c2
      have ne : s'.card ≠ 0 := by omega
      have test_mem : (J', Q') ∈ tests z := by
        refine mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 sJ, mem_powerset.2 (sQ.trans sdiff_subset)⟩, ?_⟩
        show J'.card + Q'.card = (J z).card + 1
        omega
      apply hω z _ test_mem
      refine mem_filter.2 ⟨mem_univ _, fun d hd h0 => ?_⟩
      by_contra free
      obtain ⟨d1, d2⟩ := (mem_filter.1 hd).2
      obtain ⟨x, hx, xd⟩ := mem_image.1 d1
      have d2' := mem_sdiff.1 (sQ d2)
      refine d2'.2 (mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨d2'.1, ?_⟩⟩)
      have e : (x.1, d.1.2) = d.1 := Prod.ext xd rfl
      refine ⟨e ▸ d.2, ?_⟩
      have : (⟨(x.1, d.1.2), e ▸ d.2⟩ : P) = d := Subtype.ext e
      rw [this]
      exact ⟨h0, free⟩
    obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_exists_injective nb).1 hall
    refine ⟨f, inj, fun i => (mem_filter.1 (mem i)).1, fun i => (mem_filter.1 (mem i)).2⟩
  choose f finj fQ fsurv using match_
  set Mi : ι → Finset M.Cell := fun i => univ.filter fun e => ∃ z, ∃ h : i ∈ J z, f z ⟨i, h⟩ = e with hMi
  have mi : ∀ i e, e ∈ Mi i → e ∈ Q (M.na e 2) ∧ i ∈ J (M.na e 2) ∧ (∃ h : i ∈ J (M.na e 2), f _ ⟨i, h⟩ = e) ∧
      ∃ h : (i, e) ∈ G, surv ω ⟨(i, e), h⟩ := by
    intro i e he
    obtain ⟨z, h, q⟩ := (mem_filter.1 he).2
    have c : M.na e 2 = z := q ▸ (QE z _ (fQ z ⟨i, h⟩)).2.1
    subst c
    have fq : e ∈ Q (M.na e 2) := by
      have := fQ (M.na e 2) ⟨i, h⟩
      rwa [q] at this
    refine ⟨fq, h, ⟨h, q⟩, ?_⟩
    obtain ⟨hG', sv⟩ := fsurv _ ⟨i, h⟩
    have e' : (i, f (M.na e 2) ⟨i, h⟩) = (i, e) := by rw [q]
    refine ⟨e' ▸ hG', ?_⟩
    have : (⟨(i, e), e' ▸ hG'⟩ : P) = ⟨(i, f (M.na e 2) ⟨i, h⟩), hG'⟩ := Subtype.ext e'.symm
    rw [this]; exact sv
  have notF0 : ∀ i e, e ∈ Mi i → ∀ j, e ∉ F0 j := fun i e he => (mem_filter.1 (mi i e he).1).2.2
  set F : ι → Finset M.Cell := fun i => F0 i ∪ Mi i with hF
  have apart : ∀ i, ∀ c ∈ F i, ∀ c' ∈ F i, ∀ k, M.na c k = M.na c' k → c = c' := by
    intro i c hc c' hc' k eq
    have mixed : ∀ x ∈ F0 i, ∀ y ∈ Mi i, M.na x k ≠ M.na y k := by
      intro x hx y hy q
      obtain ⟨-, yJ, -, yG, -⟩ := mi i y hy
      have yb := ((mem_filter.1 yG).2).2.2
      by_cases k2 : k = 2
      · subst k2
        have z0 := (mem_filter.1 yJ).2.2
        unfold Model.deg at z0
        rw [card_eq_zero, filter_eq_empty_iff] at z0
        exact z0 hx q
      · have five : S.lab (i, (k, M.na y k)) = 5 := by
          fin_cases k
          · exact yb.1
          · exact yb.2
          · exact absurd rfl k2
        rw [← q] at five
        have v := first.vert i x hx
        fin_cases k
        · exact v.1 five
        · exact v.2 five
        · exact k2 rfl
    rcases mem_union.1 hc with h | h <;> rcases mem_union.1 hc' with h' | h'
    · have d := first.matching i (k, M.na c k)
      unfold Model.deg at d
      exact card_le_one.1 d c (mem_filter.2 ⟨h, rfl⟩) c' (mem_filter.2 ⟨h', eq.symm⟩)
    · exact absurd eq (mixed c h c' h')
    · exact absurd eq.symm (mixed c' h' c h)
    · by_contra ne
      obtain ⟨-, -, ⟨hz, fz⟩, hg, sv⟩ := mi i c h
      obtain ⟨-, -, ⟨hz', fz'⟩, hg', sv'⟩ := mi i c' h'
      by_cases k2 : k = 2
      · subst k2
        apply ne
        have gen : ∀ z z' (h : i ∈ J z) (h' : i ∈ J z'), z = z' → f z ⟨i, h⟩ = f z' ⟨i, h'⟩ := by
          intro z z' h h' e; subst e; rfl
        rw [← fz, ← fz']
        exact gen _ _ hz hz' eq
      · have kv : ∃ x : Fin 2, (x.castSucc : Fin 3) = k := by
          fin_cases k
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact absurd rfl k2
        obtain ⟨x, hx⟩ := kv
        have d : (⟨(i, c'), hg'⟩ : P) ∈ N x ⟨(i, c), hg⟩ :=
          mem_filter.2 ⟨mem_univ _, rfl, fun q => ne q.symm, by rw [hx]; exact eq.symm⟩
        exact sv.2 ⟨x, _, d, sv'.1⟩
  have matching : ∀ i, M.Matching (F i) := by
    intro i v
    unfold Model.deg
    refine card_le_one.2 fun c hc c' hc' => ?_
    obtain ⟨a1, a2⟩ := mem_filter.1 hc
    obtain ⟨b1, b2⟩ := mem_filter.1 hc'
    exact apart i c a1 c' b1 v.1 (a2.trans b2.symm)
  refine ⟨F, fun e => ⟨fun he => ?_, ?_⟩, fun i j ij => ?_, matching, fun i v hv => ?_, fun i v hv hR => ?_⟩
  · by_cases q : ∃ i, e ∈ F0 i
    · obtain ⟨i, hi⟩ := q
      exact ⟨i, mem_union_left _ hi⟩
    have eQ : e ∈ Q (M.na e 2) := mem_filter.2 ⟨he, rfl, fun i hi => q ⟨i, hi⟩⟩
    set z := M.na e 2 with hz
    have img : univ.image (f z) = Q z := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        exact fQ z i
      · rw [card_image_of_injective _ (finj z), card_univ, Fintype.card_coe, sizes]
    rw [← img] at eQ
    obtain ⟨i, -, hi⟩ := mem_image.1 eQ
    exact ⟨i.1, mem_union_right _ (mem_filter.2 ⟨mem_univ _, z, i.2, hi⟩)⟩
  · rintro ⟨i, hi⟩
    rcases mem_union.1 hi with h | h
    · exact first.sub i h
    · exact (mem_filter.1 (mi i e h).1).1
  · refine disjoint_left.2 fun c hi hj => ?_
    rcases mem_union.1 hi with h | h <;> rcases mem_union.1 hj with h' | h'
    · exact disjoint_left.1 (first.disj i j ij) h h'
    · exact notF0 j c h' i h
    · exact notF0 i c h j h'
    · obtain ⟨-, -, ⟨hz, fz⟩, -⟩ := mi i c h
      obtain ⟨-, -, ⟨hz', fz'⟩, -⟩ := mi j c h'
      have := finj (M.na c 2) (fz.trans fz'.symm)
      exact ij (congrArg Subtype.val this)
  · unfold Model.deg
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc eq
    rcases mem_union.1 hc with h | h
    · have z := first.inside i v hv
      unfold Model.deg at z
      rw [card_eq_zero, filter_eq_empty_iff] at z
      exact z h eq
    obtain ⟨-, cJ, -, cG, -⟩ := mi i c h
    have cb := ((mem_filter.1 cG).2).2.2
    apply hv
    obtain ⟨k, x⟩ := v
    have eq : M.na c k = x := eq
    subst eq
    have ofR : S.lab (i, (k, M.na c k)) = 5 → (k, M.na c k) ∈ Vh i := fun q' =>
      (rest.names i).1 ((inR _ _).2 (by rw [q']; decide))
    fin_cases k
    · exact ofR cb.1
    · exact ofR cb.2
    · exact (mem_filter.1 cJ).2.1
  · refine le_antisymm (matching i v) (card_pos.2 ?_)
    by_cases d : M.deg (F0 i) v ≠ 0
    · obtain ⟨c, hc⟩ := card_pos.1 (Nat.pos_of_ne_zero d)
      obtain ⟨h1, h2⟩ := mem_filter.1 hc
      exact ⟨c, mem_filter.2 ⟨mem_union_left _ h1, h2⟩⟩
    rw [not_not] at d
    have sym : v.1 = 2 := by
      rcases hR with h | h
      · have := first.exact i v hv h
        omega
      · exact h
    obtain ⟨k, z⟩ := v
    have sym : k = 2 := sym
    subst sym
    have iJ : i ∈ J z := mem_filter.2 ⟨mem_univ _, hv, d⟩
    refine ⟨f z ⟨i, iJ⟩, mem_filter.2 ⟨mem_union_right _ (mem_filter.2 ⟨mem_univ _, z, iJ, rfl⟩), ?_⟩⟩
    exact (QE z _ (fQ z ⟨i, iJ⟩)).2.1

end Groups.ClosingProof
