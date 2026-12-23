module

public import RuskeySavage.Paths.Opening
public import Tests.UniformWeight

@[expose] public section

/-!
# The hypotheses of the opening lemma are satisfiable with a late double

`M` is a perfect matching of case (a), `G = {ab}` is one free edge and `T = {a}`: the vertex `a` has degree
two in `M ∪ G`. The weight has degree `10 δ` at `a` and `b` and degree one elsewhere: the uniform weight is
lowered on the free edges at `a` and at `b`, and raised on the parallel edges `{a^i, b^i}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-- The matching of `exists_perfect_inCase`, with its direction function `c`. -/
theorem exists_explicit_inCase (n : ℕ) (hn : 3 ≤ n) :
    ∃ (M : Finset (Sym2 (V n))) (c : V n → Fin n), IsPerfectMatchingOf (Q n) M ∧ InCase M none ∧
      (∀ v i, s(v, fl i v) ∈ M ↔ i = c v) ∧ (∀ v, (c v : ℕ) ≤ 2) ∧
      ∀ v (k : Fin n), 3 ≤ (k : ℕ) → c (fl k v) = c v := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have h02 : i0 ≠ i2 := by simp [i0, i2]
  have h12 : i1 ≠ i2 := by simp [i1, i2]
  let c : V n → Fin n := fun v => if v i0 = false then i1 else i2
  have hc0 : ∀ v, c v ≠ i0 := fun v => by
    simp only [c]; split_ifs; exacts [h01.symm, h02.symm]
  have hcfl : ∀ v, c (fl (c v) v) = c v := fun v => by
    have : (fl (c v) v) i0 = v i0 := flip_apply_ne (hc0 v).symm v
    simp only [c] at this ⊢; rw [this]
  let M : Finset (Sym2 (V n)) := univ.image fun v => s(v, fl (c v) v)
  have hmem : ∀ v i, s(v, fl i v) ∈ M ↔ i = c v := by
    intro v i
    constructor
    · intro h
      obtain ⟨w, -, hw⟩ := mem_image.1 h
      rcases Sym2.eq_iff.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at h2; exact (flip_inj_left h2).symm
      · have h3 : c v = c w := by rw [← h2]; exact hcfl w
        have h4 : fl (c w) v = w := by
          rw [← h2]; exact RuskeySavage.flip_flip _ _
        rw [h3]
        exact (flip_inj_left (v := v) (h4.trans h1)).symm
    · rintro rfl; exact mem_image_of_mem _ (mem_univ v)
  have hdeg : ∀ v, deg M v = 1 := by
    intro v
    unfold deg
    rw [card_eq_one]
    refine ⟨s(v, fl (c v) v), ?_⟩
    ext e
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨w, -, rfl⟩ := mem_image.1 he
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · rfl
      · rw [hcfl w]
        simp only [fl, RuskeySavage.flip_flip]; rw [Sym2.eq_swap]
    · rintro rfl
      exact ⟨mem_image_of_mem _ (mem_univ v), Sym2.mem_mk_left _ _⟩
  have hc2 : ∀ v, (c v : ℕ) ≤ 2 := fun v => by
    simp only [c]; split_ifs <;> simp [i1, i2]
  have hc3 : ∀ v (k : Fin n), 3 ≤ (k : ℕ) → c (fl k v) = c v := fun v k hk => by
    have hne : i0 ≠ k := fun h => by rw [← h] at hk; simp [i0] at hk
    have : (fl k v) i0 = v i0 := flip_apply_ne hne v
    simp only [c]; rw [this]
  refine ⟨M, c, ⟨⟨fun e he => ?_, fun v => (hdeg v).le⟩, hdeg⟩, fun i => ?_, hmem, hc2, hc3⟩
  · obtain ⟨v, -, rfl⟩ := mem_image.1 he
    exact edge_flip_mem _ v
  · -- at least a quarter of the vertices give a free edge of direction `i`
    obtain ⟨S, hS1, hS2, hS3⟩ : ∃ S : Finset (V n), (∀ v ∈ S, i ≠ c v) ∧ (∀ v ∈ S, v i = false) ∧
        2 ^ n ≤ 4 * S.card := by
      have hcardV : (univ : Finset (V n)).card = 2 ^ n := by
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      by_cases hi : i = i0
      · subst hi
        refine ⟨univ.filter fun v => v i0 = false, fun v _ => (hc0 v).symm,
          fun v hv => (mem_filter.1 hv).2, ?_⟩
        have : (univ : Finset (V n)) ⊆ (univ.filter fun v => v i0 = false) ∪
            (univ.filter fun v => v i0 = false).image (fl i0) := by
          intro v _
          by_cases hv : v i0 = false
          · exact mem_union_left _ (mem_filter.2 ⟨mem_univ v, hv⟩)
          · refine mem_union_right _ (mem_image.2 ⟨fl i0 v, mem_filter.2 ⟨mem_univ _, ?_⟩,
              RuskeySavage.flip_flip _ _⟩)
            rw [fl, flip_apply_self]; simpa using hv
        have h := (card_le_card this).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left card_image_le _))
        rw [hcardV] at h; omega
      · let b : Bool := decide (i = i1)
        have hb : ∀ v : V n, v i0 = b → i ≠ c v := by
          intro v hv
          simp only [c, hv, b]
          by_cases h : i = i1
          · simp [h, h12]
          · simp [h]
        let S := univ.filter fun v : V n => v i0 = b ∧ v i = false
        refine ⟨S, fun v hv => hb v (mem_filter.1 hv).2.1, fun v hv => (mem_filter.1 hv).2.2, ?_⟩
        have : (univ : Finset (V n)) ⊆ (S ∪ S.image (fl i0)) ∪
            (S.image (fl i) ∪ (S.image (fl i)).image (fl i0)) := by
          intro v _
          have e1 : (fl i0 v) i0 = !v i0 := flip_apply_self _ _
          have e2 : (fl i0 v) i = v i := flip_apply_ne hi v
          have e3 : ∀ w : V n, (fl i w) i = !w i := fun w => flip_apply_self _ _
          have e4 : ∀ w : V n, (fl i w) i0 = w i0 := fun w => flip_apply_ne (Ne.symm hi) w
          have hinv : ∀ (j : Fin n) (w : V n), fl j (fl j w) = w := fun j w =>
            RuskeySavage.flip_flip j w
          have hne : ∀ x y : Bool, x ≠ y → (!x) = y := by decide
          by_cases h1 : v i0 = b <;> by_cases h2 : v i = false
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ v, h1, h2⟩))
          · refine mem_union_right _ (mem_union_left _ (mem_image.2 ⟨fl i v,
              mem_filter.2 ⟨mem_univ _, by rw [e4, h1], by rw [e3]; exact hne _ _ h2⟩, hinv i v⟩))
          · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨fl i0 v,
              mem_filter.2 ⟨mem_univ _, by rw [e1]; exact hne _ _ h1, by rw [e2, h2]⟩, hinv i0 v⟩))
          · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨fl i0 v,
              mem_image.2 ⟨fl i (fl i0 v), mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, hinv i _⟩, hinv i0 v⟩))
            · rw [e4, e1]; exact hne _ _ h1
            · rw [e3, e2]; exact hne _ _ h2
        have h := card_le_card this
        have h1 := card_union_le (S ∪ S.image (fl i0)) (S.image (fl i) ∪ (S.image (fl i)).image (fl i0))
        have h2 := card_union_le S (S.image (fl i0))
        have h3 := card_union_le (S.image (fl i)) ((S.image (fl i)).image (fl i0))
        have h4 : (S.image (fl i0)).card ≤ S.card := card_image_le
        have h5 : (S.image (fl i)).card ≤ S.card := card_image_le
        have h6 : ((S.image (fl i)).image (fl i0)).card ≤ (S.image (fl i)).card := card_image_le
        rw [hcardV] at h; omega
    have hle : S.card ≤ freeDir M i := by
      unfold freeDir Wcount
      refine card_le_card_of_injOn (fun v => s(v, fl i v)) ?_ ?_
      · intro v hv
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨⟨edge_flip_mem i v, fun h => hS1 v hv ((hmem v i).1 h)⟩, v, rfl⟩
      · intro v hv w hw h
        rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · have e1 := hS2 v hv
          have e2 := hS2 w hw
          rw [h1, fl, flip_apply_self, e2] at e1
          exact absurd e1 (by decide)
    have h1 : ((2 : ℕ) ^ n : ℝ) ≤ 4 * freeDir M i := by
      have : 2 ^ n ≤ 4 * freeDir M i := hS3.trans (Nat.mul_le_mul_left 4 hle)
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ freeDir M i := Nat.cast_nonneg _
    push_cast at h1
    linarith

/-- A sum of indicators of distinct edges is zero or one. -/
lemma sum_oneEdge {α ι : Type} [DecidableEq α] [DecidableEq ι] (I : Finset ι) (g : ι → Sym2 α)
    (hg : Set.InjOn g I) (e : Sym2 α) :
    (∃ i ∈ I, e = g i ∧ ∑ j ∈ I, oneEdge (g j) e = 1) ∨ ∑ j ∈ I, oneEdge (g j) e = 0 := by
  by_cases h : ∃ i ∈ I, e = g i
  · obtain ⟨i, hi, he⟩ := h
    refine Or.inl ⟨i, hi, he, ?_⟩
    rw [sum_eq_single i (fun j hj hne => ?_) fun h => absurd hi h]
    · unfold oneEdge; exact if_pos he
    · unfold oneEdge; exact if_neg fun h => hne (hg hj hi (h.symm.trans he))
  · exact Or.inr (sum_eq_zero fun j hj => by
      unfold oneEdge; exact if_neg fun he => h ⟨j, hj, he⟩)

/-- **Check for the opening lemma.** -/
theorem open_example : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (C : ℝ) (H p : ℕ), 0 ≤ C →
    ∃ (M G : Finset (Sym2 (V n))) (W : Sym2 (V n) → ℝ) (T : Finset (V n)),
      IsPerfectMatchingOf (Q n) M ∧ T.Nonempty ∧ OpenHyp (1 / 2) 2 C H p M none G W T := by
  classical
  have hz : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(6 / 1000 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁, h₁⟩ := eventually_atTop.1 (hz.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  refine ⟨max n₁ 4, fun n hn C H p hC => ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hδeq : deltaP n = (n : ℝ) ^ (-(6 / 1000 : ℝ)) := deltaP_eq
  have hδ0 : 0 < deltaP n := deltaP_pos (by omega)
  have hδ1 : deltaP n ≤ 1 / 10 := by rw [hδeq]; exact h₁ n ((le_max_left _ _).trans hn)
  set ε : ℝ := 10 * deltaP n with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by linarith
  set w : ℝ := wP n with hw
  have hwε : w = 1 - ε := rfl
  have hw0 : 0 ≤ w := by linarith
  obtain ⟨M, c, hM, hcase, hmem, hc2, hc3⟩ := exists_explicit_inCase n (by omega)
  have hMm : IsMatchingOf (Q n) M := hM.1
  -- the edge `ab`
  let k : Fin n := ⟨3, by omega⟩
  have hck : ∀ v, k ≠ c v := fun v h => by
    have h1 := hc2 v; rw [← h] at h1; simp [k] at h1
  let a : V n := fun _ => false
  set b : V n := fl k a with hb
  set m := c a with hm
  have hcb : c b = m := hc3 a k (by simp [k])
  have hfree : ∀ v i, s(v, fl i v) ∈ freeE M ↔ i ≠ c v := fun v i => by
    rw [mem_freeE, hmem]; exact and_iff_right (fl_mem_edge i v)
  have hsa : ∀ v : V n, sgn v ≠ -sgn v := fun v h => by
    rcases sgn_eq v with h1 | h1 <;> rw [h1] at h <;> norm_num at h
  have hne : ∀ (i : Fin n) v, v ≠ fl i v := fun i v h => hsa v (by
    have h1 := sgn_fl i v; rw [← h] at h1; exact h1)
  have hab : a ≠ b := hne k a
  have hba : fl k b = a := fl_fl k a
  have hcomm : ∀ i, fl i b = fl k (fl i a) := fun i => fl_comm i k a
  set I : Finset (Fin n) := (univ.erase k).erase m with hI
  have hImem : ∀ i ∈ I, i ≠ m ∧ i ≠ k := fun i hi =>
    ⟨(mem_erase.1 hi).1, (mem_erase.1 (mem_erase.1 hi).2).1⟩
  have hIc : (I.card : ℝ) + 1 = n - 1 := by
    have h1 : I.card = n - 1 - 1 := by
      rw [hI, card_erase_of_mem (mem_erase.2 ⟨(hck a).symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
    have h2 : I.card + 2 = n := by omega
    have h3 : (I.card : ℝ) + 2 = n := by exact_mod_cast h2
    linarith
  -- the three families of edges
  set Ea : Fin n → Sym2 (V n) := fun i => s(a, fl i a) with hEa
  set Eb : Fin n → Sym2 (V n) := fun i => s(b, fl i b) with hEb
  set Ed : Fin n → Sym2 (V n) := fun i => s(fl i a, fl i b) with hEd
  have hEai : Set.InjOn Ea I := fun i _ j _ h => line1_injective a (Sym2.congr_right.1 h)
  have hEbi : Set.InjOn Eb I := fun i _ j _ h => line1_injective b (Sym2.congr_right.1 h)
  have hEdi : Set.InjOn Ed I := fun i _ j _ h => by
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact line1_injective a h1
    · exfalso
      have h2 := congrArg sgn h1
      rw [sgn_fl, sgn_fl, hb, sgn_fl, neg_neg] at h2
      exact hsa a h2.symm
  have hEaF : ∀ i ∈ I, Ea i ∈ freeE M := fun i hi => (hfree a i).2 (hImem i hi).1
  have hEbF : ∀ i ∈ I, Eb i ∈ freeE M := fun i hi => (hfree b i).2 (by rw [hcb]; exact (hImem i hi).1)
  have hEdF : ∀ i ∈ I, Ed i ∈ freeE M := fun i _ => by
    simp only [hEd]; rw [hcomm]; exact (hfree _ k).2 (hck _)
  have habF : s(a, b) ∈ freeE M := (hfree a k).2 (hck a)
  set X : Sym2 (V n) → ℝ := fun e => ∑ i ∈ I, oneEdge (Ea i) e + ∑ i ∈ I, oneEdge (Eb i) e -
    ∑ i ∈ I, oneEdge (Ed i) e + oneEdge s(a, b) e with hX
  have hXb : ∀ e, -1 ≤ X e ∧ X e ≤ 1 := fun e => by
    have hA := sum_oneEdge I Ea hEai e
    have hB := sum_oneEdge I Eb hEbi e
    have hDd := sum_oneEdge I Ed hEdi e
    have hO : (e = s(a, b) ∧ oneEdge s(a, b) e = 1) ∨ oneEdge s(a, b) e = 0 := by
      unfold oneEdge
      by_cases h : e = s(a, b)
      · exact Or.inl ⟨h, if_pos h⟩
      · exact Or.inr (if_neg h)
    have hD' : 0 ≤ ∑ i ∈ I, oneEdge (Ed i) e ∧ ∑ i ∈ I, oneEdge (Ed i) e ≤ 1 := by
      rcases hDd with ⟨_, _, _, h⟩ | h <;> rw [h] <;> norm_num
    have x1 : ∀ i ∈ I, ∀ j ∈ I, Ea i ≠ Eb j := fun i _ j hj h => by
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hab h1
      · exact (hImem j hj).2 (line1_injective b (h1.symm.trans hba.symm))
    have x2 : ∀ i ∈ I, Ea i ≠ s(a, b) := fun i hi h =>
      (hImem i hi).2 (line1_injective a (Sym2.congr_right.1 h))
    have x3 : ∀ i ∈ I, Eb i ≠ s(a, b) := fun i hi h => by
      rw [Sym2.eq_swap (a := a)] at h
      exact (hImem i hi).2 (line1_injective b ((Sym2.congr_right.1 h).trans hba.symm))
    simp only [hX]
    rcases hA with ⟨i, hi, hie, hA⟩ | hA <;> rcases hB with ⟨j, hj, hje, hB⟩ | hB <;>
      rcases hO with ⟨hOe, hO⟩ | hO <;> rw [hA, hB, hO]
    · exact absurd (hie.symm.trans hje) (x1 i hi j hj)
    · exact absurd (hie.symm.trans hje) (x1 i hi j hj)
    · exact absurd (hie.symm.trans hOe) (x2 i hi)
    · constructor <;> linarith [hD'.1, hD'.2]
    · exact absurd (hje.symm.trans hOe) (x3 j hj)
    all_goals constructor <;> linarith [hD'.1, hD'.2]
  have hXoff : ∀ e ∉ freeE M, X e = 0 := fun e he => by
    have h1 : ∀ e₀ ∈ freeE M, oneEdge e₀ e = 0 := fun e₀ h0 => by
      unfold oneEdge; exact if_neg fun h => he (by rw [h]; exact h0)
    simp only [hX]
    rw [sum_eq_zero fun i hi => h1 _ (hEaF i hi), sum_eq_zero fun i hi => h1 _ (hEbF i hi),
      sum_eq_zero fun i hi => h1 _ (hEdF i hi), h1 _ habF]
    norm_num
  set z : V n → ℝ := fun v => (if v = a then 1 else 0) + (if v = b then 1 else 0) with hzdef
  have hz01 : ∀ v, 0 ≤ z v ∧ z v ≤ 1 := fun v => by
    simp only [hzdef]
    by_cases h3 : v = a
    · rw [if_pos h3, if_neg fun h => hab (h3.symm.trans h)]; norm_num
    · rw [if_neg h3]; split_ifs <;> norm_num
  have hXd : ∀ v, wdeg X v = ((n : ℝ) - 1) * z v := fun v => by
    have h1 : wdeg X v = ∑ i ∈ I, wdeg (oneEdge (Ea i)) v + ∑ i ∈ I, wdeg (oneEdge (Eb i)) v -
        ∑ i ∈ I, wdeg (oneEdge (Ed i)) v + wdeg (oneEdge s(a, b)) v := by
      unfold wdeg; simp only [hX]
      rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_comm, sum_comm (t := I),
        sum_comm (t := I)]
    rw [h1, ← sum_add_distrib, ← sum_sub_distrib, ← hIc, add_mul, one_mul, ← nsmul_eq_mul, ← sum_const]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp only [hEa, hEb, hEd]
      rw [wdeg_oneEdge (hne i a), wdeg_oneEdge (hne i b),
        wdeg_oneEdge fun h => hab (fl_injective i h)]
      simp only [hzdef]; ring
    · rw [wdeg_oneEdge hab]
  -- the weight
  set c₀ : ℝ := 1 / ((n : ℝ) - 1) with hc₀
  have hc₀0 : 0 < c₀ := one_div_pos.2 (by linarith)
  have hc₀n : c₀ * ((n : ℝ) - 1) = 1 := one_div_mul_cancel (by linarith)
  set W : Sym2 (V n) → ℝ := fun e => unifW M e - w * c₀ * X e with hW
  have hWoff : ∀ e ∉ freeE M, W e = 0 := fun e he => by
    simp only [hW, unifW]; rw [if_neg he, hXoff e he]; ring
  have hWb : ∀ e ∈ freeE M, ε * c₀ ≤ W e ∧ W e ≤ 2 * c₀ := fun e he => by
    simp only [hW, unifW]; rw [if_pos he, ← hc₀]
    have h1 := mul_nonneg hw0 hc₀0.le
    have h2 := mul_le_mul_of_nonneg_left (hXb e).1 h1
    have h3 := mul_le_mul_of_nonneg_left (hXb e).2 h1
    have h4 : w * c₀ = c₀ - ε * c₀ := by rw [hwε]; ring
    have h5 := mul_pos hε0 hc₀0
    constructor <;> linarith
  have hWd : ∀ v, wdeg W v = 1 - w * z v := fun v => by
    have h1 : wdeg W v = wdeg (unifW M) v - w * c₀ * wdeg X v := by
      unfold wdeg; simp only [hW]; rw [sum_sub_distrib, mul_sum]
    rw [h1, wdeg_unifW hM (by omega), hXd]
    linear_combination (-(w * z v)) * hc₀n
  have hWlow : ∀ v, ε ≤ wdeg W v := fun v => by
    rw [hWd]
    have := mul_le_mul_of_nonneg_left (hz01 v).2 hw0
    linarith
  set G : Finset (Sym2 (V n)) := {s(a, b)} with hG
  have hGF : G ⊆ freeE M := singleton_subset_iff.2 habF
  have hGd : ∀ v, deg G v = if v ∈ s(a, b) then 1 else 0 := fun v => Pairings.deg_singleton _ v
  have hGz : ∀ v, (deg G v : ℝ) = z v := fun v => by
    rw [hGd]; simp only [hzdef, Sym2.mem_iff]
    by_cases h1 : v = a
    · rw [if_pos (Or.inl h1), if_pos h1, if_neg fun h => hab (h1.symm.trans h)]; norm_num
    · by_cases h2 : v = b
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; norm_num
      · rw [if_neg fun h => h.elim h1 h2, if_neg h1, if_neg h2]; norm_num
  have hbdem : ∀ v, bdem M v = 1 := fun v => by unfold bdem; rw [hM.2 v]
  have hdegU : ∀ v, deg (M ∪ G) v = 1 + deg G v := fun v => by rw [deg_union_free hGF, hM.2 v]
  have hdega : deg G a = 1 := by rw [hGd, if_pos (Sym2.mem_mk_left _ _)]
  have hloop : IsLoopless (M ∪ G) := loopless_union hMm hGF
  -- `M ∪ {ab}` has no cycle: the partner of `a` is a leaf
  have hac : IsAcyc (M ∪ G) := by
    intro S hS hSne
    set a' := fl m a with ha'
    have haM : s(a, a') ∈ M := (hmem a m).2 rfl
    have ha'd : deg (M ∪ G) a' = 1 := by
      rw [hdegU, hGd, if_neg fun h => ?_]
      rcases Sym2.mem_iff.1 h with h1 | h1
      · exact hne m a h1.symm
      · exact hck a (line1_injective a h1).symm
    have h1 := deg_le_of_subset hS a
    rw [hdegU, hdega] at h1
    have hcases : deg S a = 0 ∨ deg S a = 1 ∨ deg S a = 2 := by omega
    rcases hcases with h2 | h2 | h2
    · obtain ⟨e, he⟩ := hSne
      have hSM : S ⊆ M := fun g hg => by
        refine (mem_union.1 (hS hg)).resolve_right fun h => ?_
        rw [mem_singleton.1 h] at hg
        exact deg_eq_zero_iff.1 h2 _ hg (Sym2.mem_mk_left _ _)
      induction e using Sym2.ind with
      | h x y =>
        refine ⟨x, le_antisymm ((deg_le_of_subset hSM x).trans (hMm.2 x)) ?_⟩
        exact deg_pos_iff.2 ⟨_, he, Sym2.mem_mk_left _ _⟩
    · exact ⟨a, h2⟩
    · refine ⟨a', le_antisymm ((deg_le_of_subset hS a').trans ha'd.le) ?_⟩
      have h3 : S.filter (fun e => a ∈ e) = (M ∪ G).filter fun e => a ∈ e :=
        eq_of_subset_of_card_le (filter_subset_filter _ hS) (by
          have h4 := hdegU a
          rw [hdega] at h4
          exact (h4.trans h2.symm).le)
      have h4 : s(a, a') ∈ S.filter fun e => a ∈ e := by
        rw [h3]; exact mem_filter.2 ⟨mem_union_left _ haM, Sym2.mem_mk_left _ _⟩
      exact deg_pos_iff.2 ⟨_, (mem_filter.1 h4).1, Sym2.mem_mk_right _ _⟩
  have hinv : (n : ℝ) ^ (-(1 : ℝ)) = (n : ℝ)⁻¹ := Real.rpow_neg_one _
  have hεn : (n : ℝ)⁻¹ ≤ ε := by
    have h1 : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(6 / 1000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [hinv, ← hδeq] at h1; linarith
  have hc₀lo : (n : ℝ)⁻¹ ≤ c₀ := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hc₀hi : c₀ ≤ 2 * (n : ℝ)⁻¹ := by
    rw [hc₀, div_le_iff₀ (by linarith)]
    have : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn0.ne'
    have h2 : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn0
    nlinarith
  refine ⟨M, G, W, {a}, hM, singleton_nonempty a, ?_⟩
  refine
    { maximal := ⟨hMm, fun e he hne' hbad => ?_⟩, inCase := hcase, sel_free := hGF,
      sel_deg := fun v => by rw [hbdem, hGd]; split_ifs <;> omega
      weight := ⟨fun e => ?_, hWoff⟩
      deg_eq := fun v => by simp only [dOf, hWd, hbdem, hGz, Nat.cast_one, hw]
      floor := fun e he => ?_, quot := fun u v => ?_, late := fun t ht => ?_, cycles := ?_
      late_ball := fun v => ?_, late_vert := fun s hs => by simp at hs
      chord := fun u v huv => ?_ }
  · induction e using Sym2.ind with
    | h u v =>
      have := hbad.2 u
      rw [deg_insert hne', if_pos (Sym2.mem_mk_left _ _), hM.2 u] at this
      omega
  · by_cases he : e ∈ freeE M
    · exact (mul_pos hε0 hc₀0).le.trans (hWb e he).1
    · rw [hWoff e he]
  · refine le_trans ?_ (hWb e he).1
    have h1 : (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
      rw [← hinv, ← Real.rpow_add hn0]; norm_num
    rw [h1]; exact mul_le_mul hεn hc₀lo (inv_pos.2 hn0).le hε0.le
  · have h1 : W s(u, v) ≤ 2 * c₀ := by
      by_cases he : s(u, v) ∈ freeE M
      · exact (hWb _ he).2
      · rw [hWoff _ he]; positivity
    have h2 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * deltaP n ^ 2 := by
      have h3 : deltaP n ^ 2 = (n : ℝ) ^ (-(12 / 1000 : ℝ)) := by
        rw [hδeq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      rw [h3, ← Real.rpow_add hn0, ← hinv]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : ε * ε ≤ wdeg W u * wdeg W v :=
      mul_le_mul (hWlow u) (hWlow v) hε0.le (hε0.le.trans (hWlow u))
    have h4 : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn0
    calc W s(u, v) ≤ 100 * (n : ℝ)⁻¹ := by linarith
      _ ≤ 100 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * deltaP n ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ε * ε) := by rw [hε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  · rw [mem_singleton.1 ht, hdegU, hdega]; exact ⟨rfl, one_pos⟩
  · intro u q hq
    exact absurd hq ((isAcyc_iff_isAcyclic hloop).1 hac q)
  · have h1 : (({a} : Finset (V n)) ∩ ball v H).card ≤ 1 :=
      (card_le_card inter_subset_left).trans (card_singleton a).le
    exact (by exact_mod_cast h1 : ((({a} : Finset (V n)) ∩ ball v H).card : ℝ) ≤ 1).trans
      (Real.one_le_rpow (by linarith) hC)
  · -- the only component with an edge of `G` contains `a`
    exfalso
    obtain ⟨-, u', v', -, -, ⟨g, hg, x, hx, hr⟩, hT⟩ := mem_chords.1 huv
    refine hT a (mem_singleton_self a) (hr.trans' ?_)
    rw [mem_singleton.1 hg] at hx
    exact reach_of_mem hloop (mem_union_right _ (mem_singleton_self _)) hx (Sym2.mem_mk_left _ _)

/-- `stepOpen` applies to these data: the edge `ab` is removed. -/
theorem open_example_apply : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (M G F : Finset (Sym2 (V n)))
    (Y : Sym2 (V n) → ℝ) (t : V n), IsPerfectMatchingOf (Q n) M ∧ F ⊆ G ∧ deg F t < deg G t ∧
      ForestState (1 / 2 / 2) (2 + 1) (10 * deltaP n) (1 / 1000) M F Y := by
  obtain ⟨H, -, n₁, h₁⟩ := stepOpen (1 / 2) 2 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₂, h₂⟩ := open_example
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  obtain ⟨M, G, W, T, hM, ⟨t, ht⟩, h⟩ := h₂ n ((le_max_right _ _).trans hn) 0 H _ le_rfl
  obtain ⟨F, Y, hF, hT, hY⟩ := h₁ n ((le_max_left _ _).trans hn) M none G W T h
  exact ⟨M, G, F, Y, t, hM, hF, hT t ht, hY⟩

end Combined.Proofs
