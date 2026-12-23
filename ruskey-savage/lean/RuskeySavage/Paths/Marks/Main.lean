module

public import RuskeySavage.Paths.Marks.Numbers
public import RuskeySavage.Paths.Marks.Lists
public import RuskeySavage.Tools.RelayFromLists

@[expose] public section

/-!
# The marking proposition

All the tests of the draw are put together (`toolTests`); a state where none occurs gives the marks, the short
components and the new weight.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-! ## Sizes of the global families -/

lemma two_half_le_regSize (hn : 2 ≤ n) (o : Option (Fin n)) : (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ regSize o := by
  have h1 := card_hdirs_ge o
  have h2 : freeExp * (n : ℝ) ≤ ((hdirs o).card : ℕ) := by
    refine (freeExp_mul_le_half n).trans ?_
    have h3 : (n : ℝ) ≤ (hdirs o).card + 1 := by exact_mod_cast (by omega : n ≤ (hdirs o).card + 1)
    have h4 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold regSize
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2

lemma two_half_le_pow : (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ (2 : ℝ) ^ n := by
  exact two_free_le_pow n

lemma card_V : Fintype.card (V n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma card_matching_le {M : Finset (Sym2 (V n))} (hM : IsMatchingOf (Q n) M) : M.card ≤ 2 ^ n := by
  have hl : IsLoopless M := fun e he => not_isDiag_of_edge (hM.1 e he)
  have h1 := ForestPieces.sum_deg_eq hl
  have h2 : ∑ v, deg M v ≤ ∑ _v : V n, 1 := sum_le_sum fun v _ => hM.2 v
  rw [sum_const, card_univ, card_V, smul_eq_mul, mul_one] at h2
  omega

/-- Scale of the family of the vertical free edges. -/
noncomputable def vertScale (M : Finset (Sym2 (V n))) : Option (Fin n) → ℝ
  | none => 2 ^ (freeExp * (n : ℝ))
  | some s => freeDir M s

lemma card_freeVert (M : Finset (Sym2 (V n))) (s : Fin n) :
    (freeVert M (some s)).card = freeDir M s := by
  classical
  unfold freeVert freeDir Wcount
  congr 1
  ext e
  constructor
  · intro he
    obtain ⟨h1, s', hs', h2⟩ := mem_filter.1 he
    obtain rfl := Option.some.inj hs'
    exact mem_filter.2 ⟨mem_univ _, mem_freeE.1 h1, h2⟩
  · intro he
    obtain ⟨-, h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_freeE.2 h1, s, rfl, h2⟩

lemma freeVert_none (M : Finset (Sym2 (V n))) : freeVert M none = ∅ := by
  classical
  exact filter_eq_empty_iff.2 fun e _ ⟨s, hs, _⟩ => by simp at hs

lemma card_endsOf_le (e : Sym2 (V n)) : (endsOf e).card ≤ 4 :=
  (card_filter_mem_sym2_le e).trans (by norm_num)

/-- Two vertical edges with a common end are equal. -/
lemma vert_disjoint {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {e e' : Sym2 (V n)}
    (he : e ∈ freeVert M o) (he' : e' ∈ freeVert M o) (hne : e ≠ e') : Disjoint (endsOf e) (endsOf e') := by
  classical
  obtain ⟨-, s, hs, x, rfl⟩ := mem_filter.1 he
  obtain ⟨-, s', hs', y, rfl⟩ := mem_filter.1 he'
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [mem_endsOf, Sym2.mem_iff] at hv hv'
  have key : ∀ z : V n, (v = z ∨ v = RuskeySavage.flip s z) →
      s(z, RuskeySavage.flip s z) = s(v, RuskeySavage.flip s v) := fun z hz => by
    rcases hz with rfl | rfl
    · rfl
    · rw [RuskeySavage.flip_flip, Sym2.eq_swap]
  exact hne ((key x hv).trans (key y hv').symm)

/-! ## The statement for a given `n` -/

open Classical in
/-- The marking proposition for a given `n`, once the numerical conditions hold. -/
theorem marks_core {a B C : ℝ} {j : ℕ} (hN : AllNum a B C j n) (ha : 0 < a) (hB : 0 < B) (hC0 : 0 ≤ C)
    (hj : j = ⌊2 * ((5 * 2 + 2 * (B + 3) + 5) + 1) / a⌋₊ + 1)
    (hT : ∀ (Pr : FinProd) (τ : Type) (_ : Fintype τ) (bad : τ → Pr.Outcome → Prop),
      TestFamily (C + 1 + 1 + 1 + 1) n Pr bad → ∃ ω, ∀ t, ¬ bad t ω)
    {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {F : Finset (Sym2 (V n))} {Y : Sym2 (V n) → ℝ}
    (hM : IsMaximalMatchingOf (Q n) M) (hc : InCase M o)
    (hF : ForestState a B (10 * deltaP n) (1 / 1000) M F Y) :
    ∃ (F' : Finset (Sym2 (V n))) (Y' : Sym2 (V n) → ℝ) (K : Finset (V n × Fin n)), F' ⊆ F ∧
      ForestState (a / 2) (B + 1) (epsCut n) (1 / 500) M F' Y' ∧
      (∀ u, (F'.filter fun g => InComp (M ∪ F') u g).card < lenCut n) ∧
      Marks (1 / 200) M o (marked M F') K := by
  have hn604 : 604 ≤ n := hN.mark.large
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnR : (604 : ℝ) ≤ n := by exact_mod_cast hn604
  have hn0 : (0 : ℝ) < n := by linarith
  set ε := 10 * deltaP n with hε
  have hε0 : 0 < ε := by have := deltaP_pos (n := n) hn1; positivity
  have hε1 : ε ≤ 1 / 10 := hN.mark.eps
  obtain ⟨hw1, hw2⟩ := epsCut_bounds hε0 hε1 hN.mark.log
  have h2 := hF.forest.2.1
  have hdegF2 : ∀ v, deg F v ≤ 2 := fun v => (deg_le_of_subset subset_union_right v).trans (h2 v)
  have hdegF : ∀ x, deg (M ∪ F) x = deg M x + deg F x := deg_union_free hF.F_free
  -- data of the tests on the received quantities
  have hR : RecvData a ε M F o Y := by
    have hb : ∀ v, 1 ≤ bdem M v ∧ bdem M v ≤ 2 ∧ deg F v ≤ bdem M v := fun v => by
      have h1 := hM.1.2 v
      have h3 := h2 v
      rw [hdegF] at h3
      unfold bdem; omega
    refine ⟨hF.forest, hF.weight, hε0, fun v => ?_, fun v => ?_, hF.quot, by linarith [hN.mark.qa], hdegF2⟩
    · obtain ⟨h1, -, h4⟩ := hb v
      have h1' : (1 : ℝ) ≤ bdem M v := by exact_mod_cast h1
      have h4' : (deg F v : ℝ) ≤ bdem M v := by exact_mod_cast h4
      rw [hF.deg_eq]
      have h5 := mul_le_mul_of_nonneg_left h4' (show 0 ≤ 1 - ε by linarith)
      have h6 := mul_le_mul_of_nonneg_left h1' hε0.le
      linarith
    · have h1' : (bdem M v : ℝ) ≤ 2 := by exact_mod_cast (hb v).2.1
      rw [hF.deg_eq]
      have : 0 ≤ (1 - ε) * (deg F v : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
  have hchg : ∀ (ω : Sym2 (V n) → Bool) (u : V n), |chg F (kept F ω) u| ≤ 2 := fun ω u => by
    have h3 : (deg F u : ℝ) ≤ 2 := by exact_mod_cast hdegF2 u
    have h4 : (deg (kept F ω) u : ℝ) ≤ 2 := by
      exact_mod_cast (deg_le_of_subset (kept_subset F ω) u).trans (hdegF2 u)
    have h5 : (0 : ℝ) ≤ deg F u := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ deg (kept F ω) u := Nat.cast_nonneg _
    have h7 : (1 - ε) * (deg F u : ℝ) ≤ 1 * 2 := mul_le_mul (by linarith) h3 h5 (by norm_num)
    have h8 : (1 - epsCut n) * (deg (kept F ω) u : ℝ) ≤ 1 * 2 :=
      mul_le_mul (by linarith) h4 h6 (by norm_num)
    have h9 : 0 ≤ (1 - ε) * (deg F u : ℝ) := mul_nonneg (by linarith) h5
    have h10 : 0 ≤ (1 - epsCut n) * (deg (kept F ω) u : ℝ) := mul_nonneg (by linarith) h6
    unfold chg
    rw [← hε, abs_le]; constructor <;> linarith
  -- a horizontal direction
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, o ≠ some i₀ := by
    have h3 := card_hdirs_ge o
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < (hdirs o).card)
    exact ⟨i, mem_hdirs.1 hi⟩
  set θ : ℝ := (n : ℝ) ^ (-(1 / 10) : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hn0 _
  -- windows
  have hL1 : 1 ≤ lenCut n := by
    by_contra hcon
    have h3 : lenCut n = 0 := by omega
    have h4 := hN.len'
    rw [h3, Nat.cast_zero, mul_zero] at h4
    have := hN.mark.log
    nlinarith
  obtain ⟨𝒲, hW1, hW2, hW3⟩ := exists_windows hF.forest (subset_union_right (s₁ := M) (s₂ := F)) hL1
  -- the families of tests
  set P := coin n (piP n) hN.recv.pi0 hN.recv.pi1.le with hP
  have hτ1 : (Fintype.card Unit : ℝ) ≤ (n : ℝ) ^ C := by
    simp only [Fintype.card_unit, Nat.cast_one]
    exact Real.one_le_rpow (by linarith) hC0
  have hτ2 : (Fintype.card (Bool × Fin n) : ℝ) ≤ (n : ℝ) ^ C := by
    refine le_trans ?_ hN.n16
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; push_cast; linarith
  have hkk : ∀ R k : ℕ, R ≤ 2 → k ≤ n ^ 2 → ((2 * (n + 1) ^ (R + 1) * k : ℕ) : ℝ) ≤ (n : ℝ) ^ C :=
    fun R k hR hk => by
      refine le_trans ?_ hN.n5
      have h3 : (n + 1) ^ (R + 1) ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 h3) hk
  have f1 : TestFamily C n P (winBad 𝒲) := window_family (fun S hS => (hW1 S hS).2)
    (fun g T hT hg => (card_le_card fun S hS => mem_filter.2 ⟨hT hS, hg S hS⟩).trans (hW2 g)) hN.len hN.len'
  have f2 := recv_family hR hN.recv
  have f3 := far_family hR hN.recv ha (by linarith) hj hchg
  have f4 : TestFamily C n P fun x => rowBad M F θ (list1 M o x) fun i => {fl i x} :=
    rows_local hM.1 hdegF2 hθ0 hN.theta (fun x => list1 M o x) (fun x i => {fl i x}) (fun x i _ => by simp)
      (fun x i _ i' _ hne => by
        rw [disjoint_singleton]; exact fun h => hne (line1_injective x h)) id 1 1 (fun x i _ v hv => by
        rw [mem_singleton.1 hv]; exact (hammingDist_fl i x).le) (fun x => card_le_one.2 fun y hy z hz => by
        rw [show y = x from (mem_filter.1 hy).2, show z = x from (mem_filter.1 hz).2]) (fun x =>
        (card_le_univ _).trans_eq (Fintype.card_fin n)) (fun x => Or.inr (list1_large hM.1.2 o (by omega) x))
      hN.n16 (hkk 1 1 (by norm_num) (Nat.one_le_pow _ _ hn1)) hN.rowsL
  have f5 : TestFamily C n P fun t => rowBad M F θ (J2 M o t) (line2 t.1 t.2) := by
    have hJ : ∀ t, ∀ r ∈ J2 M o t, GoodPair M o t.1 t.2 ∧ r ∈ list2 M o t.1 t.2 := fun t r hr => by
      unfold J2 at hr; split_ifs at hr with h
      · exact ⟨h, hr⟩
      · simp at hr
    refine rows_local hM.1 hdegF2 hθ0 hN.theta (J2 M o) (fun t => line2 t.1 t.2)
      (fun t r _ => card_le_two.trans (by norm_num)) (fun t r hr r' _ hne => line2_disjoint (hJ t r hr).2 hne)
      Prod.snd 2 n (fun t r _ v hv => ?_) (fun x => ?_) (fun t => (card_le_univ _).trans_eq (Fintype.card_fin n))
      (fun t => ?_) hN.n16 (hkk 2 n le_rfl (by nlinarith)) hN.rowsL
    · simp only [line2, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (hammingDist_fl r t.2).le.trans (by norm_num)
      · exact hammingDist_fl_fl _ _ _
    · refine (card_le_card_of_injOn Prod.fst (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
        fun y hy z hz h => ?_).trans_eq (by rw [card_univ, Fintype.card_fin])
      exact Prod.ext h (((mem_filter.1 (mem_coe.1 hy)).2).trans ((mem_filter.1 (mem_coe.1 hz)).2).symm)
    · unfold J2; split_ifs with h
      · exact Or.inr (list2_large hM.1.2 (by omega) h)
      · exact Or.inl rfl
  have f6 : TestFamily C n P fun t => rowBad M F θ (J3 M o t) (line3 t.1.1 t.1.2 t.2) := by
    have hJ : ∀ t, ∀ r ∈ J3 M o t, r ∈ list3 M o t.1.1 t.1.2 t.2 := fun t r hr => by
      unfold J3 at hr; split_ifs at hr with h
      · exact hr
      · simp at hr
    refine rows_local hM.1 hdegF2 hθ0 hN.theta (J3 M o) (fun t => line3 t.1.1 t.1.2 t.2)
      (fun t r _ => card_le_three.trans (by norm_num)) (fun t r hr r' _ hne => line3_disjoint (hJ t r hr) hne)
      Prod.snd 2 (n ^ 2) (fun t r _ v hv => ?_) (fun x => ?_)
      (fun t => (card_le_univ _).trans_eq (Fintype.card_fin n))
      (fun t => ?_) hN.n16 (hkk 2 (n ^ 2) le_rfl le_rfl) hN.rowsL
    · simp only [line3, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hammingDist_fl_fl _ _ _
      · exact (hammingDist_fl r t.2).le.trans (by norm_num)
      · exact hammingDist_fl_fl _ _ _
    · refine (card_le_card_of_injOn Prod.fst (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
        fun y hy z hz h => ?_).trans_eq (by rw [card_univ, Fintype.card_prod, Fintype.card_fin]; ring)
      exact Prod.ext h (((mem_filter.1 (mem_coe.1 hy)).2).trans ((mem_filter.1 (mem_coe.1 hz)).2).symm)
    · unfold J3; split_ifs with h
      · exact Or.inr (list3_large hM.1.2 (by omega) h.1 h.2)
      · exact Or.inl rfl
  have f7 : TestFamily C n P fun t => rowBad M F θ (J4 M o t) (line4 t.2) := by
    have hJ : ∀ t, ∀ r ∈ J4 M o t, r ∈ list4 M o t.1 t.2 := fun t r hr => by
      unfold J4 at hr; split_ifs at hr with h
      · exact hr
      · simp at hr
    refine rows_global hM.1 hdegF2 hθ0 hN.theta (J4 M o) (fun t => line4 t.2)
      (fun t r _ => card_le_two.trans (by norm_num)) (fun t r hr r' hr' hne =>
        line4_disjoint (hJ t r hr) (hJ t r' hr') hne) (fun _ => regSize o)
      (fun _ => two_half_le_regSize hn2 o) (fun t => ?_) (fun t => ?_) hn1 hC0 hN.n16 hτ2 hN.rowsG
    · unfold J4; split_ifs with h
      · exact Or.inr (by exact_mod_cast list4_large hM.1.2 hc t.1 h)
      · exact Or.inl rfl
    · have h3 : (J4 M o t).card ≤ regSize o := by
        rw [← card_region o t.1]
        exact card_le_card fun x hx => (mem_list4.1 (hJ t x hx)).1
      calc ((J4 M o t).card : ℝ) ≤ regSize o := by exact_mod_cast h3
        _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have hMdisj : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Disjoint (endsOf e) (endsOf e') := fun e he e' he' hne => by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hne (eq_of_deg_le_one (hM.1.2 v) he he' (mem_endsOf.1 hv) (mem_endsOf.1 hv'))
  have hpn : (2 : ℝ) ^ n ≤ 2 ^ n * n := le_mul_of_one_le_right (by positivity) (by linarith)
  have f8 : TestFamily C n P fun _ : Unit => rowBad M F θ (J5 M o) endsOf := by
    have hJ : J5 M o ⊆ M := by unfold J5; split_ifs <;> simp
    refine rows_global hM.1 hdegF2 hθ0 hN.theta (fun _ => J5 M o) (fun _ => endsOf)
      (fun _ e _ => card_endsOf_le e) (fun _ e he e' he' hne => hMdisj e (hJ he) e' (hJ he') hne)
      (fun _ => 2 ^ n) (fun _ => two_half_le_pow) (fun _ => ?_) (fun _ => ?_) hn1 hC0 hN.n16 hτ1 hN.rowsG
    · unfold J5; split_ifs with h
      · right
        have h3 : (2 : ℝ) ^ n ≤ 4 * M.card := by exact_mod_cast card_matching_ge hn1 hM
        have h4 : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
        linarith
      · exact Or.inl rfl
    · refine le_trans ?_ hpn
      exact_mod_cast (card_le_card hJ).trans (card_matching_le hM.1)
  have f9 : TestFamily C n P fun _ : Unit => rowBad M F θ (freeVert M o) endsOf := by
    refine rows_global hM.1 hdegF2 hθ0 hN.theta (fun _ => freeVert M o) (fun _ => endsOf)
      (fun _ e _ => card_endsOf_le e) (fun _ e he e' he' hne => vert_disjoint he he' hne)
      (fun _ => vertScale M o) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) hn1 hC0 hN.n16 hτ1 hN.rowsG
    · cases o with
      | none => exact le_rfl
      | some s =>
        exact hc.1
    · cases o with
      | none => left; exact freeVert_none M
      | some s =>
        right; rw [card_freeVert]
        change (freeDir M s : ℝ) ≤ _
        have : (0 : ℝ) ≤ freeDir M s := Nat.cast_nonneg _
        linarith
    · cases o with
      | none => rw [freeVert_none]; simp [vertScale]; positivity
      | some s =>
        rw [card_freeVert]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have f10 : TestFamily C n P fun _ : Unit => rowBad M F θ (J6 M o i₀) (U6 o i₀) := by
    refine rows_global hM.1 hdegF2 hθ0 hN.theta (fun _ => J6 M o i₀) (fun _ => U6 o i₀)
      (fun _ v hv => ?_) (fun _ v hv w hw hne => ?_)
      (fun _ => 2 ^ n) (fun _ => two_half_le_pow) (fun _ => ?_) (fun _ => ?_) hn1 hC0 hN.n16 hτ1 hN.rowsG
    · obtain ⟨-, s, hs, -⟩ := mem_filter.1 hv
      rw [hs, U6_some]; exact card_couplePos_le s _
    · obtain ⟨-, s, hs, h3, h4, -⟩ := mem_filter.1 hv
      obtain ⟨-, s', hs', h5, h6, -⟩ := mem_filter.1 hw
      rw [hs] at hs'; obtain rfl := Option.some.inj hs'
      rw [hs, U6_some, U6_some]
      exact couple_disjoint h3 h4 h5 h6 hne
    · cases ho : o with
      | none =>
        left
        exact filter_eq_empty_iff.2 fun v _ ⟨s, hs, _⟩ => by simp at hs
      | some s =>
        right
        rw [ho] at hc
        have h3 := card_J6 (M := M) (s := s) (i := i₀) (fun h => hi₀ (by rw [ho, h])) hc.2
        have h4 : (0 : ℝ) ≤ (J6 M (some s) i₀).card := Nat.cast_nonneg _
        linarith
    · refine le_trans ?_ hpn
      have h3 : (J6 M o i₀).card ≤ 2 ^ n := (card_le_univ _).trans_eq card_V
      exact_mod_cast h3
  have f11 : TestFamily C n P (balBad F M o (2 * B + 3)) := balance_family hF.F_free hc hN.recv.pi0 hN.recv.pi1
    (by linarith) (by linarith) hn1 hC0 hN.bal
  -- all together
  have fA := testFamily_sum hn2 (testFamily_sum hn2 (testFamily_sum hn2 f1 f2) (testFamily_sum hn2 f3 f4))
    (testFamily_sum hn2 (testFamily_sum hn2 f5 f6) (testFamily_sum hn2 f7 f8))
  have fB := testFamily_sum hn2 (testFamily_sum hn2 (testFamily_sum hn2 f9 f10) (testFamily_sum hn2 f11 f11))
    (testFamily_sum hn2 (testFamily_sum hn2 f11 f11) (testFamily_sum hn2 f11 f11))
  obtain ⟨ω, hω⟩ := hT P _ _ _ (testFamily_sum hn2 fA fB)
  have g1 : ∀ S, ¬ winBad 𝒲 S ω := fun S => hω (.inl (.inl (.inl (.inl S))))
  have g2 : ∀ v, ¬ _ := fun v => hω (.inl (.inl (.inl (.inr v))))
  have g3 : ∀ t, ¬ _ := fun t => hω (.inl (.inl (.inr (.inl t))))
  have g4 : ∀ x, ¬ rowBad M F θ (list1 M o x) (fun i => {fl i x}) ω := fun x =>
    hω (.inl (.inl (.inr (.inr x))))
  have g5 : ∀ t, ¬ rowBad M F θ (J2 M o t) (line2 t.1 t.2) ω := fun t => hω (.inl (.inr (.inl (.inl t))))
  have g6 : ∀ t, ¬ rowBad M F θ (J3 M o t) (line3 t.1.1 t.1.2 t.2) ω := fun t =>
    hω (.inl (.inr (.inl (.inr t))))
  have g7 : ∀ t, ¬ rowBad M F θ (J4 M o t) (line4 t.2) ω := fun t => hω (.inl (.inr (.inr (.inl t))))
  have g8 : ¬ rowBad M F θ (J5 M o) endsOf ω := hω (.inl (.inr (.inr (.inr ()))))
  have g9 : ¬ rowBad M F θ (freeVert M o) endsOf ω := hω (.inr (.inl (.inl (.inl ()))))
  have g10 : ¬ rowBad M F θ (J6 M o i₀) (U6 o i₀) ω := hω (.inr (.inl (.inl (.inr ()))))
  have g11 : ¬ balBad F M o (2 * B + 3) () ω := hω (.inr (.inl (.inr (.inl ()))))
  obtain ⟨Y', hY'⟩ := mark_weight hN.mark hB.le hM.1 hc hF (kept_subset F ω)
    (fun v => not_lt.1 (g2 v)) (fun s hs => not_lt.1 fun h => g11 ⟨s, hs, h⟩)
    (fun b v => not_lt.1 (g3 (b, v)))
  obtain ⟨K, hK⟩ := marks_of_good (by omega) hM hc hi₀ hθ g4 g5 g6 g7 g8 g9 g10
  exact ⟨kept F ω, Y', K, kept_subset F ω, hY', fun u => by
    convert short_of_windows hF.F_free (fun S hS => (hW1 S hS).1)
      (fun H' hH' u hu => hW3 H' hH' u hu) g1 u, hK⟩

end Combined.Proofs.Mk

namespace Combined

open Finset SimpleGraph RuskeySavage Proofs Proofs.Mk

/-- **The marking proposition**: the hypothesis `StepMarks` of the main proof, with `c = 1/200`. -/
theorem stepMarks : StepMarks := by
  refine ⟨1 / 200, by norm_num, fun a B ha _ hB => ?_⟩
  set j : ℕ := ⌊2 * ((5 * 2 + 2 * (B + 3) + 5) + 1) / a⌋₊ + 1 with hj
  set C : ℝ := 2 * ((j : ℝ) + 1) + 4 * B + 20 with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨n₁, h₁⟩ := toolTests (C + 1 + 1 + 1 + 1) (by linarith)
  obtain ⟨n₂, h₂⟩ := Filter.eventually_atTop.1 (eventually_allNum (C := C) ha hB (j := j) le_rfl)
  refine ⟨max n₁ n₂, fun n hn M o F Y hM hc hF => ?_⟩
  exact marks_core (h₂ n ((le_max_right _ _).trans hn)) ha hB hC0 hj
    (h₁ n ((le_max_left _ _).trans hn)) hM hc hF

end Combined
