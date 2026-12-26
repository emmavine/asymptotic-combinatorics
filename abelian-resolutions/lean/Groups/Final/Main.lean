module

public import Groups.Steps

/-!
# `StepCompletion` and `StepCount`
-/

@[expose] public section

namespace Groups.FinalProof

open Finset
open scoped Classical

theorem stepCompletion : StepCompletion := by
  intro upper core paths
  obtain ⟨c, c0, Ck, core⟩ := core
  refine ⟨min c (1 / 4), lt_min c0 (by norm_num), fun K => ?_⟩
  obtain ⟨Cp, n1, hp⟩ := paths Ck
  obtain ⟨Cl, n2, hl⟩ := core Cp K
  obtain ⟨Cu, hu⟩ := upper K
  refine ⟨max |Cl| |Cu|, max (max n1 n2) 1, fun G _ _ ι _ E U hn gaps bal => ?_⟩
  have n1' : n1 ≤ Fintype.card G := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hn
  have n2' : n2 ≤ Fintype.card G := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hn
  have npos : 1 ≤ Fintype.card G := le_trans (le_max_right _ _) hn
  set M := abModel G with hM
  have S : Setting M K E U := by
    refine ⟨gaps.card, fun v => ?_, fun v => ?_, fun i k => ?_, fun i => ?_⟩
    · have h := gaps.name v
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype] at h
      unfold Model.deg
      convert h using 2
      ext e
      simp only [mem_filter, mem_compl, mem_univ, true_and]
      rfl
    · have h := gaps.name v
      have q := gaps.name_le v
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at q
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype] at h
      refine le_trans (le_of_eq ?_) q
      unfold Model.deg
      convert h using 2
      ext e
      simp only [mem_filter, mem_compl, mem_univ, true_and]
      rfl
    · convert gaps.kind i k
    · convert gaps.kind_le i
  have B : Balanced M U := by
    intro i
    have h := bal i
    unfold SumBalanced at h
    have split : ∑ v ∈ U i, M.lab v = ∑ v ∈ (U i).filter (fun v => v.1 = 0), v.2 +
        ∑ v ∈ (U i).filter (fun v => v.1 = 1), v.2 - ∑ v ∈ (U i).filter (fun v => v.1 = 2), v.2 := by
      change ∑ v ∈ U i, (if v.1 = 2 then -v.2 else v.2 : G) = _
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      obtain ⟨k, x⟩ := v
      fin_cases k <;> simp
    have s : M.sigma = ∑ g : G, g := rfl
    rw [split, s]
    have h' : ∑ v ∈ (U i).filter (fun v => v.1 = 0), v.2 + ∑ v ∈ (U i).filter (fun v => v.1 = 1), v.2 =
        ∑ v ∈ (U i).filter (fun v => v.1 = 2), v.2 + ∑ g : G, g := by convert h
    rw [h']
    exact add_sub_cancel_left _ _
  obtain ⟨num, low⟩ := hl M n2' (hp G n1') ι E U S B
  have up := hu M ι E U S num
  have e : numCompletions M.L E U = numCompletions (fun x y : G => x + y) E U := rfl
  have nM : M.n = Fintype.card G := rfl
  rw [e, nM] at low up
  unfold EstimateN
  have nR : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast npos
  have p1 : (Fintype.card G : ℝ) ^ (2 - c) ≤ (Fintype.card G : ℝ) ^ (2 - min c (1 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le nR (by linarith [min_le_left c (1 / 4)])
  have p2 : (Fintype.card G : ℝ) ^ (2 - 1 / 4 : ℝ) ≤ (Fintype.card G : ℝ) ^ (2 - min c (1 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le nR (by linarith [min_le_right c (1 / 4)])
  have q1 : Cl * (Fintype.card G : ℝ) ^ (2 - c) ≤
      max |Cl| |Cu| * (Fintype.card G : ℝ) ^ (2 - min c (1 / 4)) :=
    mul_le_mul ((le_abs_self _).trans (le_max_left _ _)) p1 (by positivity)
      ((abs_nonneg _).trans (le_max_left _ _))
  have q2 : Cu * (Fintype.card G : ℝ) ^ (2 - 1 / 4 : ℝ) ≤
      max |Cl| |Cu| * (Fintype.card G : ℝ) ^ (2 - min c (1 / 4)) :=
    mul_le_mul ((le_abs_self _).trans (le_max_right _ _)) p2 (by positivity)
      ((abs_nonneg _).trans (le_max_left _ _))
  rw [abs_le]
  constructor <;> linarith

/-! ## Numbered and unnumbered partitions -/

section Count

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem card_decomp (P : Set (Set (G × G))) [Fintype P] (hP : IsDecomposition (fun x y : G => x + y) P) :
    Fintype.card P = Fintype.card G := by
  have row : ∀ T : P, ∃! c, c ∈ T.1 ∧ c.1 = (0 : G) := fun T => (hP.1 T.1 T.2).1 0
  choose col hc uniq using fun T : P => (row T).exists.imp fun c hc => (⟨hc, fun c' h => (row T).unique h hc⟩ :
    (c ∈ T.1 ∧ c.1 = (0 : G)) ∧ ∀ c', c' ∈ T.1 ∧ c'.1 = (0 : G) → c' = c)
  refine Fintype.card_of_bijective (f := fun T : P => (col T).2) ⟨fun a b h => ?_, fun y => ?_⟩
  · have e : col a = col b := Prod.ext (by rw [(hc a).2, (hc b).2]) h
    have u := (hP.2 (col a)).unique (y₁ := a.1) (y₂ := b.1) ⟨a.2, (hc a).1⟩ ⟨b.2, e ▸ (hc b).1⟩
    exact Subtype.ext u
  · obtain ⟨T, ⟨TP, mem⟩, -⟩ := hP.2 ((0 : G), y)
    refine ⟨⟨T, TP⟩, ?_⟩
    have := uniq ⟨T, TP⟩ (0, y) ⟨mem, rfl⟩
    exact (congrArg Prod.snd this).symm

theorem count :
    numCompletions (fun x y : G => x + y) (univ : Finset (G × G)) (fun _ : Fin (Fintype.card G) => ∅) =
      numDecomp (fun x y : G => x + y) * (Fintype.card G).factorial := by
  set n := Fintype.card G with hn
  set L := fun x y : G => x + y with hL
  set E := (univ : Finset (G × G)) with hE
  set U : Fin n → Finset (Name G) := fun _ => ∅ with hU
  have n0 : 0 < n := Fintype.card_pos
  set cls : (E → Fin n) → Fin n → Set (G × G) := fun f i => {c | f ⟨c, mem_univ _⟩ = i} with hcls
  have trans : ∀ f : E → Fin n, IsCompletion L E U f → ∀ i, IsTransversal L (cls f i) := by
    intro f hf i
    have key : ∀ (k : Fin 3) (x : G), ∃! c, c ∈ cls f i ∧ nm L c k = x := by
      intro k x
      obtain ⟨c, ⟨a, b⟩, u⟩ := (hf i (k, x)).1 (notMem_empty _)
      refine ⟨c.1, ⟨a, b⟩, fun c' h => ?_⟩
      exact congrArg Subtype.val (u ⟨c', mem_univ _⟩ h)
    exact ⟨fun x => key 0 x, fun y => key 1 y, fun s => key 2 s⟩
  have decomp : ∀ f : E → Fin n, IsCompletion L E U f → IsDecomposition L (Set.range (cls f)) := by
    intro f hf
    refine ⟨?_, fun c => ⟨cls f (f ⟨c, mem_univ _⟩), ⟨⟨_, rfl⟩, rfl⟩, ?_⟩⟩
    · rintro T ⟨i, rfl⟩
      exact trans f hf i
    · rintro T ⟨⟨i, rfl⟩, h⟩
      have h : f ⟨c, mem_univ _⟩ = i := h
      rw [h]
  -- the class of a cell in a decomposition
  have which : ∀ P : {P // IsDecomposition L P}, ∀ c : G × G, ∃ T : P.1, c ∈ T.1 ∧ ∀ T' : P.1, c ∈ T'.1 → T' = T := by
    intro P c
    obtain ⟨T, ⟨TP, mem⟩, u⟩ := P.2.2 c
    exact ⟨⟨T, TP⟩, mem, fun T' h => Subtype.ext (u T'.1 ⟨T'.2, h⟩)⟩
  choose wh whm whu using which
  set back : (Σ P : {P // IsDecomposition L P}, (Fin n ≃ P.1)) → (E → Fin n) :=
    fun s c => s.2.symm (wh s.1 c.1) with hback
  have cls_back : ∀ s i, cls (back s) i = (s.2 i).1 := by
    intro s i
    ext c
    show s.2.symm (wh s.1 c) = i ↔ c ∈ (s.2 i).1
    rw [Equiv.symm_apply_eq]
    exact ⟨fun h => h ▸ whm s.1 c, fun h => (whu s.1 c (s.2 i) h).symm⟩
  have comp : ∀ s, IsCompletion L E U (back s) := by
    intro s i v
    refine ⟨fun _ => ?_, fun h => absurd h (notMem_empty _)⟩
    have T : IsTransversal L (s.2 i).1 := s.1.2.1 _ (s.2 i).2
    have key : ∃! c, c ∈ (s.2 i).1 ∧ nm L c v.1 = v.2 := by
      obtain ⟨k, x⟩ := v
      fin_cases k
      · exact T.1 x
      · exact T.2.1 x
      · exact T.2.2 x
    obtain ⟨c, ⟨a, b⟩, u⟩ := key
    have mem : ∀ c : G × G, back s ⟨c, mem_univ _⟩ = i ↔ c ∈ (s.2 i).1 := fun c => by
      have := Set.ext_iff.1 (cls_back s i) c
      exact this
    refine ⟨⟨c, mem_univ _⟩, ⟨(mem c).2 a, b⟩, fun c' h => Subtype.ext (u c'.1 ⟨(mem c'.1).1 h.1, h.2⟩)⟩
  have range_back : ∀ s, Set.range (cls (back s)) = s.1.1 := by
    intro s
    ext T
    constructor
    · rintro ⟨i, rfl⟩
      rw [cls_back]; exact (s.2 i).2
    · intro h
      exact ⟨s.2.symm ⟨T, h⟩, by rw [cls_back, Equiv.apply_symm_apply]⟩
  set g : (Σ P : {P // IsDecomposition L P}, (Fin n ≃ P.1)) → {f : E → Fin n // IsCompletion L E U f} :=
    fun s => ⟨back s, comp s⟩ with hg
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨P, e⟩ ⟨P', e'⟩ h
      have h : back ⟨P, e⟩ = back ⟨P', e'⟩ := congrArg Subtype.val h
      have PP : P = P' := by
        apply Subtype.ext
        rw [← range_back ⟨P, e⟩, ← range_back ⟨P', e'⟩, h]
      subst PP
      have ee : e = e' := by
        refine Equiv.ext fun i => Subtype.ext ?_
        have a := cls_back ⟨P, e⟩ i
        have b := cls_back ⟨P, e'⟩ i
        rw [h] at a
        exact a.symm.trans b
      rw [ee]
    · rintro ⟨f, hf⟩
      set P : {P // IsDecomposition L P} := ⟨Set.range (cls f), decomp f hf⟩ with hP
      have card : Fintype.card P.1 = n := card_decomp P.1 P.2
      set q : Fin n → P.1 := fun i => ⟨cls f i, i, rfl⟩ with hq
      have surj : Function.Surjective q := by
        rintro ⟨T, i, rfl⟩
        exact ⟨i, rfl⟩
      have qb : Function.Bijective q :=
        (Fintype.bijective_iff_surjective_and_card q).2 ⟨surj, by rw [Fintype.card_fin, card]⟩
      set e := Equiv.ofBijective q qb with he
      refine ⟨⟨P, e⟩, Subtype.ext (funext fun c => ?_)⟩
      show e.symm (wh P c.1) = f c
      rw [Equiv.symm_apply_eq]
      exact (whu P c.1 (e (f c)) (show f ⟨c.1, mem_univ _⟩ = f c from rfl)).symm
  unfold numCompletions numDecomp
  rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_eq_fintype_card, Fintype.card_sigma,
    Nat.card_eq_fintype_card]
  have each : ∀ P : {P // IsDecomposition L P}, Fintype.card (Fin n ≃ P.1) = n.factorial := by
    intro P
    have card : Fintype.card P.1 = n := card_decomp P.1 P.2
    have e : Fin n ≃ P.1 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card])
    rw [Fintype.card_equiv e, Fintype.card_fin]
  rw [sum_congr rfl fun P _ => each P, sum_const, card_univ, smul_eq_mul]

end Count

theorem stepCount : StepCount := by
  intro h
  obtain ⟨c, c0, h⟩ := h
  obtain ⟨C, n0, h⟩ := h 0
  refine ⟨min c (1 / 2), lt_min c0 (by norm_num), |C| + 2, n0, fun G _ _ hn sum => ?_⟩
  set n := Fintype.card G with hndef
  have npos : 0 < n := Fintype.card_pos
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast npos
  have gaps : Gaps 0 (fun x y : G => x + y) (univ : Finset (G × G)) (fun _ : Fin n => ∅) := by
    have z : ∀ v : Name G, Nat.card {i : Fin n // v ∈ (∅ : Finset (Name G))} = 0 := fun v => by
      have : IsEmpty {i : Fin n // v ∈ (∅ : Finset (Name G))} := ⟨fun i => notMem_empty _ i.2⟩
      exact Nat.card_of_isEmpty
    refine ⟨by rw [Fintype.card_fin], fun v => ?_, fun v => (z v).le, fun i k => by simp, fun i => by simp⟩
    have : IsEmpty {c : G × G // c ∉ (univ : Finset (G × G)) ∧ nm (fun x y : G => x + y) c v.1 = v.2} :=
      ⟨fun c => c.2.1 (mem_univ _)⟩
    rw [z, Nat.card_of_isEmpty]
  have bal : ∀ i : Fin n, SumBalanced (G := G) ((fun _ : Fin n => ∅) i) := by
    intro i
    unfold SumBalanced
    simp [sum]
  have est := h G (Fin n) univ (fun _ => ∅) hn gaps bal
  unfold EstimateN at est
  rw [← hndef, count, ← hndef] at est
  unfold Estimate
  rw [Nat.card_eq_fintype_card, ← hndef]
  set D := numDecomp (fun x y : G => x + y) with hD
  have p1 : (n : ℝ) ^ (2 - c) ≤ (n : ℝ) ^ (2 - min c (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le nR (by linarith [min_le_left c (1 / 2)])
  have P0 : (0 : ℝ) ≤ (n : ℝ) ^ (2 - min c (1 / 2)) := by positivity
  have fact : Real.log (n.factorial : ℝ) ≤ 2 * (n : ℝ) ^ (2 - min c (1 / 2)) := by
    have n0' : (0 : ℝ) < n := by linarith
    have a : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have b := Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) a
    rw [Real.log_pow] at b
    have l : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have q := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos n0' (1 / 2 : ℝ))
      rw [Real.log_rpow n0'] at q
      linarith
    have m := mul_le_mul_of_nonneg_left l n0'.le
    have e : (n : ℝ) * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) = 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have : (n : ℝ) ^ (3 / 2 : ℝ) = n * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add n0', Real.rpow_one]
      rw [this]; ring
    have r : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (2 - min c (1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le nR (by linarith [min_le_right c (1 / 2)])
    linarith
  have fact0 : 0 ≤ Real.log (n.factorial : ℝ) := Real.log_natCast_nonneg _
  have main : C * (n : ℝ) ^ (2 - c) ≤ |C| * (n : ℝ) ^ (2 - min c (1 / 2)) :=
    mul_le_mul (le_abs_self _) p1 (by positivity) (abs_nonneg _)
  have e : (|C| + 2) * (n : ℝ) ^ (2 - min c (1 / 2)) =
      |C| * (n : ℝ) ^ (2 - min c (1 / 2)) + 2 * (n : ℝ) ^ (2 - min c (1 / 2)) := by ring
  rw [e]
  rcases Nat.eq_zero_or_pos D with z | z
  · rw [z, Nat.zero_mul] at est
    rw [z]
    have q : C * (n : ℝ) ^ (2 - c) ≤ |C| * (n : ℝ) ^ (2 - min c (1 / 2)) + 2 * (n : ℝ) ^ (2 - min c (1 / 2)) := by
      linarith
    exact le_trans (by convert est) q
  have s : Real.log ((D * n.factorial : ℕ) : ℝ) = Real.log D + Real.log (n.factorial : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast z.ne') (by exact_mod_cast (Nat.factorial_pos n).ne')]
  rw [s] at est
  have a := abs_le.1 est
  rw [abs_le]
  constructor <;> linarith [a.1, a.2]

end Groups.FinalProof
