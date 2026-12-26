module

public import Groups.PathsGroup.Setup

/-!
# `AssemblyStep` from the four parts
-/

@[expose] public section

namespace Groups.PG

open Finset Filter
open scoped Classical
open Groups.PathsProof (Cyc cyc_all)

theorem eventually_log4 (B : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 3 ≤ n ∧ B * Real.log n ^ 4 ≤ n := by
  have t : Tendsto (fun n : ℕ => Real.log n ^ 4 / (n : ℝ)) atTop (nhds 0) := by
    have a := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, one_mul, add_zero] using a
  obtain ⟨n1, h1⟩ := eventually_atTop.1 ((t.eventually_lt_const (show (0 : ℝ) < 1 / (|B| + 1) by positivity)).and
    (eventually_ge_atTop 3))
  refine ⟨n1, fun n hn => ?_⟩
  obtain ⟨sm, n3⟩ := h1 n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨n3, ?_⟩
  rw [div_lt_div_iff₀ n0 (by positivity), one_mul] at sm
  have l4 : 0 ≤ Real.log n ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_right (le_abs_self B) l4
  nlinarith

theorem clog_le_log (n : ℕ) (hn : 3 ≤ n) (L1 : 1 ≤ Real.log n) : (Nat.clog 2 n : ℝ) ≤ 5 / 2 * Real.log n := by
  have a : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    (Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.lt_pow_succ_log_self one_lt_two n).le
  have b : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have c := Real.log_le_log (by positivity) b
  rw [Real.log_pow] at c
  have l2 := Real.log_two_gt_d9
  have d : (Nat.log 2 n : ℝ) * 0.69 ≤ Nat.log 2 n * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have e : (Nat.clog 2 n : ℝ) ≤ Nat.log 2 n + 1 := by exact_mod_cast a
  linarith

section

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem lb_mul (x y : G) : lb (x * y) = lb x + lb y := by simp only [lb, map_mul, ofMul_mul]

/-- The path law applies to every good choice of the common colours. -/
theorem pathFacts (I : Inp G) (Cp n1 : ℕ) (hm : I.m = mm (Fintype.card G)) (nG : n1 ≤ Fintype.card G)
    (law : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], n1 ≤ Fintype.card G → ∀ D : Data G,
      D.u ≠ D.v → D.a ≠ D.d → D.mu ≠ D.d → Labelled D →
      let n := Fintype.card G
      let m := mm n
      let S := closing D m
      S.Nonempty ∧
      (∀ t, 0 < t → t < 2 * m + 8 → ∀ g : G, (S.filter fun c => vert D c t = g).card * n ≤ Cp * S.card) ∧
      (∀ t t', t < t' → t' ≤ 2 * m + 8 → side D.σ t = side D.σ t' →
        (S.filter fun c => vert D c t = vert D c t').card * n ≤ Cp * S.card) ∧
      (∀ (i : Fin (m + 2)) (g : G), (S.filter fun c => c i = g).card * n ≤ Cp * S.card) ∧
      (∀ i j : Fin (m + 2), i ≠ j → (S.filter fun c => c i = c j).card * n ≤ Cp * S.card) ∧
      (∀ t, FreeEdge m t → ∀ g g' : G,
        (S.filter fun c => vert D c t = g ∧ vert D c (t + 1) = g').card * n ^ 2 ≤ Cp * S.card)) :
    I.PathFacts Cp := by
  obtain ⟨k, m, e, f, s, hs, inj, meven, m2, Z, sec, hsec⟩ := I
  change m = mm (Fintype.card G) at hm
  subst hm
  generalize hI : (⟨k, mm (Fintype.card G), e, f, s, hs, inj, meven, m2, Z, sec, hsec⟩ : Inp G) = J
  have Jm : J.m = mm (Fintype.card G) := by rw [← hI]
  intro ω hω l
  have w := (mem_filter.1 hω).2
  have πlam : ∀ l, lb (J.lam ω l) = ω.1 (J.Z.rep l) - J.Z.off l := by
    intro l
    have t : lb (ω.2 l).1 = 0 := by
      have : Abelianization.of (ω.2 l).1 = 1 := (QuotientGroup.eq_one_iff _).2 (ω.2 l).2
      simp only [lb, this, ofMul_one]
    unfold Inp.lam
    rw [lb_mul, J.hsec, t, add_zero]
  have two : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have πa : lb (J.aa l) = lb (J.xx l) + lb (J.uu l) := by
    unfold Inp.aa Inp.xx Inp.uu
    rw [lb_mul]
    rcases two (J.σ l) with q | q <;> rw [q] <;> simp [pj] <;> abel
  have πd : lb (J.dd l) = lb (J.yy l) + lb (J.vv l) := by
    unfold Inp.dd Inp.yy Inp.vv
    rw [lb_mul]
    rcases two (J.σ l) with q | q <;> rw [q] <;> simp [pj] <;> abel
  have uv : J.uu l ≠ J.vv l := by
    intro h
    have a : ∀ (p : G × G) (κ : Fin 2), nam p κ.castSucc = pj p κ := by
      intro p κ
      rcases two κ with q | q <;> simp [q, nam, pj]
    have b : nam (J.e l) (J.σ l).castSucc = nam (J.f l) (J.σ l).castSucc := by rw [a, a]; exact h
    have := J.inj _ (a₁ := .inl l) (a₂ := .inr l) b
    cases this
  have ad : J.aa l ≠ J.dd l := by
    intro h
    have b : nam (J.e l) 2 = nam (J.f l) 2 := h
    have := J.inj _ (a₁ := .inl l) (a₂ := .inr l) b
    cases this
  have lab : Labelled (J.D ω l) := by
    unfold Labelled
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    change lb (J.uu l) - lb (J.vv l) = lb (J.aa l) - lb (J.dd l) - lb (J.lam ω l) + lb (J.lam ω (J.Z.nxt l))
    have zl : lb (pj (J.e l) (1 - sig (J.s l))) - lb (pj (J.f l) (1 - sig (J.s l))) = lb (J.xx l) - lb (J.yy l) := rfl
    rw [πa, πd, πlam, πlam, J.Z.rep_nxt l (mem_univ _), J.Z.off_nxt l (mem_univ _), zl]
    abel
  have h := law G nG (J.D ω l) uv ad (w.2 (J.Z.nxt l) l).2 lab
  have key : ∀ j, j = mm (Fintype.card G) →
      let n := Fintype.card G
      let S := closing (J.D ω l) j
      S.Nonempty ∧
      (∀ t, 0 < t → t < 2 * j + 8 → ∀ g : G, (S.filter fun c => vert (J.D ω l) c t = g).card * n ≤ Cp * S.card) ∧
      (∀ t t', t < t' → t' ≤ 2 * j + 8 → side (J.D ω l).σ t = side (J.D ω l).σ t' →
        (S.filter fun c => vert (J.D ω l) c t = vert (J.D ω l) c t').card * n ≤ Cp * S.card) ∧
      (∀ (i : Fin (j + 2)) (g : G), (S.filter fun c => c i = g).card * n ≤ Cp * S.card) ∧
      (∀ i i' : Fin (j + 2), i ≠ i' → (S.filter fun c => c i = c i').card * n ≤ Cp * S.card) ∧
      (∀ t, FreeEdge j t → ∀ g g' : G,
        (S.filter fun c => vert (J.D ω l) c t = g ∧ vert (J.D ω l) c (t + 1) = g').card * n ^ 2 ≤ Cp * S.card) := by
    intro j hj
    subst hj
    exact h
  exact key J.m Jm

end

theorem assembly_of (common : PartCommon) (realise : PartRealise) (defects : PartDefects) (counts : PartCounts) :
    AssemblyStep := by
  intro law Ck
  obtain ⟨Cp, n1, law⟩ := law
  set K0 := |Ck| with hK0
  have K00 : 0 ≤ K0 := abs_nonneg _
  obtain ⟨n2, h2⟩ := eventually_log4 (500000 * K0 ^ 2 * (Cp + 1))
  refine ⟨1000 * K0 * (Cp + 1), max n1 n2, fun G _ _ _ hG k e f s hk hs inj sum => ?_⟩
  set n := Fintype.card G with hn
  obtain ⟨n3, big⟩ := h2 n (le_trans (le_max_right _ _) hG)
  have nG : n1 ≤ Fintype.card G := le_trans (le_max_left _ _) hG
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nM : (grModel G).n = n := rfl
  rw [nM] at hk
  have L1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le n0]
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact this.trans (by exact_mod_cast n3)
  have kK : (k : ℝ) ≤ K0 * Real.log n := hk.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  -- the length of the walks
  set m := mm n with hm
  have meven : Even m := by
    rw [hm]; unfold mm
    exact Even.mul_right (by decide) _
  have m2 : 2 ≤ m := by
    have : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
    rw [hm]; unfold mm; omega
  have mlog : (m : ℝ) ≤ 60 * Real.log n := by
    have c := clog_le_log n n3 L1
    have e : (m : ℝ) = 24 * (Nat.clog 2 n : ℝ) := by rw [hm]; unfold mm; push_cast; ring
    rw [e]; linarith
  -- the names and the labels
  have πsurj : ∀ h : Lb G, ∃ x : G, lb x = h := fun h => by
    obtain ⟨x, hx⟩ : ∃ x : G, Abelianization.of x = Additive.toMul h := QuotientGroup.mk_surjective _
    exact ⟨x, by simp only [lb, hx, ofMul_toMul]⟩
  choose sec hsec using πsurj
  have zsum : ∑ l, (lb (pj (e l) (1 - sig (s l))) - lb (pj (f l) (1 - sig (s l))) : Lb G) = 0 := by
    refine Eq.trans (sum_congr rfl fun l _ => ?_) sum
    have two : s l = 0 ∨ s l = 1 := (show ∀ x : Fin 3, x ≠ 2 → x = 0 ∨ x = 1 by decide) _ (hs l)
    have a : ∀ c : G × G, (grModel G).π ((grModel G).na c (s l)) = lb (pj c (1 - sig (s l))) := by
      intro c
      rcases two with q | q <;> rw [q] <;> rfl
    rw [a, a]
  obtain ⟨Z⟩ := cyc_all (fun l => (lb (pj (e l) (1 - sig (s l))) - lb (pj (f l) (1 - sig (s l))) : Lb G)) univ zsum
  obtain ⟨I, Ik, Im, Ie, If, Is⟩ : ∃ I : Inp G, ∃ _ : I.k = k, I.m = m ∧ HEq I.e e ∧ HEq I.f f ∧ HEq I.s s :=
    ⟨⟨k, m, e, f, s, hs, inj, meven, m2, Z, sec, hsec⟩, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  subst Ik
  obtain rfl := eq_of_heq Ie
  obtain rfl := eq_of_heq If
  obtain rfl := eq_of_heq Is
  -- the parts
  have facts : I.PathFacts Cp := pathFacts I Cp n1 Im nG law
  obtain ⟨lamv, half'⟩ := common G I
  have cp0 : (0 : ℝ) ≤ Cp := Nat.cast_nonneg _
  have k2 : 6 * (I.k : ℝ) ^ 2 ≤ n := by
    have a : (I.k : ℝ) ^ 2 ≤ (K0 * Real.log n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) kK 2
    have b : Real.log n ^ 2 ≤ Real.log n ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
    have c := mul_le_mul_of_nonneg_left b (sq_nonneg K0)
    rw [mul_pow] at a
    have d : 6 * K0 ^ 2 ≤ 500000 * K0 ^ 2 * (Cp + 1) := by
      have : (1 : ℝ) ≤ (Cp : ℝ) + 1 := by linarith
      have h := mul_le_mul_of_nonneg_left this (show 0 ≤ 500000 * K0 ^ 2 by positivity)
      have := sq_nonneg K0
      linarith
    have e := mul_le_mul_of_nonneg_right d (show 0 ≤ Real.log n ^ 4 by positivity)
    linarith
  have half : I.Half := half' k2
  have Llog : (I.L : ℝ) + 1 ≤ 130 * Real.log n := by
    have e : I.L = 2 * m + 8 := by rw [← Im]
    rw [e]; push_cast; linarith
  have halfG : 1 / 2 ≤ I.Qf I.Good := by
    refine defects G I Cp half facts ?_
    have a : 10 * (I.k : ℝ) ^ 2 * ((I.L : ℝ) + 1) ^ 2 ≤ 10 * (K0 * Real.log n) ^ 2 * (130 * Real.log n) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) kK 2
      have h2' := pow_le_pow_left₀ (by positivity) Llog 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2' (by positivity) (by positivity)
    have e : 10 * (K0 * Real.log n) ^ 2 * (130 * Real.log n) ^ 2 = 169000 * K0 ^ 2 * Real.log n ^ 4 := by ring
    have h := mul_le_mul_of_nonneg_right (a.trans_eq e) cp0
    have l4 : 0 ≤ K0 ^ 2 * Real.log n ^ 4 := by positivity
    have c : 169000 * K0 ^ 2 * Real.log n ^ 4 * Cp ≤ 500000 * K0 ^ 2 * (Cp + 1) * Real.log n ^ 4 / 2 := by
      have d := mul_nonneg l4 cp0
      nlinarith
    change _ ≤ (n : ℝ) / 2
    linarith
  obtain ⟨cname, ccell, cfree⟩ := counts G I Cp lamv half facts
  -- the law of the output
  have G0 : 0 < I.Qf I.Good := by linarith
  set out : I.Om → (Fin I.k → Fin (I.m + 2) → G) → Finset (grModel G).Cell × Finset (grModel G).Cell := fun ω c =>
    (I.OO ω c, I.II ω c) with hout
  set μ : Finset (grModel G).Cell × Finset (grModel G).Cell → ℝ := fun o =>
    I.Qf (fun ω c => I.Good ω c ∧ out ω c = o) / I.Qf I.Good with hμ
  have Qf0 : ∀ A, 0 ≤ I.Qf A := fun A => div_nonneg (sum_nonneg fun _ _ => pr_nonneg _ _) (Nat.cast_nonneg _)
  have Qf_mono : ∀ (A B : I.Om → (Fin I.k → Fin (I.m + 2) → G) → Prop), (∀ ω c, A ω c → B ω c) →
      I.Qf A ≤ I.Qf B := by
    intro A B h
    refine div_le_div_of_nonneg_right (sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
    unfold pr
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (Nat.cast_nonneg _)
    obtain ⟨c1, c2⟩ := mem_filter.1 hc
    exact mem_filter.2 ⟨c1, h ω c c2⟩
  have fiber : ∀ (T : Finset (Finset (grModel G).Cell × Finset (grModel G).Cell)),
      ∑ o ∈ T, I.Qf (fun ω c => I.Good ω c ∧ out ω c = o) = I.Qf (fun ω c => I.Good ω c ∧ out ω c ∈ T) := by
    intro T
    unfold Inp.Qf
    rw [← sum_div, sum_comm]
    refine congrArg (· / _) (sum_congr rfl fun ω _ => ?_)
    unfold pr
    rw [← sum_div, ← Nat.cast_sum]
    congr 2
    have e : ∀ o, ((Fintype.piFinset (I.S ω)).filter fun c => I.Good ω c ∧ out ω c = o) =
        ((Fintype.piFinset (I.S ω)).filter fun c => I.Good ω c).filter fun c => out ω c = o := fun o => by
      rw [filter_filter]
    simp only [e]
    rw [sum_card_fiberwise_eq_card_filter, filter_filter]
  have prob : ∀ (P : Finset (grModel G).Cell × Finset (grModel G).Cell → Prop) [DecidablePred P] (B : ℝ),
      I.Qf (fun ω c => P (out ω c)) ≤ B → ∑ o ∈ univ.filter P, μ o ≤ 2 * B := by
    intro P _ B h
    simp only [hμ]
    rw [← sum_div, fiber, div_le_iff₀ G0]
    have a : I.Qf (fun ω c => I.Good ω c ∧ out ω c ∈ univ.filter P) ≤ B :=
      le_trans (Qf_mono _ _ fun ω c q => (mem_filter.1 q.2).2) h
    have B0 : 0 ≤ B := le_trans (Qf0 _) h
    have := mul_le_mul_of_nonneg_left halfG (show 0 ≤ 2 * B by linarith)
    linarith
  -- numbers
  have klog : (I.k : ℝ) * ((I.L : ℝ) + 1) ≤ 130 * K0 * Real.log n ^ 2 := by
    have := mul_le_mul kK Llog (by positivity) (mul_nonneg K00 (by linarith))
    refine this.trans (le_of_eq (by ring))
  have klog1 : (I.k : ℝ) ≤ K0 * Real.log n ^ 2 :=
    kK.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ L1 two_ne_zero) K00)
  have q0' : 0 ≤ K0 * Real.log n ^ 2 := by positivity
  have nC : ∀ (x d : ℝ), 0 < d → x ≤ 500 * K0 * (Cp + 1) * Real.log n ^ 2 → 2 * (x / d) ≤
      1000 * K0 * (Cp + 1) * Real.log n ^ 2 / d := by
    intro x d d0 h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) d0.le
  have klCp := mul_le_mul_of_nonneg_right klog cp0
  have q2 := mul_nonneg q0' cp0
  refine ⟨μ, fun o => div_nonneg (Qf0 _) G0.le, ?_, fun o ho => ?_, fun v hv => ?_, fun q => ?_, fun q free => ?_⟩
  · simp only [hμ]
    rw [← sum_div, fiber]
    have e' : (fun ω c => I.Good ω c ∧ out ω c ∈ (univ : Finset _)) = I.Good := by
      funext ω c
      exact propext ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
    rw [e', div_self G0.ne']
  · have ne : ∃ ω ∈ I.Wc, ∃ c ∈ Fintype.piFinset (I.S ω), I.Good ω c ∧ out ω c = o := by
      by_contra none
      apply ho
      have z : I.Qf (fun ω c => I.Good ω c ∧ out ω c = o) = 0 := by
        unfold Inp.Qf
        rw [sum_eq_zero, zero_div]
        intro ω hω
        exact div_eq_zero_iff.2 (Or.inl (Nat.cast_eq_zero.2 (card_eq_zero.2
          (eq_empty_of_forall_notMem fun c hc => by
            simp only [mem_filter] at hc
            exact none ⟨ω, hω, c, hc.1, hc.2⟩))))
      simp only [hμ, z, zero_div]
    obtain ⟨ω, hω, c, hc, good, eq⟩ := ne
    subst eq
    refine ⟨realise G I ω hω c hc good, ?_⟩
    have a : (I.OO ω c).card ≤ I.k * (I.m + 4) := card_image_le.trans (by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    have b : (I.II ω c).card ≤ I.k * (I.m + 4) := card_image_le.trans (by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    have h : ((out ω c).1 ∪ (out ω c).2).card ≤ 2 * (I.k * (I.m + 4)) :=
      (card_union_le _ _).trans (by simp only [hout]; omega)
    have h' : (((out ω c).1 ∪ (out ω c).2).card : ℝ) ≤ 2 * ((I.k : ℝ) * ((I.m : ℝ) + 4)) := by exact_mod_cast h
    have m4 : (I.m : ℝ) + 4 ≤ 64 * Real.log n := by rw [Im]; linarith
    have p := mul_le_mul kK m4 (by positivity) (mul_nonneg K00 (by linarith))
    rw [nM]
    nlinarith
  · have r := prob (fun o => (grModel G).deg (o.1 ∪ o.2) v ≠ 0) _ (cname v hv)
    rw [nM]
    refine r.trans (nC _ _ n0 ?_)
    have Lm : (I.m : ℝ) + 2 ≤ (I.L : ℝ) + 1 := by
      have e : I.L = 2 * I.m + 8 := rfl
      rw [e]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) I.m]
    have b := mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left Lm (Nat.cast_nonneg I.k)) klog) cp0
    nlinarith
  · have r := prob (fun o => q ∈ o.1 ∪ o.2) _ (ccell q)
    rw [nM]
    refine r.trans (nC _ _ n0 ?_)
    nlinarith
  · have r := prob (fun o => q ∈ o.1 ∪ o.2) _ (cfree q free)
    rw [nM]
    refine r.trans (nC _ _ (pow_pos n0 2) ?_)
    have b := mul_le_mul_of_nonneg_right klog1 cp0
    nlinarith

end Groups.PG
