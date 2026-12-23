module

public import RuskeySavage.Selection.FromLists
public import RuskeySavage.Selection.Lists.Tails
public import RuskeySavage.Selection.Lists.CertificateFamilies

@[expose] public section

/-!
# The list proposition, and the end of the proof of the selection theorem

`Inst.lists_bound` puts the four concentration events together (`S0`, `T1`, `S1`, union over the two directions).
`listsExist` takes the certificate families of the certificate lemma, and `interfaceT` follows from
`interfaceT_of_lists`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined Filter Topology SForest

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

namespace Inst

variable (I : Inst B₀ M o k x Y BB) (P : I.Hyp) (y : Sym2 (V n) → ℝ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
  (L : Finset (Sym2 (V n))) (hL : L ⊆ freeE M) (hm : ∀ v, deg L v ≤ 1)
include P hy hL hm

/-- A certified vertex: the minorant `ell'` is below `ell`. -/
lemma ell'_le {ω} (p : (I.S.D (Gm M I.S)).Possible ω) {e : Sym2 (V n)} (he : e ∈ freeE M) :
    I.ell' ω e ≤ I.ellv ω (bb M k e) := by
  obtain ⟨m, el, -⟩ := I.ell_possible P p (bb M k e)
  rw [el, ell_split I.hD I.pok P.d_pos m]
  unfold ell'
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (I.tt_bound P _).1) _
  unfold Aind
  split_ifs with c
  swap
  · rcases Iv_01 I.hD I.pok m (bb M k e) with h | h <;> rw [h]
    norm_num
  set s := dir M k e with hs
  have z0 : 0 < zetaP n := Real.rpow_pos_of_pos (qP_pos n) _
  have z1 : zetaP n ≤ 1 := le_trans P.z_small (by norm_num)
  have Q := I.isQ he s rfl (I.lb e)
  have b := cert_bit (I.fam s (I.lb e)) I.S.m I.S.Δ (I.famO s (I.lb e)) (P.joint s (I.lb e)) z0.le z1
    I.S.Δ0 I.S.Δ1 (w := I.wd s (I.S.words ω (I.lb e))) (I.pr_words p s (I.lb e)) c Q
  have l := I.bit_level P.q_small p s (bb M k e) (I.lb e) rfl Q
  exact (l.symm.trans b).ge

/-- The deterministic step: outside the six events the list keeps its weight. -/
lemma keep {ω} (hlaw : 0 < (I.S.D (Gm M I.S)).law ω) (z : ℝ) (hz : 0 ≤ z)
    (E0 : ∑ e ∈ L.filter (fun e => I.la e = I.lb e), y e - z ≤
      ∑ e ∈ L.filter (fun e => I.la e = I.lb e), y e * prodEnds (ellOf M (realG I.S ω) Y) e)
    (E1 : ∑ e ∈ L.filter (fun e => I.la e ≠ I.lb e), y e * I.th e - z ≤
      ∑ e ∈ L.filter (fun e => I.la e ≠ I.lb e), y e * I.th e * I.ellv ω (aa M k e))
    (E2 : ∀ s, -z ≤ ∑ e ∈ L.filter (fun e => I.la e ≠ I.lb e ∧ dir M k e = s),
      y e * I.cl (I.ellv ω (aa M k e)) * I.alv ω e * (I.ell' ω e - I.th e))
    (E3 : ∀ s, ∑ i, (I.pf y L s i ω - 2 * (Real.exp 1 - 1) * locExp (I.pr_s s i) (I.pf y L s i) i ω) ≤
      z / (3 / qP n) ^ 2) :
    (1 - 50 * zetaP n) * ∑ e ∈ L, y e - 6 * z ≤
      ∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e := by
  classical
  have p := IData.possible_of_law P.good hlaw
  set Λ : ℝ := (3 / qP n) ^ 2 with hΛ
  have q0 := qP_pos n
  have Λ0 : 0 < Λ := by rw [hΛ]; positivity
  have z0 : 0 < zetaP n := Real.rpow_pos_of_pos q0 _
  have zs := P.z_small
  set ℓa : Sym2 (V n) → ℝ := fun e => I.ellv ω (aa M k e) with hℓa
  set ℓb : Sym2 (V n) → ℝ := fun e => I.ellv ω (bb M k e) with hℓb
  have cla : ∀ e, I.cl (I.ellv ω (aa M k e)) = ℓa e := fun e => (I.ell_possible P p _).2.2
  have clb : ∀ e, I.cl (I.ellv ω (bb M k e)) = ℓb e := fun e => (I.ell_possible P p _).2.2
  have a0 : ∀ e, 0 ≤ ℓa e := fun e => (cla e) ▸ (I.cl_range _).1
  have b0 : ∀ e, 0 ≤ ℓb e := fun e => (clb e) ▸ (I.cl_range _).1
  have th0 : ∀ e, 0 ≤ I.th e := fun e => le_trans (by linarith) (I.th_range P e).1
  have lq : ∀ e ∈ L, prodEnds (ellOf M (realG I.S ω) Y) e = ℓa e * ℓb e := fun e he => I.prod_eq (hL he) ω
  -- the tests
  set test : Sym2 (V n) → Fin I.S.N → Prop := fun e i =>
    I.ChordTest (bb M k e) (aa M k e) (dir M k e) i ω with htest
  set early : Sym2 (V n) → Fin I.S.N → Prop := fun e i =>
    Before (dir M k e) (I.S.blk i) (I.lb e).val with hearly
  set R : Sym2 (V n) → ℝ := fun e =>
    if I.la e = I.lb e then (if ∃ i, test e i then y e * (ℓa e * ℓb e) else 0)
    else if ∃ i, early e i ∧ test e i then y e * (ℓa e * I.th e)
    else if ∃ i, test e i then y e * (ℓa e * (I.ell' ω e * I.alv ω e)) else 0 with hR
  set G : Sym2 (V n) → ℝ := fun e =>
    if I.la e = I.lb e then y e * (ℓa e * ℓb e)
    else y e * (ℓa e * I.th e) * (1 - I.alv ω e) + y e * (ℓa e * (I.ell' ω e * I.alv ω e)) with hG
  have l0 : ∀ e, 0 ≤ I.ell' ω e := fun e => (I.ell'_range P ω e).1
  have al := I.alv_01 ω
  have n1 : ∀ e, 0 ≤ y e * (ℓa e * ℓb e) := fun e => mul_nonneg (hy e).1 (mul_nonneg (a0 e) (b0 e))
  have n2 : ∀ e, 0 ≤ y e * (ℓa e * I.th e) := fun e => mul_nonneg (hy e).1 (mul_nonneg (a0 e) (th0 e))
  have n3 : ∀ e, 0 ≤ y e * (ℓa e * (I.ell' ω e * I.alv ω e)) := fun e =>
    mul_nonneg (hy e).1 (mul_nonneg (a0 e) (mul_nonneg (l0 e) (al e).1))
  have R0 : ∀ e, 0 ≤ R e := fun e => by
    simp only [hR]
    split_ifs
    exacts [n1 e, le_rfl, n2 e, n3 e, le_rfl]
  -- what the realised weights pay
  have Rle : ∀ e, R e ≤ ∑ i, if test e i then I.wt y ω e i else 0 := by
    intro e
    have nn : ∀ i ∈ (univ : Finset (Fin I.S.N)), 0 ≤ if test e i then I.wt y ω e i else 0 := by
      intro i _
      split_ifs
      exacts [(I.wt_range P y hy ω e i).1, le_rfl]
    have pick : ∀ i, test e i → ∀ v, v = I.wt y ω e i → v ≤ ∑ j, if test e j then I.wt y ω e j else 0 := by
      intro i t v hv
      refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_univ i))
      rw [if_pos t, hv]
    have S0 : (0 : ℝ) ≤ ∑ j, if test e j then I.wt y ω e j else 0 := sum_nonneg nn
    simp only [hR]
    split_ifs with eq h1 h2 h3
    · obtain ⟨i, t⟩ := h1
      refine pick i t _ ?_
      unfold wt
      rw [if_pos eq, cla, clb]
    · exact S0
    · obtain ⟨i, ea, t⟩ := h2
      refine pick i t _ ?_
      unfold wt
      rw [if_neg eq, if_pos (show Before (dir M k e) (I.S.blk i) (I.lb e).val from ea), cla]
    · obtain ⟨i, t⟩ := h3
      refine pick i t _ ?_
      unfold wt
      rw [if_neg eq, if_neg (show ¬ Before (dir M k e) (I.S.blk i) (I.lb e).val from
        fun c => h2 ⟨i, c, t⟩), cla]
    · exact S0
  -- one direction
  have pay : ∀ s, ∑ e ∈ L.filter (fun e => dir M k e = s), R e ≤
      z + 24 * zetaP n * ∑ e ∈ L.filter (fun e => dir M k e = s), I.Bw y ω e := by
    intro s
    have pf_eq : ∀ i, I.pf y L s i ω =
        ∑ e ∈ L, if dir M k e = s ∧ test e i then I.wt y ω e i / Λ else 0 := by
      intro i
      unfold pf
      refine min_eq_right ?_
      by_cases ex : ∃ e ∈ L, dir M k e = s ∧ test e i
      swap
      · rw [sum_eq_zero fun e he => if_neg fun c => ex ⟨e, he, c⟩]
        exact zero_le_one
      obtain ⟨e, he, c⟩ := ex
      rw [sum_eq_single e]
      · rw [if_pos (show dir M k e = s ∧ I.ChordTest (bb M k e) (aa M k e) (dir M k e) i ω from c),
          div_le_one Λ0]
        exact (I.wt_range P y hy ω e i).2
      · intro e' he' ne
        refine if_neg fun c' => ne ?_
        have E := I.ori_spec (hL he)
        have E' := I.ori_spec (hL he')
        have t : I.ChordTest (bb M k e) (aa M k e) s i ω := c.1 ▸ c.2
        have t' : I.ChordTest (bb M k e') (aa M k e') s i ω := c'.1 ▸ c'.2
        have one := I.chordTest_one_edge hm (u := bb M k e') (v := aa M k e') (u' := bb M k e)
          (v' := aa M k e) (s := s) (E'.1 ▸ he') (E.1 ▸ he) (c'.1 ▸ E'.2) (c.1 ▸ E.2) t' t
        exact E'.1.trans (one.trans E.1.symm)
      · exact fun c' => absurd he c'
    have low : ∑ e ∈ L.filter (fun e => dir M k e = s), R e ≤ Λ * ∑ i, I.pf y L s i ω := by
      rw [sum_congr rfl fun i _ => pf_eq i, sum_comm, mul_sum, sum_filter]
      refine sum_le_sum fun e _ => ?_
      by_cases d : dir M k e = s
      swap
      · rw [if_neg d, sum_eq_zero fun i _ => if_neg fun c => d c.1, mul_zero]
      rw [if_pos d, mul_sum]
      refine (Rle e).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
      by_cases t : test e i
      · rw [if_pos t, if_pos ⟨d, t⟩, mul_div_cancel₀ _ Λ0.ne']
      · rw [if_neg t, if_neg (fun c => t c.2), mul_zero]
    have e1 : 0 ≤ Real.exp 1 - 1 := by have := Real.add_one_le_exp 1; linarith
    have e3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have small : (I.S.m : ℝ) * I.S.Δ * (3 * I.S.qb) ≤ 6 * zetaP n := by
      rw [P.hm, P.hΔ, P.hqb]
      have d : (0 : ℝ) < ΔP := by unfold ΔP; norm_num
      have mhigh : (mP n : ℝ) * ΔP ≤ (zetaP n)⁻¹ + ΔP := by
        have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (zetaP n)⁻¹ / ΔP by positivity)).le
        have := mul_le_mul_of_nonneg_right this d.le
        rw [add_mul, one_mul, div_mul_cancel₀ _ d.ne'] at this
        unfold mP
        exact this
      have le1 : ΔP ≤ (zetaP n)⁻¹ := by
        have : (1 : ℝ) ≤ (zetaP n)⁻¹ := (one_le_inv₀ z0).2 (le_trans zs (by norm_num))
        exact le_trans (by unfold ΔP; norm_num) this
      have two : (mP n : ℝ) * ΔP ≤ 2 * (zetaP n)⁻¹ := by linarith
      refine (mul_le_mul_of_nonneg_right two (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    have V := I.loc_sum P y hy L hL s p
    rw [← sum_filter] at V
    set Bs := ∑ e ∈ L.filter (fun e => dir M k e = s), I.Bw y ω e with hBs
    have Bs0 : 0 ≤ Bs := sum_nonneg fun e _ => (I.wt_le_Bw P y hy ω e (I.cpos s (I.lb e))).2
    have V' : ∑ i, locExp (I.pr_s s i) (I.pf y L s i) i ω ≤ Bs / Λ * (6 * zetaP n) :=
      V.trans (mul_le_mul_of_nonneg_left small (div_nonneg Bs0 Λ0.le))
    have tot := E3 s
    rw [sum_sub_distrib, ← mul_sum] at tot
    have locnn : 0 ≤ ∑ i, locExp (I.pr_s s i) (I.pf y L s i) i ω := by
      refine sum_nonneg fun i _ => sum_nonneg fun g _ => ?_
      exact mul_nonneg (I.pr_s_nonneg P _ _ _) (I.pf_range P y hy L s i _).1
    have a : ∑ i, I.pf y L s i ω ≤ z / Λ + 4 * (Bs / Λ * (6 * zetaP n)) := by
      have c : 2 * (Real.exp 1 - 1) ≤ 4 := by linarith
      have := mul_le_mul c V' locnn (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    have := mul_le_mul_of_nonneg_left a Λ0.le
    have e : Λ * (z / Λ + 4 * (Bs / Λ * (6 * zetaP n))) = z + 24 * zetaP n * Bs := by
      field_simp
      ring
    linarith
  have both : ∀ f : Sym2 (V n) → ℝ, ∀ T : Finset (Sym2 (V n)),
      ∑ e ∈ T, f e = ∑ e ∈ T.filter (fun e => dir M k e = true), f e +
        ∑ e ∈ T.filter (fun e => dir M k e = false), f e := by
    intro f T
    rw [← sum_filter_add_sum_filter_not T (fun e => dir M k e = true)]
    congr 2
  have Z : ∑ e ∈ L, R e ≤ 2 * z + 24 * zetaP n * ∑ e ∈ L, I.Bw y ω e := by
    rw [both R L, both (I.Bw y ω) L]
    have t := pay true
    have f := pay false
    linarith
  -- the three sums
  set Le := L.filter (fun e => I.la e = I.lb e) with hLe
  set Ln := L.filter (fun e => I.la e ≠ I.lb e) with hLn
  have eqn : ∀ f : Sym2 (V n) → ℝ, ∑ e ∈ L, f e = ∑ e ∈ Le, f e + ∑ e ∈ Ln, f e := fun f =>
    (sum_filter_add_sum_filter_not L _ f).symm
  set S0 := ∑ e ∈ Le, y e * (ℓa e * ℓb e) with hS0
  set T1 := ∑ e ∈ Ln, y e * (ℓa e * I.th e) with hT1
  set S1 := ∑ e ∈ Ln, y e * (ℓa e * (I.ell' ω e * I.alv ω e)) with hS1
  set Dd := ∑ e ∈ Ln, y e * (ℓa e * I.th e) * (1 - I.alv ω e) with hDd
  have mLe : ∀ e ∈ Le, e ∈ L ∧ I.la e = I.lb e := fun e he => mem_filter.1 he
  have mLn : ∀ e ∈ Ln, e ∈ L ∧ I.la e ≠ I.lb e := fun e he => mem_filter.1 he
  have Bsum : ∑ e ∈ L, I.Bw y ω e = S0 + (T1 + S1) := by
    rw [eqn, hS0, hT1, hS1, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun e he => ?_
      unfold Bw
      rw [if_pos (mLe e he).2, cla, clb]
    · refine sum_congr rfl fun e he => ?_
      unfold Bw
      rw [if_neg (mLn e he).2, cla]
  have Gsum : ∑ e ∈ L, G e = S0 + (Dd + S1) := by
    rw [eqn, hS0, hDd, hS1, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun e he => ?_
      simp only [hG, if_pos (mLe e he).2]
    · refine sum_congr rfl fun e he => ?_
      simp only [hG, if_neg (mLn e he).2]
  have S00 : 0 ≤ S0 := sum_nonneg fun e _ => n1 e
  have T10 : 0 ≤ T1 := sum_nonneg fun e _ => n2 e
  have D0 : 0 ≤ Dd := sum_nonneg fun e _ => mul_nonneg (n2 e) (by linarith [(al e).2])
  -- the certificates
  have S1low : T1 - Dd - 2 * z ≤ S1 := by
    have one : ∀ s, ∑ e ∈ Ln.filter (fun e => dir M k e = s), y e * (ℓa e * I.th e) * I.alv ω e - z ≤
        ∑ e ∈ Ln.filter (fun e => dir M k e = s), y e * (ℓa e * (I.ell' ω e * I.alv ω e)) := by
      intro s
      have h := E2 s
      have f : L.filter (fun e => I.la e ≠ I.lb e ∧ dir M k e = s) =
          Ln.filter (fun e => dir M k e = s) := by rw [hLn, filter_filter]
      rw [f] at h
      have : ∑ e ∈ Ln.filter (fun e => dir M k e = s),
            y e * I.cl (I.ellv ω (aa M k e)) * I.alv ω e * (I.ell' ω e - I.th e) =
          ∑ e ∈ Ln.filter (fun e => dir M k e = s), y e * (ℓa e * (I.ell' ω e * I.alv ω e)) -
          ∑ e ∈ Ln.filter (fun e => dir M k e = s), y e * (ℓa e * I.th e) * I.alv ω e := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        rw [cla]; ring
      linarith
    have s1 : S1 = _ := both (fun e => y e * (ℓa e * (I.ell' ω e * I.alv ω e))) Ln
    have td : T1 - Dd = ∑ e ∈ Ln, y e * (ℓa e * I.th e) * I.alv ω e := by
      rw [hT1, hDd, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by ring
    have s2 := both (fun e => y e * (ℓa e * I.th e) * I.alv ω e) Ln
    have t := one true
    have f := one false
    linarith
  -- what is kept
  have Q : ∑ e ∈ L, (G e - R e) ≤
      ∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e := by
    rw [← sum_sdiff (inter_subset_left (s₁ := L) (s₂ := chords M (realG I.S ω) (realT I.S ω) ∩ BB)),
      sdiff_inter_self_left]
    have lost : ∑ e ∈ L ∩ (chords M (realG I.S ω) (realT I.S ω) ∩ BB), (G e - R e) ≤ 0 := by
      refine sum_nonpos fun e he => ?_
      obtain ⟨eL, ec⟩ := mem_inter.1 he
      obtain ⟨ch, inB⟩ := mem_inter.1 ec
      have E := I.ori_spec (hL eL)
      have mem : ∀ T : Finset (Sym2 (V n)), e ∈ T → s(bb M k e, aa M k e) ∈ T := fun T h =>
        Eq.subst (motive := fun z => z ∈ T) E.1 h
      have caught : ∃ i, test e i :=
        I.chordTest_cover P.good hlaw E.2 (mem _ inB) (mem _ ch)
      rw [sub_nonpos]
      simp only [hG, hR]
      by_cases eq : I.la e = I.lb e
      · rw [if_pos eq, if_pos eq, if_pos caught]
      rw [if_neg eq, if_neg eq]
      by_cases ea : ∃ i, early e i ∧ test e i
      · have dead : I.alv ω e = 0 := by
          unfold alv
          refine if_neg fun a => ?_
          obtain ⟨i, e1, t⟩ := ea
          exact a i e1 t
        rw [if_pos ea, dead]
        simp
      · have live : I.alv ω e = 1 := by
          unfold alv
          exact if_pos fun i e1 t => ea ⟨i, e1, t⟩
        rw [if_neg ea, if_pos caught, live]
        simp
    have kept : ∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB), (G e - R e) ≤
        ∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
          y e * prodEnds (ellOf M (realG I.S ω) Y) e := by
      refine sum_le_sum fun e he => ?_
      have eL := (mem_sdiff.1 he).1
      rw [lq e eL]
      have Re := R0 e
      by_cases eq : I.la e = I.lb e
      · simp only [hG, if_pos eq]
        linarith
      by_cases ea : ∃ i, early e i ∧ test e i
      · have dead : I.alv ω e = 0 := by
          unfold alv
          refine if_neg fun a => ?_
          obtain ⟨i, e1, t⟩ := ea
          exact a i e1 t
        have r : R e = y e * (ℓa e * I.th e) := by simp only [hR, if_neg eq, if_pos ea]
        have g : G e = y e * (ℓa e * I.th e) := by
          simp only [hG, if_neg eq, dead]
          ring
        rw [r, g, sub_self]
        exact n1 e
      · have live : I.alv ω e = 1 := by
          unfold alv
          exact if_pos fun i e1 t => ea ⟨i, e1, t⟩
        have g : G e = y e * (ℓa e * I.ell' ω e) := by
          simp only [hG, if_neg eq, live]
          ring
        have le : y e * (ℓa e * I.ell' ω e) ≤ y e * (ℓa e * ℓb e) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (I.ell'_le P y hy L hL hm p (hL eL)) (a0 e)) (hy e).1
        linarith
    linarith
  rw [sum_sub_distrib, Gsum] at Q
  rw [Bsum] at Z
  -- arithmetic
  have E0' : ∑ e ∈ Le, y e - z ≤ S0 := by
    refine E0.trans (le_of_eq (sum_congr rfl fun e he => ?_))
    rw [lq e (mLe e he).1]
  have E1' : (1 - zetaP n) * ∑ e ∈ Ln, y e - z ≤ T1 := by
    have a : (1 - zetaP n) * ∑ e ∈ Ln, y e ≤ ∑ e ∈ Ln, y e * I.th e := by
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (I.th_range P e).1 (hy e).1
    have b : ∑ e ∈ Ln, y e * I.th e * I.ellv ω (aa M k e) = T1 :=
      sum_congr rfl fun e _ => by simp only [hℓa]; ring
    linarith
  set κ := 24 * zetaP n with hκ
  have κ0 : 0 ≤ κ := by positivity
  have κ1 : κ ≤ 1 / 100 := by rw [hκ]; linarith
  have main : (1 - 2 * κ) * (S0 + T1) - 4 * z ≤
      ∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e := by
    refine le_trans ?_ Q
    have a := mul_le_mul_of_nonneg_left S1low (show 0 ≤ 1 - κ by linarith)
    have b := mul_nonneg κ0 D0
    have c := mul_nonneg κ0 S00
    have d := mul_nonneg κ0 hz
    nlinarith
  have Y0 : ∀ T : Finset (Sym2 (V n)), 0 ≤ ∑ e ∈ T, y e := fun T => sum_nonneg fun e _ => (hy e).1
  have ST : (1 - zetaP n) * ∑ e ∈ L, y e - 2 * z ≤ S0 + T1 := by
    rw [eqn y, mul_add]
    have : (1 - zetaP n) * ∑ e ∈ Le, y e ≤ ∑ e ∈ Le, y e :=
      mul_le_of_le_one_left (Y0 _) (by linarith)
    linarith
  have c := mul_le_mul_of_nonneg_left ST (show 0 ≤ 1 - 2 * κ by linarith)
  have d : (1 - 50 * zetaP n) * ∑ e ∈ L, y e ≤ (1 - 2 * κ) * ((1 - zetaP n) * ∑ e ∈ L, y e) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Y0 _)
    rw [hκ]
    have := mul_nonneg z0.le z0.le
    nlinarith
  have f := mul_nonneg κ0 hz
  nlinarith

/-- **The list proposition.** -/
theorem lists_bound (ne : L.Nonempty) (z : ℝ) (hz : 0 < z) :
    ∑ ω, (I.S.D (Gm M I.S)).law ω *
        (if ∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
            y e * prodEnds (ellOf M (realG I.S ω) Y) e < (1 - 50 * zetaP n) * ∑ e ∈ L, y e - z
          then (1 : ℝ) else 0) ≤
      50 * Real.exp (-(1 / 23328) * qP n ^ 4 * z ^ 2 / L.card) := by
  classical
  set N : ℝ := (L.card : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast card_pos.2 ne
  have q0 := qP_pos n
  have q1 : qP n ≤ 1 := le_trans P.q_small (by norm_num)
  have z0 : 0 < zetaP n := Real.rpow_pos_of_pos q0 _
  have zs := P.z_small
  set E : ℝ := Real.exp (-(1 / 23328) * qP n ^ 4 * z ^ 2 / N) with hE
  have E0 : 0 < E := Real.exp_pos _
  have law0 := IData.law_nonneg (D := I.S.D (Gm M I.S)) P.good
  have pos : ∀ ω, 0 < (I.S.D (Gm M I.S)).law ω → ∀ e ∈ L,
      0 ≤ prodEnds (ellOf M (realG I.S ω) Y) e := by
    intro ω h e he
    have p := IData.possible_of_law P.good h
    rw [I.prod_eq (hL he)]
    have a : ∀ v, 0 ≤ I.ellv ω v := fun v => (I.ell_possible P p v).2.2 ▸ (I.cl_range _).1
    exact mul_nonneg (a _) (a _)
  by_cases big : N < z
  · refine le_of_eq_of_le (sum_eq_zero fun ω _ => ?_) (mul_nonneg (by norm_num) E0.le)
    rcases (law0 ω).eq_or_lt with h | h
    · rw [← h, zero_mul]
    rw [if_neg, mul_zero]
    rw [not_lt]
    have sy : ∑ e ∈ L, y e ≤ N := by
      refine (sum_le_card_nsmul L y 1 fun e _ => (hy e).2).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, mul_one]
    have s0 : 0 ≤ ∑ e ∈ L, y e := sum_nonneg fun e _ => (hy e).1
    have a : (1 - 50 * zetaP n) * ∑ e ∈ L, y e ≤ ∑ e ∈ L, y e := mul_le_of_le_one_left s0 (by linarith)
    have b : 0 ≤ ∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e :=
      sum_nonneg fun e he => mul_nonneg (hy e).1 (pos ω h e (mem_sdiff.1 he).1)
    linarith
  push Not at big
  set w : ℝ := z / 6 with hw
  have w0 : 0 < w := by rw [hw]; positivity
  have wN : w ≤ N := by rw [hw]; linarith
  set Λ : ℝ := (3 / qP n) ^ 2 with hΛ
  have Λ0 : 0 < Λ := by rw [hΛ]; positivity
  have base : Real.exp (-(qP n ^ 4 * w ^ 2 / (648 * N))) = E := by
    rw [hE, hw]
    congr 1
    ring
  have q42 : qP n ^ 4 ≤ qP n ^ 2 := pow_le_pow_of_le_one q0.le q1 (by norm_num)
  -- the six events
  set ev0 : (Fin I.S.N → Letter (V n ⊕ V n)) → Prop := fun ω =>
    ∑ e ∈ L.filter (fun e => I.la e = I.lb e), y e * prodEnds (ellOf M (realG I.S ω) Y) e <
      ∑ e ∈ L.filter (fun e => I.la e = I.lb e), y e - w with h0
  set ev1 : (Fin I.S.N → Letter (V n ⊕ V n)) → Prop := fun ω =>
    ∑ e ∈ L.filter (fun e => I.la e ≠ I.lb e), y e * I.th e * I.ellv ω (aa M k e) <
      ∑ e ∈ L.filter (fun e => I.la e ≠ I.lb e), y e * I.th e - w with h1
  set ev2 : Bool → (Fin I.S.N → Letter (V n ⊕ V n)) → Prop := fun s ω =>
    ∑ e ∈ L.filter (fun e => I.la e ≠ I.lb e ∧ dir M k e = s),
      y e * I.cl (I.ellv ω (aa M k e)) * I.alv ω e * (I.ell' ω e - I.th e) < -w with h2
  set ev3 : Bool → (Fin I.S.N → Letter (V n ⊕ V n)) → Prop := fun s ω =>
    w / Λ ≤ ∑ i, (I.pf y L s i ω -
      2 * (Real.exp 1 - 1) * locExp (I.pr_s s i) (I.pf y L s i) i ω) with h3
  set pr : ((Fin I.S.N → Letter (V n ⊕ V n)) → Prop) → ℝ := fun ev =>
    ∑ ω, (I.S.D (Gm M I.S)).law ω * (if ev ω then (1 : ℝ) else 0) with hpr
  have P0 : pr ev0 ≤ E :=
    (I.equal_tail P y hy L hL hm w N w0 le_rfl).trans (le_of_eq base)
  have P1 : pr ev1 ≤ E := by
    refine (I.first_tail P y hy L hL hm w N w0 le_rfl N0).trans ?_
    rw [← base, Real.exp_le_exp, neg_le_neg_iff]
    have e : w ^ 2 / (4 * (3 / qP n) ^ 2 * N) = qP n ^ 2 * w ^ 2 / (36 * N) := by
      have := q0.ne'
      have := N0.ne'
      field_simp
      ring
    rw [e]
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right q42 (sq_nonneg _)) (by positivity)
      (by linarith)
  have P2 : ∀ s, pr (ev2 s) ≤ E := by
    intro s
    refine (I.cert_tail P y hy L hL hm s w N w0 le_rfl N0).trans ?_
    rw [← base, Real.exp_le_exp, neg_le_neg_iff]
    have e : w ^ 2 / (4 * ((3 / qP n) ^ 2) ^ 2 * N) = qP n ^ 4 * w ^ 2 / (324 * N) := by
      have := q0.ne'
      have := N0.ne'
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have P3 : ∀ s, pr (ev3 s) ≤ E := by
    intro s
    refine (I.pay_tail P y hy L hL s (w / Λ)).trans ?_
    rw [← base, Real.exp_le_exp, neg_le_neg_iff]
    have e : w / Λ = qP n ^ 2 * w / 9 := by
      rw [hΛ]
      have := q0.ne'
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    have a : qP n ^ 4 * w ^ 2 ≤ qP n ^ 2 * (w * N) := by
      rw [sq w]
      exact mul_le_mul q42 (mul_le_mul_of_nonneg_left wN w0.le) (mul_nonneg w0.le w0.le) (sq_nonneg _)
    have b : 0 ≤ qP n ^ 2 * (w * N) := by positivity
    nlinarith
  have union : ∑ ω, (I.S.D (Gm M I.S)).law ω *
        (if ∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
            y e * prodEnds (ellOf M (realG I.S ω) Y) e < (1 - 50 * zetaP n) * ∑ e ∈ L, y e - z
          then (1 : ℝ) else 0) ≤
      pr ev0 + pr ev1 + pr (ev2 true) + pr (ev2 false) + pr (ev3 true) + pr (ev3 false) := by
    simp only [hpr, ← sum_add_distrib, ← mul_add]
    refine sum_le_sum fun ω _ => ?_
    rcases (law0 ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ h.le
    have nn : ∀ (c : Prop) [Decidable c], (0 : ℝ) ≤ if c then 1 else 0 := by
      intro c _; split_ifs <;> norm_num
    have n0 := nn (ev0 ω)
    have n1 := nn (ev1 ω)
    have n2 := nn (ev2 true ω)
    have n3 := nn (ev2 false ω)
    have n4 := nn (ev3 true ω)
    have n5 := nn (ev3 false ω)
    have le1 : ∀ (c : Prop) [Decidable c], (if c then (1 : ℝ) else 0) ≤ 1 := by
      intro c _; split_ifs <;> norm_num
    by_cases b0 : ev0 ω
    · rw [if_pos b0]; linarith only [le1 (∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e < (1 - 50 * zetaP n) * ∑ e ∈ L, y e - z), n1, n2, n3, n4, n5]
    by_cases b1 : ev1 ω
    · rw [if_pos b1]; linarith only [le1 (∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e < (1 - 50 * zetaP n) * ∑ e ∈ L, y e - z), n0, n2, n3, n4, n5]
    by_cases b2 : ev2 true ω
    · rw [if_pos b2]; linarith only [le1 (∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e < (1 - 50 * zetaP n) * ∑ e ∈ L, y e - z), n0, n1, n3, n4, n5]
    by_cases b3 : ev2 false ω
    · rw [if_pos b3]; linarith only [le1 (∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e < (1 - 50 * zetaP n) * ∑ e ∈ L, y e - z), n0, n1, n2, n4, n5]
    by_cases b4 : ev3 true ω
    · rw [if_pos b4]; linarith only [le1 (∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e < (1 - 50 * zetaP n) * ∑ e ∈ L, y e - z), n0, n1, n2, n3, n5]
    by_cases b5 : ev3 false ω
    · rw [if_pos b5]; linarith only [le1 (∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e < (1 - 50 * zetaP n) * ∑ e ∈ L, y e - z), n0, n1, n2, n3, n4]
    have good : ¬ ∑ e ∈ L \ (chords M (realG I.S ω) (realT I.S ω) ∩ BB),
        y e * prodEnds (ellOf M (realG I.S ω) Y) e < (1 - 50 * zetaP n) * ∑ e ∈ L, y e - z := by
      have six : 6 * w = z := by rw [hw]; ring
      have K := I.keep P y hy L hL hm h w w0.le (not_lt.1 b0) (not_lt.1 b1)
        (fun s => by
          cases s
          exacts [not_lt.1 b3, not_lt.1 b2])
        (fun s => by
          cases s
          exacts [(not_le.1 b5).le, (not_le.1 b4).le])
      rw [six] at K
      exact not_lt.2 K
    rw [if_neg good]
    linarith only [n0, n1, n2, n3, n4, n5]
  have := P2 true
  have := P2 false
  have := P3 true
  have := P3 false
  linarith

end Inst

set_option maxHeartbeats 1000000 in
attribute [local irreducible] mP in
/-- **The list proposition** holds for the concrete positions. -/
theorem listsExist : ListsExist := by
  intro B₀ _
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 eventually_zeta
  obtain ⟨n₂, hδ⟩ : ∃ n₂ : ℕ, ∀ n ≥ n₂, 10 * deltaP n ≤ 1 := by
    have : Tendsto (fun n : ℕ => deltaP n) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 6 / 1000 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact h.congr fun n => (deltaP_eq).symm
    have := (this.const_mul 10).eventually_le_const (show (10 : ℝ) * 0 < 1 by norm_num)
    exact eventually_atTop.1 this
  refine ⟨1 / 23328, 50, by norm_num, by norm_num, max (max n₁ n₂) 1,
    fun n hn M o k x Y BB hD F Fe Fq FP Fw pok law hs qz R lv lvlt hlv h36 => ?_⟩
  obtain ⟨small, zsmall⟩ := h1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have dsmall := hδ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have dpos := deltaP_pos (le_trans (le_max_right _ _) hn)
  have q0 := qP_pos n
  have z0 : 0 < zetaP n := Real.rpow_pos_of_pos q0 _
  have Vne : Nonempty (V n ⊕ V n) := ⟨.inl fun _ => false⟩
  -- the double probabilities of the augmented forest
  have qaug : ∀ v, (aug F _ hs).q v ≤ qP n := by
    intro v
    change Aug.q F (specS M k x) v ≤ qP n
    rcases v with v | v
    swap
    · exact q0.le
    change (if 0 < specS M k x v then specS M k x v else F.q v) ≤ qP n
    split_ifs with sp
    · unfold specS at sp ⊢
      split_ifs at sp ⊢ with m
      · exact hD.x_special v m
      · exact absurd sp (lt_irrefl _)
    rw [Fq v]
    split_ifs with c
    · have h : v ∈ holes M := by
        by_contra c'
        exact absurd (hD.x_covered v c') (not_le.2 c)
      have := hD.x_hole v h
      linarith
    · exact q0.le
  set F' := aug F _ hs with hF'
  have qlf : ∀ (r : Fin R) v, (lf F' (Sum.elim lv lv) hlv r).q v ≤ qP n := by
    intro r v
    change (if Sum.elim lv lv v = r then F'.q v else 0) ≤ _
    split_ifs
    exacts [qaug v, q0.le]
  have joint : ∀ (F₀ : SForest (V n ⊕ V n)) (hq : ∀ v, F₀.isP v = true → F₀.q v ≤ qP n),
      CertJoint (F₀.certsP n ⟨small, zsmall⟩ hq) (zetaP n) := by
    intro F₀ hq c T hT
    unfold SForest.certsP
    exact F₀.certFam_joint (zetaP n) _ _ _ _ _ _ c hT
  obtain ⟨Ke, hKe⟩ : ∃ Ke : ∀ r, CertFam (lf F' (Sum.elim lv lv) hlv r) (zetaP n ^ 2),
      ∀ r, CertJoint (Ke r) (zetaP n) :=
    ⟨fun r => (lf F' (Sum.elim lv lv) hlv r).certsP n ⟨small, zsmall⟩ fun v _ => qlf r v,
      fun r => joint (lf F' (Sum.elim lv lv) hlv r) fun v _ => qlf r v⟩
  obtain ⟨Ko, hKo⟩ : ∃ Ko : ∀ r, CertFam (lfo F' (Sum.elim lv lv) hlv h36 r) (zetaP n ^ 2),
      ∀ r, CertJoint (Ko r) (zetaP n) :=
    ⟨fun r => (lfo F' (Sum.elim lv lv) hlv h36 r).certsP n ⟨small, zsmall⟩ fun v _ => qlf r v,
      fun r => joint (lfo F' (Sum.elim lv lv) hlv h36 r) fun v _ => qlf r v⟩
  obtain ⟨up, down, O⟩ := F'.orders_exist
  refine ⟨Ke, Ko, up, down, O, fun Δ0 Δ1 S hS good L hL hm ne y hy z hz => ?_⟩
  let I : Inst B₀ M o k x Y BB :=
    { hD := hD, F := F, Fe := Fe, Fq := Fq, FP := FP, Fw := Fw, pok := pok, hs := hs, law := law, S := S
      SF := by rw [hS]
      lvlt := by rw [hS]; exact lvlt }
  have hk : (∀ r, CertJoint (S.Ke r) (zetaP n)) ∧ (∀ r, CertJoint (S.Ko r) (zetaP n)) := by
    subst hS
    exact ⟨hKe, hKo⟩
  have P : I.Hyp :=
    { good := good
      joint := fun s r => by
        cases s
        · exact hk.2 r
        · exact hk.1 r
      hm := by change S.m = mP n; rw [hS]
      hΔ := by change S.Δ = ΔP; rw [hS]
      hqb := by change S.qb = zetaP n ^ 2; rw [hS]
      q_small := small
      z_small := zsmall
      w_small := dsmall
      d_pos := dpos }
  exact I.lists_bound P y hy L hL hm ne z hz

/-- **The selection theorem**: the draw. -/
theorem interfaceT : InterfaceT := interfaceT_of_lists listsExist

end Combined.Draw
