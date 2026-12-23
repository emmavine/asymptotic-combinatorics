module

public import RuskeySavage.Selection.ChordTests
public import RuskeySavage.Selection.Lists.Certificates
public import RuskeySavage.Selection.Lists.TreeBits
public import RuskeySavage.Selection.Lists.Concentration

@[expose] public section

/-!
# The facts about one reading word used by the list proposition

* the joint law of the certificate letter and of the selection of a word (`word_law`), hence the
  concentration of the certificates (`cert_word`) and the fact that a certified vertex has its minimal
  degree (`cert_bit`);
* the degrees of a possible configuration seen in the forest of its level (`card_level`);
* `ell = mm + tt * I`, where `I` is the indicator of the minimal degree (`ell_split`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined SForest

/-! ## The certificate letter of a word -/

section Words

variable {V : Type*} [Fintype V] [DecidableEq V] {F : SForest V} {qb : ℝ} (K : CertFam F qb)
  (es : List (Trial V)) (m : ℕ) (Δ : ℝ)

/-- The certificate read by the first letter of a word. -/
def certOf (w : Fin (rlen es m) → Letter V) : Finset V :=
  match w ⟨0, Nat.succ_pos _⟩ with
  | some (Sum.inr c) => c
  | _ => ∅

lemma certOf_congr {w w' : Fin (rlen es m) → Letter V}
    (h : w ⟨0, Nat.succ_pos _⟩ = w' ⟨0, Nat.succ_pos _⟩) : certOf es m w = certOf es m w' := by
  unfold certOf
  rw [h]

lemma cst_c (w : Fin (rlen es m) → Letter V) : ∀ t, 1 ≤ t → (cst (ru m) RS.init w t).c = certOf es m w := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have h0 : 0 < rlen es m := Nat.succ_pos _
    change (cst (ru m) RS.init w (0 + 1)).c = _
    rw [cst, dif_pos h0]
    unfold certOf ru
    rw [if_pos rfl]
    rcases w ⟨0, h0⟩ with _ | (o | c) <;> rfl
  | succ t ht ih =>
    rw [cst]
    split_ifs with h
    swap
    · exact ih
    rw [← ih]
    generalize cst (ru m) RS.init w t = σ
    have t0 : t ≠ 0 := by omega
    unfold ru
    rw [if_neg t0]
    rcases w ⟨t, h⟩ with _ | (o | c) <;> dsimp only <;> split_ifs <;> rfl

/-- `rv` preserves the certificate. -/
lemma rv_c (g : Finset V → RS V → ℝ) : ∀ (l : List (Trial V)) (σ : RS V),
    rv K m Δ (fun τ => g τ.c τ) l σ = rv K m Δ (g σ.c) l σ := by
  intro l
  induction l with
  | nil => intro σ; rfl
  | cons e l ih =>
    intro σ
    rw [rv, rv]
    refine sum_congr rfl fun o _ => ?_
    have a : ∀ b, rv K m Δ (fun τ => g τ.c τ) l (σ.put o b).fresh = rv K m Δ (g σ.c) l (σ.put o b).fresh :=
      fun b => ih _
    rw [a, a]

variable {up down : List V} (O : F.Orders up down)
include O

/-- **The joint law of the certificate letter and of the selection.** -/
theorem word_law (h : Finset V → Finset V → ℝ) :
    ∑ w, rp K (trials up down) m Δ w * h (certOf _ m w) (fsel _ m w) =
      ∑ c, K.κ c * ∑ T ∈ F.nonroot.powerset, (∏ u, (K.G c).kern u (decide (u ∈ T)) T) * h c T := by
  classical
  have s := sum_word K (trials up down) m Δ (fun τ => h τ.c (sel τ.s))
  have e : ∀ w : Fin (rlen (trials up down) m) → Letter V,
      rp K (trials up down) m Δ w * h (certOf _ m w) (fsel _ m w) =
        cprob (rk K (trials up down) m Δ) (ru m) RS.init w *
          h (cst (ru m) RS.init w (rlen (trials up down) m)).c
            (sel (cst (ru m) RS.init w (rlen (trials up down) m)).s) := by
    intro w
    rw [cst_c (trials up down) m w (rlen (trials up down) m) (Nat.succ_le_succ (Nat.zero_le _))]
    rfl
  rw [sum_congr rfl fun w _ => e w, s]
  refine sum_congr rfl fun c _ => ?_
  congr 1
  refine (rv_c K m Δ (fun c' τ => h c' (sel τ.s)) _ _).trans ?_
  refine (rv_law K m Δ (fun S _ => h c S) _ _).trans ?_
  change Dist.ex ((K.G c).runAll (trials up down) SForest.init) (fun r => h c (sel r.1)) = _
  rw [(K.G c).reading_law (orders_G K O c) fun S _ => h c S]
  have nr : (K.G c).nonroot = F.nonroot := by unfold nonroot; rw [K.par_eq]
  have : ∀ P C, (K.G c).hw P C * h c ((K.G c).takenSet P C) = ∑ S ∈ F.nonroot.powerset,
      (K.G c).hw P C * (if (K.G c).takenSet P C = S then 1 else 0) * h c S := by
    intro P C
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [sum_ite_eq F.nonroot.powerset, if_pos (mem_powerset.2 (takenSet_nonroot K O c P C))]
  simp only [this]
  rw [sum_congr rfl fun P _ => sum_comm, sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [← (K.G c).takenSet_law (S := S) fun j hj => ?_, sum_mul]
  · exact sum_congr rfl fun P _ => by rw [sum_mul]
  · have := F.mem_nonroot.1 (mem_powerset.1 hS hj)
    rwa [K.par_eq]

end Words

/-- The families of certificates satisfy the certificate lemma with parameter `z`: given the selection, the certificates
are independent coins. -/
def CertJoint {V : Type*} [Fintype V] [DecidableEq V] {F : SForest V} {qb : ℝ} (K : CertFam F qb) (z : ℝ) :
    Prop :=
  ∀ c : Finset V, ∀ T ⊆ F.nonroot,
    K.κ c * ∏ u, (K.G c).kern u (decide (u ∈ T)) T =
      (∏ u, F.kern u (decide (u ∈ T)) T) *
        ∏ v, F.gfac z v (decide (v ∈ c)) (T.image F.pe ∩ inc F.edges v).card

section Cert

variable {V : Type*} [Fintype V] [DecidableEq V] {F : SForest V} {qb : ℝ} (K : CertFam F qb)
  (m : ℕ) (Δ : ℝ) {up down : List V} (O : F.Orders up down) {z : ℝ} (J : CertJoint K z)
include O

lemma image_nonroot (g : Finset (Sym2 V) → ℝ) :
    ∑ T ∈ F.nonroot.powerset, g (T.image F.pe) = ∑ S ∈ F.edges.powerset, g S := by
  unfold SForest.edges
  rw [powerset_image, sum_image]
  intro A hA B hB e
  rw [mem_coe, mem_powerset] at hA hB
  have half : ∀ A B : Finset V, A ⊆ F.nonroot → B ⊆ F.nonroot → A.image F.pe = B.image F.pe → A ⊆ B := by
    intro A B hA hB e j hj
    obtain ⟨i, hi, ei⟩ := mem_image.1 (e ▸ mem_image_of_mem F.pe hj)
    rwa [F.pe_inj (F.mem_nonroot.1 (hB hi)) (F.mem_nonroot.1 (hA hj)) ei] at hi
  exact Subset.antisymm (half A B hA hB e) (half B A hB hA e.symm)

/-- The law of the selection of a word, as a law of sets of edges. -/
lemma word_edges (g : Finset (Sym2 V) → ℝ) :
    ∑ w, rp K (trials up down) m Δ w * g ((fsel _ m w).image F.pe) =
      ∑ S ∈ F.edges.powerset, F.law0 S * g S := by
  rw [law_sel K m Δ O fun T => g (T.image F.pe), ← image_nonroot O fun S => F.law0 S * g S]
  refine sum_congr rfl fun T hT => ?_
  rw [F.kern_prod_law0 (mem_powerset.1 hT)]

include J

lemma joint_law (h : Finset V → Finset (Sym2 V) → ℝ) :
    ∑ w, rp K (trials up down) m Δ w * h (certOf _ m w) ((fsel _ m w).image F.pe) =
      ∑ S ∈ F.edges.powerset, F.law0 S *
        ∑ c : Finset V, (∏ v, F.gfac z v (decide (v ∈ c)) (S ∩ inc F.edges v).card) * h c S := by
  rw [word_law K m Δ O fun c T => h c (T.image F.pe),
    ← image_nonroot O fun S => F.law0 S *
      ∑ c : Finset V, (∏ v, F.gfac z v (decide (v ∈ c)) (S ∩ inc F.edges v).card) * h c S]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, J c T (mem_powerset.1 hT), F.kern_prod_law0 (mem_powerset.1 hT), mul_assoc]

/-- **The certificate bound, one level**, for the certificate letter of a word. -/
lemma cert_word (z0 : 0 ≤ z) (z1 : z ≤ 1) (a : V → ℝ) (aP : ∀ v, F.isP v = true → a v = 0) :
    ∑ w, rp K (trials up down) m Δ w * Real.exp (∑ v, a v * ((if v ∈ certOf _ m w then 1 else 0) -
        (1 - z) * ∑ T ∈ F.edges.powerset, F.law0 T * F.bit v T)) ≤ Real.exp (∑ v, a v ^ 2) := by
  rw [joint_law K m Δ O J fun c _ => Real.exp (∑ v, a v * ((if v ∈ c then 1 else 0) -
    (1 - z) * ∑ T ∈ F.edges.powerset, F.law0 T * F.bit v T))]
  exact F.cert_mgf z z0 z1 a aP

/-- A certified vertex has its minimal degree. -/
lemma cert_bit (z0 : 0 ≤ z) (z1 : z ≤ 1) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1)
    {w : Fin (rlen (trials up down) m) → Letter V} (hw : 0 < rp K (trials up down) m Δ w) {v : V}
    (hv : v ∈ certOf _ m w) (vQ : F.isP v = false) : F.bit v ((fsel _ m w).image F.pe) = 1 := by
  classical
  set c0 := certOf (trials up down) m w with hc0
  set S0 := (fsel (trials up down) m w).image F.pe with hS0
  have pos : 0 < ∑ w', rp K (trials up down) m Δ w' *
      (fun c S => if c = c0 ∧ S = S0 then (1 : ℝ) else 0) (certOf _ m w') ((fsel _ m w').image F.pe) := by
    refine lt_of_lt_of_le hw (le_trans (le_of_eq ?_) (single_le_sum
      (f := fun w' => rp K (trials up down) m Δ w' *
        (if certOf (trials up down) m w' = c0 ∧ (fsel (trials up down) m w').image F.pe = S0
          then (1 : ℝ) else 0))
      (fun w' _ => mul_nonneg (rp_nonneg K _ m Δ h0 h1 _) (by split_ifs <;> norm_num)) (mem_univ w)))
    rw [if_pos ⟨hc0.symm, hS0.symm⟩, mul_one]
  rw [joint_law K m Δ O J fun c S => if c = c0 ∧ S = S0 then (1 : ℝ) else 0] at pos
  obtain ⟨S, -, ne⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  obtain ⟨law, ne⟩ := mul_ne_zero_iff.1 ne
  obtain ⟨c, -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨prod, ind⟩ := mul_ne_zero_iff.1 ne
  split_ifs at ind with e
  swap
  · exact absurd rfl ind
  obtain ⟨ec, eS⟩ := e
  have g := prod_ne_zero_iff.1 prod v (mem_univ v)
  rw [ec, decide_eq_true hv] at g
  rw [← eS]
  have b := F.bit_01 law v
  have b' : F.bitc v (S ∩ inc F.edges v).card = 0 ∨ F.bitc v (S ∩ inc F.edges v).card = 1 := b
  rw [F.gfac_Q z vQ _ z0 z1 b', if_pos rfl] at g
  refine b.resolve_left fun c' => g ?_
  change (1 - z) * F.bit v S = 0
  rw [c', mul_zero]

end Cert

/-! ## `ell` at a vertex, split along the indicator of the minimal degree -/

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

/-- `ell` when the indicator of the minimal degree is `i`. -/
noncomputable def lev (M : Finset (Sym2 (V n))) (Y x : Sym2 (V n) → ℝ) (v : V n) (i : ℝ) : ℝ :=
  3 / qP n * hv M Y x v (if sgn v = 1 then 1 - i else i)

noncomputable def mm (M : Finset (Sym2 (V n))) (Y x : Sym2 (V n) → ℝ) (v : V n) : ℝ := lev M Y x v 0

noncomputable def tt (M : Finset (Sym2 (V n))) (Y x : Sym2 (V n) → ℝ) (v : V n) : ℝ :=
  lev M Y x v 1 - lev M Y x v 0

/-- The indicator of the minimal degree. -/
noncomputable def Iv (x : Sym2 (V n) → ℝ) (v : V n) (S : Finset (Sym2 (V n))) : ℝ :=
  1 - (dg (wsupp x) v S - regv x v)

section Ell

variable {par : V n → Sym2 (V n)} (hD : DrawData B₀ M o k x Y BB) (hpar : ParentOK x par)
  (hq : qP n ≤ 1 / 36) (hw : 10 * deltaP n ≤ 1) (hd : 0 < deltaP n)
include hD hpar hq hw hd

lemma lev_range (v : V n) {i : ℝ} (hi : i = 0 ∨ i = 1) : 0 ≤ lev M Y x v i ∧ lev M Y x v i ≤ 3 / qP n := by
  have q0 := qP_pos n
  have b : (if sgn v = 1 then 1 - i else i) = 0 ∨ (if sgn v = 1 then 1 - i else i) = 1 := by
    rcases hi with e | e <;> rw [e] <;> split_ifs <;> norm_num
  have r := hv_range hD hpar hq hw hd v b
  have L0 : (0 : ℝ) ≤ 3 / qP n := by positivity
  exact ⟨mul_nonneg L0 r.1, mul_le_of_le_one_right L0 r.2⟩

lemma tt_nonneg (v : V n) : 0 ≤ tt M Y x v := by
  unfold tt lev
  rw [sub_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) (qP_pos n).le)
  unfold hv
  split_ifs with h s
  · exact le_rfl
  all_goals
    have r0 := r_pos hD hd v
    have w := wP_bounds hD hpar hw hd
    have q0 := qP_pos n
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ r0.le) (by positivity)
    norm_num
    linarith [w.1]

lemma mm_range (v : V n) : 0 ≤ mm M Y x v ∧ mm M Y x v ≤ 3 / qP n :=
  lev_range hD hpar hq hw hd v (Or.inl rfl)

lemma tt_le (v : V n) : tt M Y x v ≤ 3 / qP n := by
  have a := (lev_range hD hpar hq hw hd v (Or.inr rfl)).2
  have b := (lev_range hD hpar hq hw hd v (Or.inl rfl)).1
  unfold tt
  linarith

omit hq hw hd in
lemma Iv_01 {S : Finset (Sym2 (V n))} (hS : S ∈ bsupp x par) (v : V n) : Iv x v S = 0 ∨ Iv x v S = 1 := by
  have c := bsupp_deg hD hpar hS v
  unfold Iv regv
  by_cases r : 1 < wdeg x v
  · rw [if_pos r]
    rcases c.1 r with q | q <;> rw [q] <;> norm_num
  · rw [if_neg r]
    rcases c.2 r with q | q <;> rw [q] <;> norm_num

omit hq hw in
lemma ell_split {S : Finset (Sym2 (V n))} (hS : S ∈ bsupp x par) (v : V n) :
    ellF M Y x v S = mm M Y x v + tt M Y x v * Iv x v S := by
  have q0 := qP_pos n
  have h := hv_bit hD hpar hd v hS
  have e : bitX x v S = if sgn v = 1 then 1 - Iv x v S else Iv x v S := by
    unfold bitX Iv
    rcases sgn_cases v with s | s
    · rw [if_pos s, s]; ring
    · rw [if_neg (by rw [s]; norm_num), s]; ring
  have l : ellF M Y x v S = lev M Y x v (Iv x v S) := by
    unfold lev
    rw [← e, h]
    field_simp
  rw [l]
  unfold mm tt
  rcases Iv_01 hD hpar hS v with i | i <;> rw [i] <;> ring

/-- The mean of the indicator of the minimal degree. -/
noncomputable def muI (x : Sym2 (V n) → ℝ) (v : V n) : ℝ := 1 - (wdeg x v - regv x v)

omit hq hw hd in
lemma mean_Iv (v : V n) : ∑ S ∈ (wsupp x).powerset, treeW x par S * Iv x v S = muI x v := by
  have e : ∀ S, treeW x par S * Iv x v S =
      treeW x par S * (1 + regv x v) - treeW x par S * dg (wsupp x) v S := by
    intro S; unfold Iv; ring
  rw [sum_congr rfl fun S _ => e S, sum_sub_distrib, ← sum_mul, treeW_sum hD hpar, tree_mean hD hpar]
  unfold muI
  ring

omit hq hw in
lemma mm_mean (v : V n) : mm M Y x v + tt M Y x v * muI x v = 1 := by
  have a := tree_mean_ell (Y := Y) (M := M) hD hpar hd v
  rw [← sum_bsupp hD hpar] at a
  have e : ∀ S ∈ bsupp x par, treeW x par S * ellF M Y x v S =
      mm M Y x v * treeW x par S + tt M Y x v * (treeW x par S * Iv x v S) := by
    intro S hS
    rw [ell_split hD hpar hd hS v]; ring
  have t1 : ∑ S ∈ bsupp x par, treeW x par S = 1 := by
    have := sum_bsupp hD hpar fun _ => 1
    simp only [mul_one] at this
    rw [this, treeW_sum hD hpar]
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum, t1, mul_one, sum_bsupp hD hpar,
    mean_Iv hD hpar v] at a
  exact a

omit hq hw hd in
lemma muI_nonneg (hb : ∀ S ∈ bsupp x par, ∀ v : V n, 0 ≤ Iv x v S) (v : V n) : 0 ≤ muI x v := by
  rw [← mean_Iv hD hpar v, ← sum_bsupp hD hpar]
  exact sum_nonneg fun S hS => mul_nonneg (treeW_nonneg hD hpar S) (hb S hS v)

omit hq hw hd in
/-- `ell - 1` is linear in the degree. -/
lemma ell_sub_one (hd : 0 < deltaP n) {S : Finset (Sym2 (V n))} (hS : S ∈ bsupp x par) (v : V n) :
    ellF M Y x v S - 1 = -(tt M Y x v) * (dg (wsupp x) v S - wdeg x v) := by
  have a := mm_mean (M := M) (Y := Y) hD hpar hd v
  rw [ell_split hD hpar hd hS v]
  unfold Iv muI at *
  linear_combination a

end Ell

/-! ## The degrees of a configuration in the forest of a level -/

namespace Inst

variable (I : Inst B₀ M o k x Y BB)

/-- The degree at `b`, leaf included, of the selection of the word of the level of `b`. -/
lemma card_level {G : Fin I.S.N → Fin I.S.N → (Fin I.S.N → Letter (V n ⊕ V n)) →
      Finset (Letter (V n ⊕ V n) × Letter (V n ⊕ V n))} {ω} (h : (I.S.D G).Possible ω) (s : Bool)
    (b : V n) (r : Fin I.S.R) (hr : I.S.lv (.inl b) = r) :
    ((I.S.sl (I.wd s (I.S.words ω r))).image (I.famF s r).pe ∩ inc (I.famF s r).edges (.inl b)).card =
      deg (realG I.S ω) b + if 0 < specS M k x b then 1 else 0 := by
  classical
  set T := I.S.sl (I.wd s (I.S.words ω r)) with hT
  have pw := I.pr_words h s r
  have lvT : ∀ j ∈ T, I.S.lv j = r ∧ I.S.F.par j ≠ none := fun j hj => I.sl_sub s r pw hj
  have pe : ∀ j, I.S.lv j = r → (I.famF s r).pe j = I.S.F.pe j := by
    intro j hj
    unfold SForest.pe
    rw [I.famF_par, if_pos hj]
  have nr : T ⊆ (I.famF s r).nonroot := fun j hj => by
    rw [(I.famF s r).mem_nonroot, I.famF_par, if_pos (lvT j hj).1]
    exact (lvT j hj).2
  have img : T.image (I.famF s r).pe ∩ inc (I.famF s r).edges (.inl b) =
      (I.S.outG ω).filter (fun e => (.inl b : V n ⊕ V n) ∈ e) := by
    ext e
    rw [mem_inter, mem_inc, mem_filter]
    constructor
    · rintro ⟨h1, -, h2⟩
      refine ⟨?_, h2⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.1 h1
      rw [pe j (lvT j hj).1]
      refine mem_image_of_mem _ ((I.S.mem_selv ω j).2 ⟨?_, (lvT j hj).2⟩)
      rw [(lvT j hj).1, ← I.sl_words h s r]
      exact hj
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj, pn, pj⟩ := I.mem_outG_at h2 h1
      rw [hr, I.sl_words h s r |>.symm] at hj
      have m1 : e ∈ T.image (I.famF s r).pe :=
        mem_image.2 ⟨j, hj, by rw [pe j (lvT j hj).1]; exact pj⟩
      exact ⟨m1, image_subset_image nr m1, h2⟩
  rw [img]
  -- the real edges and the leaf
  set A : Finset (Sym2 (V n ⊕ V n)) := ((realG I.S ω).filter fun e => b ∈ e).image (Sym2.map Sum.inl) with hA
  set L : Finset (Sym2 (V n ⊕ V n)) :=
    if 0 < specS M k x b then {s(.inl b, .inr b)} else ∅ with hL
  have eq : (I.S.outG ω).filter (fun e => (.inl b : V n ⊕ V n) ∈ e) = A ∪ L := by
    ext e
    rw [mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.1 h1
      have pn := ((I.S.mem_selv ω j).1 hj).2
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 pn
      have pej : I.S.F.pe j = s(j, u) := I.S.F.pe_of hu
      have par : Aug.par I.F (specS M k x) j = some u := by rw [← I.Par]; exact hu
      rcases j with a | a <;> rcases u with c | c
      · have eq : s((.inl a : V n ⊕ V n), .inl c) = Sym2.map Sum.inl s(a, c) := rfl
        rw [pej, eq] at h1 h2
        refine Or.inl (mem_image.2 ⟨s(a, c), mem_filter.2 ⟨mem_realE.2 h1, ?_⟩, by rw [pej, eq]⟩)
        obtain ⟨y, hy, ey⟩ := Sym2.mem_map.1 h2
        rwa [Sum.inl_injective ey] at hy
      · obtain ⟨rfl, sa, -⟩ := (Aug.par_inl_inr _ _).1 par
        rw [pej] at h2 ⊢
        have : b = a := by
          rcases Sym2.mem_iff.1 h2 with e1 | e1
          · exact Sum.inl_injective e1
          · exact absurd e1 Sum.inl_ne_inr
        subst this
        right
        rw [hL, if_pos sa, mem_singleton]
      · obtain ⟨e1, sa, -⟩ := (Aug.par_inr _ _).1 par
        cases e1
        rw [pej] at h2 ⊢
        have : b = a := by
          rcases Sym2.mem_iff.1 h2 with e2 | e2
          · exact absurd e2 Sum.inl_ne_inr
          · exact Sum.inl_injective e2
        subst this
        right
        rw [hL, if_pos sa, mem_singleton, Sym2.eq_swap]
      · exact absurd ((Aug.par_inr _ _).1 par).1 (by simp)
    · rintro (h1 | h1)
      · obtain ⟨d, hd, rfl⟩ := mem_image.1 h1
        obtain ⟨d1, d2⟩ := mem_filter.1 hd
        exact ⟨mem_realE.1 d1, Sym2.mem_map.2 ⟨b, d2, rfl⟩⟩
      · rw [hL] at h1
        split_ifs at h1 with sa
        · rw [mem_singleton] at h1
          subst h1
          exact ⟨I.leaf_taken h sa, Sym2.mem_mk_left _ _⟩
        · exact absurd h1 (notMem_empty _)
  have dis : Disjoint A L := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨d, -, rfl⟩ := mem_image.1 h1
    rw [hL] at h2
    split_ifs at h2
    · rw [mem_singleton] at h2
      have : (.inr b : V n ⊕ V n) ∈ Sym2.map Sum.inl d := by rw [h2]; exact Sym2.mem_mk_right _ _
      obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 this
      exact Sum.inl_ne_inr hy
    · exact absurd h2 (notMem_empty _)
  rw [eq, card_union_of_disjoint dis, hA,
    card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)]
  congr 1
  rw [hL]
  split_ifs <;> simp

/-- The bit of `b` in the forest of its level is the indicator of its minimal degree. -/
lemma bit_level (hq : qP n ≤ 1 / 36) {G : Fin I.S.N → Fin I.S.N → (Fin I.S.N → Letter (V n ⊕ V n)) →
      Finset (Letter (V n ⊕ V n) × Letter (V n ⊕ V n))} {ω} (h : (I.S.D G).Possible ω) (s : Bool)
    (b : V n) (r : Fin I.S.R) (hr : I.S.lv (.inl b) = r) (bQ : (I.famF s r).isP (.inl b) = false) :
    (I.famF s r).bit (.inl b) ((I.S.sl (I.wd s (I.S.words ω r))).image (I.famF s r).pe) =
      Iv x b (realG I.S ω) := by
  classical
  have q0 := qP_pos n
  have qv : (I.famF s r).q (.inl b) = I.S.F.q (.inl b) := by
    cases s <;> exact if_pos hr
  have rg : (I.famF s r).rg (.inl b) = regv x b + (if 0 < specS M k x b then 1 else 0) := by
    unfold SForest.rg
    rw [qv, I.q_inl]
    unfold regv
    by_cases sp : 0 < specS M k x b
    · have le : wdeg x b ≤ qP n := by
        unfold specS at sp
        split_ifs at sp with m
        · exact I.hD.x_special b m
        · exact absurd sp (lt_irrefl _)
      simp only [if_pos sp, if_neg (by linarith : ¬ 1 < wdeg x b), zero_add]
    · rw [if_neg sp, if_neg sp, add_zero, I.Fq]
      by_cases r1 : 1 < wdeg x b
      · rw [if_pos r1, if_pos r1, if_pos (by linarith)]
      · rw [if_neg r1, if_neg r1, if_neg (lt_irrefl _)]
  have sg : (I.famF s r).sig (.inl b) = -1 := by
    unfold SForest.sig
    rw [bQ]
    rfl
  unfold SForest.bit SForest.bitc Iv
  rw [sg, rg, I.card_level h s b r hr, dg_deg I.hD I.pok (I.sel_ok h).1]
  push_cast
  split_ifs <;> ring

end Inst

end Combined.Draw
