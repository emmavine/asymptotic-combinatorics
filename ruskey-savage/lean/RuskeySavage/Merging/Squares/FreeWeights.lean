module

public import RuskeySavage.Merging.Squares.VisitsNearTarget

@[expose] public section

/-!
# What is prepared for the landmark theorem

`landmarkData_of`: the weights left by the removal (`RemainingOK`) form a system of levels with landmarks,
with the exponents `a/2` and `B + 1`. `access_of`: the conditions of access.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined

section Data

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι Δ : Type} [Fintype ι] [DecidableEq ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W Ws : Sym2 (Place n) → ℝ} {l : ℕ}
  {R : Finset (ι × ι)} {ε : ℝ}

section Weights

variable (hD : LevelData a B C k M o P Lk inn out lev W l)
  (hR : RemainingOK o inn out lev R W Ws ε) (hε : ε ≤ 1 / 2)
include hD hR hε

lemma ws_lower {x y : ι} (hx : ¬ ExitSet R x) (hy : ¬ EntrySet R y) :
    1 / 2 * passM inn out W x y ≤ passM inn out Ws x y := by
  have h0 : 0 ≤ passM inn out W x y := hD.nonneg _
  by_cases h : passM inn out W x y = 0
  · rw [h, mul_zero]; exact hR.nonneg _
  · have h1 := (abs_le.1 (hR.close x y ((hR.supp x y).2 ⟨h, hx, hy⟩))).1
    have h2 : ε * passM inn out W x y ≤ 1 / 2 * passM inn out W x y := mul_le_mul_of_nonneg_right hε h0
    have h3 : -(ε * passM inn out W x y) ≤ passM inn out Ws x y - passM inn out W x y := h1
    linarith

lemma ws_upper (x y : ι) : passM inn out Ws x y ≤ 2 * passM inn out W x y := by
  have h0 : 0 ≤ passM inn out W x y := hD.nonneg _
  by_cases h : passM inn out Ws x y = 0
  · rw [h]; linarith
  · have h1 := (abs_le.1 (hR.close x y h)).2
    have h2 : ε * passM inn out W x y ≤ 1 / 2 * passM inn out W x y := mul_le_mul_of_nonneg_right hε h0
    have h3 : passM inn out Ws x y - passM inn out W x y ≤ ε * passM inn out W x y := h1
    linarith

lemma ws_supp (p q : Place n) (h : Ws s(p, q) ≠ 0) : s(p, q) ∈ Lk ∧
    ∃ x y, lev y = lev x + 1 ∧ s(p, q) = s(out x, inn y) := by
  obtain ⟨x, y, h1⟩ := hR.form p q h
  rw [h1] at h ⊢
  have h2 := pass_ne hD ((hR.supp x y).1 h).1
  exact ⟨h2.1, x, y, h2.2, rfl⟩

lemma ws_max {b : ℝ} (hb : 2 * (n : ℝ) ^ (-a) ≤ b) (e : Sym2 (Place n)) : Ws e ≤ b := by
  have hb0 : 0 ≤ b := by have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-a); linarith
  induction e using Sym2.ind with
  | h p q =>
    by_cases h : Ws s(p, q) = 0
    · rw [h]; exact hb0
    · obtain ⟨x, y, h1⟩ := hR.form p q h
      rw [h1]
      have h2 := ws_upper hD hR hε x y
      have h3 := hD.max_le s(out x, inn y)
      have h4 : passM inn out Ws x y = Ws s(out x, inn y) := rfl
      have h5 : passM inn out W x y = W s(out x, inn y) := rfl
      linarith

/-- **Two free rows in every sector.** `c` bounds the number of touched pieces that are neighbours of a given
piece. -/
lemma two_free_rows (hn : 1 ≤ n) {b : ℝ} (hb : 2 * (n : ℝ) ^ (-a) ≤ b) (hb1 : b < 1) {c : ℕ}
    (hc : c * (n : ℝ) ^ (-a) < 1)
    (hloc : ∀ x (T : Finset ι), (∀ y ∈ T, EntrySet R y ∧ W s(out x, inn y) ≠ 0) → T.card ≤ c)
    (i : ZMod k) (t : Bool × Bool) (ht : o = none → t.1 = false) [DecidablePred (ExitSet R)] :
    2 ≤ (univ.filter fun x => lev x = i ∧ ptype o (out x) = t ∧ ¬ ExitSet R x).card := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- an exit in the sector
  have h1 : 0 < (univ.filter fun x => lev x = i ∧ ptype o (inn x) = (t.1, !t.2) ∧
      ptype o (out x) = (t.1, !!t.2)).card := by
    have h2 := hD.count_type i (!t.2) t.1 t.1 (fun h => ⟨ht h, ht h⟩)
    have h3 : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hD.l_low
    have h4 : (0 : ℝ) < (l : ℝ) * (n : ℝ) ^ (-C) := by positivity
    exact_mod_cast h4.trans_le h2
  obtain ⟨x₀, hx₀⟩ := card_pos.1 h1
  obtain ⟨-, h2, -, h3⟩ := mem_filter.1 hx₀
  rw [Bool.not_not] at h3
  -- a free entry in the sector
  have h4 : ∃ y, W s(out x₀, inn y) ≠ 0 ∧ ¬ EntrySet R y := by
    by_contra hcon
    push Not at hcon
    have h5 : (1 : ℝ) = ∑ y ∈ univ.filter fun y => W s(out x₀, inn y) ≠ 0, W s(out x₀, inn y) := by
      rw [sum_filter_ne_zero]; exact (pass_row hD x₀).symm
    have h6 := sum_le_card_nsmul (univ.filter fun y => W s(out x₀, inn y) ≠ 0)
      (fun y => W s(out x₀, inn y)) ((n : ℝ) ^ (-a)) fun y _ => hD.max_le _
    rw [← h5, nsmul_eq_mul] at h6
    have h7 := hloc x₀ (univ.filter fun y => W s(out x₀, inn y) ≠ 0) fun y hy =>
      ⟨hcon y (mem_filter.1 hy).2, (mem_filter.1 hy).2⟩
    have h8 : ((univ.filter fun y => W s(out x₀, inn y) ≠ 0).card : ℝ) * (n : ℝ) ^ (-a) ≤
        c * (n : ℝ) ^ (-a) := mul_le_mul_of_nonneg_right (by exact_mod_cast h7) (by positivity)
    linarith
  obtain ⟨y, hy, hyf⟩ := h4
  -- the column of this entry has at least two rows
  have h5 : ∑ x, passM inn out Ws x y = 1 := by
    rw [sum_col hD.pieces.out_inj (fun y p h => by
      obtain ⟨-, x, y', -, h6⟩ := ws_supp hD hR hε p (inn y) h
      rcases Sym2.eq_iff.1 h6 with ⟨h7, -⟩ | ⟨-, h7⟩
      · exact ⟨x, h7⟩
      · exact absurd h7 (hD.pieces.inn_ne_out _ _)) y]
    exact hR.col y hyf
  have h6 : (1 : ℝ) = ∑ x ∈ univ.filter fun x => passM inn out Ws x y ≠ 0, passM inn out Ws x y := by
    rw [sum_filter_ne_zero]; exact h5.symm
  have h7 := sum_le_card_nsmul (univ.filter fun x => passM inn out Ws x y ≠ 0)
    (fun x => passM inn out Ws x y) b fun x _ => ws_max hD hR hε hb _
  rw [← h6, nsmul_eq_mul] at h7
  have hb0 : 0 ≤ b := by have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-a); linarith
  have h8 : 2 ≤ (univ.filter fun x => passM inn out Ws x y ≠ 0).card := by
    by_contra hlt
    have h9 : ((univ.filter fun x => passM inn out Ws x y ≠ 0).card : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : (univ.filter fun x => passM inn out Ws x y ≠ 0).card ≤ 1)
    nlinarith
  refine h8.trans (card_le_card fun x hx => ?_)
  have h9 := (hR.supp x y).1 (mem_filter.1 hx).2
  have hy1 : InSector o inn out lev i t (inn y) :=
    sec_supp hD hy ((sec_out hD).2 ⟨h2, h3⟩)
  have h10 := pass_ne hD h9.1
  obtain ⟨h11, h12⟩ := (sec_out hD).1 ((sec_link hD h10.1 h10.2).2 hy1)
  exact mem_filter.2 ⟨mem_univ x, h11, h12, h9.2.1⟩

/-- **The weights left by the removal form a system with landmarks.** -/
theorem landmarkData_of (hn : 1 ≤ n) (h2 : 2 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2)))
    (h3 : (n : ℝ) ^ (-(a / 2)) < 1) (h4 : (n : ℝ) ^ (-(B + 1)) ≤ 1 / 2 * (n : ℝ) ^ (-B))
    {c : ℕ} (hc : c * (n : ℝ) ^ (-a) < 1)
    (hloc : ∀ x (T : Finset ι), (∀ y ∈ T, EntrySet R y ∧ W s(out x, inn y) ≠ 0) → T.card ≤ c)
    (hfun : ∀ x y y', (x, y) ∈ R → (x, y') ∈ R → y = y')
    (hinj : ∀ x x' y, (x, y) ∈ R → (x', y) ∈ R → x = x')
    (hlink : ∀ x y, (x, y) ∈ R → s(out x, inn y) ∈ Lk ∧ lev y = lev x + 1) :
    LandmarkData (a / 2) (B + 1) k M o P Lk inn out lev R Ws := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hrow0 : ∀ x, ExitSet R x → wdeg Ws (out x) = 0 := fun x hx => sum_eq_zero fun q _ => by
    by_contra h0
    obtain ⟨x', y, h5⟩ := hR.form _ _ h0
    rw [h5] at h0
    have h6 := ((hR.supp x' y).1 h0).2.1
    rcases Sym2.eq_iff.1 h5 with ⟨h7, -⟩ | ⟨h7, -⟩
    · exact h6 (hD.pieces.out_inj h7 ▸ hx)
    · exact hD.pieces.inn_ne_out _ _ h7.symm
  have hcol0 : ∀ y, EntrySet R y → wdeg Ws (inn y) = 0 := fun y hy => sum_eq_zero fun q _ => by
    by_contra h0
    obtain ⟨x, y', h5⟩ := hR.form _ _ h0
    rw [h5] at h0
    have h6 := ((hR.supp x y').1 h0).2.2
    rcases Sym2.eq_iff.1 h5 with ⟨h7, -⟩ | ⟨h7, -⟩
    · exact hD.pieces.inn_ne_out _ _ h7
    · exact h6 (hD.pieces.inn_inj h7 ▸ hy)
  refine
    { pieces := hD.pieces, R_fun := hfun, R_inj := hinj, R_link := hlink, nonneg := hR.nonneg
      supp := ws_supp hD hR hε
      row := fun x => ?_, col := fun y => ?_, max_le := ws_max hD hR hε h2, gap := fun i t => ?_
      two_rows := fun i t ht => ?_ }
  · split_ifs with h
    · exact hrow0 x h
    · exact hR.row x h
  · split_ifs with h
    · exact hcol0 y h
    · exact hR.col y h
  · have h5 := hR.gap i t (univ.filter fun p => InSector o inn out lev i t p) (fun p => by simp)
      ((n : ℝ) ^ (-B)) (by positivity) (hD.gap i t)
    refine h5.mono (h4.trans ?_) fun v => sum_nonneg fun q _ => ?_
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [restrictTo_mk]; split_ifs
      · exact hR.nonneg _
      · exact le_rfl
  · convert two_free_rows hD hR hε hn h2 h3 hc hloc i t ht using 1

end Weights

end Data

/-! ## Access -/

section Access

open Classical

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι Δ : Type} [Fintype ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W Ws : Sym2 (Place n) → ℝ} {l : ℕ} {ε : ℝ}

variable {na nz N : ℕ} {qA : Fin na → SkelSquare ι} {qZ : Fin nz → SkelSquare ι}
  {qM : Fin N → SkelSquare ι} {stL glL : Δ → (Fin na ⊕ Fin nz ⊕ Fin N) × Bool} {path : Δ → List ι}
  {H J₁ J₂ : ℕ} {D A Z : Finset ι}

/-- **Access after the removal.** -/
theorem access_of (hD : LevelData a B C k M o P Lk inn out lev W l)
    (hS : SysOK Lk inn out lev W (allSq qA qZ qM) stL glL path)
    (hL : Local inn out H J₁ J₂ k qA qZ qM stL glL path D A Z)
    (hR : RemainingOK o inn out lev (RS (allSq qA qZ qM) path) W Ws ε) (hε : ε ≤ 1 / 2)
    {d e f : ℝ} {t c : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hRD : ∀ x y, (x, y) ∈ RS (allSq qA qZ qM) path → x ∈ D ∧ y ∈ D)
    (hloc : ∀ x, ∀ T ⊆ D, (∀ y ∈ T, Near inn out 1 x y) → T.card ≤ c)
    (hsp : ∀ x y, iterP (passM inn out W) J₁ (indS {y}) x ≤ (n : ℝ) ^ (-e) ∧
      iterP (fun x y => passM inn out W y x) J₁ (indS {y}) x ≤ (n : ℝ) ^ (-e))
    (hAZ : ∀ j, t ≤ 2 * j → j ≤ t → ∀ x,
      (n : ℝ) ^ (-d) / 2 ≤ iterP (passM inn out W) j (indS A) x ∧
      iterP (passM inn out W) j (indS A) x ≤ 2 * (n : ℝ) ^ (-d) ∧
      (n : ℝ) ^ (-d) / 2 ≤ iterP (fun x y => passM inn out W y x) j (indS Z) x ∧
      iterP (fun x y => passM inn out W y x) j (indS Z) x ≤ 2 * (n : ℝ) ^ (-d))
    (hmass : ∀ j, t ≤ 2 * j → j ≤ t → ∀ U ∈ [passM inn out W, fun x y => passM inn out W y x], ∀ x,
      iterP U j (indS D) x ≤ (n : ℝ) ^ (-d) * (n : ℝ) ^ f)
    (hsmall : t * (2 * (n : ℝ) ^ (-d) * (c * (n : ℝ) ^ (-a)) +
      (n : ℝ) ^ (-e) * ((n : ℝ) ^ (-d) * (n : ℝ) ^ f)) ≤ (n : ℝ) ^ (-d) / 4) :
    Access d t ((1 / 2) ^ t / 4) (4 * 2 ^ t) inn out (RS (allSq qA qZ qM) path) Ws A Z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP0 : ∀ x y, 0 ≤ passM inn out W x y := fun x y => hD.nonneg _
  have hQ0 : ∀ x y, 0 ≤ passM inn out Ws x y := fun x y => hR.nonneg _
  have hnr : ∀ r : ℝ, 0 ≤ (n : ℝ) ^ r := fun r => by positivity
  have hfree : ∀ x, x ∉ D → ¬ ExitSet (RS (allSq qA qZ qM) path) x ∧
      ¬ EntrySet (RS (allSq qA qZ qM) path) x := fun x hx =>
    ⟨fun ⟨y, h⟩ => hx (hRD x y h).1, fun ⟨y, h⟩ => hx (hRD y x h).2⟩
  have hAf : ∀ x ∈ A, ¬ EntrySet (RS (allSq qA qZ qM) path) x := fun x hx => by
    obtain ⟨j, rfl⟩ := hL.mem_A x hx
    exact hS.src_free (j := Sum.inl j) (b := false) fun i h => hL.noA i j (congrArg Prod.fst h)
  have hZf : ∀ x ∈ Z, ¬ ExitSet (RS (allSq qA qZ qM) path) x := fun x hx => by
    obtain ⟨j, rfl⟩ := hL.mem_Z x hx
    exact hS.tgt_free (j := Sum.inr (Sum.inl j)) (b := false) fun i h => hL.noZ i j (congrArg Prod.fst h)
  have hind : ∀ (S : Finset ι) (v : ι), 0 ≤ indS S v := fun S v => by
    unfold indS; split_ifs <;> norm_num
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun v hv => ?_, fun v hv => ?_, fun j h1 h2 v w => ?_⟩
  · obtain ⟨j, rfl⟩ := hL.mem_A x hx
    exact ⟨(qA j).t₁, mem_RS.2 (Or.inl ⟨Sum.inl j, false, rfl, rfl⟩)⟩
  · obtain ⟨j, rfl⟩ := hL.mem_Z y hy
    exact ⟨(qZ j).s₁, mem_RS.2 (Or.inl ⟨Sum.inr (Sum.inl j), false, rfl, rfl⟩)⟩
  · have h := access_lower (P := passM inn out W) (Q := passM inn out Ws) (A := A) (D := D)
      (fx := fun x => ¬ ExitSet (RS (allSq qA qZ qM) path) x)
      (fe := fun y => ¬ EntrySet (RS (allSq qA qZ qM) path) y) (c := 1 / 2) (χ := (n : ℝ) ^ (-d))
      (β := c * (n : ℝ) ^ (-a)) (γ := (n : ℝ) ^ (-e)) (δ := (n : ℝ) ^ (-d) * (n : ℝ) ^ f) (t := t) (J := J₁)
      hP0 (fun x => (pass_row hD x).le) hQ0 (by norm_num) (hnr _) (by positivity) (hnr _) ht
      (fun x y => ws_lower hD hR hε) hfree hAf (fun x => (hAZ t (by omega) le_rfl x).1)
      (fun j h1 h2 x => (hAZ j h1 h2 x).2.1)
      (fun x => one_step (hnr _) (fun y => hD.max_le _) fun T hT h =>
        hloc x T hT fun y hy => near_link hD (pass_ne hD (h y hy)).1)
      (fun x => one_target hP0 (hnr _) (fun y => (hsp x y).1)
        fun z hz z' hz' h h' => by
          obtain ⟨w, hw, h1, -⟩ := walk_fwd hD h
          obtain ⟨w', hw', h1', -⟩ := walk_fwd hD h'
          rw [mem_singleton] at hw hw'
          subst hw hw'
          exact uniq_A hD hS hL hz hz' h1 h1')
      (fun j h1 h2 x => hmass j h1 h2 _ (by simp) x) (close_A hD hS hL) hsmall hv
    exact (le_of_eq (by ring)).trans h
  · have h := access_lower (P := fun x y => passM inn out W y x) (Q := fun x y => passM inn out Ws y x)
      (A := Z) (D := D)
      (fx := fun x => ¬ EntrySet (RS (allSq qA qZ qM) path) x)
      (fe := fun y => ¬ ExitSet (RS (allSq qA qZ qM) path) y) (c := 1 / 2) (χ := (n : ℝ) ^ (-d))
      (β := c * (n : ℝ) ^ (-a)) (γ := (n : ℝ) ^ (-e)) (δ := (n : ℝ) ^ (-d) * (n : ℝ) ^ f) (t := t) (J := J₁)
      (fun x y => hP0 y x) (fun x => (pass_col hD x).le) (fun x y => hQ0 y x) (by norm_num) (hnr _)
      (by positivity) (hnr _) ht
      (fun x y hx hy => ws_lower hD hR hε hy hx) (fun x hx => (hfree x hx).symm) hZf
      (fun x => (hAZ t (by omega) le_rfl x).2.2.1) (fun j h1 h2 x => (hAZ j h1 h2 x).2.2.2)
      (fun x => one_step (hnr _) (fun y => hD.max_le _) fun T hT h =>
        hloc x T hT fun y hy => near_symm (near_link hD (pass_ne hD (h y hy)).1))
      (fun x => one_target (fun x y => hP0 y x) (hnr _) (fun y => (hsp x y).2)
        fun z hz z' hz' h h' => by
          obtain ⟨w, hw, h1, -⟩ := walk_bwd hD h
          obtain ⟨w', hw', h1', -⟩ := walk_bwd hD h'
          rw [mem_singleton] at hw hw'
          subst hw hw'
          exact uniq_Z hD hS hL hz hz' h1 h1')
      (fun j h1 h2 x => hmass j h1 h2 _ (by simp) x) (close_Z hD hS hL) hsmall hv
    exact (le_of_eq (by ring)).trans h
  · have h3 := it_le_of_le (Q := passM inn out Ws) (P := passM inn out W) hQ0 hP0 (c := 2) (by norm_num)
      (ws_upper hD hR hε) (hind A) j v
    have h4 := it_le_of_le (Q := fun x y => passM inn out Ws y x) (P := fun x y => passM inn out W y x)
      (fun x y => hQ0 y x) (fun x y => hP0 y x) (c := 2) (by norm_num)
      (fun x y => ws_upper hD hR hε y x) (hind Z) j w
    have h5 := (hAZ j h1 h2 v).2.1
    have h6 := (hAZ j h1 h2 w).2.2.2
    have h7 : (2 : ℝ) ^ j ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) h2
    have h8 : (0 : ℝ) < 2 ^ j := by positivity
    have h9 := hnr (-d)
    calc _ ≤ 2 ^ j * (2 * (n : ℝ) ^ (-d)) + 2 ^ j * (2 * (n : ℝ) ^ (-d)) := by
          refine add_le_add (h3.trans ?_) (h4.trans ?_)
          · exact mul_le_mul_of_nonneg_left h5 h8.le
          · exact mul_le_mul_of_nonneg_left h6 h8.le
      _ = 2 ^ j * (4 * (n : ℝ) ^ (-d)) := by ring
      _ ≤ 2 ^ t * (4 * (n : ℝ) ^ (-d)) := mul_le_mul_of_nonneg_right h7 (by linarith)
      _ = _ := by ring

end Access

end Combined.Skel
