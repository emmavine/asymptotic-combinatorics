module

public import RuskeySavage.Landmarks.GlobalStates
public import RuskeySavage.Flow.Basics

@[expose] public section

/-!
# The landmark theorem: sectors of a system of levels with landmarks, admissible states and matchings of a sector
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset SimpleGraph RuskeySavage Combined Matrix

noncomputable section

open scoped Classical

/-- A square bistochastic matrix (rows and columns indexed by two types) has a perfect matching in its
support. -/
lemma exists_matching {ρ χ : Type*} [Fintype ρ] [Fintype χ] [DecidableEq ρ] (W : ρ → χ → ℝ)
    (W0 : ∀ u v, 0 ≤ W u v) (row : ∀ u, ∑ v, W u v = 1) (col : ∀ v, ∑ u, W u v = 1) :
    ∃ h : ρ ≃ χ, ∀ u, W u (h u) ≠ 0 := by
  have card : Fintype.card ρ = Fintype.card χ := by
    have h1 : (Fintype.card ρ : ℝ) = ∑ u, ∑ v, W u v := by simp [row]
    have h2 : (Fintype.card χ : ℝ) = ∑ v, ∑ u, W u v := by simp [col]
    rw [sum_comm] at h1
    exact_mod_cast h1.trans h2.symm
  set e := Fintype.equivOfCardEq card with he
  set M : Matrix ρ ρ ℝ := Matrix.of fun u u' => W u (e u') with hM
  have hds : M ∈ doublyStochastic ℝ ρ := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun u u' => W0 _ _, fun u => ?_, fun u' => col _⟩
    change ∑ u', W u (e u') = 1
    rw [e.sum_comp (W u), row]
  obtain ⟨w, w0, w1, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
  obtain ⟨σ, _, hσ⟩ : ∃ σ ∈ (univ : Finset (Equiv.Perm ρ)), 0 < w σ := by
    by_contra h
    push Not at h
    have : ∑ σ, w σ ≤ 0 := sum_nonpos h
    rw [w1] at this
    linarith
  refine ⟨σ.trans e, fun u => ne_of_gt (lt_of_lt_of_le hσ ?_)⟩
  have h1 : M u (σ u) = ∑ τ : Equiv.Perm ρ, w τ * (τ.permMatrix ℝ) u (σ u) := by
    conv_lhs => rw [← hw]
    simp [Matrix.sum_apply]
  change w σ ≤ M u (σ u)
  rw [h1]
  refine le_trans (le_of_eq ?_) (single_le_sum (fun τ _ => mul_nonneg (w0 τ) ?_) (mem_univ σ))
  · simp [PEquiv.toMatrix_apply]
  · simp only [PEquiv.toMatrix_apply]; split_ifs <;> norm_num

variable {n k : ℕ} [NeZero k] {a B : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι] [DecidableEq ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {R : Finset (ι × ι)} {Ws : Sym2 (Place n) → ℝ}

/-- Sectors: level and type. -/
abbrev Sec (k : ℕ) (o : Option (Fin n)) := {s : ZMod k × (Bool × Bool) // o = none → s.2.1 = false}

abbrev Rows (o : Option (Fin n)) (out : ι → Place n) (lev : ι → ZMod k) (R : Finset (ι × ι))
    (s : Sec k o) := {x : ι // lev x = s.1.1 ∧ ptype o (out x) = s.1.2 ∧ ¬ ExitSet R x}

abbrev Cols (o : Option (Fin n)) (inn : ι → Place n) (lev : ι → ZMod k) (R : Finset (ι × ι))
    (s : Sec k o) :=
  {y : ι // lev y = s.1.1 + 1 ∧ ptype o (inn y) = (s.1.2.1, !s.1.2.2) ∧ ¬ EntrySet R y}

def secW (Ws : Sym2 (Place n) → ℝ) (inn out : ι → Place n) (x y : ι) : ℝ := Ws s(out x, inn y)

variable (D : LandmarkData a B k M o P Lk inn out lev R Ws)

include D

lemma key {x y : ι} (h : secW Ws inn out x y ≠ 0) :
    ¬ ExitSet R x ∧ ¬ EntrySet R y ∧ lev y = lev x + 1 ∧
      ptype o (inn y) = ((ptype o (out x)).1, !(ptype o (out x)).2) ∧
      (Q n).Adj (out x).1 (inn y).1 := by
  unfold secW at h
  obtain ⟨hL, x', y', hlev, e⟩ := D.supp _ _ h
  have e' : x' = x ∧ y' = y := by
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨(D.pieces.out_inj h1).symm, (D.pieces.inn_inj h2).symm⟩
    · exact absurd h1.symm (D.pieces.inn_ne_out y' x)
  obtain ⟨rfl, rfl⟩ := e'
  have nz : ∀ p, p ∈ (s(out x', inn y') : Sym2 (Place n)) → wdeg Ws p ≠ 0 := by
    intro p hp h0
    have all := (sum_eq_zero_iff_of_nonneg fun q _ => D.nonneg _).1 h0
    obtain ⟨q, hq⟩ := Sym2.mem_iff_exists.1 hp
    exact h (by rw [hq]; exact all q (mem_univ _))
  have ex : ¬ ExitSet R x' := fun hx => nz _ (Sym2.mem_mk_left _ _) (by rw [D.row, if_pos hx])
  have en : ¬ EntrySet R y' := fun hy => nz _ (Sym2.mem_mk_right _ _) (by rw [D.col, if_pos hy])
  obtain ⟨_, _, hfree, _⟩ := D.pieces.link _ _ hL
  classical
  have hf : s((out x').1, (inn y').1) ∈ freeE M ∧
      ∀ s, o = some s → ¬ IsDir s s((out x').1, (inn y').1) := by
    unfold freeHor at hfree
    exact mem_filter.1 hfree
  have adj := Flow.adj_of_free hf.1
  refine ⟨ex, en, hlev, ?_, adj⟩
  have par := Flow.parity_of_free hf.1
  have reg : regBit o (inn y').1 = regBit o (out x').1 := by
    cases ho : o with
    | none => rfl
    | some s =>
      change (inn y').1 s = (out x').1 s
      obtain ⟨j, hj⟩ := adj_iff_flip.1 adj
      have hjs : s ≠ j := by
        rintro rfl
        exact hf.2 s ho ⟨(out x').1, by rw [hj]⟩
      rw [hj]
      exact Function.update_of_ne hjs _ _
  unfold ptype
  refine Prod.ext reg ?_
  change decide (IsEvenV (inn y').1) = !(decide (IsEvenV (out x').1))
  by_cases h : IsEvenV (out x').1
  · rw [decide_eq_true h, decide_eq_false (fun h' => par.1 h' h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (par.2 h)]; rfl

lemma secW0 (x y : ι) : 0 ≤ secW Ws inn out x y := D.nonneg _

lemma row_eq (x : ι) : ∑ y, secW Ws inn out x y = wdeg Ws (out x) := by
  classical
  unfold wdeg
  refine Eq.trans ?_ (sum_subset (subset_univ (univ.image inn)) fun p _ hp => ?_)
  · rw [sum_image D.pieces.inn_inj.injOn]; rfl
  · by_contra h
    obtain ⟨_, x', y', _, e⟩ := D.supp _ _ h
    rcases Sym2.eq_iff.1 e with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hp (mem_image.2 ⟨y', mem_univ _, h2.symm⟩)
    · exact D.pieces.inn_ne_out y' x h1.symm

lemma col_eq (y : ι) : ∑ x, secW Ws inn out x y = wdeg Ws (inn y) := by
  classical
  unfold wdeg
  refine Eq.trans ?_ (sum_subset (subset_univ (univ.image out)) fun p _ hp => ?_)
  · rw [sum_image D.pieces.out_inj.injOn]
    refine sum_congr rfl fun x _ => ?_
    unfold secW; rw [Sym2.eq_swap]
  · by_contra h
    obtain ⟨_, x', y', _, e⟩ := D.supp _ _ h
    rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact D.pieces.inn_ne_out y x' h1
    · exact hp (mem_image.2 ⟨x', mem_univ _, h2.symm⟩)

/-! ## The sector matrix -/

lemma sec_row (s : Sec k o) (u : Rows o out lev R s) :
    ∑ v : Cols o inn lev R s, secW Ws inn out u.1 v.1 = 1 := by
  classical
  have h1 : ∑ v : Cols o inn lev R s, secW Ws inn out u.1 v.1 = ∑ y, secW Ws inn out u.1 y := by
    rw [← sum_subtype (univ.filter fun y => lev y = s.1.1 + 1 ∧
      ptype o (inn y) = (s.1.2.1, !s.1.2.2) ∧ ¬ EntrySet R y) (fun y => by simp)
      (fun y => secW Ws inn out u.1 y)]
    refine sum_filter_of_ne fun y _ h => ?_
    obtain ⟨_, en, hl, ht, _⟩ := key D h
    have mem := u.2
    exact ⟨by rw [hl, mem.1], by rw [ht, mem.2.1], en⟩
  rw [h1, row_eq D, D.row, if_neg u.2.2.2]

lemma sec_col (s : Sec k o) (v : Cols o inn lev R s) :
    ∑ u : Rows o out lev R s, secW Ws inn out u.1 v.1 = 1 := by
  classical
  have h1 : ∑ u : Rows o out lev R s, secW Ws inn out u.1 v.1 = ∑ x, secW Ws inn out x v.1 := by
    rw [← sum_subtype (univ.filter fun x => lev x = s.1.1 ∧
      ptype o (out x) = s.1.2 ∧ ¬ ExitSet R x) (fun x => by simp)
      (fun x => secW Ws inn out x v.1)]
    refine sum_filter_of_ne fun x _ h => ?_
    obtain ⟨ex, _, hl, ht, _⟩ := key D h
    have mem := v.2
    refine ⟨add_right_cancel (hl.symm.trans mem.1), ?_, ex⟩
    have := ht.symm.trans mem.2.1
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    exact Prod.ext h1 (Bool.not_inj h2)
  rw [h1, col_eq D, D.col, if_neg v.2.2.2]

/-! ## Admissible states -/

omit D in
open Classical in
def Omega (inn out : ι → Place n) (R : Finset (ι × ι)) (Ws : Sym2 (Place n) → ℝ) :
    Finset (Equiv.Perm ι) :=
  univ.filter fun h => (∀ x y, (x, y) ∈ R → h x = y) ∧
    ∀ x, ¬ ExitSet R x → secW Ws inn out x (h x) ≠ 0

omit D in
lemma mem_Omega {h : Equiv.Perm ι} : h ∈ Omega inn out R Ws ↔
    (∀ x y, (x, y) ∈ R → h x = y) ∧ ∀ x, ¬ ExitSet R x → secW Ws inn out x (h x) ≠ 0 := by
  unfold Omega; simp

lemma exen {w : Equiv.Perm ι} (hw : w ∈ Omega inn out R Ws) (x : ι) :
    ExitSet R x ↔ EntrySet R (w x) := by
  rw [mem_Omega] at hw
  constructor
  · rintro ⟨y, hy⟩
    rw [hw.1 x y hy]; exact ⟨x, hy⟩
  · rintro ⟨x', hx'⟩
    have := w.injective (hw.1 x' _ hx')
    exact this ▸ ⟨_, hx'⟩

lemma levw {w : Equiv.Perm ι} (hw : w ∈ Omega inn out R Ws) (x : ι) : lev (w x) = lev x + 1 := by
  rw [mem_Omega] at hw
  by_cases hx : ExitSet R x
  · obtain ⟨y, hy⟩ := hx
    rw [hw.1 x y hy]; exact (D.R_link x y hy).2
  · exact (key D (hw.2 x hx)).2.2.1

/-- The matching of the sector `s` in the state `w`. -/
lemma colmem {w : Equiv.Perm ι} (hw : w ∈ Omega inn out R Ws) (s : Sec k o)
    (u : Rows o out lev R s) :
    lev (w u.1) = s.1.1 + 1 ∧ ptype o (inn (w u.1)) = (s.1.2.1, !s.1.2.2) ∧
      ¬ EntrySet R (w u.1) := by
  have h := ((mem_Omega.1 hw).2 _ u.2.2.2)
  obtain ⟨_, en, hl, ht, _⟩ := key D h
  exact ⟨by rw [hl, u.2.1], by rw [ht, u.2.2.1], en⟩

lemma rowmem {w : Equiv.Perm ι} (hw : w ∈ Omega inn out R Ws) (s : Sec k o)
    (v : Cols o inn lev R s) :
    lev (w.symm v.1) = s.1.1 ∧ ptype o (out (w.symm v.1)) = s.1.2 ∧ ¬ ExitSet R (w.symm v.1) := by
  have wx : w (w.symm v.1) = v.1 := w.apply_symm_apply _
  have ex : ¬ ExitSet R (w.symm v.1) := fun h => by
    rw [exen D hw, wx] at h; exact v.2.2.2 h
  have h := (mem_Omega.1 hw).2 _ ex
  rw [wx] at h
  obtain ⟨_, _, hl, ht, _⟩ := key D h
  refine ⟨add_right_cancel (hl.symm.trans v.2.1), ?_, ex⟩
  have := ht.symm.trans v.2.2.1
  obtain ⟨h1, h2⟩ := Prod.mk.inj this
  exact Prod.ext h1 (Bool.not_inj h2)

def mat {w : Equiv.Perm ι} (hw : w ∈ Omega inn out R Ws) (s : Sec k o) :
    Rows o out lev R s ≃ Cols o inn lev R s where
  toFun u := ⟨w u.1, colmem D hw s u⟩
  invFun v := ⟨w.symm v.1, rowmem D hw s v⟩
  left_inv u := Subtype.ext (w.symm_apply_apply _)
  right_inv v := Subtype.ext (w.apply_symm_apply _)

lemma mat_supp {w : Equiv.Perm ι} (hw : w ∈ Omega inn out R Ws) (s : Sec k o)
    (u : Rows o out lev R s) : secW Ws inn out u.1 (mat D hw s u).1 ≠ 0 :=
  (mem_Omega.1 hw).2 _ u.2.2.2

/-- The sector of a free row. -/
lemma sec_of {x : ι} (hx : ¬ ExitSet R x) :
    ∃ s : Sec k o, lev x = s.1.1 ∧ ptype o (out x) = s.1.2 ∧ ¬ ExitSet R x := by
  refine ⟨⟨(lev x, ptype o (out x)), fun ho => ?_⟩, rfl, rfl, hx⟩
  change regBit o (out x).1 = false
  rw [ho]; rfl

lemma Omega_nonempty : (Omega inn out R Ws).Nonempty := by
  classical
  have m : ∀ s : Sec k o, ∃ h : Rows o out lev R s ≃ Cols o inn lev R s,
      ∀ u, secW Ws inn out u.1 (h u).1 ≠ 0 := fun s =>
    exists_matching (fun (u : Rows o out lev R s) (v : Cols o inn lev R s) =>
      secW Ws inn out u.1 v.1) (fun _ _ => D.nonneg _)
      (sec_row D s) (sec_col D s)
  choose m hm using m
  choose so hso using fun x (hx : ¬ ExitSet R x) => sec_of D hx
  have Ry : ∀ x, ExitSet R x → ∃ y, (x, y) ∈ R := fun _ h => h
  choose ry hry using Ry
  set f : ι → ι := fun x => if h : ExitSet R x then ry x h else (m (so x h) ⟨x, hso x h⟩).1 with hf
  have fR : ∀ x y, (x, y) ∈ R → f x = y := by
    intro x y hxy
    have h : ExitSet R x := ⟨y, hxy⟩
    simp only [hf, dif_pos h]
    exact D.R_fun x _ _ (hry x h) hxy
  have ffree : ∀ x, ¬ ExitSet R x → secW Ws inn out x (f x) ≠ 0 := by
    intro x h
    simp only [hf, dif_neg h]
    exact hm (so x h) ⟨x, hso x h⟩
  have inj : Function.Injective f := by
    intro a b e
    have enA : ∀ a, EntrySet R (f a) ↔ ExitSet R a := by
      intro a
      constructor
      · intro h
        by_contra hc
        exact (key D (ffree a hc)).2.1 h
      · intro h
        obtain ⟨y, hy⟩ := h
        rw [fR a y hy]; exact ⟨a, hy⟩
    by_cases ha : ExitSet R a
    · have hb : ExitSet R b := (enA b).1 (e ▸ (enA a).2 ha)
      obtain ⟨y, hy⟩ := ha
      obtain ⟨y', hy'⟩ := hb
      rw [fR a y hy, fR b y' hy'] at e
      exact D.R_inj _ _ _ hy (e ▸ hy')
    · have hb : ¬ ExitSet R b := fun h => ha ((enA a).1 (e ▸ (enA b).2 h))
      have ka := key D (ffree a ha)
      have kb := key D (ffree b hb)
      have hs : so a ha = so b hb := by
        have l : lev a = lev b := by
          have h1 := ka.2.2.1
          rw [e, kb.2.2.1] at h1
          exact (add_right_cancel h1).symm
        have t : ptype o (out a) = ptype o (out b) := by
          have h1 := ka.2.2.2.1
          rw [e, kb.2.2.2.1] at h1
          obtain ⟨p, q⟩ := Prod.mk.inj h1
          exact Prod.ext p.symm (Bool.not_inj q).symm
        refine Subtype.ext (Prod.ext ?_ ?_)
        · rw [← (hso a ha).1, ← (hso b hb).1, l]
        · rw [← (hso a ha).2.1, ← (hso b hb).2.1, t]
      have gen : ∀ (s s' : Sec k o) (h : s = s') (p : lev a = s.1.1 ∧ ptype o (out a) = s.1.2 ∧
          ¬ ExitSet R a) (q : lev b = s'.1.1 ∧ ptype o (out b) = s'.1.2 ∧ ¬ ExitSet R b),
          (m s ⟨a, p⟩).1 = (m s' ⟨b, q⟩).1 → a = b := by
        rintro s _ rfl p q h
        exact Subtype.mk.inj ((m s).injective (Subtype.ext h))
      simp only [hf, dif_neg ha, dif_neg hb] at e
      exact gen _ _ hs _ _ e
  set w : Equiv.Perm ι := Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj) with hw
  exact ⟨w, mem_Omega.2 ⟨fR, ffree⟩⟩

end

end Combined.Landmarks
