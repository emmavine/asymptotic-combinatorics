module

public import Resolutions.Steps
public import Groups.Paths.Cells

/-!
# The points of the exchanges

For each pair `l`: the six given points `x, u, a, y, v, d`, the common point `λ_l` and the inner points `z, p₁, …, p₅`. The random
choices are one element for each block of a decomposition into minimal zero-sum blocks (`Groups.PathsProof.Cyc`), and the `z_l`.
-/

@[expose] public section

namespace Resolutions.Exch

open Finset
open Groups.PathsProof (Cyc Om)
open scoped Classical

variable {W : Type} [AddCommGroup W]

/-- The indices of the points: given, common, inner. -/
abbrev J := Fin 6 ⊕ (Unit ⊕ Fin 6)

abbrev Gv (i : Fin 6) : J := .inl i
abbrev Lm : J := .inr (.inl ())
abbrev Nn (t : Fin 6) : J := .inr (.inr t)

/-- The sign of `z` in the inner points. -/
def sg (t : Fin 6) : Bool := ![true, false, true, false, true, false] t

/-- The other part of the inner points; `g = (x, u, a, y, v, d)`. -/
def RR (g : Fin 6 → W) (lam : W) (t : Fin 6) : W :=
  ![0, -g 1, g 1 - g 5, -g 1 + g 5 - g 2, g 1 - g 5 + g 2 - lam, -g 4] t

def inn (g : Fin 6 → W) (lam z : W) (t : Fin 6) : W := (if sg t then z else -z) + RR g lam t

section Data

variable {k : ℕ} (g : Fin k × Fin 6 → W)

/-- The differences `x_l - y_l`. -/
def ze (l : Fin k) : W := g (l, 0) - g (l, 3)

variable (Z : Cyc (ze g) univ)

def lam (ω : Om W k) (l : Fin k) : W := ω (.inl (Z.rep l)) + Z.off l

/-- All the points. -/
def PP (ω : Om W k) (q : Fin k × J) : W :=
  match q.2 with
  | .inl i => g (q.1, i)
  | .inr (.inl _) => lam g Z ω q.1
  | .inr (.inr t) => inn (fun i => g (q.1, i)) (lam g Z ω q.1) (ω (.inr q.1)) t

/-- The common point of the next pair instead of the own one. -/
def nx (q : Fin k × J) : Fin k × J := if q.2 = Lm then (Z.nxt q.1, Lm) else q

/-! The blocks: `{e_l} ∪ I` and `{f_l} ∪ O`. -/

def SL (j : Fin 4) : Finset J := ![{Gv 0, Gv 1, Gv 2}, {Nn 1, Gv 5, Nn 2}, {Nn 3, Lm, Nn 4}, {Nn 5, Nn 0, Gv 4}] j
def SR (j : Fin 4) : Finset J := ![{Gv 3, Gv 4, Gv 5}, {Nn 0, Gv 1, Nn 1}, {Nn 2, Gv 2, Nn 3}, {Nn 4, Lm, Nn 5}] j

variable [DecidableEq W]

def BL (ω : Om W k) (p : Fin k × Fin 4) : Finset W := (SL p.2).image fun i => PP g Z ω (p.1, i)
def BR (ω : Om W k) (p : Fin k × Fin 4) : Finset W := (SR p.2).image fun i => PP g Z ω (nx g Z (p.1, i))

def II (ω : Om W k) : Finset (Finset W) := univ.image fun p : Fin k × Fin 3 => BL g Z ω (p.1, p.2.succ)
def OO (ω : Om W k) : Finset (Finset W) := univ.image fun p : Fin k × Fin 3 => BR g Z ω (p.1, p.2.succ)

end Data

/-! ## Realisation -/

section Realise

variable [DecidableEq W]

/-- The degrees of a family of blocks with different points. -/
theorem deg_blocks {k : ℕ} {P : Fin k × J → W} (inj : Function.Injective P) {S : Fin 4 → Finset J} {r : J}
    (dis : ∀ j j' : Fin 4, ∀ i, i ∈ S j → i ∈ S j' → j = j') (ne : ∀ j, ∃ i, i ∈ S j) (cov : univ.biUnion S = univ.erase r) (v : W) :
    deg (univ.image fun p : Fin k × Fin 4 => (S p.2).image fun i => P (p.1, i)) v + ∑ l, (if v = P (l, r) then 1 else 0) =
      ∑ q, if v = P q then 1 else 0 := by
  have Binj : Function.Injective fun p : Fin k × Fin 4 => (S p.2).image fun i => P (p.1, i) := by
    intro p p' h
    obtain ⟨i, hi⟩ := ne p.2
    have h1 : P (p.1, i) ∈ (S p'.2).image fun i => P (p'.1, i) := by
      rw [← show (S p.2).image (fun i => P (p.1, i)) = (S p'.2).image (fun i => P (p'.1, i)) from h]
      exact mem_image_of_mem (fun i => P (p.1, i)) hi
    obtain ⟨i', hi', e⟩ := mem_image.1 h1
    have e := Prod.ext_iff.1 (inj e)
    have e1 : p'.1 = p.1 := e.1
    have e2 : i' = i := e.2
    exact Prod.ext e1.symm (dis _ _ i hi (e2 ▸ hi'))
  have one : ∀ (l : Fin k) (T : Finset J), (if v ∈ T.image (fun i => P (l, i)) then 1 else 0) =
      ∑ i ∈ T, if v = P (l, i) then 1 else 0 := by
    intro l T
    split_ifs with h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      rw [sum_eq_single_of_mem i hi, if_pos rfl]
      intro i' _ ne
      exact if_neg fun e => ne (Prod.ext_iff.1 (inj e)).2.symm
    · refine (sum_eq_zero fun i hi => if_neg fun e => h ?_).symm
      rw [e]; exact mem_image_of_mem (fun i => P (l, i)) hi
  have h1 : deg (univ.image fun p : Fin k × Fin 4 => (S p.2).image fun i => P (p.1, i)) v =
      ∑ l, ∑ i ∈ univ.erase r, if v = P (l, i) then 1 else 0 := by
    unfold deg
    rw [card_filter, sum_image fun p _ p' _ h => Binj h, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun l _ => ?_
    rw [← cov, sum_biUnion]
    · exact sum_congr rfl fun j _ => one l (S j)
    · intro j _ j' _ ne'
      exact disjoint_left.2 fun i h h' => ne' (dis j j' i h h')
  rw [h1, ← sum_add_distrib, ← univ_product_univ, sum_product]
  exact sum_congr rfl fun l _ => sum_erase_add _ _ (mem_univ r)

variable {k : ℕ} {g : Fin k × Fin 6 → W} (Z : Cyc (ze g) univ)

theorem nx_inj : Function.Injective (nx g Z) := by
  rintro ⟨l, i⟩ ⟨l', i'⟩ h
  unfold nx at h
  split_ifs at h with h1 h2 h2
  · have := Z.nxt_inj l (mem_univ _) l' (mem_univ _) (Prod.ext_iff.1 h).1
    exact Prod.ext this (h1.trans h2.symm)
  · exact absurd (Prod.ext_iff.1 h).2.symm h2
  · exact absurd (Prod.ext_iff.1 h).2 h1
  · exact h

theorem nx_ne {l : Fin k} {i : J} (h : i ≠ Lm) : nx g Z (l, i) = (l, i) := if_neg h

theorem SL_dis : ∀ j j' : Fin 4, ∀ i, i ∈ SL j → i ∈ SL j' → j = j' := by decide
theorem SR_dis : ∀ j j' : Fin 4, ∀ i, i ∈ SR j → i ∈ SR j' → j = j' := by decide
theorem OI_dec : ∀ j j' : Fin 3, ¬∀ i, i ∈ SR j.succ → i ≠ Lm → i ∈ SL j'.succ := by decide
theorem SL_ne : ∀ j, ∃ i, i ∈ SL j := by decide
theorem SR_ne : ∀ j, ∃ i, i ∈ SR j := by decide
theorem SL_cov : univ.biUnion SL = univ.erase (Gv 3) := by ext i; revert i; decide
theorem SR_cov : univ.biUnion SR = univ.erase (Gv 0) := by ext i; revert i; decide

variable {ω : Om W k} (inj : Function.Injective (PP g Z ω))

theorem mem_BL {l l' : Fin k} {i : J} {j : Fin 4} (inj : Function.Injective (PP g Z ω)) (h : PP g Z ω (l, i) ∈ BL g Z ω (l', j)) :
    i ∈ SL j := by
  obtain ⟨i', hi', e⟩ := mem_image.1 h
  have := (Prod.ext_iff.1 (inj e)).2
  simp only at this
  exact this ▸ hi'

theorem mem_BR {l l' : Fin k} {i : J} {j : Fin 4} (inj : Function.Injective (PP g Z ω)) (ne : i ≠ Lm)
    (h : PP g Z ω (l, i) ∈ BR g Z ω (l', j)) : i ∈ SR j := by
  obtain ⟨i', hi', e⟩ := mem_image.1 h
  rw [← nx_ne Z ne] at e
  have := (Prod.ext_iff.1 (nx_inj Z (inj e))).2
  simp only at this
  exact this ▸ hi'

theorem in_BL {l : Fin k} {i : J} {j : Fin 4} (h : i ∈ SL j) : PP g Z ω (l, i) ∈ BL g Z ω (l, j) :=
  mem_image_of_mem (fun i => PP g Z ω (l, i)) h

theorem in_BR {l : Fin k} {i : J} {j : Fin 4} (ne : i ≠ Lm) (h : i ∈ SR j) : PP g Z ω (l, i) ∈ BR g Z ω (l, j) := by
  have := mem_image_of_mem (fun i => PP g Z ω (nx g Z (l, i))) h
  simp only [nx_ne Z ne] at this
  exact this

theorem union_split {k : ℕ} (B : Fin k × Fin 4 → Finset W) (e : Fin k → Finset W) (h : ∀ l, B (l, 0) = e l) :
    univ.image e ∪ (univ.image fun p : Fin k × Fin 3 => B (p.1, p.2.succ)) = univ.image B := by
  ext t
  simp only [mem_union, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨l, h1⟩ | ⟨l, j, h1⟩)
    · exact ⟨l, 0, (h l).trans h1⟩
    · exact ⟨l, j.succ, h1⟩
  · rintro ⟨l, j, h1⟩
    refine Fin.cases (fun h1 => .inl ⟨l, (h l).symm.trans h1⟩) (fun j h1 => .inr ⟨l, j, h1⟩) j h1

theorem sum_le_one {P : Fin k × J → W} (inj : Function.Injective P) (v : W) : ∑ q, (if v = P q then 1 else 0) ≤ 1 := by
  rw [← card_filter]
  exact card_le_one.2 fun q hq q' hq' => inj ((mem_filter.1 hq).2.symm.trans (mem_filter.1 hq').2)

theorem realises {E : Finset (Finset W)} (inj : Function.Injective (PP g Z ω)) (inE : OO g Z ω ∪ II g Z ω ⊆ E)
    {x y : Fin k → W} {e f : Fin k → Finset W} (hx : ∀ l, x l = g (l, 0)) (hy : ∀ l, y l = g (l, 3))
    (he : ∀ l, e l = {g (l, 0), g (l, 1), g (l, 2)}) (hf : ∀ l, f l = {g (l, 3), g (l, 4), g (l, 5)}) :
    Realises x y e f E (OO g Z ω) (II g Z ω) := by
  have e0 : ∀ l, BL g Z ω (l, 0) = e l := by
    intro l
    rw [he]
    simp [BL, SL, PP, image_insert]
  have f0 : ∀ l, BR g Z ω (l, 0) = f l := by
    intro l
    rw [hf]
    simp [BR, SR, PP, image_insert, nx]
  have uL := union_split (BL g Z ω) e e0
  have uR := union_split (BR g Z ω) f f0
  have dL : ∀ v, deg (univ.image e ∪ II g Z ω) v + ∑ l, (if v = y l then 1 else 0) = ∑ q, if v = PP g Z ω q then 1 else 0 := by
    intro v
    unfold II
    rw [uL]
    have := deg_blocks inj (S := SL) (r := Gv 3) SL_dis SL_ne SL_cov v
    simp only [hy]
    exact this
  have dR : ∀ v, deg (univ.image f ∪ OO g Z ω) v + ∑ l, (if v = x l then 1 else 0) = ∑ q, if v = PP g Z ω q then 1 else 0 := by
    intro v
    unfold OO
    rw [uR]
    have := deg_blocks (P := fun q => PP g Z ω (nx g Z q)) (fun q q' h => nx_inj Z (inj h)) (S := SR) (r := Gv 0) SR_dis SR_ne SR_cov v
    simp only [hx]
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · exact Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (nx_inj Z))) fun q => if v = PP g Z ω q then 1 else 0
  refine ⟨inE, ?_, fun l => ⟨?_, ?_⟩, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · refine disjoint_left.2 fun t h h' => ?_
    obtain ⟨⟨l, j⟩, -, rfl⟩ := mem_image.1 h
    obtain ⟨⟨l', j'⟩, -, h2⟩ := mem_image.1 h'
    have q : ∀ i, i ∈ SR j.succ → i ≠ Lm → i ∈ SL j'.succ := fun i hi ne =>
      mem_BL Z inj (by rw [show BL g Z ω (l', j'.succ) = _ from h2]; exact in_BR Z ne hi)
    exact OI_dec j j' q
  · rw [← e0]
    intro h
    rcases mem_union.1 h with h | h <;> obtain ⟨⟨l', j⟩, -, h2⟩ := mem_image.1 h
    · have q : ∀ i, i ∈ SR j.succ → i ≠ Lm → i ∈ SL 0 := fun i hi ne =>
        mem_BL Z inj (by rw [← show BR g Z ω (l', j.succ) = _ from h2]; exact in_BR Z ne hi)
      revert q; clear h h2; revert j; decide
    · have q : ∀ i, i ∈ SL j.succ → i ∈ SL 0 := fun i hi =>
        mem_BL Z inj (by rw [← show BL g Z ω (l', j.succ) = _ from h2]; exact in_BL Z hi)
      revert q; clear h h2; revert j; decide
  · rw [← f0]
    intro h
    rcases mem_union.1 h with h | h <;> obtain ⟨⟨l', j⟩, -, h2⟩ := mem_image.1 h
    · have q : ∀ i, i ∈ SR j.succ → i ≠ Lm → i ∈ SR 0 := fun i hi ne =>
        mem_BR Z inj ne (by rw [← show BR g Z ω (l', j.succ) = _ from h2]; exact in_BR Z ne hi)
      revert q; clear h h2; revert j; decide
    · have q : ∀ i, i ∈ SL j.succ → i ≠ Lm → i ∈ SR 0 := fun i hi ne =>
        mem_BR Z inj ne (by rw [← show BL g Z ω (l', j.succ) = _ from h2]; exact in_BL Z hi)
      revert q; clear h h2; revert j; decide
  · have := dL v
    have := sum_le_one inj v
    omega
  · have := dR v
    have := sum_le_one inj v
    omega
  · have h1 := dL v
    have h2 := dR v
    have h3 : (deg (univ.image e ∪ II g Z ω) v : ℤ) + ∑ l, (if v = y l then 1 else 0) =
        deg (univ.image f ∪ OO g Z ω) v + ∑ l, (if v = x l then 1 else 0) := by exact_mod_cast h1.trans h2.symm
    rw [sum_sub_distrib]
    linarith

end Realise

/-! ## Coincidences of inner points -/

theorem RR_lt {g : Fin 6 → W} (inj : Function.Injective g) (e0 : g 0 + g 1 + g 2 = 0) (f0 : g 3 + g 4 + g 5 = 0) {t t' : Fin 6}
    (lt : t < t') (h : sg t = sg t' ∨ (∀ w : W, w + w = 0) ∧ ∀ i, g i ≠ 0) : ∃ c, ∀ lam, RR g lam t = RR g lam t' → lam = c := by
  have no : ∀ {i j : Fin 6}, i ≠ j → g i ≠ g j := fun ne h => ne (inj h)
  have same : sg t = sg t' → ∃ c, ∀ lam, RR g lam t = RR g lam t' → lam = c := by
    intro h
    fin_cases t <;> fin_cases t' <;> first
      | exact absurd lt (by decide)
      | exact absurd h (by decide)
      | skip
    · refine ⟨0, fun lam q => absurd ?_ (no (show (1 : Fin 6) ≠ 5 by decide))⟩
      have q : 0 = g 1 - g 5 := q
      exact (sub_eq_zero.1 q.symm)
    · refine ⟨g 1 - g 5 + g 2, fun lam q => ?_⟩
      have q : 0 = g 1 - g 5 + g 2 - lam := q
      exact (sub_eq_zero.1 q.symm).symm
    · refine ⟨0, fun lam q => absurd ?_ (no (show (2 : Fin 6) ≠ 5 by decide))⟩
      have q : -g 1 = -g 1 + g 5 - g 2 := q
      have : g 5 - g 2 = 0 := by
        have h1 : g 5 - g 2 = (-g 1 + g 5 - g 2) - -g 1 := by abel
        rw [h1, ← q, sub_self]
      exact (sub_eq_zero.1 this).symm
    · refine ⟨0, fun lam q => absurd ?_ (no (show (1 : Fin 6) ≠ 4 by decide))⟩
      have q : -g 1 = -g 4 := q
      exact neg_injective q
    · refine ⟨g 2, fun lam q => ?_⟩
      have q : g 1 - g 5 = g 1 - g 5 + g 2 - lam := q
      have : g 2 - lam = 0 := by
        have h1 : g 2 - lam = (g 1 - g 5 + g 2 - lam) - (g 1 - g 5) := by abel
        rw [h1, ← q, sub_self]
      exact (sub_eq_zero.1 this).symm
    · refine ⟨0, fun lam q => absurd ?_ (no (show (0 : Fin 6) ≠ 3 by decide))⟩
      have q : -g 1 + g 5 - g 2 = -g 4 := q
      have : g 0 - g 3 = 0 := by
        have h1 : g 0 - g 3 = (g 0 + g 1 + g 2) - (g 3 + g 4 + g 5) + ((-g 1 + g 5 - g 2) - -g 4) := by abel
        rw [h1, e0, f0, q]; abel
      exact sub_eq_zero.1 this
  rcases h with h | ⟨two, nz⟩
  · exact same h
  by_cases h : sg t = sg t'
  · exact same h
  have ng : ∀ w : W, -w = w := fun w => neg_eq_of_add_eq_zero_left (two w)
  have sb : ∀ w w' : W, w - w' = w + w' := fun w w' => by rw [sub_eq_add_neg, ng]
  have x0 : g 0 = g 1 + g 2 := by
    rw [← ng (g 0)]; exact neg_eq_of_add_eq_zero_right (by rw [← add_assoc]; exact e0)
  have y0 : g 3 = g 4 + g 5 := by
    rw [← ng (g 3)]; exact neg_eq_of_add_eq_zero_right (by rw [← add_assoc]; exact f0)
  fin_cases t <;> fin_cases t' <;> first
    | exact absurd lt (by decide)
    | exact absurd rfl h
    | skip
  · refine ⟨0, fun lam q => absurd ?_ (nz 1)⟩
    have q : 0 = -g 1 := q
    rw [ng] at q; exact q.symm
  · refine ⟨0, fun lam q => absurd ?_ (no (show (0 : Fin 6) ≠ 5 by decide))⟩
    have q : 0 = -g 1 + g 5 - g 2 := q
    have : g 5 - (g 1 + g 2) = 0 := by rw [q]; abel
    rw [x0]; exact (sub_eq_zero.1 this).symm
  · refine ⟨0, fun lam q => absurd ?_ (nz 4)⟩
    have q : 0 = -g 4 := q
    rw [ng] at q; exact q.symm
  · refine ⟨0, fun lam q => absurd ?_ (nz 5)⟩
    have q : -g 1 = g 1 - g 5 := q
    have h1 : g 5 = (g 1 + g 1) + (-g 1 - (g 1 - g 5)) := by abel
    rw [h1, q, sub_self, two, add_zero]
  · refine ⟨g 1 + g 1 - g 5 + g 2, fun lam q => ?_⟩
    have q : -g 1 = g 1 - g 5 + g 2 - lam := q
    have h1 : lam = (g 1 + g 1 - g 5 + g 2) + (-g 1 - (g 1 - g 5 + g 2 - lam)) := by abel
    rw [q, sub_self, add_zero] at h1; exact h1
  · refine ⟨0, fun lam q => absurd ?_ (nz 2)⟩
    have q : g 1 - g 5 = -g 1 + g 5 - g 2 := q
    have h1 : g 2 = (g 5 + g 5) - (g 1 + g 1) + ((g 1 - g 5) - (-g 1 + g 5 - g 2)) := by abel
    rw [h1, q, sub_self, two, two]; simp
  · refine ⟨0, fun lam q => absurd ?_ (no (show (1 : Fin 6) ≠ 3 by decide))⟩
    have q : g 1 - g 5 = -g 4 := q
    have h1 : g 1 = g 5 - g 4 + ((g 1 - g 5) - -g 4) := by abel
    rw [q, sub_self, add_zero, sb, add_comm] at h1
    rw [y0]; exact h1
  · refine ⟨g 1 + g 1 - g 5 - g 5 + g 2 + g 2, fun lam q => ?_⟩
    have q : -g 1 + g 5 - g 2 = g 1 - g 5 + g 2 - lam := q
    have h1 : lam = (g 1 + g 1 - g 5 - g 5 + g 2 + g 2) + ((-g 1 + g 5 - g 2) - (g 1 - g 5 + g 2 - lam)) := by abel
    rw [q, sub_self, add_zero] at h1; exact h1
  · refine ⟨g 1 - g 5 + g 2 + g 4, fun lam q => ?_⟩
    have q : g 1 - g 5 + g 2 - lam = -g 4 := q
    have h1 : lam = (g 1 - g 5 + g 2 + g 4) - ((g 1 - g 5 + g 2 - lam) - -g 4) := by abel
    rw [q, sub_self, sub_zero] at h1; exact h1

theorem RR_eq {g : Fin 6 → W} (inj : Function.Injective g) (e0 : g 0 + g 1 + g 2 = 0) (f0 : g 3 + g 4 + g 5 = 0) {t t' : Fin 6}
    (ne : t ≠ t') (h : sg t = sg t' ∨ (∀ w : W, w + w = 0) ∧ ∀ i, g i ≠ 0) : ∃ c, ∀ lam, RR g lam t = RR g lam t' → lam = c := by
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact RR_lt inj e0 f0 lt h
  · obtain ⟨c, hc⟩ := RR_lt inj e0 f0 lt (h.imp Eq.symm id)
    exact ⟨c, fun lam q => hc lam q.symm⟩

end Resolutions.Exch
