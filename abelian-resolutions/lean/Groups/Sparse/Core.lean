module

public import Groups.Sparse.Signed
public import Groups.Sparse.Split

/-!
# The sparse table, from a partition of the rows and of the columns

`h : J → Fin m`, `f : X → Fin m` divide the rows and the columns into `m` groups of at most `t` elements, such that each block
contains at most `κ` places of the support. Each group has `κ` formal rows (columns). Three kinds of tables: a group of rows with
its formal rows (values `D`, `-P`), a group of columns with its formal columns (values `P`, `-Q`), the formal rows and
columns (values `Q`).
-/

@[expose] public section

namespace Groups.Lists

open Finset

section Core

variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X] {m κ : ℕ}

/-- The formal names: a group and a number. -/
abbrev Gp (m κ : ℕ) := Fin m × Fin κ

/-- The tables. -/
abbrev Tb (m : ℕ) := Fin m ⊕ (Fin m ⊕ Unit)

/-- The values of the tables. -/
def Ev (h : J → Fin m) (f : X → Fin m) (D : J × X → ℤ) (P : Gp m κ → X → ℤ) (Q : Gp m κ → Gp m κ → ℤ) :
    Tb m → (J ⊕ Gp m κ) × (X ⊕ Gp m κ) → ℤ
  | .inl a, (.inl i, .inl x) => if h i = a then D (i, x) else 0
  | .inl a, (.inr g, .inl x) => if g.1 = a then -P g x else 0
  | .inl _, (_, .inr _) => 0
  | .inr (.inl b), (.inr g, .inl x) => if f x = b then P g x else 0
  | .inr (.inl b), (.inr g, .inr g') => if g'.1 = b then -Q g g' else 0
  | .inr (.inl _), (.inl _, _) => 0
  | .inr (.inr _), (.inr g, .inr g') => Q g g'
  | .inr (.inr _), (.inl _, _) => 0
  | .inr (.inr _), (.inr _, .inl _) => 0

variable (sg : J × X → ℤ) (h : J → Fin m) (f : X → Fin m)

/-- The block `(a, b)` meets the support. -/
def Adj (a b : Fin m) : Prop := ∃ i x, sg (i, x) ≠ 0 ∧ h i = a ∧ f x = b

/-- The column `x` has a place of the support in the group `a`. -/
def Nb (a : Fin m) (x : X) : Prop := ∃ i, sg (i, x) ≠ 0 ∧ h i = a

open scoped Classical in
/-- The rows of the tables. -/
noncomputable def As : Tb m → Finset (J ⊕ Gp m κ)
  | .inl a => (univ.filter fun i => h i = a).disjSum (univ.filter fun g => g.1 = a)
  | .inr (.inl b) => (∅ : Finset J).disjSum (univ.filter fun g => Adj sg h f g.1 b)
  | .inr (.inr _) => (∅ : Finset J).disjSum univ

open scoped Classical in
/-- The columns of the tables. -/
noncomputable def Bs : Tb m → Finset (X ⊕ Gp m κ)
  | .inl a => (univ.filter fun x => Nb sg h a x).disjSum ∅
  | .inr (.inl b) => (univ.filter fun x => f x = b).disjSum (univ.filter fun g => g.1 = b)
  | .inr (.inr _) => (∅ : Finset X).disjSum univ

/-- The signs allowed: those of the support on the real places. -/
def Al (s : ℤ) : (J ⊕ Gp m κ) × (X ⊕ Gp m κ) → Prop
  | (.inl i, .inl x) => sg (i, x) = s
  | _ => True

lemma sum_ite_le {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (c : ι → ℝ) {M : ℝ} {N : ℕ} (hc : ∀ i, c i ≤ M)
    (hM : 0 ≤ M) (hN : (univ.filter p).card ≤ N) : ∑ i, (if p i then c i else 0) ≤ N * M := by
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ M fun i _ => hc i).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) hM

variable {sg h f}

section Values

variable {D : J × X → ℤ} {P : Gp m κ → X → ℤ} {Q : Gp m κ → Gp m κ → ℤ}

/-- The hypotheses on `D`, `P`, `Q`. -/
structure Vals (sg : J × X → ℤ) (h : J → Fin m) (f : X → Fin m) (D : J × X → ℤ) (P : Gp m κ → X → ℤ)
    (Q : Gp m κ → Gp m κ → ℤ) : Prop where
  val : ∀ p, sg p = -1 ∨ sg p = 0 ∨ sg p = 1
  carried : Carried sg D
  zero : ZeroMargins D
  P1 : ∀ g x, P g x = -1 ∨ P g x = 0 ∨ P g x = 1
  Psum : ∀ a x, ∑ ν, P (a, ν) x = ∑ i, if h i = a then D (i, x) else 0
  Prow : ∀ g, ∑ x, P g x = 0
  Pnb : ∀ g x, P g x ≠ 0 → Nb sg h g.1 x
  Q1 : ∀ g g', Q g g' = -1 ∨ Q g g' = 0 ∨ Q g g' = 1
  Qsum : ∀ g b, ∑ ν, Q g (b, ν) = ∑ x, if f x = b then P g x else 0
  Qcol : ∀ g', ∑ g, Q g g' = 0
  Qad : ∀ g g', Q g g' ≠ 0 → Adj sg h f g.1 g'.1

lemma sum_group (F : Gp m κ → ℤ) (a : Fin m) : ∑ g : Gp m κ, (if g.1 = a then F g else 0) = ∑ ν, F (a, ν) := by
  rw [Fintype.sum_prod_type, sum_eq_single a (fun b _ hb => sum_eq_zero fun ν _ => if_neg hb) (fun h => absurd (mem_univ _) h)]
  exact sum_congr rfl fun ν _ => if_pos rfl

lemma sum_fibres {T : Type} [Fintype T] (k : T → Fin m) (F : T → ℤ) : ∑ a, ∑ t, (if k t = a then F t else 0) = ∑ t, F t := by
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by rw [sum_ite_eq]; exact if_pos (mem_univ _)

lemma Vals.margins (V : Vals sg h f D P Q) (t : Tb m) : ZeroMargins (Ev h f D P Q t) := by
  rcases t with a | b | u
  · constructor
    · rintro (i | g) <;> rw [Fintype.sum_sum_type] <;> simp only [Ev, sum_const_zero, add_zero]
      · split_ifs
        exacts [V.zero.1 i, sum_const_zero]
      · split_ifs
        · rw [sum_neg_distrib, V.Prow, neg_zero]
        · exact sum_const_zero
    · rintro (x | g) <;> rw [Fintype.sum_sum_type] <;> simp only [Ev, sum_const_zero, add_zero]
      rw [sum_group (fun g => -P g x) a, sum_neg_distrib, V.Psum]
      ring
  · constructor
    · rintro (i | g) <;> rw [Fintype.sum_sum_type] <;> simp only [Ev, sum_const_zero, add_zero]
      rw [sum_group (fun g' => -Q g g') b, sum_neg_distrib, V.Qsum]
      ring
    · rintro (x | g') <;> rw [Fintype.sum_sum_type] <;> simp only [Ev, sum_const_zero, zero_add]
      · split_ifs
        · rw [Fintype.sum_prod_type, sum_congr rfl fun a _ => V.Psum a x, sum_fibres h fun i => D (i, x)]
          exact V.zero.2 x
        · exact sum_const_zero
      · split_ifs
        · rw [sum_neg_distrib, V.Qcol, neg_zero]
        · exact sum_const_zero
  · constructor
    · rintro (i | g) <;> rw [Fintype.sum_sum_type] <;> simp only [Ev, sum_const_zero, zero_add]
      rw [Fintype.sum_prod_type, sum_congr rfl fun b _ => V.Qsum g b, sum_fibres f fun x => P g x]
      exact V.Prow g
    · rintro (x | g') <;> rw [Fintype.sum_sum_type] <;> simp only [Ev, sum_const_zero, zero_add]
      exact V.Qcol g'

lemma neg_cases {z : ℤ} (h : z = -1 ∨ z = 0 ∨ z = 1) : -z = -1 ∨ -z = 0 ∨ -z = 1 := by omega

lemma Vals.allowed (V : Vals sg h f D P Q) (t : Tb m) (p) :
    Ev h f D P Q t p = 0 ∨ (Ev h f D P Q t p = 1 ∧ Al sg 1 p) ∨ (Ev h f D P Q t p = -1 ∧ Al sg (-1) p) := by
  have three : ∀ z : ℤ, ∀ q : (J ⊕ Gp m κ) × (X ⊕ Gp m κ), Al sg 1 q → Al sg (-1) q → (z = -1 ∨ z = 0 ∨ z = 1) →
      z = 0 ∨ (z = 1 ∧ Al sg 1 q) ∨ (z = -1 ∧ Al sg (-1) q) := by
    intro z q h1 h2 h
    rcases h with h | h | h
    exacts [Or.inr (Or.inr ⟨h, h2⟩), Or.inl h, Or.inr (Or.inl ⟨h, h1⟩)]
  have it : ∀ (c : Prop) [Decidable c] (z : ℤ), (z = -1 ∨ z = 0 ∨ z = 1) →
      ((if c then z else 0) = -1 ∨ (if c then z else 0) = 0 ∨ (if c then z else 0) = 1) := by
    intro c _ z h
    split_ifs
    exacts [h, Or.inr (Or.inl rfl)]
  rcases t with a | b | u <;> obtain ⟨i | g, x | g'⟩ := p
  · by_cases hi : h i = a
    · have e : Ev h f D P Q (.inl a) (.inl i, .inl x) = D (i, x) := if_pos hi
      rw [e]
      rcases V.carried (i, x) with h0 | h0
      · exact Or.inl h0
      · rw [h0]
        rcases V.val (i, x) with h1 | h1 | h1
        exacts [Or.inr (Or.inr ⟨h1, h1⟩), Or.inl h1, Or.inr (Or.inl ⟨h1, h1⟩)]
    · exact Or.inl (if_neg hi)
  · exact Or.inl rfl
  · exact three _ _ trivial trivial (it _ _ (neg_cases (V.P1 g x)))
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact three _ _ trivial trivial (it _ _ (V.P1 g x))
  · exact three _ _ trivial trivial (it _ _ (neg_cases (V.Q1 g g')))
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact three _ _ trivial trivial (V.Q1 g g')

open scoped Classical in
lemma Vals.support (V : Vals sg h f D P Q) (t : Tb m) (p) (hp : Ev h f D P Q t p ≠ 0) :
    p.1 ∈ As (κ := κ) sg h f t ∧ p.2 ∈ Bs (κ := κ) sg h f t := by
  have ne : ∀ (c : Prop) [Decidable c] (z : ℤ), (if c then z else 0) ≠ 0 → c ∧ z ≠ 0 := by
    intro c _ z h
    split_ifs at h with hc
    exacts [⟨hc, h⟩, absurd rfl h]
  rcases t with a | b | u <;> obtain ⟨i | g, x | g'⟩ := p
  · obtain ⟨h1, h2⟩ := ne _ _ hp
    refine ⟨inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1⟩), inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, i, ?_, h1⟩)⟩
    rcases V.carried (i, x) with h3 | h3
    exacts [absurd h3 h2, h3 ▸ h2]
  · exact absurd rfl hp
  · obtain ⟨h1, h2⟩ := ne _ _ hp
    exact ⟨inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1⟩),
      inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1 ▸ V.Pnb g x (neg_ne_zero.1 h2)⟩)⟩
  · exact absurd rfl hp
  · exact absurd rfl hp
  · exact absurd rfl hp
  · obtain ⟨h1, h2⟩ := ne _ _ hp
    obtain ⟨i, h3, h4⟩ := V.Pnb g x h2
    exact ⟨inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, i, x, h3, h4, h1⟩), inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1⟩)⟩
  · obtain ⟨h1, h2⟩ := ne _ _ hp
    exact ⟨inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1 ▸ V.Qad g g' (neg_ne_zero.1 h2)⟩),
      inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1⟩)⟩
  · exact absurd rfl hp
  · exact absurd rfl hp
  · exact absurd rfl hp
  · exact ⟨inr_mem_disjSum.2 (mem_univ _), inr_mem_disjSum.2 (mem_univ _)⟩

/-- The sum of the tables is `D`. -/
lemma sum_Ev : (fun p => ∑ t, Ev h f D P Q t p) = ext D := by
  funext p
  have un : ∀ F : Unit → ℤ, ∑ u, F u = F () := fun F => by simp
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, un]
  obtain ⟨i | g, x | g'⟩ := p <;> simp only [Ev, sum_const_zero, add_zero, zero_add, sum_ite_eq, mem_univ, if_true] <;>
    simp [ext]

/-- At each place at most two values are different from zero, and they are opposite. -/
lemma cross_Ev (p) (t t' : Tb m) (ht : t ≠ t') :
    (Ev h f D P Q t p = 1 → Ev h f D P Q t' p ≠ 1) ∧ (Ev h f D P Q t p = -1 → Ev h f D P Q t' p ≠ -1) := by
  rcases t with a | b | u <;> rcases t' with a' | b' | u' <;> obtain ⟨i | g, x | g'⟩ := p <;> simp only [Ev] <;>
    (try split_ifs) <;> (try subst_vars) <;> first
      | exact absurd rfl ht
      | exact ⟨fun h1 h2 => by omega, fun h1 h2 => by omega⟩

end Values

/-! ## The sizes of the tables -/

/-- The bounds for the partition. -/
structure Part (sg : J × X → ℤ) (h : J → Fin m) (f : X → Fin m) (t σ κ : ℕ) : Prop where
  hh : ∀ a, (univ.filter fun i => h i = a).card ≤ t
  hf : ∀ b, (univ.filter fun x => f x = b).card ≤ t
  row : ∀ i, (univ.filter fun x => sg (i, x) ≠ 0).card ≤ σ
  col : ∀ x, (univ.filter fun i => sg (i, x) ≠ 0).card ≤ σ
  block : ∀ a b, (univ.filter fun p : J × X => sg p ≠ 0 ∧ h p.1 = a ∧ f p.2 = b).card ≤ κ
  t1 : 1 ≤ t
  κ1 : 1 ≤ κ

variable {t σ : ℕ}

section Sizes

open scoped Classical

lemma Part.nb_cols (p : Part sg h f t σ κ) (a : Fin m) : (univ.filter fun x => Nb sg h a x).card ≤ t * σ := by
  have : (univ.filter fun x => Nb sg h a x) ⊆ (univ.filter fun i => h i = a).biUnion fun i => univ.filter fun x => sg (i, x) ≠ 0 := by
    intro x hx
    obtain ⟨i, h1, h2⟩ := (mem_filter.1 hx).2
    exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩⟩
  exact (card_le_card this).trans ((card_biUnion_le_card_mul _ _ σ fun i _ => p.row i).trans (Nat.mul_le_mul_right _ (p.hh a)))

lemma Part.nb_groups (p : Part sg h f t σ κ) (x : X) : (univ.filter fun a => Nb sg h a x).card ≤ σ := by
  have : (univ.filter fun a => Nb sg h a x) ⊆ (univ.filter fun i => sg (i, x) ≠ 0).image h := by
    intro a ha
    obtain ⟨i, h1, h2⟩ := (mem_filter.1 ha).2
    exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩
  exact (card_le_card this).trans (card_image_le.trans (p.col x))

lemma Part.adj_rows (p : Part sg h f t σ κ) (b : Fin m) : (univ.filter fun a => Adj sg h f a b).card ≤ t * σ := by
  have : (univ.filter fun a => Adj sg h f a b) ⊆ (univ.filter fun x => f x = b).biUnion fun x =>
      (univ.filter fun i => sg (i, x) ≠ 0).image h := by
    intro a ha
    obtain ⟨i, x, h1, h2, h3⟩ := (mem_filter.1 ha).2
    exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, h3⟩, mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩⟩
  exact (card_le_card this).trans ((card_biUnion_le_card_mul _ _ σ fun x _ => card_image_le.trans (p.col x)).trans
    (Nat.mul_le_mul_right _ (p.hf b)))

lemma Part.adj_cols (p : Part sg h f t σ κ) (a : Fin m) : (univ.filter fun b => Adj sg h f a b).card ≤ t * σ := by
  have : (univ.filter fun b => Adj sg h f a b) ⊆ (univ.filter fun i => h i = a).biUnion fun i =>
      (univ.filter fun x => sg (i, x) ≠ 0).image f := by
    intro b hb
    obtain ⟨i, x, h1, h2, h3⟩ := (mem_filter.1 hb).2
    exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, h2⟩, mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, h1⟩, h3⟩⟩
  exact (card_le_card this).trans ((card_biUnion_le_card_mul _ _ σ fun i _ => card_image_le.trans (p.row i)).trans
    (Nat.mul_le_mul_right _ (p.hh a)))

lemma card_group (a : Fin m) : (univ.filter fun g : Gp m κ => g.1 = a).card = κ := by
  have : (univ.filter fun g : Gp m κ => g.1 = a) = ({a} : Finset (Fin m)) ×ˢ univ := by
    ext ⟨b, ν⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
  rw [this, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]

lemma card_adj (p : Part sg h f t σ κ) (b : Fin m) : (univ.filter fun g : Gp m κ => Adj sg h f g.1 b).card ≤ t * σ * κ := by
  have : (univ.filter fun g : Gp m κ => Adj sg h f g.1 b) ⊆ (univ.filter fun a => Adj sg h f a b) ×ˢ univ := fun g hg =>
    mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2⟩, mem_univ _⟩
  refine (card_le_card this).trans ?_
  rw [card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (p.adj_rows b)

/-- The number of formal names is `m κ`. -/
lemma card_Gp : (univ : Finset (Gp m κ)).card = m * κ := by
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma Part.As1 (p : Part sg h f t σ κ) (a : Fin m) : (As (κ := κ) sg h f (.inl a)).card ≤ t + κ := by
  unfold As
  rw [card_disjSum, card_group]
  exact Nat.add_le_add_right (p.hh a) _

lemma Part.Bs1 (p : Part sg h f t σ κ) (a : Fin m) : (Bs (κ := κ) sg h f (.inl a)).card ≤ t * σ := by
  unfold Bs
  rw [card_disjSum, card_empty, add_zero]
  exact p.nb_cols a

lemma Part.As2 (p : Part sg h f t σ κ) (b : Fin m) : (As (κ := κ) sg h f (.inr (.inl b))).card ≤ t * σ * κ := by
  unfold As
  rw [card_disjSum, card_empty, zero_add]
  exact card_adj p b

lemma Part.Bs2 (p : Part sg h f t σ κ) (b : Fin m) : (Bs (κ := κ) sg h f (.inr (.inl b))).card ≤ t + κ := by
  unfold Bs
  rw [card_disjSum, card_group]
  exact Nat.add_le_add_right (p.hf b) _

lemma As3 (u : Unit) : (As (κ := κ) sg h f (.inr (.inr u))).card = m * κ := by
  unfold As
  rw [card_disjSum, card_empty, zero_add, card_Gp]

lemma Bs3 (u : Unit) : (Bs (κ := κ) sg h f (.inr (.inr u))).card = m * κ := by
  unfold Bs
  rw [card_disjSum, card_empty, zero_add, card_Gp]

end Sizes

/-! ## The values `P` and `Q` -/

open scoped Classical in
lemma exists_vals (p : Part sg h f t σ κ) (val : ∀ q, sg q = -1 ∨ sg q = 0 ∨ sg q = 1) {D : J × X → ℤ} (hD : Carried sg D)
    (hz : ZeroMargins D) : ∃ (P : Gp m κ → X → ℤ) (Q : Gp m κ → Gp m κ → ℤ), Vals sg h f D P Q := by
  have D1 : ∀ q, |D q| ≤ if sg q ≠ 0 then 1 else 0 := by
    intro q
    rcases hD q with h0 | h0 <;> rw [h0]
    · split_ifs <;> norm_num
    · rcases val q with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  have ex : ∀ a, _ := fun a => distribute κ p.κ1 (fun x => ∑ i, if h i = a then D (i, x) else 0)
    (fun x => by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ i ∈ (univ : Finset J), |if h i = a then D (i, x) else 0| ≤ if sg (i, x) ≠ 0 ∧ h i = a then 1 else 0 := by
        intro i _
        by_cases h2 : h i = a
        · simpa [h2] using D1 (i, x)
        · simp [h2]
      refine (sum_le_sum h1).trans ?_
      rw [sum_boole]
      refine Nat.cast_le.2 (le_trans ?_ (p.block a (f x)))
      exact card_le_card_of_injOn (fun i => (i, x))
        (fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2, rfl⟩)
        (fun i _ i' _ e => congrArg Prod.fst e))
    (by
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      split_ifs
      exacts [hz.1 i, sum_const_zero])
  choose P0 a1 a2 a3 a4 using ex
  let P : Gp m κ → X → ℤ := fun g => P0 g.1 g.2
  have Pnb : ∀ g x, P g x ≠ 0 → Nb sg h g.1 x := by
    intro g x hx
    by_contra hn
    refine a4 g.1 g.2 x hx (sum_eq_zero fun i _ => ?_)
    split_ifs with h1
    · rcases hD (i, x) with h2 | h2
      · exact h2
      · by_contra h3
        exact hn ⟨i, h2 ▸ h3, h1⟩
    · rfl
  have Pval : ∀ g x, |P g x| ≤ 1 := fun g x => by
    rcases a1 g.1 g.2 x with h1 | h1 | h1 <;> change |P0 g.1 g.2 x| ≤ 1 <;> rw [h1] <;> norm_num
  have ey : ∀ b, _ := fun b => distribute κ p.κ1 (fun g : Gp m κ => ∑ x, if f x = b then P g x else 0)
    (fun g => by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ x ∈ (univ : Finset X), |if f x = b then P g x else 0| ≤ if Nb sg h g.1 x ∧ f x = b then 1 else 0 := by
        intro x _
        by_cases h2 : f x = b
        · by_cases h3 : Nb sg h g.1 x
          · simpa [h2, h3] using Pval g x
          · have : P g x = 0 := by_contra fun h4 => h3 (Pnb g x h4)
            simp [this, h3]
        · simp [h2]
      refine (sum_le_sum h1).trans ?_
      rw [sum_boole]
      refine Nat.cast_le.2 (le_trans ?_ (p.block g.1 b))
      refine le_trans (card_le_card fun x hx => ?_) (card_image_le (f := Prod.snd))
      obtain ⟨-, ⟨i, h2, h3⟩, h4⟩ := mem_filter.1 hx
      exact mem_image.2 ⟨(i, x), mem_filter.2 ⟨mem_univ _, h2, h3, h4⟩, rfl⟩)
    (by
      rw [sum_comm]
      refine sum_eq_zero fun x _ => ?_
      split_ifs
      · rw [Fintype.sum_prod_type, sum_congr rfl fun a _ => a2 a x, sum_fibres h fun i => D (i, x)]
        exact hz.2 x
      · exact sum_const_zero)
  choose Q0 b1 b2 b3 b4 using ey
  refine ⟨P, fun g g' => Q0 g'.1 g'.2 g, val, hD, hz, fun g x => a1 _ _ _, fun a x => a2 a x, fun g => a3 _ _, Pnb,
    fun g g' => b1 _ _ _, fun g b => b2 b g, fun g' => b3 _ _, fun g g' hq => ?_⟩
  by_contra hn
  refine b4 g'.1 g'.2 g hq (sum_eq_zero fun x _ => ?_)
  split_ifs with h1
  · by_contra h2
    obtain ⟨i, h3, h4⟩ := Pnb g x h2
    exact hn ⟨i, x, h3, h4, h1⟩
  · rfl

open scoped Classical in
/-- **The sparse table, from a partition.** -/
theorem sparse_core (dl : DenseLists) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (J X : Type) [Fintype J] [Fintype X] [DecidableEq J]
    [DecidableEq X] (m κ t σ Z : ℕ) (sg : J × X → ℤ) (h : J → Fin m) (f : X → Fin m) (μ : ℝ), Part sg h f t σ κ →
    (∀ q, sg q = -1 ∨ sg q = 0 ∨ sg q = 1) → 1 ≤ μ → Z = (t + κ) * (t * σ + 1) * κ + m * κ → Real.log (4 * Z) ≤ μ →
    ∃ L : Lst J X, (∀ D, Carried sg D → ZeroMargins D → L.Makes D (fun _ => True) fun _ => True) ∧
      L.Sg (fun p => sg p = 1) (fun p => sg p = -1) ∧
      L.Bd C (fun _ => C) (fun _ => C * (Z * μ)) (fun _ => C * (Z * μ)) (C * (Z * μ)) (C * (m * κ * Z * μ ^ 2)) := by
  obtain ⟨C, C0, hC⟩ := signed dl
  refine ⟨3 * C, by positivity, ?_⟩
  intro J X _ _ _ _ m κ t σ Z sg h f μ p val hμ hZ hlog
  have t1 := p.t1
  have κ1 := p.κ1
  -- the products which occur
  set q := t + κ with hq
  set w := t * σ with hw
  have z0 : q * (w + 1) ≤ q * (w + 1) * κ := Nat.le_mul_of_pos_right _ κ1
  have z1 : q * (w + 1) = q * w + q := by ring
  have z2 : w ≤ q * w := Nat.le_mul_of_pos_left _ (by omega)
  have z3 : q * (w + 1) * κ = q * (w * κ) + q * κ := by ring
  have z4 : w * κ ≤ q * (w * κ) := Nat.le_mul_of_pos_left _ (by omega)
  have z5 : σ * q ≤ q * w := by
    calc σ * q = q * σ := Nat.mul_comm _ _
      _ ≤ q * w := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ t1)
  have Zw : w ≤ Z := by omega
  have Zq : q ≤ Z := by omega
  have Zqw : w * q ≤ Z := by rw [Nat.mul_comm]; omega
  have Zwκ : w * κ ≤ Z := by omega
  have Zσ : σ * q ≤ Z := by omega
  have Zm : m * κ ≤ Z := by omega
  have Z1 : 1 ≤ Z := by omega
  have Zqwκ : q * (w * κ) ≤ Z := by omega
  clear_value q w
  -- the sizes
  have sA : ∀ τ, (As (κ := κ) sg h f τ).card ≤ Z := by
    rintro (a | b | u)
    exacts [(p.As1 a).trans (hq ▸ Zq), (p.As2 b).trans (hw ▸ Zwκ), (As3 u).le.trans Zm]
  have sB : ∀ τ, (Bs (κ := κ) sg h f τ).card ≤ Z := by
    rintro (a | b | u)
    exacts [(p.Bs1 a).trans (hw ▸ Zw), (p.Bs2 b).trans (hq ▸ Zq), (Bs3 u).le.trans Zm]
  have lg : ∀ z : ℕ, z ≤ Z → Real.log (4 * z) ≤ μ := by
    intro z hz
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · rw [h0]; simp; linarith
    · refine (Real.log_le_log (by positivity) ?_).trans hlog
      have : (z : ℝ) ≤ Z := by exact_mod_cast hz
      linarith
  have ex : ∀ τ, _ := fun τ => hC (J ⊕ Gp m κ) (X ⊕ Gp m κ) (As sg h f τ) (Bs sg h f τ) (Al sg 1) (Al sg (-1)) μ hμ
    (lg _ (sA τ)) (lg _ (sB τ))
  choose L g1 g2 g3 using ex
  have μ0 : 0 ≤ μ := by linarith
  have Cμ : 0 ≤ C * μ := by positivity
  have mz : ∀ {a b : ℕ}, a ≤ b → C * (a * μ) ≤ C * (b * μ) := fun {a b} hab =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) μ0) C0
  have pz : ∀ z : ℕ, 0 ≤ C * (z * μ) := fun z => by positivity
  refine ⟨(Lst.glue L).assoc, ?_, ?_, ?_⟩
  · intro D hD hz
    obtain ⟨P, Q, V⟩ := exists_vals p val hD hz
    have m1 := Lst.glue_makes L (fun τ => g1 τ (Ev h f D P Q τ) (V.allowed τ) (V.support τ) (V.margins τ))
      fun q τ τ' ht => cross_Ev q τ τ' ht
    rw [sum_Ev] at m1
    obtain ⟨S, hS, hc, hs, -⟩ := Lst.assoc_makes _ m1
    exact ⟨S, hS, hc, hs, fun _ _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩
  · intro r hr i x
    have s := Lst.assoc_sg _ (Lst.glue_sg L g2) r hr i x
    exact ⟨fun hp => by obtain ⟨τ, -, -, h3⟩ := s.1 hp; exact h3, fun hp => by obtain ⟨τ, -, -, h3⟩ := s.2 hp; exact h3⟩
  · -- in how many tables a row or a column occurs
    have rA : ∀ r : J ⊕ Gp m κ, (univ.filter fun a : Fin m => r ∈ As (κ := κ) sg h f (.inl a)).card ≤ 1 := by
      rintro (i | g)
      · refine card_le_one.2 fun a ha b hb => ?_
        have h1 := (mem_filter.1 (inl_mem_disjSum.1 (mem_filter.1 ha).2)).2
        have h2 := (mem_filter.1 (inl_mem_disjSum.1 (mem_filter.1 hb).2)).2
        exact h1.symm.trans h2
      · refine card_le_one.2 fun a ha b hb => ?_
        have h1 := (mem_filter.1 (inr_mem_disjSum.1 (mem_filter.1 ha).2)).2
        have h2 := (mem_filter.1 (inr_mem_disjSum.1 (mem_filter.1 hb).2)).2
        exact h1.symm.trans h2
    have rB : ∀ r : J ⊕ Gp m κ, (univ.filter fun b : Fin m => r ∈ As (κ := κ) sg h f (.inr (.inl b))).card ≤ w := by
      rintro (i | g)
      · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun b _ hb => ?_)).le.trans (Nat.zero_le _)
        exact notMem_empty _ (inl_mem_disjSum.1 hb)
      · rw [hw]
        refine le_trans (card_le_card fun b hb => ?_) (p.adj_cols g.1)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (inr_mem_disjSum.1 (mem_filter.1 hb).2)).2⟩
    have cA : ∀ s : X ⊕ Gp m κ, (univ.filter fun a : Fin m => s ∈ Bs (κ := κ) sg h f (.inl a)).card ≤ σ := by
      rintro (x | g)
      · refine le_trans (card_le_card fun b hb => ?_) (p.nb_groups x)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (inl_mem_disjSum.1 (mem_filter.1 hb).2)).2⟩
      · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun b _ hb => ?_)).le.trans (Nat.zero_le _)
        exact notMem_empty _ (inr_mem_disjSum.1 hb)
    have cB : ∀ s : X ⊕ Gp m κ, (univ.filter fun b : Fin m => s ∈ Bs (κ := κ) sg h f (.inr (.inl b))).card ≤ 1 := by
      rintro (x | g)
      · refine card_le_one.2 fun a ha b hb => ?_
        have h1 := (mem_filter.1 (inl_mem_disjSum.1 (mem_filter.1 ha).2)).2
        have h2 := (mem_filter.1 (inl_mem_disjSum.1 (mem_filter.1 hb).2)).2
        exact h1.symm.trans h2
      · refine card_le_one.2 fun a ha b hb => ?_
        have h1 := (mem_filter.1 (inr_mem_disjSum.1 (mem_filter.1 ha).2)).2
        have h2 := (mem_filter.1 (inr_mem_disjSum.1 (mem_filter.1 hb).2)).2
        exact h1.symm.trans h2
    have un : ∀ F : Unit → ℝ, ∑ u, F u = F () := fun F => by simp
    have Z1' : (1 : ℝ) ≤ Z := by exact_mod_cast Z1
    have each : ∀ τ, (L τ).Bd C (fun p => if p.1 ∈ As sg h f τ ∧ p.2 ∈ Bs sg h f τ then C else 0)
        (fun r => if r ∈ As sg h f τ then C * ((Bs (κ := κ) sg h f τ).card * μ) else 0)
        (fun s => if s ∈ Bs sg h f τ then C * ((As (κ := κ) sg h f τ).card * μ) else 0) (3 * C * (Z * μ))
        (C * ((As (κ := κ) sg h f τ).card * (Bs (κ := κ) sg h f τ).card * μ ^ 2)) := fun τ =>
      (g3 τ).bd.mono le_rfl (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (by
        have h1 : ((As (κ := κ) sg h f τ).card : ℝ) ≤ Z := by exact_mod_cast sA τ
        have h2 : ((Bs (κ := κ) sg h f τ).card : ℝ) ≤ Z := by exact_mod_cast sB τ
        have h3 := mul_le_mul_of_nonneg_left (show ((As (κ := κ) sg h f τ).card : ℝ) + (Bs (κ := κ) sg h f τ).card + 1 ≤ 3 * Z by
          linarith) Cμ
        linarith) le_rfl
    have gb := (Lst.glue_bd L C0 each).mono (υ' := fun _ => 3 * C) (ρ' := fun _ => 3 * C * (Z * μ))
      (χ' := fun _ => 3 * C * (Z * μ)) (N' := 3 * C * (m * κ * Z * μ ^ 2)) (show C ≤ 3 * C by linarith)
      (fun q => by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, un]
        have h1 := sum_ite_le (fun a : Fin m => q.1 ∈ As (κ := κ) sg h f (.inl a) ∧ q.2 ∈ Bs (κ := κ) sg h f (.inl a))
          (fun _ => C) (fun _ => le_rfl) C0 (N := 1)
          ((card_le_card fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.1⟩).trans (rA q.1))
        have h2 := sum_ite_le (fun b : Fin m => q.1 ∈ As (κ := κ) sg h f (.inr (.inl b)) ∧ q.2 ∈ Bs (κ := κ) sg h f (.inr (.inl b)))
          (fun _ => C) (fun _ => le_rfl) C0 (N := 1)
          ((card_le_card fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.2⟩).trans (cB q.2))
        have h3 : (if q.1 ∈ As (κ := κ) sg h f (.inr (.inr ())) ∧ q.2 ∈ Bs (κ := κ) sg h f (.inr (.inr ())) then C else 0) ≤ C := by
          split_ifs <;> linarith
        push_cast at h1 h2
        linarith)
      (fun r => by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, un]
        have h1 := sum_ite_le (fun a : Fin m => r ∈ As (κ := κ) sg h f (.inl a))
          (fun a => C * ((Bs (κ := κ) sg h f (.inl a)).card * μ)) (M := C * (w * μ)) (fun a => mz (hw ▸ p.Bs1 a)) (pz _) (rA r)
        have h2 := sum_ite_le (fun b : Fin m => r ∈ As (κ := κ) sg h f (.inr (.inl b)))
          (fun b => C * ((Bs (κ := κ) sg h f (.inr (.inl b))).card * μ)) (M := C * (q * μ)) (fun b => mz (hq ▸ p.Bs2 b)) (pz _) (rB r)
        have h3 : (if r ∈ As (κ := κ) sg h f (.inr (.inr ())) then C * ((Bs (κ := κ) sg h f (.inr (.inr ()))).card * μ) else 0) ≤
            C * (Z * μ) := by
          split_ifs
          exacts [mz (sB _), pz _]
        have h4 := mz Zw
        have h5 := mz Zqw
        push_cast at h1 h2 h5
        have e : (w : ℝ) * (C * (q * μ)) = C * (w * q * μ) := by ring
        rw [e] at h2
        linarith)
      (fun s => by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, un]
        have h1 := sum_ite_le (fun a : Fin m => s ∈ Bs (κ := κ) sg h f (.inl a))
          (fun a => C * ((As (κ := κ) sg h f (.inl a)).card * μ)) (M := C * (q * μ)) (fun a => mz (hq ▸ p.As1 a)) (pz _) (cA s)
        have h2 := sum_ite_le (fun b : Fin m => s ∈ Bs (κ := κ) sg h f (.inr (.inl b)))
          (fun b => C * ((As (κ := κ) sg h f (.inr (.inl b))).card * μ)) (M := C * ((w * κ : ℕ) * μ))
          (fun b => mz (hw ▸ p.As2 b)) (pz _) (cB s)
        have h3 : (if s ∈ Bs (κ := κ) sg h f (.inr (.inr ())) then C * ((As (κ := κ) sg h f (.inr (.inr ()))).card * μ) else 0) ≤
            C * (Z * μ) := by
          split_ifs
          exacts [mz (sA _), pz _]
        have h4 := mz Zwκ
        have h5 := mz Zσ
        push_cast at h1 h2 h4 h5
        have e : (σ : ℝ) * (C * (q * μ)) = C * (σ * q * μ) := by ring
        rw [e] at h1
        linarith)
      le_rfl
      (by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, un]
        have Cμ2 : 0 ≤ C * μ ^ 2 := by positivity
        have pr : ∀ {a b z : ℕ}, a * b ≤ z → C * ((a : ℝ) * b * μ ^ 2) ≤ C * μ ^ 2 * z := by
          intro a b z hz
          have : ((a : ℝ) * b) ≤ z := by exact_mod_cast hz
          have := mul_le_mul_of_nonneg_left this Cμ2
          linarith
        have h1 : ∑ a : Fin m, C * (((As (κ := κ) sg h f (.inl a)).card : ℝ) * (Bs (κ := κ) sg h f (.inl a)).card * μ ^ 2) ≤
            m * (C * μ ^ 2 * Z) := by
          refine (sum_le_card_nsmul _ _ _ fun a _ => pr (z := Z) ((Nat.mul_le_mul (p.As1 a) (p.Bs1 a)).trans ?_)).trans_eq ?_
          · rw [← hq, ← hw]; omega
          · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2 : ∑ b : Fin m, C * (((As (κ := κ) sg h f (.inr (.inl b))).card : ℝ) *
            (Bs (κ := κ) sg h f (.inr (.inl b))).card * μ ^ 2) ≤ m * (C * μ ^ 2 * Z) := by
          refine (sum_le_card_nsmul _ _ _ fun b _ => pr (z := Z) ((Nat.mul_le_mul (p.As2 b) (p.Bs2 b)).trans ?_)).trans_eq ?_
          · rw [← hq, ← hw, Nat.mul_comm]; exact Zqwκ
          · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h3 := pr (a := (As (κ := κ) sg h f (.inr (.inr ()))).card) (b := (Bs (κ := κ) sg h f (.inr (.inr ()))).card)
          (z := m * κ * Z) (by rw [As3, Bs3]; exact Nat.mul_le_mul_left _ Zm)
        have h4 : (m : ℝ) * (C * μ ^ 2 * Z) ≤ C * μ ^ 2 * (m * κ * Z) := by
          have κ1' : (1 : ℝ) ≤ κ := by exact_mod_cast κ1
          have h5 : (m : ℝ) * Z ≤ m * Z * κ := le_mul_of_one_le_right (by positivity) κ1'
          have := mul_le_mul_of_nonneg_left h5 Cμ2
          linarith
        push_cast at h3
        linarith)
    exact Lst.assoc_bd _ gb le_rfl (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl

end Core

end Groups.Lists
