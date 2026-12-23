module

public import RuskeySavage.Basic.Regions

@[expose] public section

/-!
# A quadratic label on the cube (used to realize the levels theorem)

The coordinates of the cube are indexed by `J = (F × RowX) ⊕ (F × RowY)`, with `F = 𝔽₂³`. A *row* of type
`X` is a surjective map `RowY → F`. The label `lam : Q_n → F` is quadratic: flipping the coordinate
`(v, x)` adds `v + RX c x`, flipping `(v, y)` adds `v + RY c y`, and the second derivative between `(v, x)`
and `(v', y)` is `x y`.

* In each row, for each `g ∈ F`, exactly one coordinate adds `g`.
* `conn`: two vertices with the same label and the same parity are joined by steps that add `δ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Realize

open Finset SimpleGraph RuskeySavage Combined

/-- The group of labels. -/
abbrev F := ZMod 2 × ZMod 2 × ZMod 2

lemma F_self (x : F) : x + x = 0 := by revert x; decide

lemma F_cancel (x y : F) : x + (x + y) = y := by rw [← add_assoc, F_self, zero_add]

lemma F_eq_of_add {x y : F} (h : x + y = 0) : x = y := by
  have := F_cancel x y
  rw [h, add_zero] at this
  exact this

lemma F_id₁ : ∀ z g δ : F, g + z = δ + (z + (g + δ)) := by decide
lemma F_id₂ : ∀ g g' δ : F, g + g' + (g' + δ) + (g + δ) = 0 := by decide
lemma F_id₃ : ∀ z g δ : F, z + g + 0 = z + δ + (g + δ) := by decide
lemma F_id₄ : ∀ a δ z : F, a = δ + (z + (a + δ + z)) := by decide
lemma F_id₅ : ∀ g g' δ : F, g + g' + δ = g → g' = δ := by decide
lemma F_id₆ : ∀ g g' δ : F, g + g' + δ = g' → g = δ := by decide

/-- Rows of type `Y`. -/
abbrev RowY := F × Fin 4

/-- Rows of type `X`: surjective maps `RowY → F`. -/
abbrev RowX := {φ : RowY → F // Function.Surjective φ}

/-- Indices of the coordinates. -/
abbrev J := (F × RowX) ⊕ (F × RowY)

/-- There is an `X` row with prescribed values at three distinct `Y` rows. -/
lemma exists_row {r₁ r₂ r₃ : RowY} (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃) (a₁ a₂ a₃ : F) :
    ∃ x : RowX, x.1 r₁ = a₁ ∧ x.1 r₂ = a₂ ∧ x.1 r₃ = a₃ := by
  obtain ⟨t, h1, h2, h3⟩ : ∃ t : Fin 4, t ≠ r₁.2 ∧ t ≠ r₂.2 ∧ t ≠ r₃.2 := by
    have : ∀ a b c : Fin 4, ∃ t : Fin 4, t ≠ a ∧ t ≠ b ∧ t ≠ c := by decide
    exact this _ _ _
  let φ : RowY → F := fun r => if r = r₁ then a₁ else if r = r₂ then a₂ else if r = r₃ then a₃ else
    if r.2 = t then r.1 else 0
  refine ⟨⟨φ, fun g => ⟨(g, t), ?_⟩⟩, by simp [φ], by simp [φ, h₁₂.symm], by
    simp [φ, h₁₃.symm, h₂₃.symm]⟩
  have e1 : ((g, t) : RowY) ≠ r₁ := fun h => h1 (by rw [← h])
  have e2 : ((g, t) : RowY) ≠ r₂ := fun h => h2 (by rw [← h])
  have e3 : ((g, t) : RowY) ≠ r₃ := fun h => h3 (by rw [← h])
  simp only [φ, if_neg e1, if_neg e2, if_neg e3, if_true]

lemma exists_ne_row (r : RowY) : ∃ r₂ r₃ : RowY, r ≠ r₂ ∧ r ≠ r₃ ∧ r₂ ≠ r₃ := by
  have : ∀ a : Fin 4, ∃ b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide
  obtain ⟨b, c, h1, h2, h3⟩ := this r.2
  exact ⟨(0, b), (0, c), fun h => h1 (by rw [h]), fun h => h2 (by rw [h]),
    fun h => h3 (congrArg Prod.snd h)⟩

lemma exists_third {r r' : RowY} : ∃ r₃ : RowY, r ≠ r₃ ∧ r' ≠ r₃ := by
  have : ∀ a b : Fin 4, ∃ c : Fin 4, a ≠ c ∧ b ≠ c := by decide
  obtain ⟨c, h1, h2⟩ := this r.2 r'.2
  exact ⟨(0, c), fun h => h1 (by rw [h]), fun h => h2 (by rw [h])⟩

section Lin

variable {n : ℕ}

lemma fl_xor (i : Fin n) (c : V n) (k : Fin n) : fl i c k = xor (c k) (decide (k = i)) := by
  by_cases h : k = i
  · subst h; rw [fl, flip_apply_self]; simp
  · rw [fl, flip_apply_ne h]; simp [h]

lemma fl_comm' (i j : Fin n) (c : V n) : fl i (fl j c) = fl j (fl i c) := by
  funext k
  simp only [fl_xor]
  cases c k <;> cases decide (k = i) <;> cases decide (k = j) <;> rfl

lemma fl_fl (i : Fin n) (c : V n) : fl i (fl i c) = c := RuskeySavage.flip_flip i c

/-- The linear form with weights `w`. -/
def lin (w : Fin n → F) (c : V n) : F := ∑ j, if c j then w j else 0

lemma lin_fl (w : Fin n → F) (c : V n) (i : Fin n) : lin w (fl i c) = lin w c + w i := by
  unfold lin
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => if c j then w j else 0)
    (mem_univ i)]
  have h1 : ∑ j ∈ univ.erase i, (if fl i c j then w j else 0) =
      ∑ j ∈ univ.erase i, if c j then w j else 0 :=
    sum_congr rfl fun j hj => by rw [fl, flip_apply_ne (ne_of_mem_erase hj)]
  have h2 : (if fl i c i then w i else 0) = (if c i then w i else 0) + w i := by
    rw [fl, flip_apply_self]
    cases c i <;> simp [F_self]
  rw [h1, h2]; abel

lemma lin_add (w w' : Fin n → F) (c : V n) : lin (fun j => w j + w' j) c = lin w c + lin w' c := by
  unfold lin
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

end Lin

variable {n : ℕ} (ix : J ≃ Fin n)

/-- `RX c x = ∑_{y} ρ_y(c) x(y)`. -/
def RX (c : V n) (x : RowX) : F := lin (fun j => Sum.elim (fun _ => 0) (fun p => x.1 p.2) (ix.symm j)) c

/-- `RY c y = ∑_{(v, x)} c_{(v,x)} x(y)`. -/
def RY (c : V n) (y : RowY) : F := lin (fun j => Sum.elim (fun p => p.2.1 y) (fun _ => 0) (ix.symm j)) c

/-- The label. -/
def lam (c : V n) : F := lin (fun j => Sum.elim Prod.fst Prod.fst (ix.symm j)) c +
  lin (fun j => Sum.elim (fun p => RX ix c p.2) (fun _ => 0) (ix.symm j)) c

/-- Flip the coordinate `(v, x)`. -/
abbrev fX (v : F) (x : RowX) (c : V n) : V n := fl (ix (Sum.inl (v, x))) c

/-- Flip the coordinate `(v, y)`. -/
abbrev fY (v : F) (y : RowY) (c : V n) : V n := fl (ix (Sum.inr (v, y))) c

@[simp] lemma RX_fX (v : F) (x x' : RowX) (c : V n) : RX ix (fX ix v x c) x' = RX ix c x' := by
  unfold RX; rw [lin_fl]; simp

@[simp] lemma RX_fY (v : F) (y : RowY) (x : RowX) (c : V n) :
    RX ix (fY ix v y c) x = RX ix c x + x.1 y := by
  unfold RX; rw [lin_fl]; simp

@[simp] lemma RY_fY (v : F) (y y' : RowY) (c : V n) : RY ix (fY ix v y c) y' = RY ix c y' := by
  unfold RY; rw [lin_fl]; simp

@[simp] lemma RY_fX (v : F) (x : RowX) (y : RowY) (c : V n) :
    RY ix (fX ix v x c) y = RY ix c y + x.1 y := by
  unfold RY; rw [lin_fl]; simp

lemma lam_fX (v : F) (x : RowX) (c : V n) :
    lam ix (fX ix v x c) = lam ix c + (v + RX ix c x) := by
  unfold lam
  simp only [RX_fX]
  rw [lin_fl, lin_fl]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl]
  abel

lemma lam_fY (v : F) (y : RowY) (c : V n) :
    lam ix (fY ix v y c) = lam ix c + (v + RY ix c y) := by
  unfold lam
  simp only [RX_fY]
  have h : (fun j => Sum.elim (fun p : F × RowX => RX ix c p.2 + p.2.1 y) (fun _ => (0 : F))
      (ix.symm j)) = fun j => Sum.elim (fun p : F × RowX => RX ix c p.2) (fun _ => 0) (ix.symm j) +
        Sum.elim (fun p : F × RowX => p.2.1 y) (fun _ => 0) (ix.symm j) := by
    funext j; cases ix.symm j <;> simp
  rw [h, lin_add, lin_fl, lin_fl, lin_fl]
  simp only [Equiv.symm_apply_apply, Sum.elim_inr, add_zero]
  unfold RY
  abel

/-- A `δ`-step: flip a coordinate that adds `δ` to the label. -/
def Mv (δ : F) (u v : V n) : Prop := ∃ j, v = fl j u ∧ lam ix v = lam ix u + δ

/-- The `δ`-step in the row `x`. -/
lemma mv_X (δ : F) (x : RowX) (u : V n) : Mv ix δ u (fX ix (δ + RX ix u x) x u) :=
  ⟨_, rfl, by rw [lam_fX, add_assoc, F_self, add_zero]⟩

/-- The `δ`-step in the row `y`. -/
lemma mv_Y (δ : F) (y : RowY) (u : V n) : Mv ix δ u (fY ix (δ + RY ix u y) y u) :=
  ⟨_, rfl, by rw [lam_fY, add_assoc, F_self, add_zero]⟩

/-- Connected by `δ`-steps. -/
def Cn (δ : F) : V n → V n → Prop := Relation.EqvGen (Mv ix δ)

variable {ix}

lemma Cn.tr {δ : F} {u v w : V n} (h : Cn ix δ u v) (h' : Cn ix δ v w) : Cn ix δ u w :=
  Relation.EqvGen.trans _ _ _ h h'

lemma Mv.cn {δ : F} {u v : V n} (h : Mv ix δ u v) : Cn ix δ u v := Relation.EqvGen.rel _ _ h

lemma mv_X' {δ : F} {x : RowX} {u : V n} {v : F} (h : v = δ + RX ix u x) : Mv ix δ u (fX ix v x u) := by
  subst h; exact mv_X ix δ x u

lemma mv_Y' {δ : F} {y : RowY} {u : V n} {v : F} (h : v = δ + RY ix u y) : Mv ix δ u (fY ix v y u) := by
  subst h; exact mv_Y ix δ y u

/-- Two `Y` coordinates in different rows with the same derivative `g`. -/
lemma pair_move (δ g : F) {r r' : RowY} (hr : r ≠ r') (u : V n) :
    Cn ix δ u (fY ix (g + RY ix u r) r (fY ix (g + RY ix u r') r' u)) := by
  obtain ⟨r₃, h3, h3'⟩ := exists_third (r := r) (r' := r')
  obtain ⟨x, hx, hx', -⟩ := exists_row hr h3 h3' (g + δ) (g + δ) 0
  set vx := δ + RX ix u x with hvx
  have m1 := mv_X ix δ x u
  have m2 : Mv ix δ (fX ix vx x u) (fY ix (g + RY ix u r') r' (fX ix vx x u)) :=
    mv_Y' (by rw [RY_fX, hx']; exact F_id₁ _ _ _)
  have m3 : Mv ix δ (fY ix (g + RY ix u r') r' (fX ix vx x u))
      (fY ix (g + RY ix u r) r (fY ix (g + RY ix u r') r' (fX ix vx x u))) :=
    mv_Y' (by rw [RY_fY, RY_fX, hx]; exact F_id₁ _ _ _)
  have m4 : Mv ix δ (fY ix (g + RY ix u r) r (fY ix (g + RY ix u r') r' (fX ix vx x u)))
      (fX ix vx x (fY ix (g + RY ix u r) r (fY ix (g + RY ix u r') r' (fX ix vx x u)))) :=
    mv_X' (by
      rw [RX_fY, RX_fY, RX_fX, hx, hx', hvx, add_assoc (RX ix u x), F_self, add_zero])
  have e : fX ix vx x (fY ix (g + RY ix u r) r (fY ix (g + RY ix u r') r' (fX ix vx x u))) =
      fY ix (g + RY ix u r) r (fY ix (g + RY ix u r') r' u) := by
    simp only [fX, fY]
    rw [fl_comm' (ix (Sum.inl (vx, x))), fl_comm' (ix (Sum.inl (vx, x))), fl_fl]
  rw [e] at m4
  exact ((m1.cn.tr m2.cn).tr m3.cn).tr m4.cn

/-- Three `Y` coordinates in different rows, with derivatives `g, g', g + g' + δ`. -/
lemma triple_move (δ g g' : F) {r r₂ r₃ : RowY} (h₁₂ : r ≠ r₂) (h₁₃ : r ≠ r₃) (h₂₃ : r₂ ≠ r₃)
    (u : V n) : Cn ix δ u (fY ix (g + RY ix u r) r (fY ix (g' + RY ix u r₂) r₂
      (fY ix (g + g' + δ + RY ix u r₃) r₃ u))) := by
  obtain ⟨x, hx, hx₂, hx₃⟩ := exists_row h₁₂ h₁₃ h₂₃ (g + δ) (g' + δ) (g + g')
  set vx := δ + RX ix u x with hvx
  have m1 := mv_X ix δ x u
  have m2 : Mv ix δ (fX ix vx x u) (fY ix (g + g' + δ + RY ix u r₃) r₃ (fX ix vx x u)) :=
    mv_Y' (by rw [RY_fX, hx₃]; abel_nf)
  have m3 : Mv ix δ (fY ix (g + g' + δ + RY ix u r₃) r₃ (fX ix vx x u)) (fY ix (g' + RY ix u r₂) r₂
      (fY ix (g + g' + δ + RY ix u r₃) r₃ (fX ix vx x u))) :=
    mv_Y' (by rw [RY_fY, RY_fX, hx₂]; exact F_id₁ _ _ _)
  have m4 : Mv ix δ (fY ix (g' + RY ix u r₂) r₂ (fY ix (g + g' + δ + RY ix u r₃) r₃ (fX ix vx x u)))
      (fY ix (g + RY ix u r) r (fY ix (g' + RY ix u r₂) r₂
        (fY ix (g + g' + δ + RY ix u r₃) r₃ (fX ix vx x u)))) :=
    mv_Y' (by rw [RY_fY, RY_fY, RY_fX, hx]; exact F_id₁ _ _ _)
  have m5 : Mv ix δ (fY ix (g + RY ix u r) r (fY ix (g' + RY ix u r₂) r₂
        (fY ix (g + g' + δ + RY ix u r₃) r₃ (fX ix vx x u))))
      (fX ix vx x (fY ix (g + RY ix u r) r (fY ix (g' + RY ix u r₂) r₂
        (fY ix (g + g' + δ + RY ix u r₃) r₃ (fX ix vx x u))))) :=
    mv_X' (by
      rw [RX_fY, RX_fY, RX_fY, RX_fX, hx, hx₂, hx₃, hvx]
      rw [add_assoc (RX ix u x), add_assoc (RX ix u x), F_id₂, add_zero])
  have e : fX ix vx x (fY ix (g + RY ix u r) r (fY ix (g' + RY ix u r₂) r₂
        (fY ix (g + g' + δ + RY ix u r₃) r₃ (fX ix vx x u)))) =
      fY ix (g + RY ix u r) r (fY ix (g' + RY ix u r₂) r₂
        (fY ix (g + g' + δ + RY ix u r₃) r₃ u)) := by
    simp only [fX, fY]
    rw [fl_comm' (ix (Sum.inl (vx, x))), fl_comm' (ix (Sum.inl (vx, x))),
      fl_comm' (ix (Sum.inl (vx, x))), fl_fl]
  rw [e] at m5
  exact (((m1.cn.tr m2.cn).tr m3.cn).tr m4.cn).tr m5.cn

/-- The same move, brought back into a single row. -/
lemma row_move (δ g g' : F) (r : RowY) (u : V n) :
    Cn ix δ u (fY ix (g + RY ix u r) r (fY ix (g' + RY ix u r) r
      (fY ix (g + g' + δ + RY ix u r) r u))) := by
  obtain ⟨r₂, r₃, h₁₂, h₁₃, h₂₃⟩ := exists_ne_row r
  have t := triple_move (ix := ix) δ g g' h₁₂ h₁₃ h₂₃ u
  set u₁ := fY ix (g + RY ix u r) r (fY ix (g' + RY ix u r₂) r₂
    (fY ix (g + g' + δ + RY ix u r₃) r₃ u)) with hu₁
  have hR₁ : ∀ s, RY ix u₁ s = RY ix u s := fun s => by rw [hu₁, RY_fY, RY_fY, RY_fY]
  have p1 := pair_move (ix := ix) δ g' h₁₂ u₁
  set u₂ := fY ix (g' + RY ix u₁ r) r (fY ix (g' + RY ix u₁ r₂) r₂ u₁) with hu₂
  have hR₂ : ∀ s, RY ix u₂ s = RY ix u s := fun s => by rw [hu₂, RY_fY, RY_fY, hR₁]
  have p2 := pair_move (ix := ix) δ (g + g' + δ) h₁₃ u₂
  refine (cast (congrArg (Cn ix δ u) ?_) ((t.tr p1).tr p2))
  rw [hR₂, hR₂, hu₂, hR₁, hR₁, hu₁]
  funext k
  simp only [fY, fl_xor]
  generalize decide (k = ix (Sum.inr (g + RY ix u r, r))) = b1
  generalize decide (k = ix (Sum.inr (g' + RY ix u r₂, r₂))) = b2
  generalize decide (k = ix (Sum.inr (g + g' + δ + RY ix u r₃, r₃))) = b3
  generalize decide (k = ix (Sum.inr (g' + RY ix u r, r))) = b4
  generalize decide (k = ix (Sum.inr (g + g' + δ + RY ix u r, r))) = b5
  generalize u k = b0
  revert b0 b1 b2 b3 b4 b5; decide

/-- `λ(u) + |u| δ`, the invariant of the `δ`-steps. -/
def Lam (δ : F) (ix : J ≃ Fin n) (u : V n) : F := lam ix u + if IsEvenV u then 0 else δ

lemma Lam_fl {δ : F} {u : V n} {j : Fin n} {g : F} (h : lam ix (fl j u) = lam ix u + g) :
    Lam δ ix (fl j u) = Lam δ ix u + (g + δ) := by
  unfold Lam
  rw [h]
  have := CubeParity.even_flip j u
  by_cases hu : IsEvenV u
  · rw [if_pos hu, if_neg (fun h' => this.1 h' hu)]; abel
  · rw [if_neg hu, if_pos (this.2 hu)]
    exact F_id₃ _ _ _

lemma Lam_cn {δ : F} {u v : V n} (h : Cn ix δ u v) : Lam δ ix u = Lam δ ix v := by
  induction h with
  | rel u v h =>
    obtain ⟨j, rfl, hj⟩ := h
    rw [Lam_fl hj, F_self, add_zero]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Step 1: all the `X` coordinates can be adjusted. -/
lemma adjust_X (δ : F) (v : V n) : ∀ (m : ℕ) (u : V n),
    (univ.filter fun p : Fin n => (ix.symm p).isLeft ∧ u p ≠ v p).card = m →
    ∃ u', Cn ix δ u u' ∧ ∀ p : F × RowX, u' (ix (Sum.inl p)) = v (ix (Sum.inl p)) := by
  intro m
  induction m with
  | zero =>
    intro u hu
    refine ⟨u, Relation.EqvGen.refl u, fun p => ?_⟩
    by_contra hne
    have : ix (Sum.inl p) ∈ (univ.filter fun p : Fin n => (ix.symm p).isLeft ∧ u p ≠ v p) :=
      mem_filter.2 ⟨mem_univ _, by simp, hne⟩
    rw [card_eq_zero.1 hu] at this
    exact notMem_empty _ this
  | succ m ih =>
    intro u hu
    obtain ⟨q, hq⟩ := card_pos.1 (by rw [hu]; exact Nat.succ_pos m)
    obtain ⟨-, hl, hne⟩ := mem_filter.1 hq
    obtain ⟨⟨a, x⟩, hp⟩ := Sum.isLeft_iff.1 hl
    have hqx : q = ix (Sum.inl (a, x)) := by rw [← hp, Equiv.apply_symm_apply]
    -- one `Y` step sets the derivative of `(a, x)` to `δ`
    obtain ⟨y, hy⟩ := x.2 (a + δ + RX ix u x)
    set u₁ := fY ix (δ + RY ix u y) y u with hu₁
    have m1 : Mv ix δ u u₁ := mv_Y ix δ y u
    have m2 : Mv ix δ u₁ (fX ix a x u₁) := mv_X' (by
      rw [hu₁, RX_fY, hy]; exact F_id₄ _ _ _)
    obtain ⟨u', hu', hX⟩ := ih (fX ix a x u₁) (by
      have : (univ.filter fun p : Fin n => (ix.symm p).isLeft ∧ fX ix a x u₁ p ≠ v p) =
          (univ.filter fun p : Fin n => (ix.symm p).isLeft ∧ u p ≠ v p).erase q := by
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases hpq : p = q
        · subst hpq
          have hy' : p ≠ ix (Sum.inr (δ + RY ix u y, y)) := fun h => by
            rw [h] at hl; simp at hl
          have : fX ix a x u₁ p = v p := by
            rw [hu₁]; simp only [fX, fY, fl_xor, ← hqx]
            simp only [hy', decide_false, decide_true, Bool.xor_false, Bool.xor_true]
            revert hne; cases u p <;> cases v p <;> simp
          simp [this]
        · constructor
          · rintro ⟨h1, h2⟩
            refine ⟨hpq, h1, ?_⟩
            have hy' : p ≠ ix (Sum.inr (δ + RY ix u y, y)) := fun h => by rw [h] at h1; simp at h1
            rwa [hu₁, fX, fY, fl_xor, fl_xor, ← hqx, decide_eq_false hpq, decide_eq_false hy',
              Bool.xor_false, Bool.xor_false] at h2
          · rintro ⟨-, h1, h2⟩
            refine ⟨h1, ?_⟩
            have hy' : p ≠ ix (Sum.inr (δ + RY ix u y, y)) := fun h => by rw [h] at h1; simp at h1
            rwa [hu₁, fX, fY, fl_xor, fl_xor, ← hqx, decide_eq_false hpq, decide_eq_false hy',
              Bool.xor_false, Bool.xor_false]
      rw [this, card_erase_of_mem hq, hu]; rfl)
    exact ⟨u', (m1.cn.tr m2.cn).tr hu', hX⟩

/-- Step 2: the `X` coordinates being equal, adjust the `Y` rows other than `r`. -/
lemma adjust_Y (δ : F) (r : RowY) (v : V n) : ∀ (m : ℕ) (u : V n),
    (∀ p : F × RowX, u (ix (Sum.inl p)) = v (ix (Sum.inl p))) →
    (univ.filter fun p : F × RowY => p.2 ≠ r ∧ u (ix (Sum.inr p)) ≠ v (ix (Sum.inr p))).card = m →
    ∃ u', Cn ix δ u u' ∧ (∀ p : F × RowX, u' (ix (Sum.inl p)) = v (ix (Sum.inl p))) ∧
      ∀ p : F × RowY, p.2 ≠ r → u' (ix (Sum.inr p)) = v (ix (Sum.inr p)) := by
  intro m
  induction m with
  | zero =>
    intro u hX hu
    refine ⟨u, Relation.EqvGen.refl u, hX, fun p hp => ?_⟩
    by_contra hne
    have : p ∈ (univ.filter fun p : F × RowY =>
        p.2 ≠ r ∧ u (ix (Sum.inr p)) ≠ v (ix (Sum.inr p))) := mem_filter.2 ⟨mem_univ p, hp, hne⟩
    rw [card_eq_zero.1 hu] at this
    exact notMem_empty _ this
  | succ m ih =>
    intro u hX hu
    obtain ⟨⟨a, y⟩, hq⟩ := card_pos.1 (by rw [hu]; exact Nat.succ_pos m)
    obtain ⟨-, hy, hne⟩ := mem_filter.1 hq
    simp only at hy hne
    set g := a + RY ix u y with hg
    have ha : g + RY ix u y = a := by rw [hg, add_assoc, F_self, add_zero]
    have mv := pair_move (ix := ix) δ g (Ne.symm hy) u
    rw [ha] at mv
    obtain ⟨u', hu', h1, h2⟩ := ih (fY ix (g + RY ix u r) r (fY ix a y u)) (fun p => by
        rw [← hX p]; simp [fY, fl_xor]) (by
      have : (univ.filter fun p : F × RowY => p.2 ≠ r ∧
            fY ix (g + RY ix u r) r (fY ix a y u) (ix (Sum.inr p)) ≠ v (ix (Sum.inr p))) =
          (univ.filter fun p : F × RowY => p.2 ≠ r ∧ u (ix (Sum.inr p)) ≠ v (ix (Sum.inr p))).erase
            (a, y) := by
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases hpr : p.2 = r
        · simp [hpr]
        · have e1 : p ≠ (g + RY ix u r, r) := fun h => hpr (by rw [h])
          by_cases hp : p = (a, y)
          · subst hp
            have : fY ix (g + RY ix u r) r (fY ix a y u) (ix (Sum.inr (a, y))) =
                !u (ix (Sum.inr (a, y))) := by
              simp only [fY, fl_xor, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, e1, decide_false,
                decide_true, Bool.xor_false, Bool.xor_true]
            simp only [this, ne_eq, not_true_eq_false, false_and, iff_false, not_and, not_not]
            intro _
            revert hne; cases u (ix (Sum.inr (a, y))) <;> cases v (ix (Sum.inr (a, y))) <;> simp
          · have : fY ix (g + RY ix u r) r (fY ix a y u) (ix (Sum.inr p)) = u (ix (Sum.inr p)) := by
              simp only [fY, fl_xor, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, e1, hp, decide_false,
                Bool.xor_false]
            simp [this, hp]
      rw [this, card_erase_of_mem hq, hu]; rfl)
    exact ⟨u', mv.tr hu', h1, h2⟩

/-- Step 3: only the row `r` is left. -/
lemma adjust_row (δ : F) (r : RowY) (v : V n) : ∀ (m : ℕ) (u : V n),
    (∀ q : Fin n, (∀ a : F, q ≠ ix (Sum.inr (a, r))) → u q = v q) → Lam δ ix u = Lam δ ix v →
    (univ.filter fun g : F => u (ix (Sum.inr (g + RY ix u r, r))) ≠
      v (ix (Sum.inr (g + RY ix u r, r)))).card = m → Cn ix δ u v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro u hq hL hm
  set G := univ.filter fun g : F => u (ix (Sum.inr (g + RY ix u r, r))) ≠
    v (ix (Sum.inr (g + RY ix u r, r))) with hG
  -- the effect on `G` of flipping a coordinate of the row `r`
  have hstep : ∀ (w : V n) (a : F), (fun g : F => fY ix (a + RY ix u r) r w
      (ix (Sum.inr (g + RY ix u r, r)))) = fun g => xor (w (ix (Sum.inr (g + RY ix u r, r))))
        (decide (g = a)) := by
    intro w a; funext g
    simp [fY, fl_xor]
  have hout : ∀ (w : V n) (a : F), (∀ q : Fin n, (∀ a : F, q ≠ ix (Sum.inr (a, r))) → w q = v q) →
      ∀ q : Fin n, (∀ a : F, q ≠ ix (Sum.inr (a, r))) → fY ix (a + RY ix u r) r w q = v q := by
    intro w a hw q hq'
    rw [fY, fl_xor, decide_eq_false (hq' _), Bool.xor_false, hw q hq']
  rcases G.eq_empty_or_nonempty with h0 | ⟨g, hg⟩
  · -- no difference left
    have : u = v := by
      funext q
      by_cases h : ∃ a : F, q = ix (Sum.inr (a, r))
      · obtain ⟨a, rfl⟩ := h
        by_contra hne
        have : a + RY ix u r ∈ G := by
          rw [hG]; refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rwa [add_assoc, F_self, add_zero]
        rw [h0] at this; exact notMem_empty _ this
      · push Not at h; exact hq q h
    rw [this]; exact Relation.EqvGen.refl v
  · by_cases hδ : δ ∈ G
    · -- a direct step
      have mv : Mv ix δ u (fY ix (δ + RY ix u r) r u) := mv_Y ix δ r u
      have hR : RY ix (fY ix (δ + RY ix u r) r u) r = RY ix u r := RY_fY ix _ _ _ _
      refine mv.cn.tr (ih (G.erase δ).card ?_ _ (hout u δ hq) ((Lam_cn mv.cn).symm.trans hL) ?_)
      · rw [← hm]; exact card_erase_lt_of_mem hδ
      · rw [hR]; congr 1; ext h
        have := congrFun (hstep u δ) h
        rw [mem_filter, this, mem_erase, hG, mem_filter]
        by_cases hh : h = δ
        · subst hh
          have h' := (mem_filter.1 hδ).2
          revert h'
          cases u (ix (Sum.inr (h + RY ix u r, r))) <;> cases v (ix (Sum.inr (h + RY ix u r, r))) <;>
            simp
        · simp [hh]
    · -- `δ ∉ G`: there are two elements, otherwise the invariant is violated
      obtain ⟨g', hg', hne⟩ : ∃ g' ∈ G, g' ≠ g := by
        by_contra hn
        push Not at hn
        have hv : v = fY ix (g + RY ix u r) r u := by
          funext q
          by_cases h : ∃ a : F, q = ix (Sum.inr (a, r))
          · obtain ⟨a, rfl⟩ := h
            by_cases ha : a = g + RY ix u r
            · subst ha
              have := (mem_filter.1 hg).2
              rw [fY, fl_xor, decide_eq_true rfl]
              revert this
              cases u (ix (Sum.inr (g + RY ix u r, r))) <;>
                cases v (ix (Sum.inr (g + RY ix u r, r))) <;> simp
            · have h1 : a + RY ix u r ∉ G := fun h => ha (by
                rw [← hn _ h, add_assoc, F_self, add_zero])
              rw [hG, mem_filter] at h1
              simp only [mem_univ, true_and, ne_eq, not_not, add_assoc, F_self, add_zero] at h1
              rw [fY, fl_xor, decide_eq_false (by simpa using ha), Bool.xor_false, h1]
          · push Not at h
            rw [fY, fl_xor, decide_eq_false (h _), Bool.xor_false, hq q h]
        have h2 : lam ix v = lam ix u + g := by
          rw [hv, lam_fY, add_assoc g, F_self, add_zero]
        rw [hv] at h2 hL
        rw [Lam_fl h2] at hL
        have h3 : g + δ = 0 := by
          have := congrArg (Lam δ ix u + ·) hL
          simp only [F_self, F_cancel] at this
          exact this.symm
        exact hδ (F_eq_of_add h3 ▸ hg)
      have hgδ : g ≠ δ := fun h => hδ (h ▸ hg)
      have hgδ' : g' ≠ δ := fun h => hδ (h ▸ hg')
      set g'' := g + g' + δ with hg''
      have n1 : g'' ≠ g := fun h => hgδ' (F_id₅ _ _ _ h)
      have n2 : g'' ≠ g' := fun h => hgδ (F_id₆ _ _ _ h)
      have mv := row_move (ix := ix) δ g g' r u
      set u' := fY ix (g + RY ix u r) r (fY ix (g' + RY ix u r) r (fY ix (g'' + RY ix u r) r u))
        with hu'
      have hR : RY ix u' r = RY ix u r := by rw [hu', RY_fY, RY_fY, RY_fY]
      -- `G' = (G \ {g, g'}) ∆ {g''}`
      have hG' : ∀ h : F, h ∈ (univ.filter fun h : F => u' (ix (Sum.inr (h + RY ix u r, r))) ≠
          v (ix (Sum.inr (h + RY ix u r, r)))) ↔
          (h ≠ g ∧ h ≠ g' ∧ (h ≠ g'' ∧ h ∈ G ∨ h = g'' ∧ h ∉ G)) := by
        intro h
        have e : u' (ix (Sum.inr (h + RY ix u r, r))) = xor (xor (xor
            (u (ix (Sum.inr (h + RY ix u r, r)))) (decide (h = g''))) (decide (h = g')))
              (decide (h = g)) := by
          rw [hu']
          have h1 := congrFun (hstep (fY ix (g' + RY ix u r) r (fY ix (g'' + RY ix u r) r u)) g) h
          have h2 := congrFun (hstep (fY ix (g'' + RY ix u r) r u) g') h
          have h3 := congrFun (hstep u g'') h
          rw [h1, h2, h3]
        rw [mem_filter, e, hG, mem_filter]
        have k1 := (mem_filter.1 hg).2
        have k2 := (mem_filter.1 hg').2
        by_cases c1 : h = g
        · subst c1
          simp only [mem_univ, true_and, decide_true, decide_eq_false (Ne.symm n1),
            decide_eq_false (Ne.symm hne), ne_eq, not_true_eq_false, false_and, iff_false]
          revert k1
          cases u (ix (Sum.inr (h + RY ix u r, r))) <;> cases v (ix (Sum.inr (h + RY ix u r, r))) <;>
            simp
        · by_cases c2 : h = g'
          · subst c2
            simp only [mem_univ, true_and, decide_true, decide_eq_false (Ne.symm n2),
              decide_eq_false c1, ne_eq, not_true_eq_false, false_and, and_false, iff_false]
            revert k2
            cases u (ix (Sum.inr (h + RY ix u r, r))) <;>
              cases v (ix (Sum.inr (h + RY ix u r, r))) <;> simp
          · by_cases c3 : h = g''
            · have t1 : (h = g'') = True := eq_true c3
              simp only [mem_univ, true_and, t1, decide_true, decide_eq_false c1, decide_eq_false c2,
                ne_eq, c1, c2, not_false_eq_true, not_true_eq_false, false_and, false_or]
              cases u (ix (Sum.inr (h + RY ix u r, r))) <;>
                cases v (ix (Sum.inr (h + RY ix u r, r))) <;> simp
            · simp [c1, c2, c3]
      have hcard : (univ.filter fun h : F => u' (ix (Sum.inr (h + RY ix u r, r))) ≠
          v (ix (Sum.inr (h + RY ix u r, r)))).card < G.card := by
        have hsub : (univ.filter fun h : F => u' (ix (Sum.inr (h + RY ix u r, r))) ≠
            v (ix (Sum.inr (h + RY ix u r, r)))) ⊆ insert g'' ((G.erase g).erase g') := by
          intro h hh
          obtain ⟨c1, c2, c3 | c3⟩ := (hG' h).1 hh
          · exact mem_insert_of_mem (mem_erase.2 ⟨c2, mem_erase.2 ⟨c1, c3.2⟩⟩)
          · rw [c3.1]; exact mem_insert_self _ _
        have h1 := card_le_card hsub
        have h2 := card_insert_le g'' ((G.erase g).erase g')
        have h3 : ((G.erase g).erase g').card + 1 = (G.erase g).card :=
          card_erase_add_one (mem_erase.2 ⟨hne, hg'⟩)
        have h4 : (G.erase g).card + 1 = G.card := card_erase_add_one hg
        omega
      refine mv.tr (ih _ (hm ▸ hcard) u' (hout _ g (hout _ g' (hout _ g'' hq)))
        ((Lam_cn mv).symm.trans hL) ?_)
      rw [hR]

/-- **Connectivity.** Two vertices with the same invariant are joined by `δ`-steps. -/
theorem conn (δ : F) {u v : V n} (h : Lam δ ix u = Lam δ ix v) : Cn ix δ u v := by
  obtain ⟨u₁, h₁, hX⟩ := adjust_X (ix := ix) δ v _ u rfl
  obtain ⟨u₂, h₂, hX₂, hY⟩ := adjust_Y (ix := ix) δ ((0, 0) : RowY) v _ u₁ hX rfl
  refine (h₁.tr h₂).tr (adjust_row δ ((0, 0) : RowY) v _ u₂ (fun q hq => ?_)
    ((Lam_cn (h₁.tr h₂)).symm.trans h) rfl)
  obtain ⟨p | ⟨a, y⟩, rfl⟩ := ix.surjective q
  · exact hX₂ p
  · exact hY (a, y) fun h' => hq a (by simp only at h'; rw [h'])

end Combined.Realize
