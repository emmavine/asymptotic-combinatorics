module

public import Decomp.Net.Defs
public import Decomp.Net.Link

@[expose] public section

/-!
# One more matching between two stages

`orient_step`: the rows are at the stage `s₁`, on the side `i₀`, the columns at the stage `s₂`, on the side `j₀`.
`nat_step`: the same for two consecutive stages of a window, from the first one to the second one. In both cases of parity the even stage is on the
rows. Two linked matchings are chosen, outside of the reserved edges `R`; the new state has a constant larger by an amount independent of `R`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Thin Decomp.Extract Decomp.Place Decomp.Commutator Relation
open Realization.Slicing hiding ind

noncomputable section

/-- The conclusion of `link` at the scale `n`, for the exponents of the free sectors. -/
def LinkAt (C₁ a β D F : ℝ) (nn : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ (P₁ P₂ : Type) [Fintype P₁] [Fintype P₂] [DecidableEq P₁] [DecidableEq P₂] (Z₀ Z₁ : P₁ → P₂ → ℝ),
    IsSector (a / 3) (β + a / 50) D (F + 2) nn n Z₀ → IsSector (a / 3) (β + a / 50) D (F + 2) nn n Z₁ →
      ∃ m₀ m₁ : P₁ ≃ P₂, (∀ p, Z₀ p (m₀ p) ≠ 0) ∧ (∀ p, Z₁ p (m₁ p) ≠ 0) ∧ (∀ f, En (ones (arcs m₀)) f ≤ C₁ * En Z₀ f) ∧
        (∀ f, En (ones (arcs m₁)) f ≤ C₁ * En Z₁ f) ∧ ∀ x y, EqvGen (Lnk m₀ m₁) x y

/-- **All the hypotheses at a scale `n`**, for reserved edges with constants at most `Cm`. -/
structure Setup {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} (a β D F Cₑ C₁ Cm : ℝ) (nn : ℕ → ℕ) (n : ℕ) (sd : ℕ → σ) (i₀ j₀ : σ)
    (G : SimpleGraph V) (d M : ℕ) (pt : V → σ) (I J : Finset V) (ν : (Vertex → V) → ℝ) (L : Layout T) (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) : Prop where
  ha : 0 < a
  alt : Layout.Alt sd i₀ j₀
  frame : Frame a β D F nn n G d M pt i₀ j₀ I J
  inj : ∀ φ, ν φ ≠ 0 → Function.Injective φ
  edge : ∀ φ, ν φ ≠ 0 → ∀ p q, commutator.Arc p q → G.Adj (φ p) (φ q)
  dens : (n : ℝ) ^ (-a / 1000) ≤ (L.u : ℝ) / M
  placed : LevelPlaced L sd i₀ j₀ pt ν a β D F Cₑ nn n d M G I J cell copies
  large : Large a β Cm nn n
  link : LinkAt C₁ a β D F nn n
  hC₁ : 1 ≤ C₁

/-- The increase of the constant when a pair of matchings is reserved. -/
def inc (T : ℕ) (C₁ : ℝ) : ℝ := 2 * max 1 (4 * C₁ * (30 * 3 ^ T))

lemma inc_pos (T : ℕ) (C₁ : ℝ) : 0 < inc T C₁ := by have := le_max_left 1 (4 * C₁ * (30 * 3 ^ T)); unfold inc; linarith

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {a β D F Cₑ C₁ Cm : ℝ} {nn : ℕ → ℕ} {n : ℕ} {sd : ℕ → σ} {i₀ j₀ : σ}
  {G : SimpleGraph V} {d M : ℕ} {pt : V → σ} {I J : Finset V} {ν : (Vertex → V) → ℝ} {L : Layout T} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}

/-- The active rows are the vertices of `P`. -/
def eRow {P P' : Finset V} (hP : P ⊆ I) : P ≃ Rows (rc I J P P') where
  toFun v := ⟨⟨v, hP v.2⟩, by rw [mem_active]; exact v.2⟩
  invFun x := ⟨x.1, by have := x.2; rw [mem_active] at this; exact this⟩
  left_inv _ := rfl
  right_inv _ := rfl

def eCol {P P' : Finset V} (hP : P' ⊆ J) : P' ≃ Cols (rc I J P P') where
  toFun v := ⟨⟨v, hP v.2⟩, by rw [mem_active]; exact v.2⟩
  invFun x := ⟨x.1, by have := x.2; rw [mem_active] at this; exact this⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma ones_congr {α β α' β' : Type} {A : α → β → Prop} {A' : α' → β' → Prop} {x : α} {y : β} {x' : α'} {y' : β'} (h : A x y ↔ A' x' y') : ones A x y = ones A' x' y' := by
  classical
  unfold ones; exact if_congr h rfl rfl

/-- The edges of a matching between named vertices. -/
def Edg {P₁ P₂ : Type} (α : P₁ → V) (β : P₂ → V) (m : P₁ ≃ P₂) (v w : V) : Prop := ∃ p, v = α p ∧ w = β (m p)

variable (E : Setup a β D F Cₑ C₁ Cm nn n sd i₀ j₀ G d M pt I J ν L cell copies)
include E

/-- The free sector between two unions of (word, class), with names for its rows and columns, and the state of a thin matching. -/
lemma named_sector {s₁ s₂ : Fin L.K} (hs : sd s₁ = i₀) (hs' : sd s₂ = j₀) (h1 : ∀ x ∈ L.Sh, x.1 ≠ s₁) (h2 : ∀ x ∈ L.Sh, x.1 ≠ s₂) {C : ℝ} (C0 : 0 ≤ C) (hC : C ≤ Cm)
    {R : V → V → Prop} (hR : Thinned (blk G d I J) (L.u / M) C fun x y => R x y) {Q Q' : Finset (Word T × Cls)} (hQ : #Q = #Q') (hQ0 : Q.Nonempty)
    {P₁ P₂ : Type} [Fintype P₁] [Fintype P₂] [DecidableEq P₁] [DecidableEq P₂] (α : P₁ ≃ vs cell s₁ Q) (γ : P₂ ≃ vs cell s₂ Q') :
    ∃ Z : P₁ → P₂ → ℝ, IsSector (a / 3) (β + a / 50) D (F + 2) nn n Z ∧ (∀ p q, Z p q ≠ 0 → G.Adj (α p) (γ q) ∧ ¬ R (α p) (γ q)) ∧
      ∀ m : P₁ ≃ P₂, (∀ f, En (ones (arcs m)) f ≤ C₁ * En Z f) →
        Thinned (blk G d I J) (L.u / M) (max 1 (4 * C₁ * (30 * 3 ^ T))) fun x y => Edg (fun p => (α p : V)) (fun q => (γ q : V)) m x y := by
  have Lg := E.large
  have n1 : 1 ≤ n := by have := Lg.two; omega
  have M0 : (0 : ℝ) < M := E.frame.M0
  have hI := E.frame.mem_I
  have hJ := E.frame.mem_J
  have sub : ∀ (s : Fin L.K) (Q : Finset (Word T × Cls)), ∀ v ∈ vs cell s Q, pt v = sd s := fun s Q v hv => by
    obtain ⟨w, -, h⟩ := mem_image.1 (mem_filter.1 hv).2
    rw [← E.placed.placed.side v]
    change sd (cell v).1 = _
    rw [← h]
  have sI : vs cell s₁ Q ⊆ I := fun v h => (hI v).2 ((sub s₁ Q v h).trans hs)
  have sJ : vs cell s₂ Q' ⊆ J := fun v h => (hJ v).2 ((sub s₂ Q' v h).trans hs')
  obtain ⟨Rs, -⟩ := E.placed.class_sector hI hJ hs hs' h1 h2 hQ hQ0
  set S := rc I J (vs cell s₁ Q) (vs cell s₂ Q') with hS
  have p0 : 0 < (L.u : ℝ) / M := (rpow_pos n1 _).trans_le E.dens
  have c1 : (1 : ℝ) ≤ #Q := by exact_mod_cast hQ0.card_pos
  have cN : (#Q : ℝ) ≤ 30 * 3 ^ T := by
    have := card_le_univ Q
    rw [Layout.card_pairs] at this
    calc (#Q : ℝ) ≤ ((3 ^ T * 30 : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by push_cast; ring
  have hpp : (L.u : ℝ) / M ≤ #Q * (L.u / M) := le_mul_of_one_le_left p0.le c1
  have cards : Fintype.card (Rows S) = Fintype.card (Cols S) := by rw [rows_card sI, cols_card sJ, vs_card E.placed.placed h1, vs_card E.placed.placed h2, hQ]
  obtain ⟨Z, z1, z2, z3, z4⟩ := free_sector E.frame.sector E.ha Lg Rs E.dens hpp cards hR C0 hC
  have Zc : ∀ x y, cut (blk G d I J) S x y = 0 → Z x y = 0 := fun x y h => by
    have := z3 x y
    rw [h, zero_div, sub_zero] at this
    exact abs_nonpos_iff.1 this
  have off : ∀ x y, ¬(.inl x ∈ S ∧ .inr y ∈ S) → Z x y = 0 := fun x y h => Zc x y (if_neg h)
  let e₁ : P₁ ≃ Rows S := α.trans (eRow sI)
  let e₂ : P₂ ≃ Cols S := γ.trans (eCol sJ)
  refine ⟨fun p q => Z (e₁ p).1 (e₂ q).1, z4.reindex e₁ e₂, fun p q h => ⟨?_, fun h' => h (z1 _ _ h')⟩, fun m hm => ?_⟩
  · by_contra c
    refine h (Zc _ _ ?_)
    unfold cut
    split_ifs
    · exact if_neg c
    · rfl
  · refine thinned_of_thin E.frame.sector Lg Rs E.dens hpp (mul_le_mul_of_nonneg_right cN p0.le) (by linarith [E.hC₁]) z3 ⟨?_, ?_⟩ fun g => ?_
    · rintro x y y' ⟨p, h1, h2⟩ ⟨p', h1', h2'⟩
      have : p = p' := α.injective (Subtype.ext (h1.symm.trans h1'))
      subst this
      exact Subtype.ext (h2.trans h2'.symm)
    · rintro x x' y ⟨p, h1, h2⟩ ⟨p', h1', h2'⟩
      have : p = p' := m.injective (γ.injective (Subtype.ext (h2.symm.trans h2')))
      subst this
      exact Subtype.ext (h1.trans h1'.symm)
    · have k := hm (fun z => g ((z.map e₁ e₂).map Subtype.val Subtype.val))
      have k1 : En (fun p q => Z (e₁ p).1 (e₂ q).1) (fun z => g ((z.map e₁ e₂).map Subtype.val Subtype.val)) = En Z g := by
        rw [← En_sub off g]
        exact En_reindex (fun (x : Rows S) (y : Cols S) => Z x y) e₁ e₂ fun z => g (z.map Subtype.val Subtype.val)
      set A : I → J → Prop := fun x y => Edg (fun p => (α p : V)) (fun q => (γ q : V)) m x y with hA
      have offA : ∀ x y, ¬(.inl x ∈ S ∧ .inr y ∈ S) → ones A x y = 0 := fun x y h => ones_not fun ⟨p, h1, h2⟩ => h ⟨by
        rw [mem_active]; simp only [Sum.elim_inl]; rw [h1]; exact (α p).2, by rw [mem_active]; simp only [Sum.elim_inr]; rw [h2]; exact (γ _).2⟩
      have k2 : En (ones (arcs m)) (fun z => g ((z.map e₁ e₂).map Subtype.val Subtype.val)) = En (ones A) g := by
        rw [← En_sub offA g, ← En_reindex (fun (x : Rows S) (y : Cols S) => ones A x y) e₁ e₂ fun z => g (z.map Subtype.val Subtype.val)]
        refine congrArg (fun X => En X _) (funext fun p => funext fun q => ones_congr ?_)
        constructor
        · intro h; exact ⟨p, rfl, by rw [show m p = q from h]; rfl⟩
        · rintro ⟨p', h1, h2⟩
          have e1 : p = p' := α.injective (Subtype.ext h1)
          subst e1
          exact (γ.injective (Subtype.ext h2)).symm
      rw [k1, k2] at k
      exact k

/-- **Two linked matchings**, rows at `s₁`, columns at `s₂`. -/
lemma orient_step {s₁ s₂ : Fin L.K} (hs : sd s₁ = i₀) (hs' : sd s₂ = j₀) (h1 : ∀ x ∈ L.Sh, x.1 ≠ s₁) (h2 : ∀ x ∈ L.Sh, x.1 ≠ s₂) {C : ℝ} (C0 : 0 ≤ C) (hC : C ≤ Cm)
    {R : V → V → Prop} (hR : Thinned (blk G d I J) (L.u / M) C fun x y => R x y) {Q₀ Q₀' Q₁ Q₁' : Finset (Word T × Cls)} (hQ₀ : #Q₀ = #Q₀') (hQ₀0 : Q₀.Nonempty)
    (hQ₁ : #Q₁ = #Q₁') (hQ₁0 : Q₁.Nonempty) {P₁ P₂ : Type} [Fintype P₁] [Fintype P₂] (α₀ : P₁ ≃ vs cell s₁ Q₀) (γ₀ : P₂ ≃ vs cell s₂ Q₀')
    (α₁ : P₁ ≃ vs cell s₁ Q₁) (γ₁ : P₂ ≃ vs cell s₂ Q₁') : ∃ m₀ m₁ : P₁ ≃ P₂, (∀ p, G.Adj (α₀ p) (γ₀ (m₀ p)) ∧ ¬ R (α₀ p) (γ₀ (m₀ p))) ∧
      (∀ p, G.Adj (α₁ p) (γ₁ (m₁ p)) ∧ ¬ R (α₁ p) (γ₁ (m₁ p))) ∧ (∀ x y, EqvGen (Lnk m₀ m₁) x y) ∧
      Thinned (blk G d I J) (L.u / M) (C + inc T C₁) fun x y => R x y ∨
        Edg (fun p => (α₀ p : V)) (fun q => (γ₀ q : V)) m₀ x y ∨ Edg (fun p => (α₁ p : V)) (fun q => (γ₁ q : V)) m₁ x y := by
  classical
  obtain ⟨Z₀, a1, a2, a3⟩ := named_sector E hs hs' h1 h2 C0 hC hR hQ₀ hQ₀0 α₀ γ₀
  obtain ⟨Z₁, b1, b2, b3⟩ := named_sector E hs hs' h1 h2 C0 hC hR hQ₁ hQ₁0 α₁ γ₁
  obtain ⟨m₀, m₁, c1, c2, c3, c4, c5⟩ := E.link P₁ P₂ Z₀ Z₁ a1 b1
  refine ⟨m₀, m₁, fun p => a2 _ _ (c1 p), fun p => b2 _ _ (c2 p), c5, ?_⟩
  have := hR.union ((a3 m₀ c3).union (b3 m₁ c4))
  rwa [show C + (max 1 (4 * C₁ * (30 * 3 ^ T)) + max 1 (4 * C₁ * (30 * 3 ^ T))) = C + inc T C₁ by unfold inc; ring] at this

omit E in
/-- **The state of the transition `s → s + 1`**; `R v w` for `v` at the stage `s`, `w` at the next one. The even stage is on the rows. -/
def St (G : SimpleGraph V) (I J : Finset V) (d M u s : ℕ) (C : ℝ) (R : V → V → Prop) : Prop :=
  Thinned (blk G d I J) ((u : ℝ) / M) C fun x y => if Even s then R x y else R y x

omit E [Fintype σ] [DecidableEq σ] in
lemma sh_stage {j : Fin L.r} {o : ℕ} (ho : o ≤ 1883) (hK : L.wa j + o < L.K) : ∀ x ∈ L.Sh, x.1 ≠ ⟨L.wa j + o, hK⟩ := fun x hx e => by
  have := L.sh_win x hx j
  rw [e] at this; simp only at this; omega

/-- **Two linked matchings between two consecutive stages of a window.** -/
theorem nat_step {j : Fin L.r} {o : ℕ} (ho : o < 1883) (hK : L.wa j + o < L.K) (hK' : L.wa j + o + 1 < L.K) {C : ℝ} (C0 : 0 ≤ C) (hC : C ≤ Cm) {R : V → V → Prop}
    (hR : St G I J d M L.u (L.wa j + o) C R) {Q₀ Q₀' Q₁ Q₁' : Finset (Word T × Cls)} (hQ₀ : #Q₀ = #Q₀') (hQ₀0 : Q₀.Nonempty)
    (hQ₁ : #Q₁ = #Q₁') (hQ₁0 : Q₁.Nonempty) {P₁ P₂ : Type} [Fintype P₁] [Fintype P₂] (α₀ : P₁ ≃ vs cell ⟨L.wa j + o, hK⟩ Q₀) (γ₀ : P₂ ≃ vs cell ⟨L.wa j + o + 1, hK'⟩ Q₀')
    (α₁ : P₁ ≃ vs cell ⟨L.wa j + o, hK⟩ Q₁) (γ₁ : P₂ ≃ vs cell ⟨L.wa j + o + 1, hK'⟩ Q₁') : ∃ m₀ m₁ : P₁ ≃ P₂, (∀ p, G.Adj (α₀ p) (γ₀ (m₀ p)) ∧ ¬ R (α₀ p) (γ₀ (m₀ p))) ∧
      (∀ p, G.Adj (α₁ p) (γ₁ (m₁ p)) ∧ ¬ R (α₁ p) (γ₁ (m₁ p))) ∧ (∀ x y, EqvGen (Lnk m₀ m₁) x y) ∧
      St G I J d M L.u (L.wa j + o) (C + inc T C₁) fun v w => R v w ∨
        Edg (fun p => (α₀ p : V)) (fun q => (γ₀ q : V)) m₀ v w ∨ Edg (fun p => (α₁ p : V)) (fun q => (γ₁ q : V)) m₁ v w := by
  have n1 := sh_stage (L := L) (j := j) ho.le hK
  have n2 := sh_stage (L := L) (j := j) (o := o + 1) ho hK'
  unfold St at hR ⊢
  by_cases h : Even (L.wa j + o)
  · simp only [h, if_true] at hR ⊢
    refine orient_step E ?_ ?_ n1 n2 C0 hC hR hQ₀ hQ₀0 hQ₁ hQ₁0 α₀ γ₀ α₁ γ₁
    · rw [E.alt]; exact if_pos h
    · rw [E.alt]; exact if_neg (show ¬ Even (L.wa j + o + 1) by rw [Nat.even_add_one, not_not]; exact h)
  · simp only [h, if_false] at hR ⊢
    obtain ⟨m₀, m₁, c1, c2, c3, c4⟩ := orient_step E (R := fun x y => R y x) (s₁ := ⟨L.wa j + o + 1, hK'⟩) (s₂ := ⟨L.wa j + o, hK⟩) (by rw [E.alt]; exact if_pos (show Even (L.wa j + o + 1) by
      rw [Nat.even_add_one]; exact h)) (by rw [E.alt]; exact if_neg h) n2 n1 C0 hC hR hQ₀.symm (card_pos.1 (hQ₀ ▸ hQ₀0.card_pos)) hQ₁.symm
        (card_pos.1 (hQ₁ ▸ hQ₁0.card_pos)) γ₀ α₀ γ₁ α₁
    refine ⟨m₀.symm, m₁.symm, fun p => ?_, fun p => ?_, fun x y => ?_, ?_⟩
    · have := c1 (m₀.symm p)
      rw [Equiv.apply_symm_apply] at this; exact ⟨this.1.symm, this.2⟩
    · have := c2 (m₁.symm p)
      rw [Equiv.apply_symm_apply] at this; exact ⟨this.1.symm, this.2⟩
    · have key : ∀ x y, EqvGen (Lnk m₀ m₁) x y → EqvGen (Lnk m₀.symm m₁.symm) x.swap y.swap := by
        intro x y h
        induction h with
        | rel x y h =>
          obtain ⟨p, q, rfl, rfl, h⟩ := h
          refine .symm _ _ (.rel _ _ ⟨q, p, rfl, rfl, h.imp (fun h => ?_) fun h => ?_⟩) <;> rw [← h, Equiv.symm_apply_apply]
        | refl x => exact .refl _
        | symm x y _ ih => exact .symm _ _ ih
        | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
      have := key _ _ (c3 x.swap y.swap)
      rwa [Sum.swap_swap, Sum.swap_swap] at this
    · refine c4.mono (fun x y h => h.imp id (Or.imp ?_ ?_)) le_rfl (by positivity) E.frame.sector.bisto.nonneg
      · rintro ⟨p, h1, h2⟩; exact ⟨m₀.symm p, h2, by rw [Equiv.apply_symm_apply]; exact h1⟩
      · rintro ⟨p, h1, h2⟩; exact ⟨m₁.symm p, h2, by rw [Equiv.apply_symm_apply]; exact h1⟩

end

end Decomp.Net
