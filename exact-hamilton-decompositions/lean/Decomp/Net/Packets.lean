module

public import Decomp.Net.Transition
public import Decomp.Net.Cross

@[expose] public section

/-!
# Packets of ten trajectories

In each pass every principal trajectory runs through exactly one copy of the commutator. `Pk b e` is the set of the copies of the pass `b` whose word has
the digit `e` at the place `l`. `nameA`, `nameB`: for a position `w`, the copies of the first pass correspond to the vertices of this position just before the
junction, those of the second pass to the vertices just after it. `linked_request`: the choice of the matchings of the positions `0, 1` at the junction.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Thin Decomp.Extract Decomp.Place Decomp.Commutator Relation
open Realization.Slicing hiding ind

noncomputable section

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {a β D F Cₑ C₁ Cm : ℝ} {nn : ℕ → ℕ} {n : ℕ} {sd : ℕ → σ} {i₀ j₀ : σ}
  {G : SimpleGraph V} {d M : ℕ} {pt : V → σ} {I J : Finset V} {ν : (Vertex → V) → ℝ} {L : Layout T} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}

/-- `P` advances by one stage and is injective, between the stages `wa j + o₁` and `wa j + o₂`. -/
structure Run (cell : V → L.Cell) (j : Fin L.r) (P : V → V) (o₁ o₂ : ℕ) : Prop where
  le : o₂ ≤ 1883
  stage : ∀ v, L.wa j + o₁ ≤ sg' cell v → sg' cell v < L.wa j + o₂ → sg' cell (P v) = sg' cell v + 1
  inj : ∀ v v', L.wa j + o₁ ≤ sg' cell v → sg' cell v < L.wa j + o₂ → sg' cell v' = sg' cell v → P v = P v' → v = v'

namespace Run

variable {j : Fin L.r} {P P' : V → V} {o₁ o₂ : ℕ}

lemma it_stage (h : Run cell j P o₁ o₂) {o k : ℕ} (h1 : o₁ ≤ o) (h2 : o + k ≤ o₂) {v : V} (hv : sg' cell v = L.wa j + o) : sg' cell (P^[k] v) = L.wa j + (o + k) := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    have := ih (by omega)
    rw [Function.iterate_succ_apply', h.stage _ (by omega) (by omega), this]; ring

lemma it_inj (h : Run cell j P o₁ o₂) {o k : ℕ} (h1 : o₁ ≤ o) (h2 : o + k ≤ o₂) {v v' : V} (hv : sg' cell v = L.wa j + o) (hv' : sg' cell v' = L.wa j + o)
    (e : P^[k] v = P^[k] v') : v = v' := by
  induction k with
  | zero => exact e
  | succ k ih =>
    have a1 := h.it_stage h1 (by omega : o + k ≤ o₂) hv
    have a2 := h.it_stage h1 (by omega : o + k ≤ o₂) hv'
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
    exact ih (by omega) (h.inj _ _ (by omega) (by omega) (a2.trans a1.symm) e)

lemma it_surj (h : Run cell j P o₁ o₂) (H : Placed (L.plan sd) pt ν cell copies) {o k : ℕ} (h1 : o₁ ≤ o) (h2 : o + k ≤ o₂) {v : V} (hv : sg' cell v = L.wa j + (o + k)) :
    ∃ u, sg' cell u = L.wa j + o ∧ P^[k] u = v := by
  have h3 := h.le
  have h1' : (univ.filter fun v => sg' cell v = L.wa j + o).image P^[k] = univ.filter fun v => sg' cell v = L.wa j + (o + k) := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      exact mem_filter.2 ⟨mem_univ _, h.it_stage h1 h2 (mem_filter.1 hu).2⟩
    · rw [card_image_of_injOn, card_stage H (by omega), card_stage H (by omega)]
      intro u hu u' hu' e
      exact h.it_inj h1 h2 (mem_filter.1 hu).2 (mem_filter.1 hu').2 e
  have h4 : v ∈ (univ.filter fun v => sg' cell v = L.wa j + o).image P^[k] := by rw [h1']; exact mem_filter.2 ⟨mem_univ _, hv⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.1 h4
  exact ⟨u, (mem_filter.1 hu).2, rfl⟩

lemma it_cls (h : Run cell j P o₁ o₂) (hc : ∀ v, L.wa j + o₁ ≤ sg' cell v → sg' cell v < L.wa j + o₂ → (cell (P v)).2 = (cell v).2) {o k : ℕ} (h1 : o₁ ≤ o)
    (h2 : o + k ≤ o₂) {v : V} (hv : sg' cell v = L.wa j + o) : (cell (P^[k] v)).2 = (cell v).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a1 := h.it_stage h1 (by omega : o + k ≤ o₂) hv
    rw [Function.iterate_succ_apply', hc _ (by omega) (by omega), ih (by omega)]

lemma it_congr (h : Run cell j P o₁ o₂) (hP : ∀ v, L.wa j + o₁ ≤ sg' cell v → sg' cell v < L.wa j + o₂ → P' v = P v) {o k : ℕ} (h1 : o₁ ≤ o)
    (h2 : o + k ≤ o₂) {v : V} (hv : sg' cell v = L.wa j + o) : P'^[k] v = P^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a1 := h.it_stage h1 (by omega : o + k ≤ o₂) hv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), hP _ (by omega) (by omega)]

end Run

/-- The phase of the pass `b` whose active lot is `i`. -/
def ph (b : Fin 2) (i : Fin 3) : Fin 6 := ⟨3 * b + i, by omega⟩

lemma lot_ph (b : Fin 2) (i : Fin 3) : Layout.lot (ph b i) = i := by
  ext; simp only [Layout.lot, ph]; omega

/-- **Packets**: the copies of the pass `b` whose word has the digit `e` at the place `l`. -/
abbrev Pk (copies : L.Ty → Finset (Vertex → V)) (l : Fin T) (j : Fin L.r) (b : Fin 2) (e : ZMod 3) : Type :=
  Σ q : {q : Word T × Fin 3 // q.1 l = e}, {φ // φ ∈ copies (j, ph b q.1.2, q.1.1)}

/-- The classes of the position `w`, for the digit `e`. -/
def Qp (l : Fin T) (e : ZMod 3) (w : Fin 10) : Finset (Word T × Cls) := univ.filter fun q => q.1 l = e ∧ q.2.2 = w

lemma Qp_nonempty (l : Fin T) (e : ZMod 3) (w : Fin 10) : (Qp l e w).Nonempty := ⟨(fun _ => e, (0, w)), mem_filter.2 ⟨mem_univ _, rfl, rfl⟩⟩

lemma Qp_card (l : Fin T) (e : ZMod 3) (w : Fin 10) : #(Qp l e w) = Fintype.card {q : Word T × Fin 3 // q.1 l = e} := by
  rw [Fintype.card_subtype]
  refine card_bij' (fun q _ => (q.1, q.2.1)) (fun q _ => (q.1, (q.2, w))) ?_ ?_ ?_ ?_
  · intro q hq; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.1⟩
  · intro q hq; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2, rfl⟩
  · intro q hq; exact Prod.ext rfl (Prod.ext rfl (mem_filter.1 hq).2.2.symm)
  · intro q _; rfl

/-- The vertex `v` of the stage before the junction is on the wire `w` of the copy `x` of the first pass. -/
def OnA (P : V → V) {l : Fin T} {j : Fin L.r} {e : ZMod 3} (x : Pk copies l j 0 e) (w : Fin 10) (v : V) : Prop :=
  v = P^[941 - 314 * (x.1.1.2 : ℕ)] (x.2.1 (commutator.place 1 0 w))

/-- The vertex `v` of the stage after the junction is on the wire `w` of the copy `x` of the second pass. -/
def OnB (cell : V → L.Cell) (P : V → V) {l : Fin T} {j : Fin L.r} {e : ZMod 3} (x : Pk copies l j 1 e) (w : Fin 10) (v : V) : Prop :=
  sg' cell v = L.wa j + 942 ∧ P^[314 * (x.1.1.2 : ℕ)] v = x.2.1 (commutator.place 1 0 w)

/-- Two copies of different passes are linked by an arc of the matching `E`. -/
def Lk (cell : V → L.Cell) (P : V → V) {l : Fin T} {j : Fin L.r} {e : ZMod 3} (E : V → V → Prop) (x y : Pk copies l j 0 e ⊕ Pk copies l j 1 e) : Prop :=
  ∃ p q, x = .inl p ∧ y = .inr q ∧ ∃ w v v', OnA P p w v ∧ OnB cell P q w v' ∧ E v v'

/-- The property of the linked request. -/
def Linked (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (P : V → V) (l : Fin T) (j : Fin L.r) (e : ZMod 3) (E : V → V → Prop) : Prop :=
  ∀ x y : Pk copies l j 0 e ⊕ Pk copies l j 1 e, EqvGen (Lk cell P E) x y

variable (E : Setup a β D F Cₑ C₁ Cm nn n sd i₀ j₀ G d M pt I J ν L cell copies)
include E

lemma pk_card (l : Fin T) (j : Fin L.r) (b : Fin 2) (e : ZMod 3) [Fintype (Pk copies l j b e)] :
    Fintype.card (Pk copies l j b e) = Fintype.card {q : Word T × Fin 3 // q.1 l = e} * L.u := by
  classical
  rw [← Nat.card_eq_fintype_card, Nat.card_sigma]
  have : ∀ q : {q : Word T × Fin 3 // q.1 l = e}, Nat.card {φ // φ ∈ copies (j, ph b q.1.2, q.1.1)} = L.u := fun q => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact E.placed.placed.card _
  rw [sum_congr rfl fun q _ => this q]; simp

/-- The class of the wire `w` of a copy. -/
lemma pk_cell {l : Fin T} {j : Fin L.r} {b : Fin 2} {e : ZMod 3} (x : Pk copies l j b e) (w : Fin 10) :
    sg' cell (x.2.1 (commutator.place 1 0 w)) = L.wa j + 314 * (3 * b + x.1.1.2) ∧ (cell (x.2.1 (commutator.place 1 0 w))).2 = (x.1.1.1, (x.1.1.2, w)) := by
  obtain ⟨h1, h2, h3⟩ := cp_stage E x.2.2 1 (Nat.zero_le _) w
  refine ⟨h1, Prod.ext h2 ?_⟩
  rw [h3, cls_main _ (Nat.zero_le _)]
  change (Layout.lot (ph b x.1.1.2), w) = _
  rw [lot_ph]

lemma pk_ext {l : Fin T} {j : Fin L.r} {b : Fin 2} {e : ZMod 3} {x x' : Pk copies l j b e} {w : Fin 10} (h : x.2.1 (commutator.place 1 0 w) = x'.2.1 (commutator.place 1 0 w)) :
    x = x' := by
  have h1 := (pk_cell E x w).2
  have h2 := (pk_cell E x' w).2
  rw [h, h2] at h1
  obtain ⟨q, φ, hφ⟩ := x
  obtain ⟨q', φ', hφ'⟩ := x'
  simp only [Prod.mk.injEq] at h1
  have e1 : q = q' := Subtype.ext (Prod.ext h1.1.symm h1.2.1.symm)
  subst e1
  obtain ⟨-, rfl, -⟩ := cp_same E hφ hφ' h
  rfl

omit E in
/-- An injection between sets of the same size gives names. -/
lemma names {P : Type} [Fintype P] {A : Finset V} (g : P → V) (h1 : ∀ p, g p ∈ A) (h2 : Function.Injective g) (h3 : Fintype.card P = #A) : ∃ α : P ≃ A, ∀ p, (α p : V) = g p := by
  have : Function.Bijective fun p => (⟨g p, h1 p⟩ : A) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p p' h => h2 (congrArg Subtype.val h), by rw [h3, Fintype.card_coe]⟩
  exact ⟨Equiv.ofBijective _ this, fun p => rfl⟩

variable {j : Fin L.r} {P : V → V}

lemma sh_window {o : ℕ} (ho : o ≤ 1883) (hK : L.wa j + o < L.K) (Q : Finset (Word T × Cls)) : #(vs cell ⟨L.wa j + o, hK⟩ Q) = #Q * L.u :=
  vs_card E.placed.placed (sh_stage ho hK) Q

/-- Names of the vertices before the junction. -/
lemma nameA (h : Run cell j P 0 941) (hc : ∀ v, L.wa j + 0 ≤ sg' cell v → sg' cell v < L.wa j + 941 → (cell (P v)).2 = (cell v).2) (l : Fin T) (e : ZMod 3) (w : Fin 10)
    [Fintype (Pk copies l j 0 e)] (hK : L.wa j + 941 < L.K) : ∃ α : Pk copies l j 0 e ≃ vs cell ⟨L.wa j + 941, hK⟩ (Qp l e w), ∀ x, OnA P x w (α x) := by
  have st : ∀ x : Pk copies l j 0 e, sg' cell (x.2.1 (commutator.place 1 0 w)) = L.wa j + 314 * x.1.1.2 := fun x => by rw [(pk_cell E x w).1]; simp
  have cl : ∀ x : Pk copies l j 0 e, (cell (P^[941 - 314 * (x.1.1.2 : ℕ)] (x.2.1 (commutator.place 1 0 w)))).2 = (x.1.1.1, (x.1.1.2, w)) := fun x => by
    have i3 := x.1.1.2.2
    rw [h.it_cls hc (Nat.zero_le _) (by omega) (st x), (pk_cell E x w).2]
  refine names _ (fun x => ?_) (fun x x' hx => ?_) ?_
  · have i3 := x.1.1.2.2
    refine (mem_vs _ _ _).2 ⟨?_, ?_⟩
    · rw [h.it_stage (Nat.zero_le _) (by omega) (st x)]; omega
    · rw [cl]; exact mem_filter.2 ⟨mem_univ _, x.1.2, rfl⟩
  · have i3 := x.1.1.2.2
    have c1 := cl x
    rw [hx, cl x'] at c1
    simp only [Prod.mk.injEq] at c1
    have ei : ((x'.1.1.2 : Fin 3) : ℕ) = x.1.1.2 := by rw [c1.2.1]
    rw [ei] at hx
    exact pk_ext E (h.it_inj (Nat.zero_le _) (by omega) (st x) (by rw [st x', ei]) hx)
  · rw [pk_card E, sh_window E (by norm_num), Qp_card]

/-- Names of the vertices after the junction. -/
lemma nameB (h : Run cell j P 942 1883) (hc : ∀ v, L.wa j + 942 ≤ sg' cell v → sg' cell v < L.wa j + 1883 → (cell (P v)).2 = (cell v).2) (l : Fin T) (e : ZMod 3) (w : Fin 10)
    [Fintype (Pk copies l j 1 e)] (hK : L.wa j + 941 + 1 < L.K) : ∃ γ : Pk copies l j 1 e ≃ vs cell ⟨L.wa j + 941 + 1, hK⟩ (Qp l e w), ∀ x, OnB cell P x w (γ x) := by
  have st : ∀ x : Pk copies l j 1 e, sg' cell (x.2.1 (commutator.place 1 0 w)) = L.wa j + (942 + 314 * x.1.1.2) := fun x => by
    rw [(pk_cell E x w).1]; simp only [Fin.val_one]; ring
  have ex : ∀ x : Pk copies l j 1 e, ∃ u, sg' cell u = L.wa j + 942 ∧ P^[314 * (x.1.1.2 : ℕ)] u = x.2.1 (commutator.place 1 0 w) := fun x => by
    have i3 := x.1.1.2.2
    exact h.it_surj E.placed.placed le_rfl (by omega) (st x)
  choose g hg using ex
  have cl : ∀ x, (cell (g x)).2 = (x.1.1.1, (x.1.1.2, w)) := fun x => by
    have i3 := x.1.1.2.2
    rw [← h.it_cls hc le_rfl (by omega : 942 + 314 * (x.1.1.2 : ℕ) ≤ 1883) (hg x).1, (hg x).2, (pk_cell E x w).2]
  obtain ⟨γ, hγ⟩ := names (A := vs cell ⟨L.wa j + 941 + 1, hK⟩ (Qp l e w)) g (fun x => (mem_vs _ _ _).2 ⟨(hg x).1, by rw [cl]; exact mem_filter.2 ⟨mem_univ _, x.1.2, rfl⟩⟩) (fun x x' hx => by
    have c1 := cl x
    rw [hx, cl x'] at c1
    simp only [Prod.mk.injEq] at c1
    refine pk_ext E (w := w) ?_
    have ei : ((x'.1.1.2 : Fin 3) : ℕ) = x.1.1.2 := by rw [c1.2.1]
    rw [← (hg x).2, ← (hg x').2, hx, ei]) (by rw [pk_card E, sh_window E (o := 942) (by norm_num), Qp_card])
  exact ⟨γ, fun x => by rw [OnB, hγ]; exact hg x⟩

/-- **The linked request**: the positions `0, 1` at the junction, for the digit `e`. -/
lemma linked_request (h : Run cell j P 0 941) (hc : ∀ v, L.wa j + 0 ≤ sg' cell v → sg' cell v < L.wa j + 941 → (cell (P v)).2 = (cell v).2)
    (h' : Run cell j P 942 1883) (hc' : ∀ v, L.wa j + 942 ≤ sg' cell v → sg' cell v < L.wa j + 1883 → (cell (P v)).2 = (cell v).2) (l : Fin T) (e : ZMod 3)
    (hK : L.wa j + 941 < L.K) (hK' : L.wa j + 941 + 1 < L.K) {C : ℝ} {R : V → V → Prop} (C0 : 0 ≤ C) (hC : C ≤ Cm) (hR : St G I J d M L.u (L.wa j + 941) C R) :
    ∃ A : V → V → Prop, (Mat G (vs cell ⟨L.wa j + 941, hK⟩ (Qe l e)) (vs cell ⟨L.wa j + 941 + 1, hK'⟩ (Qe l e)) A ∧ Linked cell copies P l j e A) ∧
      (∀ v w, A v w → ¬ R v w) ∧ St G I J d M L.u (L.wa j + 941) (C + inc T C₁) fun v w => R v w ∨ A v w := by
  classical
  have : Fintype (Pk copies l j 0 e) := Fintype.ofFinite _
  have : Fintype (Pk copies l j 1 e) := Fintype.ofFinite _
  obtain ⟨α₀, a0⟩ := nameA E h hc l e 0 hK
  obtain ⟨α₁, a1⟩ := nameA E h hc l e 1 hK
  obtain ⟨γ₀, b0⟩ := nameB E h' hc' l e 0 hK'
  obtain ⟨γ₁, b1⟩ := nameB E h' hc' l e 1 hK'
  obtain ⟨m₀, m₁, k1, k2, k3, k4⟩ := nat_step E (j := j) (o := 941) (by norm_num) hK hK' C0 hC hR rfl (Qp_nonempty l e 0) rfl (Qp_nonempty l e 1) α₀ γ₀ α₁ γ₁
  refine ⟨_, ⟨?_, fun x y => ?_⟩, ?_, k4⟩
  · -- the union of the two matchings
    let A' : Bool → V → V → Prop := fun b => if b then Edg (fun p => (α₁ p : V)) (fun q => (γ₁ q : V)) m₁ else Edg (fun p => (α₀ p : V)) (fun q => (γ₀ q : V)) m₀
    let wb : Bool → Fin 10 := fun b => if b then 1 else 0
    have wbi : ∀ b b', wb b = wb b' → b = b' := by decide
    have key : Mat G (vs cell ⟨L.wa j + 941, hK⟩ (Qe l e)) (vs cell ⟨L.wa j + 941 + 1, hK'⟩ (Qe l e)) fun v w => ∃ b, True ∧ A' b v w := by
      refine mat_union (S := fun _ : Bool => True) (A := fun b => vs cell ⟨L.wa j + 941, hK⟩ (Qp l e (wb b))) (B := fun b => vs cell ⟨L.wa j + 941 + 1, hK'⟩ (Qp l e (wb b)))
        (fun b _ => ?_) (fun b b' v _ _ hv hv' => ?_) (fun b b' v _ _ hv hv' => ?_) (fun v hv => ?_) (fun b _ v hv => ?_) fun b _ v hv => ?_
      · cases b
        · exact edg_mat α₀ γ₀ m₀ fun p => (k1 p).1
        · exact edg_mat α₁ γ₁ m₁ fun p => (k2 p).1
      · exact wbi _ _ ((mem_filter.1 ((mem_vs _ _ _).1 hv).2).2.2.symm.trans (mem_filter.1 ((mem_vs _ _ _).1 hv').2).2.2)
      · exact wbi _ _ ((mem_filter.1 ((mem_vs _ _ _).1 hv).2).2.2.symm.trans (mem_filter.1 ((mem_vs _ _ _).1 hv').2).2.2)
      · obtain ⟨h1, h2⟩ := (mem_vs _ _ _).1 hv
        obtain ⟨-, h3, h4 | h4⟩ := mem_filter.1 h2
        · exact ⟨false, trivial, (mem_vs _ _ _).2 ⟨h1, mem_filter.2 ⟨mem_univ _, h3, h4⟩⟩⟩
        · exact ⟨true, trivial, (mem_vs _ _ _).2 ⟨h1, mem_filter.2 ⟨mem_univ _, h3, h4⟩⟩⟩
      all_goals
        obtain ⟨h1, h2⟩ := (mem_vs _ _ _).1 hv
        obtain ⟨-, h3, h4⟩ := mem_filter.1 h2
        refine (mem_vs _ _ _).2 ⟨h1, mem_filter.2 ⟨mem_univ _, h3, ?_⟩⟩
        cases b
        · exact .inl h4
        · exact .inr h4
    convert key using 3 with v w
    simp only [true_and, Bool.exists_bool, A']
    simp
  · refine (k3 x y).mono fun x y hxy => ?_
    obtain ⟨p, q, rfl, rfl, h | h⟩ := hxy
    · exact ⟨p, q, rfl, rfl, 0, _, _, a0 p, b0 q, .inl ⟨p, rfl, by rw [h]⟩⟩
    · exact ⟨p, q, rfl, rfl, 1, _, _, a1 p, b1 q, .inr ⟨p, rfl, by rw [h]⟩⟩
  · rintro v w (⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩)
    · exact (k1 p).2
    · exact (k2 p).2

end

end Decomp.Net
