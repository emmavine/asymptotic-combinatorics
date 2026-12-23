module

public import Mathlib

/-!
# Rotations and closing (deterministic part of Lemma 5.2)

Paths and cycles are lists of vertices without repetition. A path is read from its first to its
last vertex; a cycle is closed by the edge from the last vertex to the first.
-/

@[expose] public section

open Finset

namespace Tours

variable {V : Type*}

/-- The pairs of consecutive elements of a list. -/
def prs : List V → List (V × V)
  | a :: b :: l => (a, b) :: prs (b :: l)
  | _ => []

/-- The cost of a path. -/
def lcost (ℓ : V → V → ℝ) : List V → ℝ
  | a :: b :: l => ℓ a b + lcost ℓ (b :: l)
  | _ => 0

/-- The cost of a cycle. -/
def ccost (ℓ : V → V → ℝ) : List V → ℝ
  | [] => 0
  | a :: l => lcost ℓ (a :: l ++ [a])

lemma prs_append (p : List V) (i : V) (q : List V) :
    prs (p ++ i :: q) = prs (p ++ [i]) ++ prs (i :: q) := by
  induction p with
  | nil => simp [prs]
  | cons a p ih =>
    cases p with
    | nil => simp [prs]
    | cons b p =>
      simp only [List.cons_append, prs] at ih ⊢
      rw [ih]

lemma lcost_append (ℓ : V → V → ℝ) (p : List V) (i : V) (q : List V) :
    lcost ℓ (p ++ i :: q) = lcost ℓ (p ++ [i]) + lcost ℓ (i :: q) := by
  induction p with
  | nil => simp [lcost]
  | cons a p ih =>
    cases p with
    | nil => simp [lcost]
    | cons b p =>
      simp only [List.cons_append, lcost] at ih ⊢
      rw [ih]; ring

lemma lcost_concat (ℓ : V → V → ℝ) (p : List V) (i j : V) (q : List V) :
    lcost ℓ (p ++ i :: j :: q) = lcost ℓ (p ++ [i]) + ℓ i j + lcost ℓ (j :: q) := by
  rw [lcost_append]; simp only [lcost]; ring

lemma lcost_nonneg {ℓ : V → V → ℝ} (h : ∀ a b, 0 ≤ ℓ a b) : ∀ l : List V, 0 ≤ lcost ℓ l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: l => add_nonneg (h a b) (lcost_nonneg h (b :: l))

lemma lcost_reverse {ℓ : V → V → ℝ} (h : ∀ a b, ℓ a b = ℓ b a) :
    ∀ l : List V, lcost ℓ l.reverse = lcost ℓ l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := lcost_reverse h (b :: l)
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
    rw [lcost_concat, ih, h b a]
    simp only [lcost]; ring

lemma mem_prs_reverse {p q : V} : ∀ l : List V, (p, q) ∈ prs l.reverse ↔ (q, p) ∈ prs l
  | [] => by simp [prs]
  | [_] => by simp [prs]
  | a :: b :: l => by
    have ih := mem_prs_reverse (p := p) (q := q) (b :: l)
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
    rw [prs_append, List.mem_append, ih]
    simp only [prs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inr h
      · exact Or.inl ⟨h2, h1⟩
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl h

lemma prs_mem {p q : V} : ∀ {l : List V}, (p, q) ∈ prs l → p ∈ l ∧ q ∈ l
  | [], h => by simp [prs] at h
  | [_], h => by simp [prs] at h
  | a :: b :: l, h => by
    simp only [prs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have := prs_mem h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

/-- Consecutive in one of the two directions. -/
def Nb (Q : List V) (y z : V) : Prop := (y, z) ∈ prs Q ∨ (z, y) ∈ prs Q

lemma Nb.symm {Q : List V} {y z : V} (h : Nb Q y z) : Nb Q z y := Or.symm h

/-- One rotation: the edge `yx` is added at the last vertex `x` and `yz` is removed. -/
def Rot (J : V → V → Prop) (Q Q' : List V) : Prop :=
  ∃ A y z B x, Q = A ++ y :: z :: B ∧ (z :: B).getLast? = some x ∧ J x y ∧
    Q' = A ++ y :: (z :: B).reverse

/-- Paths obtained by at most `i` rotations. -/
inductive RReach (J : V → V → Prop) (Q₀ : List V) : ℕ → List V → Prop
  | refl : RReach J Q₀ 0 Q₀
  | step {i Q Q'} : RReach J Q₀ i Q → Rot J Q Q' → RReach J Q₀ (i+1) Q'
  | wait {i Q} : RReach J Q₀ i Q → RReach J Q₀ (i+1) Q

variable {J : V → V → Prop} {Q₀ : List V}

lemma Rot.perm {Q Q' : List V} (h : Rot J Q Q') : Q'.Perm Q := by
  obtain ⟨A, y, z, B, x, rfl, -, -, rfl⟩ := h
  exact List.Perm.append_left _ (List.Perm.cons _ (List.reverse_perm _))

lemma RReach.perm {i : ℕ} {Q : List V} (h : RReach J Q₀ i Q) : Q.Perm Q₀ := by
  induction h with
  | refl => exact List.Perm.refl _
  | step _ h2 ih => exact h2.perm.trans ih
  | wait _ ih => exact ih

lemma RReach.head {i : ℕ} {Q : List V} (h : RReach J Q₀ i Q) : Q.head? = Q₀.head? := by
  induction h with
  | refl => rfl
  | step _ h2 ih =>
    obtain ⟨A, y, z, B, x, rfl, -, -, rfl⟩ := h2
    rw [← ih]; cases A <;> simp
  | wait _ ih => exact ih

lemma Rot.cost {ℓ : V → V → ℝ} (h0 : ∀ a b, 0 ≤ ℓ a b) (hs : ∀ a b, ℓ a b = ℓ b a) {B₀ : ℝ}
    (hJ : ∀ a b, J a b → ℓ a b ≤ B₀) {Q Q' : List V} (h : Rot J Q Q') :
    lcost ℓ Q' ≤ lcost ℓ Q + B₀ := by
  obtain ⟨A, y, z, B, x, rfl, hx, hxy, rfl⟩ := h
  obtain ⟨C, hC⟩ := List.getLast?_eq_some_iff.1 hx
  have h1 : (z :: B).reverse = x :: C.reverse := by rw [hC]; simp
  rw [lcost_concat, h1, lcost_concat, ← h1, lcost_reverse hs]
  have := hJ x y hxy
  rw [hs y x]
  linarith [h0 y z]

lemma RReach.cost {ℓ : V → V → ℝ} (h0 : ∀ a b, 0 ≤ ℓ a b) (hs : ∀ a b, ℓ a b = ℓ b a) {B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) (hJ : ∀ a b, J a b → ℓ a b ≤ B₀) {i : ℕ} {Q : List V} (h : RReach J Q₀ i Q) :
    lcost ℓ Q ≤ lcost ℓ Q₀ + i * B₀ := by
  induction h with
  | refl => simp
  | step _ h2 ih => have := h2.cost h0 hs hJ; push_cast; linarith
  | wait _ ih => push_cast; linarith

/-- The possible last vertices after at most `i` rotations. -/
def EndS (J : V → V → Prop) (Q₀ : List V) (i : ℕ) (x : V) : Prop :=
  ∃ Q, RReach J Q₀ i Q ∧ Q.getLast? = some x

lemma EndS.mono {i : ℕ} {x : V} (h : EndS J Q₀ i x) : EndS J Q₀ (i+1) x := by
  obtain ⟨Q, h1, h2⟩ := h; exact ⟨Q, h1.wait, h2⟩

lemma last_rot (A B : List V) (y z : V) :
    (A ++ y :: (z :: B).reverse).getLast? = some z := by
  rw [List.reverse_cons, show A ++ y :: (B.reverse ++ [z]) = (A ++ y :: B.reverse) ++ [z] by simp,
    List.getLast?_concat]

/-- An edge of the initial path which has been broken has an end among the possible ends. -/
lemma RReach.inv {i : ℕ} {Q : List V} (h : RReach J Q₀ i Q) :
    ∀ y z, Nb Q₀ y z → Nb Q y z ∨ EndS J Q₀ i y ∨ EndS J Q₀ i z := by
  induction h with
  | refl => exact fun y z h => Or.inl h
  | wait _ ih =>
    intro y z h
    rcases ih y z h with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h.mono), Or.inr (Or.inr h.mono)]
  | @step i Q Q' h1 h2 ih =>
    have hr := h1.step h2
    obtain ⟨A, y₀, z₀, B, x, rfl, hx, hxy, rfl⟩ := h2
    have hz₀ : EndS J Q₀ (i+1) z₀ := ⟨_, hr, last_rot _ _ _ _⟩
    have key : ∀ p q, (p, q) ∈ prs (A ++ y₀ :: z₀ :: B) →
        Nb (A ++ y₀ :: (z₀ :: B).reverse) p q ∨ q = z₀ := by
      intro p q h
      rw [prs_append, List.mem_append] at h
      simp only [prs, List.mem_cons, Prod.mk.injEq] at h
      rcases h with h | ⟨-, h⟩ | h
      · left; left; rw [prs_append, List.mem_append]; exact Or.inl h
      · exact Or.inr h
      · left; right
        obtain ⟨C, hC⟩ := List.getLast?_eq_some_iff.1 hx
        have h3 : (z₀ :: B).reverse = x :: C.reverse := by rw [hC]; simp
        rw [prs_append, List.mem_append]
        right
        rw [h3]
        simp only [prs, List.mem_cons]
        right
        rw [← h3, mem_prs_reverse]; exact h
    intro y z h
    rcases ih y z h with (h | h) | h | h
    · rcases key y z h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (h ▸ hz₀))
    · rcases key z y h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl (h ▸ hz₀))
    · exact Or.inr (Or.inl h.mono)
    · exact Or.inr (Or.inr h.mono)

/-- In a list without repetition, the neighbours of `y` in `A ++ y :: z :: B`. -/
lemma nb_of_split {A B : List V} {y z w : V} (hnd : (A ++ y :: z :: B).Nodup)
    (h : Nb (A ++ y :: z :: B) y w) : w = z ∨ A.getLast? = some w := by
  have hyA : y ∉ A := fun h => by
    have := (List.nodup_append.1 hnd).2.2 y h y (by simp); exact this rfl
  have hyB : y ∉ z :: B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  rcases h with h | h
  · rw [prs_append, List.mem_append] at h
    simp only [prs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with h | ⟨-, h⟩ | h
    · -- `y` is last in `A ++ [y]`
      exfalso
      rcases List.eq_nil_or_concat A with rfl | ⟨A', a, rfl⟩
      · simp [prs] at h
      · rw [List.concat_eq_append, List.append_assoc, List.singleton_append, prs_append,
          List.mem_append] at h
        simp only [prs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        rcases h with h | ⟨h, -⟩
        · exact hyA (by simpa using (prs_mem h).1)
        · exact hyA (by simp [h])
    · exact Or.inl h
    · exact absurd (prs_mem h).1 hyB
  · rw [prs_append, List.mem_append] at h
    simp only [prs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with h | ⟨-, h⟩ | h
    · rcases List.eq_nil_or_concat A with rfl | ⟨A', a, rfl⟩
      · simp [prs] at h
      · rw [List.concat_eq_append, List.append_assoc, List.singleton_append, prs_append,
          List.mem_append] at h
        simp only [prs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        rcases h with h | ⟨h, -⟩
        · exact absurd (by simpa using (prs_mem h).2) hyA
        · right; simp [h]
    · exact absurd (by simp [h]) hyB
    · exact absurd (prs_mem h).2 hyB

lemma split_of_mem {Q : List V} {x y : V} (hy : y ∈ Q) (hx : Q.getLast? = some x) (hne : y ≠ x) :
    ∃ A z B, Q = A ++ y :: z :: B ∧ (z :: B).getLast? = some x := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
  cases B with
  | nil => simp at hx; exact absurd hx hne
  | cons z B => exact ⟨A, z, B, rfl, by simpa using hx⟩

/-- **Pósa's lemma**, pointwise: a neighbour of a possible end is close to a possible end. -/
lemma posa_point (hnd : Q₀.Nodup) {i : ℕ} {Q : List V} {x y : V} (hQ : RReach J Q₀ i Q)
    (hx : Q.getLast? = some x) (hxy : J x y) (hne : y ≠ x) (hy : y ∈ Q₀) :
    ∃ z, EndS J Q₀ (i+1) z ∧ (y = z ∨ Nb Q₀ y z) := by
  classical
  by_contra hcon
  push Not at hcon
  have hyQ : y ∈ Q := hQ.perm.mem_iff.2 hy
  obtain ⟨A, z, B, rfl, hlast⟩ := split_of_mem hyQ hx hne
  have hz : EndS J Q₀ (i+1) z :=
    ⟨_, hQ.step ⟨A, y, z, B, x, rfl, hlast, hxy, rfl⟩, last_rot _ _ _ _⟩
  have hndQ := hQ.perm.nodup_iff.2 hnd
  -- every neighbour of `y` in `Q₀` is the predecessor of `y` in `Q`
  have h1 : ∀ w, Nb Q₀ y w → A.getLast? = some w := by
    intro w hw
    rcases hQ.inv y w hw with h | h | h
    · rcases nb_of_split hndQ h with rfl | h
      · exact absurd hw (hcon _ hz).2
      · exact h
    · exact absurd rfl (hcon _ h.mono).1
    · exact absurd hw (hcon _ h.mono).2
  -- `y` is not the last vertex of `Q₀`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, Q₀.getLast? = some x₀ :=
    Option.isSome_iff_exists.1 (by
      rw [List.getLast?_isSome]; exact List.ne_nil_of_mem hy)
  have hyx₀ : y ≠ x₀ := fun h => by
    have : ∀ j, EndS J Q₀ j x₀ := fun j => by
      induction j with
      | zero => exact ⟨Q₀, RReach.refl, hx₀⟩
      | succ j ih => exact ih.mono
    exact (hcon _ (this _)).1 h
  obtain ⟨A₀, z₀, B₀, hQ₀, -⟩ := split_of_mem hy hx₀ hyx₀
  have h2 : A.getLast? = some z₀ := h1 z₀ (Or.inl (by rw [hQ₀, prs_append]; simp [prs]))
  rcases List.eq_nil_or_concat A₀ with rfl | ⟨A', a, rfl⟩
  · -- `y` is the first vertex of both paths
    have h3 := hQ.head
    rw [hQ₀] at h3
    cases A with
    | nil => simp at h2
    | cons a A =>
      simp only [List.cons_append, List.head?_cons, List.nil_append, Option.some.injEq] at h3
      have := (List.nodup_cons.1 hndQ).1
      exact this (by rw [h3]; simp)
  · have h3 : A.getLast? = some a := h1 a (Or.inr (by
      rw [hQ₀, List.concat_eq_append, List.append_assoc, List.singleton_append, prs_append]
      simp [prs]))
    rw [h2] at h3
    simp only [Option.some.injEq] at h3
    rw [hQ₀, h3] at hnd
    have := (List.nodup_append.1 hnd).2.2 a (by simp) a (by simp)
    exact this rfl

/-! ## Growth of the set of ends -/

section growth
variable [Fintype V] [DecidableEq V]

/-- The expansion properties of the graph `J₀`. -/
structure Expand0 (J : V → V → Prop) (h : ℝ) : Prop where
  symm : ∀ a b, J a b → J b a
  irrefl : ∀ a, ¬ J a a
  nbr : ∀ R : Finset V, (#R : ℝ) ≤ h → ∀ T : Finset V, (∀ u ∈ R, ∀ v, J u v → v ∈ T) →
    12 * #R ≤ #T
  big : ∀ R T : Finset V, h < #R → h < #T → ∃ u ∈ R, ∃ v ∈ T, J u v

open Classical in
/-- The possible ends as a finite set. -/
noncomputable def endF (J : V → V → Prop) (Q₀ : List V) (i : ℕ) : Finset V := {x | EndS J Q₀ i x}

lemma card_nb_le (hnd : Q₀.Nodup) (R S : Finset V) (hS : ∀ y ∈ S, ∃ z ∈ R, Nb Q₀ y z) :
    #S ≤ 2 * #R := by
  classical
  have key : ∀ z, #{y | Nb Q₀ y z} ≤ 2 := by
    intro z
    by_cases hz : z ∈ Q₀
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hz
      have hsub : ({y | Nb (A ++ z :: B) y z} : Finset V)
          ⊆ (A.getLast?.toFinset) ∪ (B.head?.toFinset) := by
        intro w hw
        have hw := (mem_filter.1 hw).2.symm
        rw [mem_union, Option.mem_toFinset, Option.mem_toFinset]
        cases B with
        | cons b B =>
          rcases nb_of_split hnd hw with rfl | h
          · right; simp
          · left; exact h
        | nil =>
          left
          rcases List.eq_nil_or_concat A with rfl | ⟨A', a, rfl⟩
          · rcases hw with h | h <;> simp [prs] at h
          · have hzA : z ∉ A'.concat a := fun h => by
              have := (List.nodup_append.1 hnd).2.2 z h z (by simp); exact this rfl
            have he : prs (A'.concat a ++ [z]) = prs (A' ++ [a]) ++ [(a, z)] := by
              rw [List.concat_eq_append, List.append_assoc, List.singleton_append, prs_append]
              rfl
            unfold Nb at hw
            rw [he] at hw
            simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
              or_false] at hw
            rcases hw with (h | ⟨h, -⟩) | (h | ⟨h, -⟩)
            · exact absurd (by simpa using (prs_mem h).1) hzA
            · exact absurd (by simp [h]) hzA
            · exact absurd (by simpa using (prs_mem h).2) hzA
            · simp [h]
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      have h1 : ∀ o : Option V, #o.toFinset ≤ 1 := fun o => by cases o <;> simp
      have := h1 A.getLast?; have := h1 B.head?; omega
    · have : ({y | Nb Q₀ y z} : Finset V) = ∅ := by
        refine filter_eq_empty_iff.2 fun y _ h => ?_
        rcases h with h | h
        exacts [hz (prs_mem h).2, hz (prs_mem h).1]
      rw [this]; simp
  have hsub : S ⊆ R.biUnion fun z => {y | Nb Q₀ y z} := by
    intro y hy
    obtain ⟨z, hz, h⟩ := hS y hy
    exact mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨mem_univ _, h⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun z _ => key z).trans ?_
  rw [sum_const, smul_eq_mul, mul_comm]

/-- No possible end within `i₀` rotations has a neighbour outside the path. -/
def Stuck (J : V → V → Prop) (Q₀ : List V) (i₀ : ℕ) : Prop :=
  ∀ x, EndS J Q₀ i₀ x → ∀ y, J x y → y ∈ Q₀

lemma EndS.mono_le {i j : ℕ} (hij : i ≤ j) {x : V} (h : EndS J Q₀ i x) : EndS J Q₀ j x := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih.mono

lemma growth {h : ℝ} (hJ : Expand0 J h) (hnd : Q₀.Nodup) (hne : Q₀ ≠ []) {i₀ : ℕ}
    (hst : Stuck J Q₀ i₀) : ∀ i ≤ i₀, (4 ^ i : ℝ) ≤ #(endF J Q₀ i) ∨ h < #(endF J Q₀ i) := by
  classical
  intro i
  induction i with
  | zero =>
    intro _
    left
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, Q₀.getLast? = some x₀ :=
      Option.isSome_iff_exists.1 (by rw [List.getLast?_isSome]; exact hne)
    have : x₀ ∈ endF J Q₀ 0 := mem_filter.2 ⟨mem_univ _, Q₀, RReach.refl, hx₀⟩
    have := card_pos.2 ⟨x₀, this⟩
    simpa using this
  | succ i ih =>
    intro hi
    have hsub : endF J Q₀ i ⊆ endF J Q₀ (i+1) := fun x hx =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.mono⟩
    by_cases hbig : h < #(endF J Q₀ i)
    · right; refine hbig.trans_le ?_; exact_mod_cast card_le_card hsub
    · have h4 := (ih (by omega)).resolve_right hbig
      left
      obtain ⟨NB, hNBm'⟩ : ∃ NB : Finset V, ∀ y, y ∈ NB ↔ ∃ z ∈ endF J Q₀ (i+1), Nb Q₀ y z :=
        ⟨univ.filter fun y => ∃ z ∈ endF J Q₀ (i+1), Nb Q₀ y z, fun y => by simp⟩
      have hNBm : ∀ y ∈ NB, ∃ z ∈ endF J Q₀ (i+1), Nb Q₀ y z := fun y => (hNBm' y).1
      have h1 := hJ.nbr (endF J Q₀ i) (not_lt.1 hbig)
        (endF J Q₀ (i+1) ∪ NB) (by
          intro x hx y hxy
          have hx := (mem_filter.1 hx).2
          have hyQ := hst x (hx.mono_le (by omega)) y hxy
          obtain ⟨Q, hQ, hlast⟩ := hx
          obtain ⟨z, hz, h⟩ := posa_point hnd hQ hlast hxy
            (fun h => hJ.irrefl x (h ▸ hxy)) hyQ
          have hz' : z ∈ endF J Q₀ (i+1) := mem_filter.2 ⟨mem_univ _, hz⟩
          rcases h with rfl | h
          · exact mem_union_left _ hz'
          · exact mem_union_right _ ((hNBm' y).2 ⟨z, hz', h⟩))
      have h2 := card_union_le (endF J Q₀ (i+1)) NB
      have h3 : #NB ≤ 2 * #(endF J Q₀ (i+1)) :=
        card_nb_le hnd _ _ fun y hy => hNBm y hy
      have h5 : 4 * #(endF J Q₀ i) ≤ #(endF J Q₀ (i+1)) := by omega
      have h6 : (4 * #(endF J Q₀ i) : ℝ) ≤ #(endF J Q₀ (i+1)) := by exact_mod_cast h5
      rw [pow_succ]; linarith

lemma many_ends {h : ℝ} (hJ : Expand0 J h) (hhn : h < Fintype.card V) (hnd : Q₀.Nodup)
    (hne : Q₀ ≠ []) {i₀ : ℕ} (hi₀ : (Fintype.card V : ℝ) < 4 ^ i₀) (hst : Stuck J Q₀ i₀) :
    h < #(endF J Q₀ i₀) := by
  rcases growth hJ hnd hne hst i₀ le_rfl with h1 | h1
  · have : (#(endF J Q₀ i₀) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    linarith
  · exact h1

/-- The costs are symmetric and nonnegative, and at most `B₀` on the edges of `J`. -/
structure CostOK (J : V → V → Prop) (ℓ : V → V → ℝ) (B₀ : ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ ℓ a b
  symm : ∀ a b, ℓ a b = ℓ b a
  B : 0 ≤ B₀
  le : ∀ a b, J a b → ℓ a b ≤ B₀

/-- **Extension or closing.** -/
theorem extend_or_close {h : ℝ} (hJ : Expand0 J h)
    (h1 : 1 ≤ h) (hhn : h < Fintype.card V) (hnd : Q₀.Nodup) (hne : Q₀ ≠ []) {i₀ : ℕ}
    (hi₀ : (Fintype.card V : ℝ) < 4 ^ i₀) :
    (∃ Q : List V, Q.Perm Q₀ ∧ (∀ ℓ B₀, CostOK J ℓ B₀ → lcost ℓ Q ≤ lcost ℓ Q₀ + 2 * i₀ * B₀) ∧
      ∃ x y, Q.getLast? = some x ∧ J x y ∧ y ∉ Q₀) ∨
    ∃ Pr : Finset (V × V), h ^ 2 ≤ #Pr ∧ ∀ p ∈ Pr, p.1 ≠ p.2 ∧ ∃ Q : List V, Q.Perm Q₀ ∧
      (∀ ℓ B₀, CostOK J ℓ B₀ → lcost ℓ Q ≤ lcost ℓ Q₀ + 2 * i₀ * B₀) ∧ Q.head? = some p.1 ∧ Q.getLast? = some p.2 := by
  classical
  by_cases hst : Stuck J Q₀ i₀
  swap
  · left
    unfold Stuck at hst
    push Not at hst
    obtain ⟨x, ⟨Q, hQ, hx⟩, y, hxy, hy⟩ := hst
    refine ⟨Q, hQ.perm, ?_, x, y, hx, hxy, hy⟩
    intro ℓ B₀ hc
    have := hQ.cost hc.nonneg hc.symm hc.B hc.le
    have : 0 ≤ (i₀:ℝ) * B₀ := mul_nonneg (Nat.cast_nonneg _) hc.B
    linarith
  have hR := many_ends hJ hhn hnd hne hi₀ hst
  have hmem : ∀ x ∈ endF J Q₀ i₀, ∃ Q, RReach J Q₀ i₀ Q ∧ Q.getLast? = some x := fun x hx =>
    (mem_filter.1 hx).2
  choose! P hP1 hP2 using hmem
  have hrev : ∀ x ∈ endF J Q₀ i₀, (P x).reverse.Perm Q₀ := fun x hx =>
    (List.reverse_perm _).trans (hP1 x hx).perm
  by_cases hst2 : ∀ x ∈ endF J Q₀ i₀, Stuck J (P x).reverse i₀
  swap
  · left
    push Not at hst2
    obtain ⟨x, hx, hst2⟩ := hst2
    unfold Stuck at hst2
    push Not at hst2
    obtain ⟨x', ⟨Q, hQ, hx'⟩, y, hxy, hy⟩ := hst2
    refine ⟨Q, hQ.perm.trans (hrev x hx), ?_, x', y, hx', hxy,
      fun h => hy ((hrev x hx).mem_iff.2 h)⟩
    intro ℓ B₀ hc
    have a1 := hQ.cost hc.nonneg hc.symm hc.B hc.le
    have a2 := (hP1 x hx).cost hc.nonneg hc.symm hc.B hc.le
    rw [lcost_reverse hc.symm] at a1
    linarith
  right
  have hR2 : ∀ x ∈ endF J Q₀ i₀, h < #(endF J (P x).reverse i₀) := fun x hx =>
    many_ends hJ hhn ((hrev x hx).nodup_iff.2 hnd)
      (fun h => hne (List.Perm.nil_eq (h ▸ hrev x hx)).symm) hi₀ (hst2 x hx)
  refine ⟨(endF J Q₀ i₀).biUnion fun x => (endF J (P x).reverse i₀).image fun y => (x, y),
    ?_, ?_⟩
  · rw [card_biUnion]
    · have h2 : ∀ x ∈ endF J Q₀ i₀, h ≤ (#((endF J (P x).reverse i₀).image fun y => (x, y)) : ℝ) := by
        intro x hx
        rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).2]
        exact (hR2 x hx).le
      push_cast
      calc h ^ 2 = h * h := by ring
        _ ≤ #(endF J Q₀ i₀) * h := by gcongr
        _ = ∑ _x ∈ endF J Q₀ i₀, h := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum h2
    · intro x _ x' _ hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨y, -, rfl⟩ := mem_image.1 hp
      obtain ⟨y', -, h⟩ := mem_image.1 hp'
      exact hne (Prod.mk.inj h).1.symm
  · intro p hp
    obtain ⟨x, hx, hp⟩ := mem_biUnion.1 hp
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
    obtain ⟨Q, hQ, hlast⟩ := (mem_filter.1 hy).2
    have hhead : Q.head? = some x := by rw [hQ.head, List.head?_reverse, hP2 x hx]
    have hperm := hQ.perm.trans (hrev x hx)
    refine ⟨?_, Q, hperm, ?_, hhead, hlast⟩
    · -- a path with one vertex cannot have many ends
      intro hxy
      change x = y at hxy
      subst hxy
      have hQnd := hperm.nodup_iff.2 hnd
      obtain ⟨t, rfl⟩ : ∃ t, Q = x :: t := by
        cases Q with
        | nil => simp at hhead
        | cons a t => simp at hhead; exact ⟨t, by rw [hhead]⟩
      cases t with
      | cons b t =>
        have : x ∈ b :: t := by
          have h3 : (b :: t).getLast? = some x := by simpa using hlast
          exact List.mem_of_getLast? h3
        exact (List.nodup_cons.1 hQnd).1 this
      | nil =>
        have hall : endF J Q₀ i₀ ⊆ {x} := by
          intro z hz
          obtain ⟨Q', hQ', hz'⟩ := (mem_filter.1 hz).2
          have h3 := List.mem_of_getLast? hz'
          rw [hQ'.perm.mem_iff, ← hperm.mem_iff] at h3
          simpa using h3
        have := card_le_card hall
        rw [card_singleton] at this
        have h4 : (#(endF J Q₀ i₀) : ℝ) ≤ 1 := by exact_mod_cast this
        linarith
    · intro ℓ B₀ hc
      have a1 := hQ.cost hc.nonneg hc.symm hc.B hc.le
      have a2 := (hP1 x hx).cost hc.nonneg hc.symm hc.B hc.le
      rw [lcost_reverse hc.symm] at a1
      linarith

end growth

end Tours
