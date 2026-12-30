module

public import Decomp.Place.Defs
public import Decomp.Commutator.Assembly

@[expose] public section

/-!
# Stages, words, classes and windows

Every level (stage, word) is divided into `30` classes (lot, position), at all stages. The cells are the triples (stage, word, class). A window
has six phases of `314` stages; in the phase `f` the lot `f mod 3` is active. The copies of the commutator in a phase stay in the levels with
one word; the class of a place is given by its wire and its colour.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset Realization Decomp.Commutator

noncomputable section

/-! ## The class of a place of the commutator -/

/-- The wire of a place: the wire of the principal colour at a common stage, the wire of its colour at a separate stage. -/
def wireOf : Vertex → Fin 10
  | .inl (i, false, x) => (num 1 i).symm x
  | .inl (i, true, x) => (num 1 i).symm ((F 1).symm x)
  | .inr (_, _, w, _) => w

/-- The lot of a place relatively to the active lot: `0` for the principal colour. -/
def lotOf : Vertex → Fin 3
  | .inl _ => 0
  | .inr (_, c, _, _) => c - 1

/-- (lot, position). -/
abbrev Cls : Type := Fin 3 × Fin 10

/-- The class of a place of the pattern if the lot `i` is active. -/
def cls (i : Fin 3) (ζ : Vertex) : Cls := (i + lotOf ζ, wireOf ζ)

lemma stageOf_le (ζ : Vertex) : stageOf ζ ≤ 313 := commutator.stage_le ζ

/-- At a given stage, the class determines the place. -/
lemma cls_inj {i : Fin 3} {ζ ζ' : Vertex} (h1 : stageOf ζ = stageOf ζ') (h2 : cls i ζ = cls i ζ') : ζ = ζ' := by
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  have h3 := add_left_cancel h3
  rcases ζ with ⟨k, _ | _, x⟩ | ⟨k, c, w, r⟩ <;> rcases ζ' with ⟨k', _ | _, x'⟩ | ⟨k', c', w', r'⟩ <;> simp only [stageOf] at h1
  · have : k = k' := by ext; omega
    subst this
    simp only [wireOf, EmbeddingLike.apply_eq_iff_eq] at h4; rw [h4]
  · omega
  · omega
  · omega
  · have : k = k' := by ext; omega
    subst this
    simp only [wireOf, EmbeddingLike.apply_eq_iff_eq] at h4; rw [h4]
  · omega
  · omega
  · omega
  · have e1 : k = k' := by ext; omega
    have e2 : r = r' := by ext; omega
    simp only [lotOf, sub_left_inj] at h3
    simp only [wireOf] at h4
    rw [e1, e2, h3, h4]

/-- The principal colour uses the active lot, and its wire is the position. -/
lemma cls_main (i : Fin 3) {t : ℕ} (ht : t ≤ 313) (w : Fin 10) : cls i (commutator.place 1 t w) = (i, w) := by
  change cls i (placeOf 1 t w) = (i, w)
  rcases stage_cases ht with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, r, rfl⟩
  · rw [placeOf_left]; simp [cls, lotOf, wireOf]
  · rw [placeOf_right]; simp [cls, lotOf, wireOf]
  · rw [placeOf_path]; simp [cls, lotOf, wireOf]

/-- At a separate stage the colour `c` uses the lot `i + c - 1`, and its wire is the position. -/
lemma cls_separate (i : Fin 3) (c : Fin 3) {t : ℕ} (ht : t ≤ 313) (hs : ¬ commutator.common t) (w : Fin 10) :
    cls i (commutator.place c t w) = (i + (c - 1), w) := by
  change cls i (placeOf c t w) = _
  rcases stage_cases ht with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, r, rfl⟩
  · exact absurd (.inl (by omega)) hs
  · exact absurd (.inr (by omega)) hs
  · rw [placeOf_path]; rfl

/-! ## The layout -/

/-- Words of `T` digits. -/
abbrev Word (T : ℕ) : Type := Fin T → ZMod 3

/-- **The layout**: `K` stages, `r` windows beginning at the stages `wa j`, levels of `30 u` vertices, except the short ones which have `30 u - t`. -/
structure Layout (T : ℕ) where
  K : ℕ
  r : ℕ
  u : ℕ
  t : ℕ
  wa : Fin r → ℕ
  Sh : Finset (Fin K × Word T)
  wa_end : ∀ j, wa j + 1884 ≤ K
  wa_even : ∀ j, Even (wa j)
  wa_disj : ∀ j j', j ≠ j' → wa j + 1884 ≤ wa j' ∨ wa j' + 1884 ≤ wa j
  sh_win : ∀ x ∈ Sh, ∀ j, (x.1 : ℕ) < wa j ∨ wa j + 1884 ≤ x.1
  t_le : 2 * t ≤ u

namespace Layout

variable {T : ℕ} (L : Layout T)

/-- (stage, word, class). -/
abbrev Cell : Type := Fin L.K × Word T × Cls

/-- (window, phase, word). -/
abbrev Ty : Type := Fin L.r × Fin 6 × Word T

/-- The active lot of a phase. -/
def lot (f : Fin 6) : Fin 3 := ⟨f % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The stage of a place of a copy. -/
def stg (τ : L.Ty) (ζ : Vertex) : Fin L.K := ⟨L.wa τ.1 + 314 * τ.2.1 + stageOf ζ, by
  have := L.wa_end τ.1; have := stageOf_le ζ; have := τ.2.1.2; omega⟩

/-- The cell of a role. -/
def role (τ : L.Ty) (ζ : Vertex) : L.Cell := (L.stg τ ζ, τ.2.2, cls (lot τ.2.1) ζ)

open Classical in
/-- The quota of a cell. -/
def quota (c : L.Cell) : ℕ := L.u - if (c.1, c.2.1) ∈ L.Sh ∧ c.2.2 = (0, 0) then L.t else 0

/-- The window and the phase are determined by the stage. -/
lemma stg_inj {τ τ' : L.Ty} {ζ ζ' : Vertex} (h : L.stg τ ζ = L.stg τ' ζ') : τ.1 = τ'.1 ∧ τ.2.1 = τ'.2.1 ∧ stageOf ζ = stageOf ζ' := by
  have h0 : L.wa τ.1 + 314 * τ.2.1 + stageOf ζ = L.wa τ'.1 + 314 * τ'.2.1 + stageOf ζ' := congrArg Fin.val h
  have a1 := stageOf_le ζ
  have a2 := stageOf_le ζ'
  have a3 := τ.2.1.2
  have a4 := τ'.2.1.2
  have e1 : τ.1 = τ'.1 := by
    by_contra c
    rcases L.wa_disj _ _ c with h | h <;> omega
  rw [e1] at h0
  have e2 : (τ.2.1 : ℕ) = τ'.2.1 := by omega
  exact ⟨e1, Fin.ext e2, by omega⟩

lemma role_inj {τ τ' : L.Ty} {ζ ζ' : Vertex} (h : L.role τ ζ = L.role τ' ζ') : τ = τ' ∧ ζ = ζ' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  obtain ⟨e1, e2, e3⟩ := L.stg_inj h1
  rw [e2] at h3
  exact ⟨Prod.ext e1 (Prod.ext e2 h2), cls_inj e3 h3⟩

/-- **The plan** for the sides `sd` of the stages. -/
def plan {σ : Type} (sd : ℕ → σ) : Plan σ Vertex where
  Cell := L.Cell
  Ty := L.Ty
  q := L.quota
  side c := sd c.1
  qT _ := L.u
  role := L.role

/-- The conditions on the sizes, at the scale `n`; `M` is the number of vertices of a part. -/
structure Good (a c₀ : ℝ) (n M : ℕ) {σ : Type} [DecidableEq σ] (sd : ℕ → σ) : Prop where
  total : ∀ s, M + L.t * #(L.Sh.filter fun x => sd x.1 = s) = 30 * 3 ^ T * L.u * #(univ.filter fun k : Fin L.K => sd k = s)
  stages : L.K ≤ n
  short : L.t ≤ n
  dens : (n : ℝ) ^ (-a / 1000) * M ≤ L.u
  full : 30 * 3 ^ T * L.u ≤ M
  load : (6 * L.r * 3 ^ T * L.u : ℝ) ≤ (n : ℝ) ^ (-c₀) * M

variable {L}

lemma quota_role (τ : L.Ty) (ζ : Vertex) : L.quota (L.role τ ζ) = L.u := by
  classical
  unfold quota
  rw [if_neg, Nat.sub_zero]
  rintro ⟨h, -⟩
  have h1 := L.sh_win _ h τ.1
  have h2 : ((L.role τ ζ).1 : ℕ) = L.wa τ.1 + 314 * τ.2.1 + stageOf ζ := rfl
  have a1 := stageOf_le ζ
  have a3 := τ.2.1.2
  simp only [h2] at h1
  omega

lemma quota_le (c : L.Cell) : L.quota c ≤ L.u ∧ L.u ≤ L.quota c + L.t ∧ L.u ≤ 2 * L.quota c := by
  have := L.t_le
  unfold quota
  split_ifs <;> omega

lemma card_word (T : ℕ) : Fintype.card (Word T) = 3 ^ T := by simp [Word, ZMod.card]

open Classical in
/-- The vertices of a level. -/
lemma sum_level (x : Fin L.K × Word T) : ∑ c : Cls, L.quota (x.1, x.2, c) + (if x ∈ L.Sh then L.t else 0) = 30 * L.u := by
  have h0 := L.t_le
  have e : ∀ c : Cls, L.quota (x.1, x.2, c) + (if c = (0, 0) then (if x ∈ L.Sh then L.t else 0) else 0) = L.u := by
    intro c
    unfold quota
    by_cases h1 : x ∈ L.Sh <;> by_cases h2 : c = (0, 0) <;> simp [h1, h2] <;> omega
  have h1 : ∑ c : Cls, (L.quota (x.1, x.2, c) + (if c = (0, 0) then (if x ∈ L.Sh then L.t else 0) else 0)) = 30 * L.u := by
    rw [sum_congr rfl fun c _ => e c]; simp
  rw [sum_add_distrib, sum_ite_eq' univ] at h1
  simpa using h1

variable {σ : Type} [DecidableEq σ] {sd : ℕ → σ} {a c₀ : ℝ} {n M : ℕ}

lemma sum_side (s : σ) : ∑ c ∈ univ.filter (fun c : L.Cell => sd c.1 = s), L.quota c + L.t * #(L.Sh.filter fun x => sd x.1 = s) =
    30 * 3 ^ T * L.u * #(univ.filter fun k : Fin L.K => sd k = s) := by
  classical
  have e1 : ∑ c ∈ univ.filter (fun c : L.Cell => sd c.1 = s), L.quota c = ∑ x : Fin L.K × Word T, if sd x.1 = s then ∑ c : Cls, L.quota (x.1, x.2, c) else 0 := by
    rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  have e2 : L.t * #(L.Sh.filter fun x => sd x.1 = s) = ∑ x : Fin L.K × Word T, if sd x.1 = s then (if x ∈ L.Sh then L.t else 0) else 0 := by
    have : ∑ x : Fin L.K × Word T, (if sd x.1 = s then (if x ∈ L.Sh then L.t else 0) else 0) = ∑ x ∈ L.Sh.filter (fun x => sd x.1 = s), L.t := by
      rw [sum_filter, ← sum_filter_mem (S := L.Sh)]
      refine sum_congr rfl fun x _ => ?_
      by_cases h1 : sd x.1 = s
      · by_cases h2 : x ∈ L.Sh
        · rw [if_pos h1, if_pos h2, if_pos h2, if_pos h1]
        · rw [if_pos h1, if_neg h2, if_neg h2]
      · by_cases h2 : x ∈ L.Sh
        · rw [if_neg h1, if_pos h2, if_neg h1]
        · rw [if_neg h1, if_neg h2]
    rw [this, sum_const, smul_eq_mul, mul_comm]
  rw [e1, e2, ← sum_add_distrib]
  have e3 : ∀ x : Fin L.K × Word T, ((if sd x.1 = s then ∑ c : Cls, L.quota (x.1, x.2, c) else 0) + if sd x.1 = s then (if x ∈ L.Sh then L.t else 0) else 0) =
      if sd x.1 = s then 30 * L.u else 0 := fun x => by
    split_ifs with h1 h2
    · rw [← sum_level x, if_pos h2]
    · rw [← sum_level x, if_neg h2]
    · rfl
  rw [sum_congr rfl fun x _ => e3 x, Fintype.sum_prod_type]
  have e4 : ∀ k : Fin L.K, ∑ _z : Word T, (if sd k = s then 30 * L.u else 0) = if sd k = s then 3 ^ T * (30 * L.u) else 0 := fun k => by
    split_ifs <;> simp [card_word]
  rw [sum_congr rfl fun k _ => e4 k, ← sum_filter, sum_const, smul_eq_mul]; ring
where
  sum_filter_mem {X : Type} [Fintype X] [DecidableEq X] {S : Finset X} {f : X → ℕ} : ∑ x, (if x ∈ S then f x else 0) = ∑ x ∈ S, f x := by simp

end Layout

end

end Decomp.Place
