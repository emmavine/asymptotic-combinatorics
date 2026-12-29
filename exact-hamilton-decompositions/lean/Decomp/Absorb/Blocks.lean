module

public import Decomp.Absorb.Law
public import Decomp.Absorb.Transfer
public import Decomp.Mask.Family

@[expose] public section

/-!
# The restrictions of the private sectors, and the neighbourhoods of the vertices
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Decomp.Color Decomp.Sector Realization Realization.Slicing

noncomputable section

section

variable {W : Type} {k : ℕ} (lev : W → Fin (k + 1))

abbrev Lev (i : Fin (k + 1)) : Type := {w // lev w = i}

/-- The place of the big set which belongs to a row or a column of a step. -/
def pl (i : Fin (k + 1)) : Lev lev i ⊕ Lev lev (i + 1) → W := Sum.elim (fun x => x.1) fun x => x.1

variable {lev}

lemma ne_succ (hk : 1 ≤ k) (i : Fin (k + 1)) : i ≠ i + 1 := fun h => by
  have h1 := succ_val i
  rw [← h] at h1
  split_ifs at h1 <;> omega

lemma pl_inj (hk : 1 ≤ k) (i : Fin (k + 1)) : Injective (pl lev i) := by
  rintro (x | x) (y | y) h
  · exact congrArg _ (Subtype.ext h)
  · exact absurd (x.2.symm.trans ((congrArg lev (show x.1 = y.1 from h)).trans y.2)) (ne_succ hk i)
  · exact absurd (y.2.symm.trans ((congrArg lev (show x.1 = y.1 from h)).symm.trans x.2)) (ne_succ hk i)
  · exact congrArg _ (Subtype.ext h)

variable [Fintype W] [DecidableEq W]

/-- All levels have the same number of places. -/
lemma card_level {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ} {Y : W → W → ℝ} (h : ∀ i, IsSector a B D F nn n (stepBlk lev Y i)) (i i' : Fin (k + 1)) :
    Fintype.card (Lev lev i) = Fintype.card (Lev lev i') := by
  have h1 : ∀ i, Fintype.card (Lev lev (i + 1)) = Fintype.card (Lev lev i) := fun i => card_eq_of_bistochastic (h i).bisto
  have h2 : ∀ i, Fintype.card (Lev lev i) = Fintype.card (Lev lev 0) := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← Fin.coeSucc_eq_succ, h1, ih]
  rw [h2 i, h2 i']

end

/-! ## The restrictions -/

/-- The restrictions for one colour: a step with a name, or the closing step. -/
abbrev Idx (k : ℕ) : Type := {p : Fin (k + 1) × Name k // p.1 ≠ Fin.last k ∧ Trans p.1 p.2} ⊕ Unit

section

variable {V U E κ : Type} {k : ℕ} {lev : V ⊕ U → Fin (k + 1)} {α : ℝ}

/-- The step of a restriction. -/
def lvl : Idx k → Fin (k + 1)
  | .inl p => p.1.1
  | .inr _ => Fin.last k

/-- The event which defines the active places. -/
def ev (lev : V ⊕ U → Fin (k + 1)) : Idx k → V ⊕ U → State → Name k → Prop
  | .inl p => inBox lev p.1.2
  | .inr _ => fun w => offBox lev (if lev w = Fin.last k then .A (Fin.last k) else .B 0) w

/-- The nominal density. -/
def den (k : ℕ) (α : ℝ) : Idx k → ℝ
  | .inl p => dens k α p.1.2
  | .inr _ => 1 - α

lemma card_idx (k : ℕ) : Fintype.card (Idx k) ≤ (k + 1) * (2 * (k + 1) + 1) + 1 := by
  rw [Fintype.card_sum, Fintype.card_unit]
  refine Nat.add_le_add_right ((Fintype.card_subtype_le _).trans ?_) 1
  rw [Fintype.card_prod, Fintype.card_fin, card_name]

lemma lt_succ {i : Fin (k + 1)} (hi : i ≠ Fin.last k) : i < i + 1 := by
  have h1 := succ_val i
  rw [if_neg fun c : (i : ℕ) = k => hi (Fin.ext c)] at h1
  rw [Fin.lt_def]; omega

lemma succ_le {i j : Fin (k + 1)} (hi : i ≠ Fin.last k) (h : i < j) : i + 1 ≤ j := by
  have h1 := succ_val i
  rw [if_neg fun c : (i : ℕ) = k => hi (Fin.ext c)] at h1
  rw [Fin.lt_def] at h; rw [Fin.le_def]; omega

lemma Trans.ok {i : Fin (k + 1)} {ν : Name k} (h : Trans i ν) : OkAt i ν := by
  cases ν
  · exact le_of_lt h
  · exact h
  · trivial

lemma Trans.ok_succ {i : Fin (k + 1)} (hi : i ≠ Fin.last k) {ν : Name k} (h : Trans i ν) : OkAt (i + 1) ν := by
  cases ν
  · exact succ_le hi h
  · exact le_trans h (lt_succ hi).le
  · trivial

variable [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- The nominal probability is the same at all places of a restriction. -/
lemma nominal_ev (hk : 1 ≤ k) {G : OGraph V E} {a : ℕ} (ho : ∀ x, #{e | G.tail e = x} = a) (hi : ∀ x, #{e | G.head e = x} = a)
    (hα : α = a / Fintype.card κ) (h1 : 2 * α < 1) (c : κ) (t : Idx k) (z : Lev lev (lvl t) ⊕ Lev lev (lvl t + 1)) :
    nominal (liftG U G) (lawQ κ α lev) c (ev lev t) (pl lev (lvl t) z) = den k α t := by
  rcases t with ⟨⟨i, ν⟩, h2, h3⟩ | _
  · refine nominal_box ho hi hα h1 c _ ν ?_
    rcases z with z | z
    · change OkAt (lev z.1) ν; rw [z.2]; exact h3.ok
    · change OkAt (lev z.1) ν; rw [z.2]; exact h3.ok_succ h2
  · have key : ∀ (w : V ⊕ U) (ν : Name k), (if lev w = Fin.last k then Name.A (Fin.last k) else .B 0) = ν → OkAt (lev w) ν → ν ≠ .N →
        nominal (liftG U G) (lawQ κ α lev) c (ev lev (.inr ())) w = den k α (.inr ()) := fun w ν e1 e2 e3 => by
      have e4 : nominal (liftG U G) (lawQ κ α lev) c (ev lev (.inr ())) w = nominal (liftG U G) (lawQ κ α lev) c (offBox lev ν) w := by
        subst e1; rfl
      rw [e4, nominal_off, nominal_box ho hi hα h1 c w ν e2, dens, if_neg e3, den]
    rcases z with z | z
    · have e : lev (z.1) = Fin.last k := z.2
      exact key z.1 (.A (Fin.last k)) (if_pos e) (by rw [e]; exact le_refl (Fin.last k)) (by simp)
    · have e : lev (z.1) = 0 := z.2.trans (Fin.last_add_one k)
      have e' : (0 : Fin (k + 1)) ≠ Fin.last k := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      exact key z.1 (.B 0) (if_neg (by rw [e]; exact e')) (by rw [e]; exact le_refl (0 : Fin (k + 1))) (by simp)

/-! ## Neighbourhoods -/

section

variable (lev) (Y : κ → V ⊕ U → V ⊕ U → ℝ) (j : ℕ)

/-- The places of a ball of a private sector. -/
def bigBall (c : κ) (i : Fin (k + 1)) (z : Lev lev i ⊕ Lev lev (i + 1)) : Finset (V ⊕ U) := (ball (stepBlk lev (Y c) i) j z).image (pl lev i)

/-- The vertices which belong to a common ball with `v`. -/
def nbh (v : V) : Finset V := by
  classical
  exact univ.filter fun v' => v' = v ∨ ∃ c i z, (.inl v : V ⊕ U) ∈ bigBall lev Y j c i z ∧ (.inl v' : V ⊕ U) ∈ bigBall lev Y j c i z

variable {lev Y j}

lemma nbh_symm (u v : V) : u ∈ nbh lev Y j v ↔ v ∈ nbh lev Y j u := by
  simp only [nbh, mem_filter, mem_univ, true_and]
  constructor <;> rintro (h | ⟨c, i, z, h1, h2⟩)
  · exact .inl h.symm
  · exact .inr ⟨c, i, z, h2, h1⟩
  · exact .inl h.symm
  · exact .inr ⟨c, i, z, h2, h1⟩

lemma nbh_self (v : V) : v ∈ nbh lev Y j v := by simp [nbh]

/-- A set of real vertices of one ball. -/
lemma nbh_ball (c : κ) (i : Fin (k + 1)) (z : Lev lev i ⊕ Lev lev (i + 1)) (x y : V) (hx : (.inl x : V ⊕ U) ∈ bigBall lev Y j c i z)
    (hy : (.inl y : V ⊕ U) ∈ bigBall lev Y j c i z) : y ∈ nbh lev Y j x := by
  simp only [nbh, mem_filter, mem_univ, true_and]
  exact .inr ⟨c, i, z, hx, hy⟩

/-- A place belongs to few balls of the same sector. -/
lemma card_centres (hk : 1 ≤ k) {b : ℕ} (hb : ∀ c i z, #(ball (stepBlk lev (Y c) i) j z) ≤ b) (c : κ) (i : Fin (k + 1)) (w : V ⊕ U) :
    #(univ.filter fun z => w ∈ bigBall lev Y j c i z) ≤ b := by
  by_cases h : ∃ y, pl lev i y = w
  · obtain ⟨y, rfl⟩ := h
    refine (card_le_card fun z hz => ?_).trans (hb c i y)
    obtain ⟨y', h1, h2⟩ := mem_image.1 (mem_filter.1 hz).2
    rw [pl_inj hk i h2] at h1
    exact (ball_symm _ _ _).1 h1
  · rw [filter_eq_empty_iff.2, card_empty]
    · exact Nat.zero_le _
    · intro z _ hz
      obtain ⟨y', _, h2⟩ := mem_image.1 hz
      exact h ⟨y', h2⟩

lemma card_nbh (hk : 1 ≤ k) {b : ℕ} (hb : ∀ c i z, #(ball (stepBlk lev (Y c) i) j z) ≤ b) (v : V) :
    #(nbh lev Y j v) ≤ 1 + Fintype.card κ * ((k + 1) * (b * b)) := by
  classical
  have h1 : nbh lev Y j v ⊆ {v} ∪ (univ : Finset κ).biUnion fun c => (univ : Finset (Fin (k + 1))).biUnion fun i =>
      (univ.filter fun z => (.inl v : V ⊕ U) ∈ bigBall lev Y j c i z).biUnion fun z => univ.filter fun v' : V => (.inl v' : V ⊕ U) ∈ bigBall lev Y j c i z := by
    intro v' hv
    simp only [nbh, mem_filter, mem_univ, true_and] at hv
    rcases hv with rfl | ⟨c, i, z, h1, h2⟩
    · exact mem_union_left _ (mem_singleton_self _)
    · exact mem_union_right _ (mem_biUnion.2 ⟨c, mem_univ _, mem_biUnion.2 ⟨i, mem_univ _, mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, h1⟩,
        mem_filter.2 ⟨mem_univ _, h2⟩⟩⟩⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le ?_))
  refine (card_biUnion_le_card_mul _ _ ((k + 1) * (b * b)) fun c _ => ?_).trans (by rw [card_univ])
  refine (card_biUnion_le_card_mul _ _ (b * b) fun i _ => ?_).trans (by rw [card_univ, Fintype.card_fin])
  refine (card_biUnion_le_card_mul _ _ b fun z _ => ?_).trans (Nat.mul_le_mul_right _ (card_centres hk hb c i _))
  refine (card_le_card_of_injOn (t := bigBall lev Y j c i z) Sum.inl (fun v' hv' => (mem_filter.1 hv').2) Sum.inl_injective.injOn).trans ?_
  exact card_image_le.trans (hb c i z)

end

end

end

end Decomp.Absorb
