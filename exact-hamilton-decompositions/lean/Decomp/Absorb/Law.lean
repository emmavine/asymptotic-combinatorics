module

public import Decomp.Absorb.Boxes
public import Decomp.Color.Statement

@[expose] public section

/-!
# The law of the labels, and the nominal densities of the boxes

The colouring is applied to the graph `liftG G`, whose vertices are all places; the virtual places are isolated.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Decomp.Color

noncomputable section

section

variable {V U E κ : Type}

/-- The graph on all places. -/
def liftG (U : Type) (G : OGraph V E) : OGraph (V ⊕ U) E where
  tail e := .inl (G.tail e)
  head e := .inl (G.head e)
  ne e h := G.ne e (Sum.inl_injective h)
  simple e f h := G.simple e f (h.imp (fun h => ⟨Sum.inl_injective h.1, Sum.inl_injective h.2⟩) fun h => ⟨Sum.inl_injective h.1, Sum.inl_injective h.2⟩)

lemma lift_inc {G : OGraph V E} {e : E} {x : V} : (liftG U G).Inc e (.inl x) ↔ G.Inc e x := by simp [OGraph.Inc, liftG]

lemma lift_inc_inr {G : OGraph V E} {e : E} {u : U} : ¬ (liftG U G).Inc e (.inr u) := by simp [OGraph.Inc, liftG]

lemma lift_adj {G : OGraph V E} {e f : E} : (liftG U G).Adj e f ↔ G.Adj e f := by
  refine and_congr_right fun _ => ⟨fun ⟨x, h1, h2⟩ => ?_, fun ⟨x, h1, h2⟩ => ⟨.inl x, lift_inc.2 h1, lift_inc.2 h2⟩⟩
  rcases x with x | u
  · exact ⟨x, lift_inc.1 h1, lift_inc.1 h2⟩
  · exact absurd h1 lift_inc_inr

lemma lift_state (G : OGraph V E) (φ : E → Option κ) (c : κ) (x : V) : state (liftG U G) φ c (.inl x) = state G φ c x := by
  classical
  unfold state
  simp only [liftG, Sum.inl.injEq]

lemma lift_state_inr (G : OGraph V E) (φ : E → Option κ) (c : κ) (u : U) : state (liftG U G) φ c (.inr u) = .free := by
  classical
  unfold state
  simp [liftG]

variable {k : ℕ}

/-- The box of a place. The virtual places are always free, and may have all labels which exist in their level. -/
def bxW (lev : V ⊕ U → Fin (k + 1)) (w : V ⊕ U) (s : State) (ν : Name k) : Name k :=
  match w with
  | .inl _ => boxOf (lev w) s ν
  | .inr _ => if OkAt (lev w) ν then ν else .N

/-- The law of the labels, for the density `α`. -/
def lawQ (κ : Type) (α : ℝ) (lev : V ⊕ U → Fin (k + 1)) (w : (V ⊕ U) × κ) (ν : Name k) : ℝ :=
  match w.1 with
  | .inl _ => if ν = .N then 1 - k * (α / (1 - 2 * α)) else if Inner (lev w.1) ν then α / (1 - 2 * α) else 0
  | .inr _ => if ν = .N then 1 - (k + 2) * α else if OkAt (lev w.1) ν then α else 0

/-- The nominal density of a box. -/
def dens (k : ℕ) (α : ℝ) (ν : Name k) : ℝ := if ν = .N then 1 - (k + 2) * α else α

lemma sum_name (f : Name k → ℝ) : ∑ ν, f ν = ∑ j, f (.A j) + ∑ j, f (.B j) + f .N := by
  rw [← Equiv.sum_comp (Name.equiv k).symm f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Name.equiv]

lemma sum_inner (i : Fin (k + 1)) (t : ℝ) : ∑ j, (if i < j then t else 0) + ∑ j, (if j < i then t else 0) = k * t := by
  rw [← sum_add_distrib]
  have : ∀ j, ((if i < j then t else 0) + if j < i then t else 0) = t - if j = i then t else 0 := fun j => by
    rcases lt_trichotomy i j with c | c | c
    · simp [c, c.not_gt, c.ne']
    · simp [c]
    · simp [c, c.not_gt, c.ne]
  rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, sum_ite_eq' univ i, if_pos (mem_univ _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma sum_ok (i : Fin (k + 1)) (t : ℝ) : ∑ j, (if i ≤ j then t else 0) + ∑ j, (if j ≤ i then t else 0) = (k + 2) * t := by
  rw [← sum_add_distrib]
  have : ∀ j, ((if i ≤ j then t else 0) + if j ≤ i then t else 0) = t + if j = i then t else 0 := fun j => by
    rcases lt_trichotomy i j with c | c | c
    · simp [c.le, c.not_ge, c.ne']
    · simp [c]
    · simp [c.le, c.not_ge, c.ne]
  rw [sum_congr rfl fun j _ => this j, sum_add_distrib, sum_ite_eq' univ i, if_pos (mem_univ _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

variable {α : ℝ} {lev : V ⊕ U → Fin (k + 1)}

lemma lawQ_nonneg (h0 : 0 ≤ α) (h1 : (k + 2) * α < 1) (w : (V ⊕ U) × κ) (ν : Name k) : 0 ≤ lawQ κ α lev w ν := by
  have k0 : (0 : ℝ) ≤ k * α := by positivity
  have h2 : 0 < 1 - 2 * α := by linarith
  have h3 : 0 ≤ α / (1 - 2 * α) := div_nonneg h0 h2.le
  have h4 : k * (α / (1 - 2 * α)) ≤ 1 := by rw [← mul_div_assoc, div_le_one h2]; linarith
  rcases w with ⟨x | u, c⟩ <;> simp only [lawQ] <;> split_ifs <;> first | exact le_rfl | assumption | linarith

lemma lawQ_sum (w : (V ⊕ U) × κ) : ∑ ν, lawQ κ α lev w ν = 1 := by
  rcases w with ⟨x | u, c⟩
  · rw [sum_name]
    simp only [lawQ, reduceCtorEq, if_false, if_true, Inner]
    rw [sum_inner]; ring
  · rw [sum_name]
    simp only [lawQ, reduceCtorEq, if_false, if_true, OkAt]
    rw [sum_ok]; ring

variable [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- The event that the box has the name `ν`. -/
def inBox (lev : V ⊕ U → Fin (k + 1)) (ν : Name k) (w : V ⊕ U) (s : State) (b : Name k) : Prop := bxW lev w s b = ν

/-- The complementary event. -/
def offBox (lev : V ⊕ U → Fin (k + 1)) (ν : Name k) (w : V ⊕ U) (s : State) (b : Name k) : Prop := bxW lev w s b ≠ ν

open Classical in
lemma sum_free (w : (V ⊕ U) × κ) (ν : Name k) : (∑ b, if inBox lev ν w.1 .free b then lawQ κ α lev w b else 0) = lawQ κ α lev w ν := by
  have key : ∀ (P : Name k → Prop) [DecidablePred P] (f : Name k → ℝ), P .N → (∀ b, ¬ P b → f b = 0) →
      (∑ b, if (if P b then b else .N) = ν then f b else 0) = f ν := by
    intro P _ f hN hf
    rw [sum_eq_single ν]
    · by_cases c : P ν
      · simp [c]
      · rw [hf ν c]; simp
    · intro b _ hb
      by_cases c : P b
      · rw [if_pos c, if_neg hb]
      · rw [hf b c]; simp
    · simp
  rcases w with ⟨x | u, c⟩
  · have h := key (Inner (lev (.inl x))) (lawQ κ α lev (.inl x, c)) trivial fun b hb => by
      have : b ≠ .N := fun e => hb (e ▸ trivial)
      simp only [lawQ, if_neg this, if_neg hb]
    rw [← h]
    exact sum_congr rfl fun b _ => if_congr Iff.rfl rfl rfl
  · have h := key (OkAt (lev (.inr u))) (lawQ κ α lev (.inr u, c)) trivial fun b hb => by
      have : b ≠ .N := fun e => hb (e ▸ trivial)
      simp only [lawQ, if_neg this, if_neg hb]
    rw [← h]
    exact sum_congr rfl fun b _ => if_congr Iff.rfl rfl rfl

/-- **The nominal probability of a box.** -/
theorem nominal_box {G : OGraph V E} {a : ℕ} (ho : ∀ x, #{e | G.tail e = x} = a) (hi : ∀ x, #{e | G.head e = x} = a)
    (hα : α = a / Fintype.card κ) (h1 : 2 * α < 1) (c : κ) (w : V ⊕ U) (ν : Name k) (hν : OkAt (lev w) ν) :
    nominal (liftG U G) (lawQ κ α lev) c (inBox lev ν) w = dens k α ν := by
  classical
  unfold nominal
  simp only
  have e3 := sum_free (α := α) (lev := lev) (w, c) ν
  rcases w with x | u
  · have o1 : (#{e | (liftG U G).tail e = .inl x} : ℝ) = a := by rw [← ho x]; simp [liftG]
    have o2 : (#{e | (liftG U G).head e = .inl x} : ℝ) = a := by rw [← hi x]; simp [liftG]
    have f1 : (∑ b, if inBox lev ν (.inl x) .out b then lawQ κ α lev (.inl x, c) b else 0) = if ν = .A (lev (.inl x)) then 1 else 0 := by
      by_cases c1 : ν = .A (lev (.inl x))
      · rw [if_pos c1, ← lawQ_sum (α := α) (lev := lev) ((.inl x : V ⊕ U), c)]
        exact sum_congr rfl fun b _ => if_pos c1.symm
      · rw [if_neg c1]; exact sum_eq_zero fun b _ => if_neg fun h => c1 (Eq.symm h)
    have f2 : (∑ b, if inBox lev ν (.inl x) .inn b then lawQ κ α lev (.inl x, c) b else 0) = if ν = .B (lev (.inl x)) then 1 else 0 := by
      by_cases c1 : ν = .B (lev (.inl x))
      · rw [if_pos c1, ← lawQ_sum (α := α) (lev := lev) ((.inl x : V ⊕ U), c)]
        exact sum_congr rfl fun b _ => if_pos c1.symm
      · rw [if_neg c1]; exact sum_eq_zero fun b _ => if_neg fun h => c1 (Eq.symm h)
    have e3' : (∑ b, if inBox lev ν (.inl x) .free b then lawQ κ α lev (.inl x, c) b else 0) = lawQ κ α lev (.inl x, c) ν := e3
    rw [f1, f2, e3', o1, o2, ← hα]
    have h2 : (1 - 2 * α) * (α / (1 - 2 * α)) = α := mul_div_cancel₀ _ (by linarith)
    cases ν with
    | N => simp only [lawQ, dens, reduceCtorEq, if_false, if_true]; linear_combination (-(k : ℝ)) * h2
    | A j =>
      by_cases c1 : j = lev (.inl x)
      · subst c1; simp [lawQ, dens, Inner]
      · have : lev (.inl x) < j := lt_of_le_of_ne hν (Ne.symm c1)
        simp only [lawQ, dens, reduceCtorEq, if_false, Name.A.injEq, c1, Inner, if_pos this]; linear_combination h2
    | B j =>
      by_cases c1 : j = lev (.inl x)
      · subst c1; simp [lawQ, dens, Inner]
      · have : j < lev (.inl x) := lt_of_le_of_ne hν c1
        simp only [lawQ, dens, reduceCtorEq, if_false, Name.B.injEq, c1, Inner, if_pos this]; linear_combination h2
  · have o1 : (#{e | (liftG U G).tail e = .inr u} : ℝ) = 0 := by simp [liftG]
    have o2 : (#{e | (liftG U G).head e = .inr u} : ℝ) = 0 := by simp [liftG]
    have e3' : (∑ b, if inBox lev ν (.inr u) .free b then lawQ κ α lev (.inr u, c) b else 0) = lawQ κ α lev (.inr u, c) ν := e3
    rw [o1, o2, e3']
    simp only [zero_div, zero_mul, zero_add, sub_zero, one_mul, lawQ, dens, if_pos hν]

/-- The nominal probability of the complementary event. -/
theorem nominal_off {G : OGraph V E} (c : κ) (w : V ⊕ U) (ν : Name k) :
    nominal (liftG U G) (lawQ κ α lev) c (offBox lev ν) w = 1 - nominal (liftG U G) (lawQ κ α lev) c (inBox lev ν) w := by
  classical
  have key : ∀ s, (∑ b, if offBox lev ν w s b then lawQ κ α lev (w, c) b else 0) = 1 - ∑ b, if inBox lev ν w s b then lawQ κ α lev (w, c) b else 0 := by
    intro s
    rw [← lawQ_sum (α := α) (lev := lev) (w, c), ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : inBox lev ν w s b
    · rw [if_pos h, if_neg (show ¬ offBox lev ν w s b from fun k => k h), sub_self]
    · rw [if_neg h, if_pos (show offBox lev ν w s b from h), sub_zero]
  unfold nominal
  simp only
  rw [key, key, key]; ring

end

end

end Decomp.Absorb
