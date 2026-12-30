module

public import Decomp.Color.Defs

@[expose] public section

/-!
# The colouring by proposals: deterministic facts

The colouring is proper, the colour of an arc depends on the proposals at distance at most `R`, and a change of the proposals of one
arc propagates only along the conflict graph: arcs with a common vertex and a common proposal.
-/

namespace Decomp.Color

open Finset Function

variable {V E κ : Type}

/-! ### Walks -/

section Reach

variable {r : E → E → Prop}

lemma Reach.mono_succ {j : ℕ} {e f : E} (h : Reach r j e f) : Reach r (j + 1) e f := Or.inl h

lemma Reach.mono {i j : ℕ} (hij : i ≤ j) {e f : E} (h : Reach r i e f) : Reach r j e f := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih.mono_succ

lemma Reach.refl (j : ℕ) (e : E) : Reach r j e e := Reach.mono (Nat.zero_le j) (show Reach r 0 e e from rfl)

lemma Reach.tail {j : ℕ} {e f g : E} (h : Reach r j e f) (hr : r f g) : Reach r (j + 1) e g := Or.inr ⟨f, h, hr⟩

lemma Reach.head {j : ℕ} {e f g : E} (hr : r e f) (h : Reach r j f g) : Reach r (j + 1) e g := by
  induction j generalizing g with
  | zero => cases h; exact Or.inr ⟨e, rfl, hr⟩
  | succ j ih =>
    rcases h with h | ⟨k, h, hk⟩
    · exact (ih h).mono_succ
    · exact (ih h).tail hk

lemma Reach.symm (hs : ∀ e f, r e f → r f e) {j : ℕ} {e f : E} (h : Reach r j e f) : Reach r j f e := by
  induction j generalizing f with
  | zero => exact Eq.symm (show e = f from h)
  | succ j ih =>
    rcases h with h | ⟨k, h, hk⟩
    · exact (ih h).mono_succ
    · exact Reach.head (hs _ _ hk) (ih h)

lemma Reach.imp {r' : E → E → Prop} (hr : ∀ e f, r e f → r' e f) {j : ℕ} {e f : E} (h : Reach r j e f) : Reach r' j e f := by
  induction j generalizing f with
  | zero => exact h
  | succ j ih =>
    rcases h with h | ⟨k, h, hk⟩
    · exact (ih h).mono_succ
    · exact (ih h).tail (hr _ _ hk)

/-- A walk is empty or has a first step. -/
lemma Reach.cases_head {j : ℕ} {e g : E} (h : Reach r (j + 1) e g) : e = g ∨ ∃ f, r e f ∧ Reach r j f g := by
  induction j generalizing g with
  | zero =>
    rcases h with h | ⟨k, h, hk⟩
    · exact Or.inl h
    · cases h; exact Or.inr ⟨g, hk, rfl⟩
  | succ j ih =>
    rcases h with h | ⟨k, h, hk⟩
    · rcases ih h with h | ⟨f, hf, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨f, hf, h.mono_succ⟩
    · rcases ih h with rfl | ⟨f, hf, h⟩
      · exact Or.inr ⟨g, hk, Reach.refl _ _⟩
      · exact Or.inr ⟨f, hf, h.tail hk⟩

end Reach

namespace OGraph

variable (G : OGraph V E)

lemma Adj.symm {G : OGraph V E} {e f : E} (h : G.Adj e f) : G.Adj f e := ⟨h.1.symm, h.2.imp fun _ hx => ⟨hx.2, hx.1⟩⟩

lemma inc_tail (e : E) : G.Inc e (G.tail e) := Or.inl rfl

lemma inc_head (e : E) : G.Inc e (G.head e) := Or.inr rfl

/-- Two different arcs have at most one common vertex. -/
lemma eq_of_inc {e f : E} {x y : V} (hxy : x ≠ y) (h1 : G.Inc e x) (h2 : G.Inc e y) (h3 : G.Inc f x) (h4 : G.Inc f y) : e = f := by
  refine G.simple e f ?_
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    first
      | exact absurd (h1.symm.trans h2) hxy
      | exact absurd (h3.symm.trans h4) hxy
      | exact Or.inl ⟨by rw [h1, h3], by rw [h2, h4]⟩
      | exact Or.inl ⟨by rw [h2, h4], by rw [h1, h3]⟩
      | exact Or.inr ⟨by rw [h1, h3], by rw [h2, h4]⟩
      | exact Or.inr ⟨by rw [h2, h4], by rw [h1, h3]⟩

end OGraph

/-! ### Rounds -/

variable {G : OGraph V E} {R : ℕ}

lemma run_succ (X : E × Fin R → κ) {i : ℕ} (h : i < R) : run G X (i + 1) = step G (fun e => X (e, ⟨i, h⟩)) (run G X i) := by
  simp [run, h]

lemma run_succ' (X : E × Fin R → κ) {i : ℕ} (h : ¬ i < R) : run G X (i + 1) = run G X i := by simp [run, h]

lemma step_some {x : E → κ} {φ : E → Option κ} {e : E} {c : κ} (h : φ e = some c) : step G x φ e = some c := by simp [step, h]

open Classical in
lemma step_none {x : E → κ} {φ : E → Option κ} {e : E} (h : φ e = none) :
    step G x φ e = if ∃ f, G.Adj e f ∧ (φ f).getD (x f) = x e then none else some (x e) := by simp [step, h]

lemma run_mono (X : E × Fin R → κ) {i j : ℕ} (hij : i ≤ j) {e : E} {c : κ} (h : run G X i e = some c) : run G X j e = some c := by
  induction hij with
  | refl => exact h
  | @step k _ ih =>
    by_cases hk : k < R
    · rw [run_succ X hk]; exact step_some ih
    · rw [run_succ' X hk]; exact ih

/-- A colour is one of the proposals. -/
lemma run_mem (X : E × Fin R → κ) {i : ℕ} {e : E} {c : κ} (h : run G X i e = some c) : ∃ j, X (e, j) = c := by
  classical
  induction i with
  | zero => exact absurd h (by simp [run])
  | succ i ih =>
    by_cases hi : i < R
    · rw [run_succ X hi] at h
      rcases hφ : run G X i e with _ | d
      · rw [step_none hφ] at h
        split_ifs at h
        exact ⟨_, Option.some.inj h⟩
      · rw [step_some hφ] at h
        exact ih (hφ.trans h)
    · rw [run_succ' X hi] at h; exact ih h

/-- The colouring is proper after each round. -/
lemma run_proper (X : E × Fin R → κ) (i : ℕ) {e f : E} (hef : G.Adj e f) {c : κ} (he : run G X i e = some c) :
    run G X i f ≠ some c := by
  classical
  induction i with
  | zero => exact absurd he (by simp [run])
  | succ i ih =>
    intro hf
    by_cases hi : i < R
    · rw [run_succ X hi] at he hf
      rcases h1 : run G X i e with _ | d <;> rcases h2 : run G X i f with _ | d'
      · rw [step_none h1] at he
        rw [step_none h2] at hf
        split_ifs at he hf with h3 h4
        exact h3 ⟨f, hef, by rw [h2, Option.getD_none]; exact (Option.some.inj hf).trans (Option.some.inj he).symm⟩
      · rw [step_none h1] at he
        rw [step_some h2] at hf
        split_ifs at he with h3
        exact h3 ⟨f, hef, by rw [h2, Option.getD_some]; exact (Option.some.inj hf).trans (Option.some.inj he).symm⟩
      · rw [step_some h1] at he
        rw [step_none h2] at hf
        split_ifs at hf with h3
        exact h3 ⟨e, hef.symm, by rw [h1, Option.getD_some]; exact (Option.some.inj he).trans (Option.some.inj hf).symm⟩
      · rw [step_some h1] at he
        rw [step_some h2] at hf
        exact ih (h1.trans he) (h2.trans hf)
    · rw [run_succ' X hi] at he hf; exact ih he hf

/-- The colour of an arc depends only on the proposals of the arcs at distance at most the number of rounds. -/
lemma run_congr {X X' : E × Fin R → κ} (i : ℕ) (e : E) (h : ∀ f, Reach G.Adj i e f → ∀ j, X (f, j) = X' (f, j)) :
    run G X i e = run G X' i e := by
  classical
  induction i generalizing e with
  | zero => rfl
  | succ i ih =>
    have h1 := ih e fun f hf => h f hf.mono_succ
    by_cases hi : i < R
    · rw [run_succ X hi, run_succ X' hi]
      rcases hφ : run G X' i e with _ | d
      · rw [step_none hφ, step_none (h1.trans hφ), h e (Reach.refl _ _)]
        have h2 : ∀ f, G.Adj e f → (run G X i f).getD (X (f, ⟨i, hi⟩)) = (run G X' i f).getD (X' (f, ⟨i, hi⟩)) := fun f hf => by
          rw [ih f fun g hg => h g (Reach.head hf hg), h f (Reach.head hf (Reach.refl _ _))]
        have h3 : (∃ f, G.Adj e f ∧ (run G X i f).getD (X (f, ⟨i, hi⟩)) = X' (e, ⟨i, hi⟩)) ↔
            ∃ f, G.Adj e f ∧ (run G X' i f).getD (X' (f, ⟨i, hi⟩)) = X' (e, ⟨i, hi⟩) :=
          exists_congr fun f => and_congr_right fun hf => by rw [h2 f hf]
        simp only [h3]
      · rw [step_some hφ, step_some (h1.trans hφ)]
    · rw [run_succ' X hi, run_succ' X' hi]; exact h1

/-! ### Propagation of a change -/

/-- Two arcs are in conflict if they have a common vertex and a common proposal; `W e c` means that `c` is a proposal of `e`. -/
def Conf (G : OGraph V E) (W : E → κ → Prop) (e f : E) : Prop := G.Adj e f ∧ ∃ c, W e c ∧ W f c

lemma Conf.symm {W : E → κ → Prop} (e f : E) (h : Conf G W e f) : Conf G W f e :=
  ⟨h.1.symm, h.2.imp fun _ hc => ⟨hc.2, hc.1⟩⟩

/-- **Propagation.** If the proposals differ only for the arc `e`, then the arcs whose status is changed after `i` rounds are at
distance at most `i` from `e` in the conflict graph of all these proposals. -/
theorem run_change {X X' : E × Fin R → κ} {W : E → κ → Prop} (hW : ∀ f j, W f (X (f, j))) (hW' : ∀ f j, W f (X' (f, j)))
    {e : E} (h : ∀ f, f ≠ e → ∀ j, X (f, j) = X' (f, j)) (i : ℕ) (f : E) (hf : run G X i f ≠ run G X' i f) :
    Reach (Conf G W) i e f := by
  classical
  induction i generalizing f with
  | zero => exact absurd rfl hf
  | succ i ih =>
    by_contra hr
    have h1 : run G X i f = run G X' i f := by
      by_contra h1; exact hr (ih f h1).mono_succ
    have hfe : f ≠ e := by rintro rfl; exact hr (Reach.refl _ _)
    by_cases hi : i < R
    · rw [run_succ X hi, run_succ X' hi] at hf
      rcases hφ : run G X' i f with _ | d
      · rw [step_none hφ, step_none (h1.trans hφ), h f hfe] at hf
        have mem {Y : E × Fin R → κ} (hY : ∀ g j, W g (Y (g, j))) (g : E) : W g ((run G Y i g).getD (Y (g, ⟨i, hi⟩))) := by
          rcases hg : run G Y i g with _ | d
          · exact hY g _
          · obtain ⟨j, hj⟩ := run_mem Y hg
            rw [Option.getD_some, ← hj]; exact hY g j
        have hd : W f (X' (f, ⟨i, hi⟩)) := hW' f _
        have h3 : (∃ g, G.Adj f g ∧ (run G X i g).getD (X (g, ⟨i, hi⟩)) = X' (f, ⟨i, hi⟩)) ↔
            ∃ g, G.Adj f g ∧ (run G X' i g).getD (X' (g, ⟨i, hi⟩)) = X' (f, ⟨i, hi⟩) := by
          refine exists_congr fun g => and_congr_right fun hg => ?_
          by_cases hge : Reach (Conf G W) i e g
          · constructor <;> intro hc
            · exact absurd (hge.tail ⟨hg.symm, _, hc ▸ mem hW g, hd⟩) hr
            · exact absurd (hge.tail ⟨hg.symm, _, hc ▸ mem hW' g, hd⟩) hr
          · have h4 : run G X i g = run G X' i g := by by_contra h4; exact hge (ih g h4)
            have h5 : g ≠ e := by rintro rfl; exact hge (Reach.refl _ _)
            rw [h4, h g h5]
        simp only [h3] at hf
        exact hf rfl
      · rw [step_some hφ, step_some (h1.trans hφ)] at hf
        exact hf rfl
    · rw [run_succ' X hi, run_succ' X' hi] at hf; exact hf h1

/-- If the state of a vertex differs, then an arc at this vertex has the colour in one case only. -/
lemma state_change {φ φ' : E → Option κ} {c : κ} {x : V} (h : state G φ c x ≠ state G φ' c x) :
    ∃ f, G.Inc f x ∧ φ f ≠ φ' f ∧ (φ f = some c ∨ φ' f = some c) := by
  classical
  by_contra hn
  push Not at hn
  have h1 : ∀ f, G.Inc f x → (φ f = some c ↔ φ' f = some c) := fun f hf => by
    by_cases h2 : φ f = φ' f
    · rw [h2]
    · have := hn f hf h2; tauto
  have h2 : (∃ e, G.tail e = x ∧ φ e = some c) ↔ ∃ e, G.tail e = x ∧ φ' e = some c :=
    exists_congr fun f => and_congr_right fun hf => h1 f (Or.inl hf)
  have h3 : (∃ e, G.head e = x ∧ φ e = some c) ↔ ∃ e, G.head e = x ∧ φ' e = some c :=
    exists_congr fun f => and_congr_right fun hf => h1 f (Or.inr hf)
  exact h (by unfold state; simp only [h2, h3])

/-- The change of a state comes along the conflict graph from the changed arc to an arc at `x` with the proposal `c`. -/
theorem state_reach {X X' : E × Fin R → κ} {W : E → κ → Prop} (hW : ∀ f j, W f (X (f, j))) (hW' : ∀ f j, W f (X' (f, j)))
    {e : E} (h : ∀ f, f ≠ e → ∀ j, X (f, j) = X' (f, j)) {c : κ} {x : V}
    (hs : state G (colour G X) c x ≠ state G (colour G X') c x) :
    ∃ f, G.Inc f x ∧ W f c ∧ Reach (Conf G W) R e f := by
  obtain ⟨f, hx, hf, hc⟩ := state_change hs
  refine ⟨f, hx, ?_, run_change hW hW' h R f hf⟩
  rcases hc with hc | hc
  · obtain ⟨j, hj⟩ := run_mem X hc; exact hj ▸ hW f j
  · obtain ⟨j, hj⟩ := run_mem X' hc; exact hj ▸ hW' f j

/-! ### Degrees -/

section Degrees

variable [Fintype E] [DecidableEq V] {a : ℕ}

open Classical in
lemma card_inc (h : G.DegLE a) (x : V) : #{e | G.Inc e x} ≤ 2 * a := by
  have h1 : ({e | G.Inc e x} : Finset E) ⊆ ({e | G.tail e = x} : Finset E) ∪ ({e | G.head e = x} : Finset E) := fun e he => by
    simp only [mem_filter, mem_univ, true_and, mem_union] at he ⊢; exact he
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have := h x; omega

open Classical in
lemma card_adj (h : G.DegLE a) (e : E) : #{f | G.Adj f e} ≤ 4 * a := by
  have h1 : ({f | G.Adj f e} : Finset E) ⊆ ({f | G.Inc f (G.tail e)} : Finset E) ∪ ({f | G.Inc f (G.head e)} : Finset E) := fun f hf => by
    simp only [mem_filter, mem_univ, true_and, mem_union] at hf ⊢
    obtain ⟨_, x, hx, rfl | rfl⟩ := hf
    · exact Or.inl hx
    · exact Or.inr hx
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have h2 := card_inc h (G.tail e)
  have h3 := card_inc h (G.head e)
  omega

open Classical in
/-- At most two arcs lead from a given arc to a vertex `y` outside of it. -/
lemma card_adj_inc (e : E) {y : V} (hy : ¬ G.Inc e y) : #{f | G.Adj f e ∧ G.Inc f y} ≤ 2 := by
  have h1 : ({f | G.Adj f e ∧ G.Inc f y} : Finset E) ⊆
      ({f | G.Inc f (G.tail e) ∧ G.Inc f y} : Finset E) ∪ ({f | G.Inc f (G.head e) ∧ G.Inc f y} : Finset E) := fun f hf => by
    simp only [mem_filter, mem_univ, true_and, mem_union] at hf ⊢
    obtain ⟨⟨_, x, hx, rfl | rfl⟩, hf⟩ := hf
    · exact Or.inl ⟨hx, hf⟩
    · exact Or.inr ⟨hx, hf⟩
  have h2 {z : V} (hz : z ≠ y) : #{f | G.Inc f z ∧ G.Inc f y} ≤ 1 := by
    refine card_le_one.mpr fun f hf g hg => ?_
    simp only [mem_filter, mem_univ, true_and] at hf hg
    exact G.eq_of_inc hz hf.1 hf.2 hg.1 hg.2
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have h3 := h2 fun h => hy (Or.inl h)
  have h4 := h2 fun h => hy (Or.inr h)
  omega

open Classical in
lemma card_reach (h : G.DegLE a) (e : E) (j : ℕ) : #{f | Reach G.Adj j e f} ≤ (4 * a + 1) ^ j := by
  induction j with
  | zero =>
    refine card_le_one.mpr fun f hf g hg => ?_
    simp only [mem_filter, mem_univ, true_and] at hf hg; exact (Eq.symm hf).trans hg
  | succ j ih =>
    have h1 : ({f | Reach G.Adj (j + 1) e f} : Finset E) ⊆
        ({f | Reach G.Adj j e f} : Finset E).biUnion fun g => insert g ({f | G.Adj f g} : Finset E) := fun f hf => by
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_insert] at hf ⊢
      rcases hf with hf | ⟨g, hg, hf⟩
      · exact ⟨f, hf, Or.inl rfl⟩
      · exact ⟨g, hg, Or.inr hf.symm⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (4 * a + 1) fun g _ => ?_).trans ?_))
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_adj h g))
    · rw [smul_eq_mul, pow_succ]; exact Nat.mul_le_mul_right _ ih

end Degrees

end Decomp.Color
