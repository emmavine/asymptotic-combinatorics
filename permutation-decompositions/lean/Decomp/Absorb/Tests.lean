module

public import Decomp.Absorb.Blocks
public import Decomp.Absorb.MaskLaw

@[expose] public section

/-!
# The variables read by the colours of the arcs, and the tests for the uncoloured arcs near a place
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function ArcMarginals Decomp.Color Decomp.Sector Realization Realization.Slicing Realization.Witness

noncomputable section

section Arcs

variable {W E κ Λ : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ] {G : OGraph W E} {R d : ℕ} {q : W × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1}

open Classical in
/-- The proposals of the arcs at distance at most `r`. -/
def arcVars (κ : Type) [DecidableEq κ] (G : OGraph W E) (R r : ℕ) (e : E) : Finset ((E × Fin R) ⊕ (W × κ)) :=
  (({f | Reach G.Adj r e f} : Finset E) ×ˢ (univ : Finset (Fin R))).image .inl

def arcBd (d R : ℕ) : ℕ := (4 * d + 1) ^ (R + 1) * (R + 1)

lemma mem_arcVars {r : ℕ} {e : E} {i : (E × Fin R) ⊕ (W × κ)} : i ∈ arcVars κ G R r e ↔ ∃ f j, Reach G.Adj r e f ∧ i = .inl (f, j) := by
  classical
  unfold arcVars
  constructor
  · intro h
    obtain ⟨⟨f, j⟩, h1, rfl⟩ := mem_image.1 h
    exact ⟨f, j, (mem_filter.1 (mem_product.1 h1).1).2, rfl⟩
  · rintro ⟨f, j, h1, rfl⟩
    exact mem_image_of_mem _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_univ _⟩)

open Classical in
lemma card_reach_le (hG : G.DegLE d) {r : ℕ} (hr : r ≤ R + 1) (e : E) : #(univ.filter fun f => Reach G.Adj r e f) ≤ (4 * d + 1) ^ (R + 1) := by
  refine le_trans (le_trans (le_of_eq ?_) (card_reach hG e r)) (Nat.pow_le_pow_right (by omega) hr)
  congr

lemma card_arcVars (hG : G.DegLE d) {r : ℕ} (hr : r ≤ R + 1) (e : E) : #(arcVars κ G R r e) ≤ arcBd d R := by
  classical
  unfold arcVars
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul (card_reach_le hG hr e) (by omega)

lemma card_arcReaders (hG : G.DegLE d) {r : ℕ} (hr : r ≤ R + 1) (i : (E × Fin R) ⊕ (W × κ)) : #{e | i ∈ arcVars κ G R r e} ≤ arcBd d R := by
  classical
  have p0 : 1 ≤ (4 * d + 1) ^ (R + 1) := Nat.one_le_pow _ _ (by omega)
  rcases i with ⟨f, j⟩ | l
  · refine (card_le_card (t := univ.filter fun e => Reach G.Adj r f e) fun e he => ?_).trans ((card_reach_le hG hr f).trans ?_)
    · obtain ⟨f', j', h1, h2⟩ := mem_arcVars.1 (mem_filter.1 he).2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective h2)
      exact mem_filter.2 ⟨mem_univ _, h1.symm fun _ _ h => h.symm⟩
    · unfold arcBd; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos R)
  · rw [filter_eq_empty_iff.2, card_empty]
    · exact Nat.zero_le _
    · intro e _ he
      obtain ⟨_, _, _, h⟩ := mem_arcVars.1 he
      simp at h

lemma colour_reads (e : E) : (space R E q q0 q1).DependsOn (fun ω => colour G (props ω) e) ↑(arcVars κ G R R e) := fun ω ω' h =>
  run_congr R e fun f hf j => h (.inl (f, j)) (mem_coe.2 (mem_arcVars.2 ⟨f, j, hf, rfl⟩))

lemma pair_reads (e : E) (c c' : κ) : (space R E q q0 q1).DependsOn
    (fun ω => colour G (props ω) e = some c ∧ ∀ f, G.Adj e f → colour G (props ω) f ≠ some c') ↑(arcVars κ G R (R + 1) e) := fun ω ω' h => by
  have h1 : colour G (props ω) e = colour G (props ω') e := colour_reads e ω ω' fun i hi => h i (by
    obtain ⟨f, j, h1, rfl⟩ := mem_arcVars.1 (mem_coe.1 hi)
    exact mem_coe.2 (mem_arcVars.2 ⟨f, j, h1.mono_succ, rfl⟩))
  have h2 : ∀ f, G.Adj e f → colour G (props ω) f = colour G (props ω') f := fun f hf => colour_reads f ω ω' fun i hi => h i (by
    obtain ⟨g, j, h1, rfl⟩ := mem_arcVars.1 (mem_coe.1 hi)
    exact mem_coe.2 (mem_arcVars.2 ⟨g, j, h1.head hf, rfl⟩))
  simp only [eq_iff_iff]
  rw [h1]
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [h2 f hf]

end Arcs

section Balls

variable {V U E κ : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {k : ℕ} {lev : V ⊕ U → Fin (k + 1)} {Y : κ → V ⊕ U → V ⊕ U → ℝ} {j R d b : ℕ} {G : OGraph V E}
  {q : (V ⊕ U) × κ → Name k → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1}

/-- The centres of the balls. -/
abbrev Centre (κ : Type) (lev : V ⊕ U → Fin (k + 1)) : Type := κ × Σ i, (Lev lev i ⊕ Lev lev (i + 1))

variable (lev Y j G) in
/-- The arcs which touch a ball. -/
def touch (t : Centre κ lev) : Finset E := univ.filter fun e => ∃ x : V, (.inl x : V ⊕ U) ∈ bigBall lev Y j t.1 t.2.1 t.2.2 ∧ G.Inc e x

lemma card_touch (hG : G.DegLE d) (hb : ∀ c i z, #(ball (stepBlk lev (Y c) i) j z) ≤ b) (t : Centre κ lev) : #(touch lev Y j G t) ≤ b * (2 * d) := by
  have h1 : touch lev Y j G t ⊆ (univ.filter fun x : V => (.inl x : V ⊕ U) ∈ bigBall lev Y j t.1 t.2.1 t.2.2).biUnion fun x => {e | G.Inc e x} := fun e he => by
    obtain ⟨x, h1, h2⟩ := (mem_filter.1 he).2
    exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ _ fun x _ => card_inc' hG x).trans (Nat.mul_le_mul_right _ ?_))
  refine (card_le_card_of_injOn (t := bigBall lev Y j t.1 t.2.1 t.2.2) Sum.inl (fun v' hv' => (mem_filter.1 hv').2) Sum.inl_injective.injOn).trans ?_
  exact card_image_le.trans (hb _ _ _)

/-- An arc touches few balls. -/
lemma card_touched (hk : 1 ≤ k) (hb : ∀ c i z, #(ball (stepBlk lev (Y c) i) j z) ≤ b) (e : E) :
    #{t | e ∈ touch lev Y j G t} ≤ 2 * (Fintype.card κ * ((k + 1) * b)) := by
  classical
  have one : ∀ w : V ⊕ U, #(univ.filter fun t : Centre κ lev => w ∈ bigBall lev Y j t.1 t.2.1 t.2.2) ≤ Fintype.card κ * ((k + 1) * b) := fun w => by
    rw [card_filter, Fintype.sum_prod_type]
    simp only
    refine (sum_le_card_nsmul _ _ ((k + 1) * b) fun c _ => ?_).trans (by rw [card_univ, smul_eq_mul])
    rw [Fintype.sum_sigma]
    refine (sum_le_card_nsmul _ _ b fun i _ => ?_).trans (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
    rw [← card_filter]
    exact card_centres hk hb c i w
  have h1 : (univ.filter fun t => e ∈ touch lev Y j G t) ⊆ (univ.filter fun t : Centre κ lev => (.inl (G.tail e) : V ⊕ U) ∈ bigBall lev Y j t.1 t.2.1 t.2.2) ∪
      (univ.filter fun t : Centre κ lev => (.inl (G.head e) : V ⊕ U) ∈ bigBall lev Y j t.1 t.2.1 t.2.2) := fun t ht => by
    obtain ⟨x, h1, h2⟩ := (mem_filter.1 (mem_filter.1 ht).2).2
    rcases h2 with rfl | rfl
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have := one (.inl (G.tail e)); have := one (.inl (G.head e)); omega

lemma lift_deg (hG : G.DegLE d) : (liftG U G).DegLE d := by
  intro w
  rcases w with x | u
  · have := hG x
    simpa [liftG] using this
  · simp [liftG]

/-- A variable is read by few tests. -/
lemma card_test_readers (hG : G.DegLE d) (hk : 1 ≤ k) (hb : ∀ c i z, #(ball (stepBlk lev (Y c) i) j z) ≤ b) (i : (E × Fin R) ⊕ ((V ⊕ U) × κ)) :
    #(univ.filter fun t : Centre κ lev => i ∈ (touch lev Y j G t).biUnion fun e => arcVars κ (liftG U G) R R e) ≤
      arcBd d R * (2 * (Fintype.card κ * ((k + 1) * b))) := by
  classical
  have h5 : (univ.filter fun t : Centre κ lev => i ∈ (touch lev Y j G t).biUnion fun e => arcVars κ (liftG U G) R R e) ⊆
      (univ.filter fun e => i ∈ arcVars κ (liftG U G) R R e).biUnion fun e => univ.filter fun t : Centre κ lev => e ∈ touch lev Y j G t := fun t ht => by
    obtain ⟨e, h5, h6⟩ := mem_biUnion.1 (mem_filter.1 ht).2
    exact mem_biUnion.2 ⟨e, mem_filter.2 ⟨mem_univ _, h6⟩, mem_filter.2 ⟨mem_univ _, h5⟩⟩
  exact (card_le_card h5).trans ((card_biUnion_le_card_mul _ _ _ fun e _ => card_touched hk hb e).trans
    (Nat.mul_le_mul_right _ (card_arcReaders (lift_deg hG) (Nat.le_succ R) i)))

variable (lev Y j G q q0 q1) in
/-- **The tests**: fewer than `s` uncoloured arcs touch each ball. -/
def ballTests (R s : ℕ) : Tests (space R E q q0 q1) where
  T := Centre κ lev
  instD := Classical.decEq _
  vars t := (touch lev Y j G t).biUnion fun e => arcVars κ (liftG U G) R R e
  fails t ω := s ≤ #{e ∈ touch lev Y j G t | colour (liftG U G) (props ω) e = none}
  local_ t ω ω' h := by
    have : ({e ∈ touch lev Y j G t | colour (liftG U G) (props ω) e = none} : Finset E) = {e ∈ touch lev Y j G t | colour (liftG U G) (props ω') e = none} :=
      filter_congr fun e he => by
        have h1 : colour (liftG U G) (props ω) e = colour (liftG U G) (props ω') e := colour_reads e ω ω' fun i hi => h i (mem_biUnion.2 ⟨e, he, hi⟩)
        rw [h1]
    rw [this]

/-- The tests are admissible. -/
theorem ballTests_poly {A' C ε C₃ Dc η ρ e₀ ρ₀ : ℝ} {n : ℕ} (H : Conclusion R A' C ε C₃ Dc η ρ n (liftG U G) q q0 q1) (hG : G.DegLE d) (hk : 1 ≤ k)
    (hb : ∀ c i z, #(ball (stepBlk lev (Y c) i) j z) ≤ b) (h1 : ((b * (2 * d) * arcBd d R : ℕ) : ℝ) ≤ (n : ℝ) ^ e₀) (h2 : ((b * (2 * d) : ℕ) : ℝ) ≤ (n : ℝ) ^ C)
    (h3 : Real.exp (-(n : ℝ) ^ ε) ≤ 1 / 2)
    (h4 : ((arcBd d R * (2 * (Fintype.card κ * ((k + 1) * b))) : ℕ) : ℝ) * Real.exp (-(n : ℝ) ^ ε) ≤ Real.exp (-(n : ℝ) ^ ρ₀)) :
    PolyTests e₀ ρ₀ n (ballTests lev Y j G q q0 q1 R ⌈(n : ℝ) ^ ε⌉₊) := by
  classical
  have fl : ∀ t, (space R E q q0 q1).prob ((ballTests lev Y j G q q0 q1 R ⌈(n : ℝ) ^ ε⌉₊).fails t) ≤ Real.exp (-(n : ℝ) ^ ε) := fun t =>
    H.failures (touch lev Y j G t) (le_trans (by exact_mod_cast card_touch hG hb t) h2)
  refine ⟨fun t => le_trans ?_ h1, fun t => (fl t).trans h3, fun i => ?_⟩
  · have := (card_biUnion_le_card_mul (touch lev Y j G t) (fun e => arcVars κ (liftG U G) R R e) (arcBd d R) fun e _ =>
      card_arcVars (lift_deg hG) (Nat.le_succ R) e).trans (Nat.mul_le_mul_right _ (card_touch hG hb t))
    exact_mod_cast this
  · refine (sum_le_card_nsmul _ _ _ fun t _ => fl t).trans ?_
    rw [nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) h4
    exact Nat.cast_le.2 (card_test_readers hG hk hb i)

end Balls

end

end Decomp.Absorb
