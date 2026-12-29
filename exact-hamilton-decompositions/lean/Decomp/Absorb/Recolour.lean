module

public import Decomp.Absorb.Defs
public import Decomp.Absorb.Greedy

@[expose] public section

/-!
# Completing the colouring, and giving the prescribed colours to the skips
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Decomp.Color

section

variable {V E S κ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
  (G : OGraph V E) (tl hd : S → V) (sc : S → κ)

/-- `x` is the tail of a forced arc of colour `c`. -/
def Outs (φ : E → κ) (c : κ) (x : V) : Prop := (∃ e, G.tail e = x ∧ φ e = c) ∨ ∃ s, tl s = x ∧ sc s = c

/-- `x` is the head of a forced arc of colour `c`. -/
def Inns (φ : E → κ) (c : κ) (x : V) : Prop := (∃ e, G.head e = x ∧ φ e = c) ∨ ∃ s, hd s = x ∧ sc s = c

instance (φ : E → κ) (c : κ) : DecidablePred (Outs G tl sc φ c) := fun x => by unfold Outs; infer_instance
instance (φ : E → κ) (c : κ) : DecidablePred (Inns G hd sc φ c) := fun x => by unfold Inns; infer_instance
instance (e : E) : DecidablePred (G.Inc e) := fun x => by unfold OGraph.Inc; infer_instance

/-- The state of a vertex, for a complete colouring and the skips. -/
def st (φ : E → κ) (c : κ) (x : V) : State := if Outs G tl sc φ c x then .out else if Inns G hd sc φ c x then .inn else .free

/-- A proper colouring which is compatible with the colours of the skips. -/
structure Fine (φ : E → κ) : Prop where
  proper : ∀ e f, G.Adj e f → φ e ≠ φ f
  skip : ∀ e s, φ e = sc s → ¬ G.Inc e (tl s) ∧ ¬ G.Inc e (hd s)

/-- The ends of a set of arcs. -/
def endsOf (X : Finset E) : Finset V := univ.filter fun x => ∃ e ∈ X, G.Inc e x

variable {G tl hd sc}

lemma mem_endsOf {X : Finset E} {x : V} : x ∈ endsOf G X ↔ ∃ e ∈ X, G.Inc e x := by simp [endsOf]

lemma card_endsOf (X : Finset E) : #(endsOf G X) ≤ 2 * #X := by
  have : endsOf G X ⊆ X.biUnion fun e => {G.tail e, G.head e} := fun x hx => by
    obtain ⟨e, he, h⟩ := mem_endsOf.1 hx
    refine mem_biUnion.2 ⟨e, he, ?_⟩
    rcases h with h | h <;> simp [h]
  refine (card_le_card this).trans ?_
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun e _ => card_le_two

lemma card_endsOf_inter (X : Finset E) (P : Finset V) : #(endsOf G X ∩ P) ≤ 2 * #{e ∈ X | ∃ x ∈ P, G.Inc e x} := by
  refine (card_le_card fun x hx => ?_).trans (card_endsOf (G := G) {e ∈ X | ∃ x ∈ P, G.Inc e x})
  obtain ⟨h1, h2⟩ := mem_inter.1 hx
  obtain ⟨e, he, h⟩ := mem_endsOf.1 h1
  exact mem_endsOf.2 ⟨e, mem_filter.2 ⟨he, x, h2, h⟩, h⟩

lemma st_out {φ : E → κ} {c : κ} {x : V} : st G tl hd sc φ c x = .out ↔ Outs G tl sc φ c x := by
  unfold st; split_ifs <;> simp_all

/-- A vertex cannot be a tail and a head for the same colour. -/
lemma Fine.not_both {φ : E → κ} (h : Fine G tl hd sc φ) (hs : Injective (Sum.elim tl hd)) {c : κ} {x : V} (h1 : Outs G tl sc φ c x)
    (h2 : Inns G hd sc φ c x) : False := by
  rcases h1 with ⟨e, e1, e2⟩ | ⟨s, e1, e2⟩ <;> rcases h2 with ⟨f, f1, f2⟩ | ⟨t, f1, f2⟩
  · by_cases k : e = f
    · subst k; exact G.ne e (e1.trans f1.symm)
    · exact h.proper e f ⟨k, x, .inl e1, .inr f1⟩ (e2.trans f2.symm)
  · exact (h.skip e t (e2.trans f2.symm)).2 (.inl (e1.trans f1.symm))
  · exact (h.skip f s (f2.trans e2.symm)).1 (.inr (f1.trans e1.symm))
  · have : (Sum.inl s : S ⊕ S) = .inr t := hs (e1.trans f1.symm)
    simp at this

lemma Fine.st_inn {φ : E → κ} (h : Fine G tl hd sc φ) (hs : Injective (Sum.elim tl hd)) {c : κ} {x : V} :
    st G tl hd sc φ c x = .inn ↔ Inns G hd sc φ c x := by
  unfold st
  split_ifs with h1 h2
  · simp only [false_iff, reduceCtorEq]; exact fun h2 => h.not_both hs h1 h2
  · simp [h2]
  · simp [h2]

/-- Two colourings which agree for the colour `c` at `x`. -/
lemma st_congr {φ φ' : E → κ} {c : κ} {x : V} (h : ∀ e, G.Inc e x → (φ e = c ↔ φ' e = c)) : st G tl hd sc φ c x = st G tl hd sc φ' c x := by
  have h1 : Outs G tl sc φ c x ↔ Outs G tl sc φ' c x :=
    or_congr (exists_congr fun e => and_congr_right fun he => h e (.inl he)) Iff.rfl
  have h2 : Inns G hd sc φ c x ↔ Inns G hd sc φ' c x :=
    or_congr (exists_congr fun e => and_congr_right fun he => h e (.inr he)) Iff.rfl
  unfold st
  simp only [h1, h2]

/-- Comparison with the partial colouring, at a vertex without a skip of colour `c`. -/
lemma st_eq_state {φ : E → κ} {φ₀ : E → Option κ} {c : κ} {x : V} (h : ∀ e, G.Inc e x → (φ₀ e = some c ↔ φ e = c))
    (hs : ∀ s, sc s = c → tl s ≠ x ∧ hd s ≠ x) : st G tl hd sc φ c x = state G φ₀ c x := by
  have h1 : Outs G tl sc φ c x ↔ ∃ e, G.tail e = x ∧ φ₀ e = some c := by
    constructor
    · rintro (⟨e, e1, e2⟩ | ⟨s, e1, e2⟩)
      · exact ⟨e, e1, (h e (.inl e1)).2 e2⟩
      · exact absurd e1 (hs s e2).1
    · rintro ⟨e, e1, e2⟩; exact .inl ⟨e, e1, (h e (.inl e1)).1 e2⟩
  have h2 : Inns G hd sc φ c x ↔ ∃ e, G.head e = x ∧ φ₀ e = some c := by
    constructor
    · rintro (⟨e, e1, e2⟩ | ⟨s, e1, e2⟩)
      · exact ⟨e, e1, (h e (.inr e1)).2 e2⟩
      · exact absurd e1 (hs s e2).2
    · rintro ⟨e, e1, e2⟩; exact .inl ⟨e, e1, (h e (.inr e1)).1 e2⟩
  unfold st state
  by_cases c1 : Outs G tl sc φ c x
  · rw [if_pos c1, if_pos (h1.1 c1)]
  · rw [if_neg c1, if_neg fun k => c1 (h1.2 k)]
    by_cases c2 : Inns G hd sc φ c x
    · rw [if_pos c2, if_pos (h2.1 c2)]
    · rw [if_neg c2, if_neg fun k => c2 (h2.2 k)]

/-- The result of the first two steps: `T` contains all vertices where something has changed, `T' c` the vertices whose state for the
colour `c` has changed. -/
structure First (G : OGraph V E) (tl hd : S → V) (sc : S → κ) (φ₀ : E → Option κ) (τ : ℕ) (φ : E → κ) (T : Finset V) (T' : κ → Finset V) : Prop where
  fine : Fine G tl hd sc φ
  arc : ∀ x ∉ T, ∀ e, G.Inc e x → φ₀ e = some (φ e)
  skip : ∀ x ∉ T, ∀ s, tl s ≠ x ∧ hd s ≠ x
  card : #T ≤ 2 * #{e | φ₀ e = none} + 6 * τ * Fintype.card κ
  sub : ∀ c, T' c ⊆ T
  state : ∀ c, ∀ x ∉ T' c, st G tl hd sc φ c x = Color.state G φ₀ c x
  local_ : ∀ c (P : Finset V), #(T' c ∩ P) ≤ 2 * #{e | φ₀ e = none ∧ ∃ x ∈ P, G.Inc e x} + (26 * τ + 2)

/-- **Uncoloured arcs and skips.** -/
theorem first_steps {a τ : ℕ} (hG : G.DegLE a) (φ₀ : E → Option κ) (hφ : ∀ e f c, G.Adj e f → φ₀ e = some c → φ₀ f ≠ some c)
    (hs : Injective (Sum.elim tl hd)) (hτ : ∀ c, #{s | sc s = c} ≤ τ) (hp : 8 * a + 8 ≤ Fintype.card κ) :
    ∃ φ T T', First G tl hd sc φ₀ τ φ T T' := by
  classical
  set p := Fintype.card κ with hpd
  obtain ⟨φ₁, a1, a2, -, -⟩ := complete hG φ₀ hφ (fun _ => ∅) (f := 0) (s := #{e | φ₀ e = none} + 1) (by simp) (by nlinarith)
  set X : Finset E := {e | φ₀ e = none} with hX
  set Rm : Finset E := {e | ∃ s, φ₁ e = sc s ∧ (G.Inc e (tl s) ∨ G.Inc e (hd s))} with hRm
  have one : ∀ c x, #{e | φ₁ e = c ∧ G.Inc e x} ≤ 1 := fun c x => card_le_one.2 fun e he f hf => by
    simp only [mem_filter, mem_univ, true_and] at he hf
    by_contra k
    exact a2 e f ⟨k, x, he.2, hf.2⟩ (he.1.trans hf.1.symm)
  have cR : ∀ c, #{e ∈ Rm | φ₁ e = c} ≤ 2 * τ := by
    intro c
    have : ({e ∈ Rm | φ₁ e = c} : Finset E) ⊆ (univ.filter fun s => sc s = c).biUnion fun s =>
        ({e | φ₁ e = c ∧ G.Inc e (tl s)} : Finset E) ∪ ({e | φ₁ e = c ∧ G.Inc e (hd s)} : Finset E) := fun e he => by
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      obtain ⟨s, h3, h4⟩ := (mem_filter.1 h1).2
      refine mem_biUnion.2 ⟨s, mem_filter.2 ⟨mem_univ _, h3.symm.trans h2⟩, ?_⟩
      rcases h4 with h4 | h4
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2, h4⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2, h4⟩)
    refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ 2 fun s _ => (card_union_le _ _).trans (Nat.add_le_add (one _ _) (one _ _))).trans ?_)
    have := hτ c
    omega
  have cR' : #Rm ≤ p * (2 * τ) := by
    rw [card_eq_sum_card_fiberwise (f := φ₁) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    exact (sum_le_sum fun c _ => cR c).trans (by rw [sum_const, card_univ, smul_eq_mul])
  have cS : Fintype.card S ≤ p * τ := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := sc) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    exact (sum_le_sum fun c _ => hτ c).trans (by rw [sum_const, card_univ, smul_eq_mul])
  have oneS : ∀ x, #{s | tl s = x ∨ hd s = x} ≤ 1 := fun x => card_le_one.2 fun s hs1 t ht => by
    simp only [mem_filter, mem_univ, true_and] at hs1 ht
    rcases hs1 with h1 | h1 <;> rcases ht with h2 | h2
    · simpa using hs (a₁ := .inl s) (a₂ := .inl t) (h1.trans h2.symm)
    · simpa using hs (a₁ := .inl s) (a₂ := .inr t) (h1.trans h2.symm)
    · simpa using hs (a₁ := .inr s) (a₂ := .inl t) (h1.trans h2.symm)
    · simpa using hs (a₁ := .inr s) (a₂ := .inr t) (h1.trans h2.symm)
  let Forb : E → Finset κ := fun e => (({s | tl s = G.tail e ∨ hd s = G.tail e} : Finset S) ∪ ({s | tl s = G.head e ∨ hd s = G.head e} : Finset S)).image sc
  have cF : ∀ e, #(Forb e) ≤ 2 := fun e => card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add (oneS _) (oneS _)))
  have hF : ∀ e s, (G.Inc e (tl s) ∨ G.Inc e (hd s)) → sc s ∈ Forb e := fun e s h => mem_image_of_mem _ (by
    simp only [mem_union, mem_filter, mem_univ, true_and]
    unfold OGraph.Inc at h
    rcases h with (h | h) | (h | h) <;> simp [h])
  let φ₁' : E → Option κ := fun e => if e ∈ Rm then none else some (φ₁ e)
  have hn : (univ.filter fun e => φ₁' e = none) = Rm := by
    ext e; simp only [φ₁', mem_filter, mem_univ, true_and]; split_ifs with h <;> simp [h]
  obtain ⟨φ₂, b1, b2, b3, b4⟩ := complete hG φ₁' (fun e f c hef h1 h2 => by
    simp only [φ₁'] at h1 h2
    split_ifs at h1 h2
    exact a2 e f hef ((Option.some_injective _ h1).trans (Option.some_injective _ h2).symm)) Forb (f := 2) (s := 10 * τ + 1) cF (by
    rw [hn]; nlinarith)
  have same : ∀ e ∉ Rm, φ₂ e = φ₁ e := fun e he => b1 e _ (if_neg he)
  have cN : ∀ c, #{e ∈ Rm | φ₂ e = c} ≤ 10 * τ + 1 := fun c => by
    refine (card_le_card fun e he => ?_).trans (b4 c)
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_univ _, if_pos h1, h2⟩
  have old : ∀ e ∉ X, φ₀ e = some (φ₁ e) := fun e he => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun k => he (mem_filter.2 ⟨mem_univ _, k⟩)
    rw [hc, a1 e c hc]
  let SE : Finset S → Finset V := fun A => A.image tl ∪ A.image hd
  have cSE : ∀ A, #(SE A) ≤ 2 * #A := fun A => (card_union_le _ _).trans (by
    have := card_image_le (s := A) (f := tl); have := card_image_le (s := A) (f := hd); omega)
  have cXP : ∀ P : Finset V, #(endsOf G X ∩ P) ≤ 2 * #{e | φ₀ e = none ∧ ∃ x ∈ P, G.Inc e x} := fun P => by
    refine (card_endsOf_inter X P).trans (le_of_eq ?_)
    rw [hX, filter_filter]
  refine ⟨φ₂, endsOf G X ∪ SE univ ∪ endsOf G Rm, fun c => endsOf G X ∪ SE {s | sc s = c} ∪ (endsOf G {e ∈ Rm | φ₁ e = c} ∪ endsOf G {e ∈ Rm | φ₂ e = c}),
    ⟨⟨b2, fun e s h => ?_⟩, fun x hx e he => ?_, fun x hx s => ?_, ?_, fun c x hx => ?_, fun c x hx => ?_, fun c P => ?_⟩⟩
  · by_contra k
    rw [not_and_or, not_not, not_not] at k
    by_cases r : e ∈ Rm
    · exact b3 e (if_pos r) (h ▸ hF e s k)
    · exact r (mem_filter.2 ⟨mem_univ _, s, (same e r).symm.trans h, k⟩)
  · simp only [mem_union, not_or] at hx
    have h1 : e ∉ X := fun k => hx.1.1 (mem_endsOf.2 ⟨e, k, he⟩)
    have h2 : e ∉ Rm := fun k => hx.2 (mem_endsOf.2 ⟨e, k, he⟩)
    rw [old e h1, same e h2]
  · simp only [SE, mem_union, not_or, mem_image, mem_univ, true_and, not_exists] at hx
    exact ⟨hx.1.2.1 s, hx.1.2.2 s⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
    have h1 := card_endsOf (G := G) X
    have h2 := cSE univ
    have h3 := card_endsOf (G := G) Rm
    rw [card_univ] at h2
    nlinarith
  · simp only [mem_union, mem_endsOf, SE, mem_image, mem_filter] at hx ⊢
    rcases hx with (h | h) | (⟨e, h1, h2⟩ | ⟨e, h1, h2⟩)
    · exact .inl (.inl h)
    · refine .inl (.inr (h.imp ?_ ?_)) <;> exact fun ⟨s, h1, h2⟩ => ⟨s, mem_univ _, h2⟩
    · exact .inr ⟨e, h1.1, h2⟩
    · exact .inr ⟨e, h1.1, h2⟩
  · simp only [mem_union, not_or] at hx
    refine st_eq_state (fun e he => ?_) fun s h => ?_
    · have h1 : e ∉ X := fun k => hx.1.1 (mem_endsOf.2 ⟨e, k, he⟩)
      rw [old e h1]
      by_cases r : e ∈ Rm
      · have h2 : φ₁ e ≠ c := fun k => hx.2.1 (mem_endsOf.2 ⟨e, mem_filter.2 ⟨r, k⟩, he⟩)
        have h3 : φ₂ e ≠ c := fun k => hx.2.2 (mem_endsOf.2 ⟨e, mem_filter.2 ⟨r, k⟩, he⟩)
        simp [h2, h3]
      · rw [same e r]; simp
    · have h2 := hx.1.2
      simp only [SE, mem_union, not_or, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and] at h2
      exact ⟨h2.1 s h, h2.2 s h⟩
  · have e1 : (endsOf G X ∪ SE {s | sc s = c} ∪ (endsOf G {e ∈ Rm | φ₁ e = c} ∪ endsOf G {e ∈ Rm | φ₂ e = c})) ∩ P ⊆
        (endsOf G X ∩ P) ∪ (SE {s | sc s = c} ∪ (endsOf G {e ∈ Rm | φ₁ e = c} ∪ endsOf G {e ∈ Rm | φ₂ e = c})) := fun x hx => by
      simp only [mem_inter, mem_union] at hx ⊢; tauto
    refine (card_le_card e1).trans ((card_union_le _ _).trans (Nat.add_le_add (cXP P) ?_))
    refine (card_union_le _ _).trans ((Nat.add_le_add_left (card_union_le _ _) _).trans ?_)
    have h1 := cSE {s | sc s = c}
    have h2 := hτ c
    have h3 := card_endsOf (G := G) {e ∈ Rm | φ₁ e = c}
    have h4 := cR c
    have h5 := card_endsOf (G := G) {e ∈ Rm | φ₂ e = c}
    have h6 := cN c
    omega

end

end Decomp.Absorb
