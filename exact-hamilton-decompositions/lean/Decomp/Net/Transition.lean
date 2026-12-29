module

public import Decomp.Net.Pieces

@[expose] public section

/-!
# The three matchings of one transition

`transition`: at the transition `s → s + 1`, `s = wa j + 314 f + r`, the three colours get disjoint perfect matchings between the two stages. The arcs of the
copies are completed by single requests, one for each colour, word and class outside of the lot of the colour; at the junction of the two passes
(`f = 2`, `r = 313`) the positions `0, 1` of the principal colour are given by one linked request for each value of the digit `l`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Thin Decomp.Extract Decomp.Place Decomp.Commutator Relation
open Realization.Slicing hiding ind

noncomputable section

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {a β D F Cₑ C₁ Cm : ℝ} {nn : ℕ → ℕ} {n : ℕ} {sd : ℕ → σ} {i₀ j₀ : σ}
  {G : SimpleGraph V} {d M : ℕ} {pt : V → σ} {I J : Finset V} {ν : (Vertex → V) → ℝ} {L : Layout T} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}

/-- The junction of the two passes. -/
def Junc (f : Fin 6) (r : ℕ) : Prop := (f : ℕ) = 2 ∧ r = 313

/-- The positions `0, 1`, for a value `e` of the digit `l`. -/
def Qe (l : Fin T) (e : ZMod 3) : Finset (Word T × Cls) := univ.filter fun q => q.1 l = e ∧ (q.2.2 = 0 ∨ q.2.2 = 1)

/-- The shift of the lots for the colour `c`. -/
def shl (c : Fin 3) (r : ℕ) : Fin 3 := if r < 313 then dl c (r + 1) - dl c r else 0

/-- The class after a single request. -/
def sft (c : Fin 3) (r : ℕ) (q : Word T × Cls) : Word T × Cls := (q.1, q.2.1 + shl c r, q.2.2)

/-- The pieces of a colour: the copies, the single requests, the linked requests. -/
abbrev Pc (T : ℕ) : Type := Unit ⊕ (Word T × Cls) ⊕ ZMod 3

def srcQ (l : Fin T) (f : Fin 6) (r : ℕ) (c : Fin 3) : Pc T → Finset (Word T × Cls)
  | .inl _ => univ.filter fun q => q.2.1 = Layout.lot f + dl c r
  | .inr (.inl q) => {q}
  | .inr (.inr e) => Qe l e

def tgtQ (l : Fin T) (f : Fin 6) (r : ℕ) (c : Fin 3) : Pc T → Finset (Word T × Cls)
  | .inl _ => univ.filter fun q => q.2.1 = Layout.lot f + dl c (r + 1)
  | .inr (.inl q) => {sft c r q}
  | .inr (.inr e) => Qe l e

/-- The pieces which are used. -/
def vld (f : Fin 6) (r : ℕ) (c : Fin 3) : Pc T → Prop
  | .inl _ => r < 313
  | .inr (.inl q) => (r < 313 → q.2.1 ≠ Layout.lot f + dl c r) ∧ (Junc f r → c = 1 → ¬ (q.2.2 = 0 ∨ q.2.2 = 1))
  | .inr (.inr _) => Junc f r ∧ c = 1

lemma src_uniq {l : Fin T} {f : Fin 6} {r : ℕ} {c : Fin 3} {x x' : Pc T} {q : Word T × Cls} (h : vld f r c x) (h' : vld f r c x') (hq : q ∈ srcQ l f r c x)
    (hq' : q ∈ srcQ l f r c x') : x = x' := by
  rcases x with ⟨⟩ | q₁ | e <;> rcases x' with ⟨⟩ | q₂ | e' <;> simp only [srcQ, vld, mem_filter, mem_univ, true_and, mem_singleton, Qe, Junc] at h h' hq hq'
  · rfl
  · subst hq'; exact absurd hq (h'.1 h)
  · omega
  · subst hq; exact absurd hq' (h.1 h')
  · rw [← hq, ← hq']
  · subst hq; exact absurd hq'.2 (h.2 h'.1 h'.2)
  · omega
  · subst hq'; exact absurd hq.2 (h'.2 h.1 h.2)
  · rw [← hq.1, ← hq'.1]

lemma tgt_uniq {l : Fin T} {f : Fin 6} {r : ℕ} {c : Fin 3} {x x' : Pc T} {q : Word T × Cls} (h : vld f r c x) (h' : vld f r c x') (hq : q ∈ tgtQ l f r c x)
    (hq' : q ∈ tgtQ l f r c x') : x = x' := by
  have key : ∀ q₁ : Word T × Cls, r < 313 → (sft c r q₁).2.1 = Layout.lot f + dl c (r + 1) → q₁.2.1 = Layout.lot f + dl c r := by
    intro q₁ hr h
    simp only [sft, shl, if_pos hr] at h
    have e : q₁.2.1 = q₁.2.1 + (dl c (r + 1) - dl c r) - (dl c (r + 1) - dl c r) := by abel
    rw [e, h]; abel
  have sj : ∀ q₁ : Word T × Cls, Junc f r → sft c r q₁ = q₁ := fun q₁ h => by
    simp only [sft, shl, h.2, lt_irrefl, if_false, add_zero]
  rcases x with ⟨⟩ | q₁ | e <;> rcases x' with ⟨⟩ | q₂ | e' <;> simp only [tgtQ, vld, mem_filter, mem_univ, true_and, mem_singleton, Qe] at h h' hq hq'
  · rfl
  · subst hq'; exact absurd (key _ h hq) (h'.1 h)
  · have := h'.1.2; omega
  · subst hq; exact absurd (key _ h' hq') (h.1 h')
  · have e := hq.symm.trans hq'
    simp only [sft, Prod.mk.injEq, add_left_inj] at e
    rw [show q₁ = q₂ from Prod.ext e.1 (Prod.ext e.2.1 e.2.2)]
  · rw [hq, sj _ h'.1] at hq'; exact absurd hq'.2 (h.2 h'.1 h'.2)
  · have := h.1.2; omega
  · rw [hq', sj _ h.1] at hq; exact absurd hq.2 (h'.2 h.1 h.2)
  · rw [← hq.1, ← hq'.1]

lemma src_cov (l : Fin T) (f : Fin 6) (r : ℕ) (c : Fin 3) (q : Word T × Cls) : ∃ x, vld f r c x ∧ q ∈ srcQ l f r c x := by
  by_cases h1 : r < 313 ∧ q.2.1 = Layout.lot f + dl c r
  · exact ⟨.inl (), h1.1, mem_filter.2 ⟨mem_univ _, h1.2⟩⟩
  by_cases h2 : (Junc f r ∧ c = 1) ∧ (q.2.2 = 0 ∨ q.2.2 = 1)
  · exact ⟨.inr (.inr (q.1 l)), h2.1, mem_filter.2 ⟨mem_univ _, rfl, h2.2⟩⟩
  · exact ⟨.inr (.inl q), ⟨fun hr h => h1 ⟨hr, h⟩, fun hj hc h => h2 ⟨⟨hj, hc⟩, h⟩⟩, mem_singleton_self _⟩

/-- **The data of a transition.** -/
structure Trans (G : SimpleGraph V) (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (l : Fin T) (f : Fin 6) (r s : ℕ) (Ec : Fin 3 → V → V → Prop) : Prop where
  stage : ∀ c v w, Ec c v w → sg' cell v = s ∧ sg' cell w = s + 1
  tot : ∀ c v, sg' cell v = s → ∃ w, Ec c v w
  func : ∀ c v w w', Ec c v w → Ec c v w' → w = w'
  inj : ∀ c v v' w, Ec c v w → Ec c v' w → v = v'
  adj : ∀ c v w, Ec c v w → G.Adj v w
  disj : ∀ c c' v w, Ec c v w → Ec c' v w → c = c'
  copy : ∀ c v w, Kat cell copies s c v w → Ec c v w
  digit : ∀ c v w, Ec c v w → (cell w).2.1 l = (cell v).2.1 l
  word : ∀ c v w, Ec c v w → ¬ (Junc f r ∧ c = 1) → (cell w).2.1 = (cell v).2.1
  cls : ∀ v w, Ec 1 v w → ¬ Junc f r → (cell w).2 = (cell v).2

variable (E : Setup a β D F Cₑ C₁ Cm nn n sd i₀ j₀ G d M pt I J ν L cell copies)

lemma stage_nonempty (E : Setup a β D F Cₑ C₁ Cm nn n sd i₀ j₀ G d M pt I J ν L cell copies) : 0 < L.u := by
  have n1 : 1 ≤ n := by have := E.large.two; omega
  have p0 : 0 < (L.u : ℝ) / M := (rpow_pos n1 _).trans_le E.dens
  by_contra c
  have : L.u = 0 := by omega
  rw [this] at p0; simp at p0

include E in
/-- **The matchings of a transition.** `LP e` is the property required from the linked request of the digit `e`. -/
theorem transition (hC : 8340 ≤ Cₑ) (hCm : Cₑ + 3 * (3 ^ T * 30 + 3) * inc T C₁ ≤ Cm) (l : Fin T) {j : Fin L.r} {f : Fin 6} {r : ℕ} (hr : r ≤ 313) (hfr : 314 * (f : ℕ) + r < 1883)
    {s : ℕ} (hs : s = L.wa j + (314 * f + r)) (hK : s < L.K) (hK' : s + 1 < L.K) {LP : ZMod 3 → (V → V → Prop) → Prop}
    (hlink : Junc f r → ∀ e C R, 0 ≤ C → C ≤ Cm → St G I J d M L.u s C R → ∃ E : V → V → Prop, (Mat G (vs cell ⟨s, hK⟩ (Qe l e)) (vs cell ⟨s + 1, hK'⟩ (Qe l e)) E ∧ LP e E) ∧
      (∀ v w, E v w → ¬ R v w) ∧ St G I J d M L.u s (C + inc T C₁) fun v w => R v w ∨ E v w) :
    ∃ Ec : Fin 3 → V → V → Prop, Trans G cell copies l f r s Ec ∧ (Junc f r → ∀ e, ∃ E, LP e E ∧ ∀ v w, E v w → Ec 1 v w) ∧
      St G I J d M L.u s Cm fun v w => ∃ c, Ec c v w := by
  classical
  have n1 : 1 ≤ n := by have := E.large.two; omega
  have p0 : 0 < (L.u : ℝ) / M := (rpow_pos n1 _).trans_le E.dens
  have i0 := inc_pos T C₁
  -- the requests
  let κ : Type := Fin 3 × ((Word T × Cls) ⊕ ZMod 3)
  let Sq : Finset κ := univ.filter fun k => vld f r k.1 (.inr k.2)
  let Good : κ → (V → V → Prop) → Prop := fun k E => Mat G (vs cell ⟨s, hK⟩ (srcQ l f r k.1 (.inr k.2))) (vs cell ⟨s + 1, hK'⟩ (tgtQ l f r k.1 (.inr k.2))) E ∧
    ∀ e, k.2 = .inr e → LP e E
  have step : ∀ k ∈ Sq, ∀ C R, 0 ≤ C → C ≤ Cm → St G I J d M L.u s C R → ∃ E : V → V → Prop, Good k E ∧ (∀ v w, E v w → ¬ R v w) ∧
      St G I J d M L.u s (C + inc T C₁) fun v w => R v w ∨ E v w := by
    rintro ⟨c, q | e⟩ hk C R C0 hC' hR
    · subst hs
      obtain ⟨m₀, m₁, h1, -, -, h2⟩ := nat_step E (j := j) (o := 314 * f + r) hfr hK hK' C0 hC' hR (Q₀ := {q}) (Q₀' := {sft c r q}) (Q₁ := {q}) (Q₁' := {sft c r q})
        (by simp) (singleton_nonempty _) (by simp) (singleton_nonempty _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      refine ⟨_, ⟨edg_mat (Equiv.refl _) (Equiv.refl _) m₀ fun p => (h1 p).1, fun e he => by simp at he⟩, ?_, ?_⟩
      · rintro v w ⟨p, rfl, rfl⟩; exact (h1 p).2
      · unfold St at h2 ⊢
        refine h2.mono (fun x y h => ?_) le_rfl p0.le E.frame.sector.bisto.nonneg
        split_ifs at h ⊢
        · exact h.imp id .inl
        · exact h.imp id .inl
    · have hj : Junc f r := (mem_filter.1 hk).2.1
      obtain ⟨E', ⟨h1, h2⟩, h3, h4⟩ := hlink hj e C R C0 hC' hR
      exact ⟨E', ⟨h1, fun e' he => by simp only [Sum.inr.injEq] at he; exact he ▸ h2⟩, h3, h4⟩
  have cS : (#Sq : ℝ) ≤ 3 * (3 ^ T * 30 + 3) := by
    have h1 : #Sq ≤ Fintype.card κ := card_le_univ _
    have h2 : Fintype.card κ = 3 * (3 ^ T * 30 + 3) := by
      simp only [κ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, ZMod.card, Layout.card_word]
    rw [h2] at h1; exact_mod_cast h1
  have st0 := copy_state E hC hK'
  have hC' : Cₑ + #Sq * inc T C₁ ≤ Cm := le_trans (by gcongr) hCm
  obtain ⟨Er, h1, h2, h3⟩ := seq (Good := Good) i0.le Sq step (by linarith) st0 hC'
  -- the pieces
  let Ep : Fin 3 → Pc T → V → V → Prop := fun c x => match x with
    | .inl _ => Kat cell copies s c
    | .inr k => Er (c, k)
  have good : ∀ c x, vld f r c x → Mat G (vs cell ⟨s, hK⟩ (srcQ l f r c x)) (vs cell ⟨s + 1, hK'⟩ (tgtQ l f r c x)) (Ep c x) := by
    rintro c (⟨⟩ | k) hx
    · have hs' : s = L.wa j + 314 * f + r := by omega
      subst hs'
      exact copy_mat E c hx hK hK'
    · exact (h1 (c, k) (mem_filter.2 ⟨mem_univ _, hx⟩)).1.1
  have mat : ∀ c, Mat G (vs cell ⟨s, hK⟩ univ) (vs cell ⟨s + 1, hK'⟩ univ) fun v w => ∃ x, vld f r c x ∧ Ep c x v w := fun c => by
    refine mat_union (good c) (fun x x' v hx hx' hv hv' => ?_) (fun x x' v hx hx' hv hv' => ?_) (fun v hv => ?_) (fun x _ v hv => ?_) fun x _ v hv => ?_
    · exact src_uniq hx hx' ((mem_vs _ _ _).1 hv).2 ((mem_vs _ _ _).1 hv').2
    · exact tgt_uniq hx hx' ((mem_vs _ _ _).1 hv).2 ((mem_vs _ _ _).1 hv').2
    · obtain ⟨x, hx, hq⟩ := src_cov l f r c (cell v).2
      exact ⟨x, hx, (mem_vs _ _ _).2 ⟨((mem_vs _ _ _).1 hv).1, hq⟩⟩
    · exact (mem_vs _ _ _).2 ⟨((mem_vs _ _ _).1 hv).1, mem_univ _⟩
    · exact (mem_vs _ _ _).2 ⟨((mem_vs _ _ _).1 hv).1, mem_univ _⟩
  -- the classes along an arc
  have cl : ∀ c v w x, vld f r c x → Ep c x v w → (x = .inl () ∧ Kat cell copies s c v w) ∨ (cell w).2 = sft c r (cell v).2 ∨
      ((Junc f r ∧ c = 1) ∧ (cell w).2.1 l = (cell v).2.1 l) := by
    rintro c v w (⟨⟩ | q | e) hx h
    · exact .inl ⟨rfl, h⟩
    · right; left
      have a1 := ((mem_vs _ _ _).1 ((good c _ hx).src v w h)).2
      have a2 := ((mem_vs _ _ _).1 ((good c _ hx).tgt v w h)).2
      simp only [srcQ, tgtQ, mem_singleton] at a1 a2
      rw [a2, a1]
    · right; right
      have a1 := ((mem_vs _ _ _).1 ((good c _ hx).src v w h)).2
      have a2 := ((mem_vs _ _ _).1 ((good c _ hx).tgt v w h)).2
      simp only [srcQ, tgtQ, Qe, mem_filter, mem_univ, true_and] at a1 a2
      exact ⟨hx, by rw [a1.1, a2.1]⟩
  have kw : ∀ c v w, Kat cell copies s c v w → (cell w).2.1 = (cell v).2.1 ∧ (c = 1 → (cell w).2 = (cell v).2) := by
    rintro c v w ⟨-, τ, φ, hφ, t, ht, x, rfl, rfl⟩
    obtain ⟨-, b1, b2⟩ := cp_stage E hφ c ht.le x
    obtain ⟨-, b1', b2'⟩ := cp_stage E hφ c (t := t + 1) ht x
    refine ⟨by rw [b1, b1'], fun hc => ?_⟩
    subst hc
    refine Prod.ext (by rw [b1, b1']) ?_
    rw [b2, b2', cls_main _ ht.le, cls_main _ ht]
  have wd : ∀ c v w, (∃ x, vld f r c x ∧ Ep c x v w) → ¬ (Junc f r ∧ c = 1) → (cell w).2.1 = (cell v).2.1 := by
    rintro c v w ⟨x, hx, h⟩ hj
    rcases cl c v w x hx h with ⟨-, h⟩ | h | h
    · exact (kw c v w h).1
    · rw [h]; rfl
    · exact absurd h.1 hj
  refine ⟨fun c v w => ∃ x, vld f r c x ∧ Ep c x v w, ⟨fun c v w h => ?_, fun c v hv => ?_, fun c => (mat c).func, fun c => (mat c).inj, fun c => (mat c).adj,
    ?_, fun c v w h => ?_, ?_, wd, ?_⟩, fun hj e => ⟨Er (1, .inr e), (h1 (1, .inr e) (mem_filter.2 ⟨mem_univ _, hj, rfl⟩)).1.2 e rfl, fun v w h => ⟨.inr (.inr e), ⟨hj, rfl⟩, h⟩⟩, ?_⟩
  · exact ⟨((mem_vs _ _ _).1 ((mat c).src v w h)).1, ((mem_vs _ _ _).1 ((mat c).tgt v w h)).1⟩
  · exact (mat c).tot v ((mem_vs _ _ _).2 ⟨hv, mem_univ _⟩)
  · rintro c c' v w ⟨x, hx, h⟩ ⟨x', hx', h'⟩
    by_contra hc
    rcases x with ⟨⟩ | k <;> rcases x' with ⟨⟩ | k'
    · exact hc (copy_disj E h h')
    · exact (h1 (c', k') (mem_filter.2 ⟨mem_univ _, hx'⟩)).2 v w h' ⟨c, h⟩
    · exact (h1 (c, k) (mem_filter.2 ⟨mem_univ _, hx⟩)).2 v w h ⟨c', h'⟩
    · exact h2 (c, k) (mem_filter.2 ⟨mem_univ _, hx⟩) (c', k') (mem_filter.2 ⟨mem_univ _, hx'⟩) (fun e => hc (Prod.mk.inj e).1) v w h h'
  · refine ⟨.inl (), ?_, h⟩
    obtain ⟨h0, τ, φ, hφ, t, ht, x, rfl, rfl⟩ := h
    rw [(cp_stage E hφ c ht.le x).1, hs] at h0
    obtain ⟨-, -, rfl⟩ := stage_uniq ht.le hr (h0.trans (add_assoc _ _ _).symm)
    exact ht
  · rintro c v w ⟨x, hx, h⟩
    by_cases hj : Junc f r ∧ c = 1
    · rcases cl c v w x hx h with ⟨-, h⟩ | h | h
      · rw [(kw c v w h).1]
      · rw [h]; rfl
      · exact h.2
    · rw [wd c v w ⟨x, hx, h⟩ hj]
  · rintro v w ⟨x, hx, h⟩ hj
    rcases cl 1 v w x hx h with ⟨-, h⟩ | h | h
    · exact (kw 1 v w h).2 rfl
    · rw [h]
      have : shl 1 r = 0 := by unfold shl; rw [dl_one, dl_one]; simp
      unfold sft; rw [this, add_zero]
    · exact absurd h.1.1 hj
  · unfold St at h3 ⊢
    have e : ∀ v w, (∃ c, ∃ x, vld f r c x ∧ Ep c x v w) → (∃ c, Kat cell copies s c v w) ∨ ∃ k ∈ Sq, Er k v w := by
      rintro v w ⟨c, ⟨⟩ | k, hx, h⟩
      · exact .inl ⟨c, h⟩
      · exact .inr ⟨(c, k), mem_filter.2 ⟨mem_univ _, hx⟩, h⟩
    refine h3.mono (fun x y h => ?_) hC' p0.le E.frame.sector.bisto.nonneg
    split_ifs at h ⊢
    · exact e _ _ h
    · exact e _ _ h

end

end Decomp.Net
