module

public import Decomp.Net.Step

@[expose] public section

/-!
# The pieces of the three matchings at a transition

* `Mat`: a matching from a set of vertices onto another one, as a relation; `mat_union`: union of matchings with disjoint sources and targets.
* `dl c t`: the lot of the colour `c` at the stage `t` of a phase, relatively to the active lot; `copy_mat`: the arcs of the copies.
* `copy_state`: the initial state, the edges of all the copies.
* `seq`: choosing matchings one after the other.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Thin Decomp.Extract Decomp.Place Decomp.Commutator Relation
open Realization.Slicing hiding ind

noncomputable section

section Mat

variable {V : Type} {G : SimpleGraph V}

/-- A matching defined on `A`, with values in `B`, made of edges. -/
structure Mat (G : SimpleGraph V) (A B : Finset V) (E : V → V → Prop) : Prop where
  src : ∀ v w, E v w → v ∈ A
  tgt : ∀ v w, E v w → w ∈ B
  adj : ∀ v w, E v w → G.Adj v w
  tot : ∀ v ∈ A, ∃ w, E v w
  func : ∀ v w w', E v w → E v w' → w = w'
  inj : ∀ v v' w, E v w → E v' w → v = v'

lemma mat_union {X : Type} {S : X → Prop} {A B : X → Finset V} {E : X → V → V → Prop} {A' B' : Finset V} (h : ∀ x, S x → Mat G (A x) (B x) (E x))
    (hA : ∀ x x' v, S x → S x' → v ∈ A x → v ∈ A x' → x = x') (hB : ∀ x x' v, S x → S x' → v ∈ B x → v ∈ B x' → x = x')
    (cov : ∀ v ∈ A', ∃ x, S x ∧ v ∈ A x) (sA : ∀ x, S x → A x ⊆ A') (sB : ∀ x, S x → B x ⊆ B') : Mat G A' B' fun v w => ∃ x, S x ∧ E x v w := by
  refine ⟨?_, ?_, ?_, fun v hv => ?_, ?_, ?_⟩
  · rintro v w ⟨x, hx, e⟩; exact sA x hx ((h x hx).src v w e)
  · rintro v w ⟨x, hx, e⟩; exact sB x hx ((h x hx).tgt v w e)
  · rintro v w ⟨x, hx, e⟩; exact (h x hx).adj v w e
  · obtain ⟨x, hx, e⟩ := cov v hv
    obtain ⟨w, hw⟩ := (h x hx).tot v e
    exact ⟨w, x, hx, hw⟩
  · rintro v w w' ⟨x, hx, e⟩ ⟨x', hx', e'⟩
    obtain rfl := hA x x' v hx hx' ((h x hx).src v w e) ((h x' hx').src v w' e')
    exact (h x hx).func v w w' e e'
  · rintro v v' w ⟨x, hx, e⟩ ⟨x', hx', e'⟩
    obtain rfl := hB x x' w hx hx' ((h x hx).tgt v w e) ((h x' hx').tgt v' w e')
    exact (h x hx).inj v v' w e e'

/-- The matching given by names. -/
lemma edg_mat {A B : Finset V} {P₁ P₂ : Type} (α : P₁ ≃ A) (γ : P₂ ≃ B) (m : P₁ ≃ P₂) (h : ∀ p, G.Adj (α p) (γ (m p))) :
    Mat G A B (Edg (fun p => (α p : V)) (fun q => (γ q : V)) m) := by
  refine ⟨?_, ?_, ?_, fun v hv => ⟨γ (m (α.symm ⟨v, hv⟩)), α.symm ⟨v, hv⟩, by simp, rfl⟩, ?_, ?_⟩
  · rintro v w ⟨p, rfl, rfl⟩; exact (α p).2
  · rintro v w ⟨p, rfl, rfl⟩; exact (γ _).2
  · rintro v w ⟨p, rfl, rfl⟩; exact h p
  · rintro v w w' ⟨p, h1, h2⟩ ⟨p', h1', h2'⟩
    obtain rfl : p = p' := α.injective (Subtype.ext (h1.symm.trans h1'))
    rw [h2, h2']
  · rintro v v' w ⟨p, h1, h2⟩ ⟨p', h1', h2'⟩
    obtain rfl : p = p' := m.injective (γ.injective (Subtype.ext (h2.symm.trans h2')))
    rw [h1, h1']

/-- **Choosing matchings one after the other.** Each one avoids the edges which are already reserved, and increases the constant by `δ`. -/
lemma seq {κ : Type} [DecidableEq κ] {Sta : ℝ → (V → V → Prop) → Prop} {Good : κ → (V → V → Prop) → Prop} {δ Cm : ℝ} (δ0 : 0 ≤ δ) (S : Finset κ)
    (step : ∀ k ∈ S, ∀ C R, 0 ≤ C → C ≤ Cm → Sta C R → ∃ E : V → V → Prop, Good k E ∧ (∀ v w, E v w → ¬ R v w) ∧ Sta (C + δ) fun v w => R v w ∨ E v w)
    {C₀ : ℝ} {R₀ : V → V → Prop} (h0 : 0 ≤ C₀) (hR : Sta C₀ R₀) (hC : C₀ + #S * δ ≤ Cm) :
    ∃ E : κ → V → V → Prop, (∀ k ∈ S, Good k (E k) ∧ ∀ v w, E k v w → ¬ R₀ v w) ∧ (∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ∀ v w, E k v w → ¬ E k' v w) ∧
      Sta (C₀ + #S * δ) fun v w => R₀ v w ∨ ∃ k ∈ S, E k v w := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ _ => False, by simp, by simp, by simpa using hR⟩
  | insert k S hk ih =>
    rw [card_insert_of_notMem hk] at hC ⊢
    push_cast at hC ⊢
    obtain ⟨E, h1, h2, h3⟩ := ih (fun k' h' => step k' (mem_insert_of_mem h')) (by nlinarith)
    obtain ⟨E', a1, a2, a3⟩ := step k (mem_insert_self _ _) _ _ (by positivity) (by nlinarith) h3
    have ne : ∀ k' ∈ S, k' ≠ k := fun k' h' e => hk (e ▸ h')
    refine ⟨Function.update E k E', fun k' hk' => ?_, fun k₁ h₁ k₂ h₂ h v w => ?_, ?_⟩
    · rcases mem_insert.1 hk' with rfl | h'
      · rw [Function.update_self]; exact ⟨a1, fun v w e h => a2 v w e (.inl h)⟩
      · rw [Function.update_of_ne (ne k' h')]; exact h1 k' h'
    · rcases mem_insert.1 h₁ with rfl | l₁ <;> rcases mem_insert.1 h₂ with rfl | l₂
      · exact absurd rfl h
      · rw [Function.update_self, Function.update_of_ne h.symm]; exact fun e e' => a2 v w e (.inr ⟨k₂, l₂, e'⟩)
      · rw [Function.update_self, Function.update_of_ne h]; exact fun e e' => a2 v w e' (.inr ⟨k₁, l₁, e⟩)
      · rw [Function.update_of_ne (ne _ l₁), Function.update_of_ne (ne _ l₂)]; exact h2 k₁ l₁ k₂ l₂ h v w
    · have e : (fun v w => R₀ v w ∨ ∃ k' ∈ insert k S, Function.update E k E' k' v w) = fun v w => (R₀ v w ∨ ∃ k ∈ S, E k v w) ∨ E' v w := by
        funext v w
        refine propext ⟨?_, ?_⟩
        · rintro (h | ⟨k', hk', h⟩)
          · exact .inl (.inl h)
          · rcases mem_insert.1 hk' with rfl | h'
            · rw [Function.update_self] at h; exact .inr h
            · rw [Function.update_of_ne (ne k' h')] at h; exact .inl (.inr ⟨k', h', h⟩)
        · rintro ((h | ⟨k', h', h⟩) | h)
          · exact .inl h
          · exact .inr ⟨k', mem_insert_of_mem h', by rw [Function.update_of_ne (ne k' h')]; exact h⟩
          · exact .inr ⟨k, mem_insert_self _ _, by rw [Function.update_self]; exact h⟩
      rw [e, show C₀ + (#S + 1) * δ = C₀ + #S * δ + δ by ring]
      exact a3

end Mat

/-! ## The lots of the colours -/

open Classical in
/-- The lot of the colour `c` at the stage `t` of a phase, relatively to the active lot. -/
def dl (c : Fin 3) (t : ℕ) : Fin 3 := if commutator.common t then 0 else c - 1

lemma dl_one (t : ℕ) : dl 1 t = 0 := by unfold dl; split_ifs <;> simp

lemma lot_place (i c : Fin 3) {t : ℕ} (ht : t ≤ 313) (w : Fin 10) : (cls i (commutator.place c t w)).1 = i + dl c t := by
  unfold dl
  split_ifs with h
  · obtain ⟨w', hw⟩ := commutator.place_common t ht h (commutator.place c t w) (commutator.stage_place c t ht w) 1
    rw [← hw, cls_main i ht, add_zero]
  · rw [cls_separate i c ht h]

/-- The lot of a colour is filled by its wires. -/
lemma place_lot (i c : Fin 3) {t : ℕ} (ht : t ≤ 313) (w : Fin 10) : ∃ w', cls i (commutator.place c t w') = (i + dl c t, w) := by
  unfold dl
  split_ifs with h
  · obtain ⟨w', hw⟩ := commutator.place_common t ht h (commutator.place 1 t w) (commutator.stage_place 1 t ht w) c
    exact ⟨w', by rw [hw, cls_main i ht, add_zero]⟩
  · exact ⟨w, cls_separate i c ht h w⟩

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {a β D F Cₑ C₁ Cm : ℝ} {nn : ℕ → ℕ} {n : ℕ} {sd : ℕ → σ} {i₀ j₀ : σ}
  {G : SimpleGraph V} {d M : ℕ} {pt : V → σ} {I J : Finset V} {ν : (Vertex → V) → ℝ} {L : Layout T} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}

/-- The arcs of the colour `c` in the copies, from the stage `s`. -/
def Kat (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (s : ℕ) (c : Fin 3) (v w : V) : Prop :=
  sg' cell v = s ∧ ∃ τ, ∃ φ ∈ copies τ, ∃ t < 313, ∃ x, v = φ (commutator.place c t x) ∧ w = φ (commutator.place c (t + 1) x)

lemma mem_vs {s : ℕ} (hs : s < L.K) (Q : Finset (Word T × Cls)) (v : V) : v ∈ vs cell ⟨s, hs⟩ Q ↔ sg' cell v = s ∧ (cell v).2 ∈ Q := by
  simp only [vs, Layout.cellsAt, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨w, h, e⟩; unfold sg'; rw [← e]; exact ⟨rfl, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨(cell v).2, h2, Prod.ext (Fin.ext h1.symm) rfl⟩

lemma mem_arcsAt {s s' : Fin L.K} {z : L.Ty × Vertex × Vertex} :
    z ∈ L.arcsAt s s' ↔ L.stg z.1 z.2.1 = s ∧ L.stg z.1 z.2.2 = s' ∧ (commutator.Arc z.2.1 z.2.2 ∨ commutator.Arc z.2.2 z.2.1) := by
  classical
  unfold Layout.arcsAt; simp only [mem_filter, mem_univ, true_and]

variable (E : Setup a β D F Cₑ C₁ Cm nn n sd i₀ j₀ G d M pt I J ν L cell copies)
include E

/-- The stage and the cell of a place of a copy. -/
lemma cp_stage {τ : L.Ty} {φ : Vertex → V} (h : φ ∈ copies τ) (c : Fin 3) {t : ℕ} (ht : t ≤ 313) (w : Fin 10) :
    sg' cell (φ (commutator.place c t w)) = L.wa τ.1 + 314 * τ.2.1 + t ∧ (cell (φ (commutator.place c t w))).2.1 = τ.2.2 ∧
      (cell (φ (commutator.place c t w))).2.2 = cls (Layout.lot τ.2.1) (commutator.place c t w) := by
  unfold sg'
  rw [E.placed.placed.cell_copy τ φ h]
  refine ⟨?_, rfl, rfl⟩
  change L.wa τ.1 + 314 * τ.2.1 + commutator.stage (commutator.place c t w) = _
  rw [commutator.stage_place c t ht w]

omit E in
/-- The window, the phase and the stage in the phase are determined by the stage. -/
lemma stage_uniq {j j' : Fin L.r} {f f' : Fin 6} {t t' : ℕ} (ht : t ≤ 313) (ht' : t' ≤ 313) (h : L.wa j + 314 * f + t = L.wa j' + 314 * f' + t') : j = j' ∧ f = f' ∧ t = t' := by
  have h1 := f.2
  have h2 := f'.2
  have e1 : j = j' := by
    by_contra c
    rcases L.wa_disj _ _ c with h | h <;> omega
  subst e1
  exact ⟨rfl, Fin.ext (by omega), by omega⟩

/-- Every vertex of the lot of the colour `c` is on a wire of this colour. -/
lemma lot_full {j : Fin L.r} {f : Fin 6} (c : Fin 3) {t : ℕ} (ht : t ≤ 313) {v : V} (h1 : sg' cell v = L.wa j + 314 * f + t) (h2 : (cell v).2.2.1 = Layout.lot f + dl c t) :
    ∃ φ ∈ copies (j, f, (cell v).2.1), ∃ w, φ (commutator.place c t w) = v := by
  obtain ⟨w, hw⟩ := place_lot (Layout.lot f) c ht (cell v).2.2.2
  obtain ⟨φ, h3, h4⟩ := E.placed.placed.covered v (j, f, (cell v).2.1) (commutator.place c t w) (by
    refine Prod.ext (Fin.ext ?_) (Prod.ext rfl ?_)
    · refine h1.trans ?_
      change _ = L.wa j + 314 * f + commutator.stage (commutator.place c t w)
      rw [commutator.stage_place c t ht w]
    · change _ = cls (Layout.lot f) (commutator.place c t w)
      rw [hw, ← h2])
  exact ⟨φ, h3, w, h4⟩

lemma cp_same {τ τ' : L.Ty} {φ φ' : Vertex → V} (h : φ ∈ copies τ) (h' : φ' ∈ copies τ') {p p' : Vertex} (e : φ p = φ' p') : τ = τ' ∧ φ = φ' ∧ p = p' := by
  obtain ⟨h1, h2⟩ := E.placed.placed.disjoint _ _ _ h _ h' _ _ e
  subst h2
  exact ⟨h1, rfl, E.inj _ (E.placed.placed.supp _ _ h) e⟩

/-- **The arcs of the copies** for one colour, inside a phase. -/
lemma copy_mat {j : Fin L.r} {f : Fin 6} (c : Fin 3) {t : ℕ} (ht : t < 313) (hK : L.wa j + 314 * f + t < L.K) (hK' : L.wa j + 314 * f + t + 1 < L.K) :
    Mat G (vs cell ⟨L.wa j + 314 * f + t, hK⟩ (univ.filter fun q => q.2.1 = Layout.lot f + dl c t))
      (vs cell ⟨L.wa j + 314 * f + t + 1, hK'⟩ (univ.filter fun q => q.2.1 = Layout.lot f + dl c (t + 1))) (Kat cell copies (L.wa j + 314 * f + t) c) := by
  have data : ∀ {v w : V}, Kat cell copies (L.wa j + 314 * f + t) c v w → ∃ z, ∃ φ ∈ copies (j, f, z), ∃ x, v = φ (commutator.place c t x) ∧ w = φ (commutator.place c (t + 1) x) := by
    rintro v w ⟨h, ⟨j', f', z⟩, φ, hφ, t', ht', x, rfl, rfl⟩
    rw [(cp_stage E hφ c ht'.le x).1] at h
    obtain ⟨rfl, rfl, rfl⟩ := stage_uniq ht'.le ht.le h
    exact ⟨z, φ, hφ, x, rfl, rfl⟩
  refine ⟨fun v w h => ?_, fun v w h => ?_, fun v w h => ?_, fun v hv => ?_, fun v w w' h h' => ?_, fun v v' w h h' => ?_⟩
  · obtain ⟨z, φ, hφ, x, rfl, rfl⟩ := data h
    obtain ⟨h1, -, h2⟩ := cp_stage E hφ c ht.le x
    exact (mem_vs _ _ _).2 ⟨h1, mem_filter.2 ⟨mem_univ _, by rw [h2, lot_place _ _ ht.le]⟩⟩
  · obtain ⟨z, φ, hφ, x, rfl, rfl⟩ := data h
    obtain ⟨h1, -, h2⟩ := cp_stage E hφ c (t := t + 1) ht x
    exact (mem_vs _ _ _).2 ⟨h1, mem_filter.2 ⟨mem_univ _, by rw [h2, lot_place _ _ (by omega)]⟩⟩
  · obtain ⟨z, φ, hφ, x, rfl, rfl⟩ := data h
    exact E.edge φ (E.placed.placed.supp _ _ hφ) _ _ ⟨t, ht, c, x, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := (mem_vs _ _ _).1 hv
    obtain ⟨φ, hφ, x, rfl⟩ := lot_full E c ht.le h1 (mem_filter.1 h2).2
    exact ⟨_, h1, _, φ, hφ, t, ht, x, rfl, rfl⟩
  · obtain ⟨z, φ, hφ, x, rfl, rfl⟩ := data h
    obtain ⟨z', φ', hφ', x', e, rfl⟩ := data h'
    obtain ⟨-, rfl, e₂⟩ := cp_same E hφ hφ' e
    rw [commutator.place_injective c t ht.le e₂]
  · obtain ⟨z, φ, hφ, x, rfl, rfl⟩ := data h
    obtain ⟨z', φ', hφ', x', rfl, e⟩ := data h'
    obtain ⟨-, rfl, e₂⟩ := cp_same E hφ hφ' e
    rw [commutator.place_injective c (t + 1) ht e₂]

/-- Two colours have different arcs in the copies. -/
lemma copy_disj {s : ℕ} {c c' : Fin 3} {v w : V} (h : Kat cell copies s c v w) (h' : Kat cell copies s c' v w) : c = c' := by
  obtain ⟨-, τ, φ, hφ, t, ht, x, rfl, rfl⟩ := h
  obtain ⟨-, τ', φ', hφ', t', ht', x', e, e'⟩ := h'
  obtain ⟨-, rfl, e₂⟩ := cp_same E hφ hφ' e
  obtain ⟨-, -, e₃⟩ := cp_same E hφ hφ' e'
  obtain rfl : t = t' := by rw [← commutator.stage_place c t ht.le x, ← commutator.stage_place c' t' ht'.le x', e₂]
  refine commutator.arcs_disjoint (fun _ => false) t ht c c' x x' e₂ ?_
  rw [commutator.act_ref c t ht, commutator.act_ref c' t ht]; exact e₃

/-- **The initial state**: the edges of all the copies. -/
lemma copy_state (hC : 8340 ≤ Cₑ) {s : ℕ} (hK' : s + 1 < L.K) : St G I J d M L.u s Cₑ fun v w => ∃ c, Kat cell copies s c v w := by
  have n1 : 1 ≤ n := by have := E.large.two; omega
  have p0 : 0 < (L.u : ℝ) / M := (rpow_pos n1 _).trans_le E.dens
  have key : ∀ s₁ s₂ : Fin L.K, sd s₁ = i₀ → sd s₂ = j₀ → Thinned (blk G d I J) (L.u / M) Cₑ
      fun x y => ∃ z ∈ L.arcsAt s₁ s₂, ∃ φ ∈ copies z.1, φ z.2.1 = x ∧ φ z.2.2 = y := by
    intro s₁ s₂ h1 h2
    obtain ⟨d1, d2⟩ := copyEdges_deg (I := I) (J := J) E.placed.placed E.inj (L.arcsAt s₁ s₂)
    have e : ones (fun (x : I) (y : J) => ∃ z ∈ L.arcsAt s₁ s₂, ∃ φ ∈ copies z.1, φ z.2.1 = (x : V) ∧ φ z.2.2 = (y : V)) = copyEdges (R := L.plan sd) I J copies (L.arcsAt s₁ s₂) := by
      funext x y
      unfold ones copyEdges
      by_cases h : ∃ z ∈ L.arcsAt s₁ s₂, ∃ φ ∈ copies z.1, φ z.2.1 = (x : V) ∧ φ z.2.2 = (y : V)
      · exact (if_pos h).trans (if_pos h).symm
      · exact (if_neg h).trans (if_neg h).symm
    refine ⟨fun x => ?_, fun y => ?_, ?_⟩
    · rw [e]; exact (d1 x).trans hC
    · rw [e]; exact (d2 y).trans hC
    · rw [e]; exact E.placed.energy s₁ s₂ h1 h2
  have st : ∀ {τ : L.Ty} {φ : Vertex → V}, φ ∈ copies τ → ∀ p, sg' cell (φ p) = (L.stg τ p : ℕ) := fun h p => by
    unfold sg'; rw [E.placed.placed.cell_copy _ _ h p]; rfl
  unfold St
  by_cases h : Even s
  · simp only [h, if_true]
    refine (key ⟨s, by omega⟩ ⟨s + 1, hK'⟩ (by rw [E.alt]; exact if_pos h) (by rw [E.alt]; exact if_neg (show ¬ Even (s + 1) by rw [Nat.even_add_one, not_not]; exact h))).mono
      (fun x y => ?_) le_rfl p0.le E.frame.sector.bisto.nonneg
    rintro ⟨c, h1, τ, φ, hφ, t, ht, w, e1, e2⟩
    refine ⟨(τ, commutator.place c t w, commutator.place c (t + 1) w), mem_arcsAt.2 ⟨Fin.ext ?_, Fin.ext ?_, .inl ⟨t, ht, c, w, rfl, rfl⟩⟩, φ, hφ, e1.symm, e2.symm⟩
    · rw [← st hφ, ← e1, h1]
    · have a1 := (cp_stage E hφ c ht.le w).1
      have a2 := (cp_stage E hφ c (t := t + 1) ht w).1
      rw [← e1, h1] at a1
      rw [← st hφ, a2]; simp only; omega
  · simp only [h, if_false]
    refine (key ⟨s + 1, hK'⟩ ⟨s, by omega⟩ (by rw [E.alt]; exact if_pos (show Even (s + 1) by rw [Nat.even_add_one]; exact h)) (by rw [E.alt]; exact if_neg h)).mono
      (fun x y => ?_) le_rfl p0.le E.frame.sector.bisto.nonneg
    rintro ⟨c, h1, τ, φ, hφ, t, ht, w, e1, e2⟩
    refine ⟨(τ, commutator.place c (t + 1) w, commutator.place c t w), mem_arcsAt.2 ⟨Fin.ext ?_, Fin.ext ?_, .inr ⟨t, ht, c, w, rfl, rfl⟩⟩, φ, hφ, e2.symm, e1.symm⟩
    · have a1 := (cp_stage E hφ c ht.le w).1
      have a2 := (cp_stage E hφ c (t := t + 1) ht w).1
      rw [← e1, h1] at a1
      rw [← st hφ, a2]; simp only; omega
    · rw [← st hφ, ← e1, h1]

end

end Decomp.Net
