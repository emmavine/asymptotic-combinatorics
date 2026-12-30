module

public import Mathlib
public import Decomp.Finish.Peel

@[expose] public section

/-!
# Windows: merging the cycles of the last colours

A window for the principal colour `c` occupies the stages `a, …, b`. Its commands change the factors between these stages,
without changing the set of the arcs. Seen from the entrance (the stage `a`), the commands act on the trajectories of the
principal colour as optional transpositions, and do nothing on the other colours. When the transpositions connect the entries
having the same last digit, the principal colour can be made a single cycle, and the other colours which were circuits
remain circuits.
-/

namespace Decomp

open Equiv Equiv.Perm Relation

variable {V C : Type*} {K T : ℕ}

/-- The vertices of the stages `a, …, b-1`: the points whose outgoing arcs belong to the window. -/
def LevelData.region (L : LevelData V K T) (a b : ℕ) : Set V := {x | a ≤ L.stage x ∧ L.stage x < b}

/-- The entrance of a window. -/
def LevelData.entrance (L : LevelData V K T) (a : ℕ) : Set V := {x | L.stage x = a}

open Classical in
/-- A window for the colour `c`, for the reference factors `σ₀`. The last digit is `l`. -/
structure Window (L : LevelData V K T) (g : C → ℕ) (σ₀ : C → Perm V) (l : Fin T) (c : C) where
  a : ℕ
  b : ℕ
  a_lt : a < b
  b_lt : b < K
  /-- no arc skips the entrance -/
  a_mem : a ∈ L.marks
  /-- the window is after all the decisive transitions -/
  pos_lt : ∀ i, L.pos i < a
  /-- the commands, in physical order -/
  Cmd : Type
  cmds : List Cmd
  nodup : cmds.Nodup
  /-- the transposition of a command -/
  left : Cmd → L.entrance a
  right : Cmd → L.entrance a
  /-- the factors at a setting of the commands -/
  win : (Cmd → Bool) → C → Perm V
  /-- nothing changes outside the window -/
  off : ∀ ε d, ∀ x ∉ L.region a b, win ε d x = σ₀ d x
  /-- inside the window, every arc goes to the next stage and keeps the digits which matter for its colour -/
  stage_ref : ∀ d, ∀ x ∈ L.region a b, L.stage (σ₀ d x) = L.stage x + 1
  stage_win : ∀ ε d, ∀ x ∈ L.region a b, L.stage (win ε d x) = L.stage x + 1
  word_win : ∀ ε d, ∀ x ∈ L.region a b, ∀ i, LevelData.Kept (g d) i → L.word (win ε d x) i = L.word x i
  /-- the same arcs are shared by the colours at every setting -/
  arcs : ∀ ε, ∀ x ∈ L.region a b, ∀ y, (∃ d, win ε d x = y) ↔ ∃ d, σ₀ d x = y
  inj : ∀ ε, ∀ x ∈ L.region a b, Function.Injective fun d => win ε d x
  /-- the principal colour: the commands are optional transpositions on the reference trajectories -/
  cross_main : ∀ ε (e : L.entrance a), ∃ y, L.stage y = b ∧ Walk (L.region a b) (win ε c) e y ∧
    Walk (L.region a b) (σ₀ c) ((optSwaps left right ε cmds e : L.entrance a) : V) y
  /-- the other colours cross the window with the same end points -/
  cross_other : ∀ ε, ∀ d ≠ c, ∀ e : L.entrance a, ∃ y, L.stage y = b ∧ Walk (L.region a b) (win ε d) e y ∧
    Walk (L.region a b) (σ₀ d) e y
  /-- the transpositions connect the entries with the same last digit -/
  connected : ∀ e e' : L.entrance a, L.word e l = L.word e' l →
    EqvGen (fun x y => ∃ i ∈ cmds, x = left i ∧ y = right i) e e'

/-- Three digits: a relation containing "same digit" and a map which always changes the digit connects everything. -/
lemma connected_of_digits {W : Type*} (D : W → ZMod 3) (R : W → W → Prop) (P : W → W)
    (h1 : ∀ x y, D x = D y → EqvGen R x y) (h2 : ∀ x, EqvGen R x (P x)) (h3 : ∀ x, D (P x) ≠ D x) (x y : W) :
    EqvGen R x y := by
  by_cases h : D x = D y
  · exact h1 x y h
  by_cases h4 : D (P x) = D y
  · exact .trans _ _ _ (h2 x) (h1 _ _ h4)
  by_cases h5 : D (P y) = D x
  · exact .symm _ _ (.trans _ _ _ (h2 y) (h1 _ _ h5))
  · have h6 : D (P x) = D (P y) := by
      have key : ∀ a b c d : ZMod 3, ¬ a = b → ¬ c = b → ¬ d = a → c ≠ a → d ≠ b → c = d := by decide
      exact key _ _ _ _ h h4 h5 (h3 x) (h3 y)
    exact .trans _ _ _ (h2 x) (.trans _ _ _ (h1 _ _ h6) (.symm _ _ (h2 y)))

variable {L : LevelData V K T} {g : C → ℕ}

/-- **One window.** `σ` coincides with the reference in the window of the principal colour `c`, which uses the free arcs at
all the decisive transitions. The commands can be chosen so that `c` becomes a circuit; the other circuits remain
circuits, the set of the arcs does not change, nor do the factors outside the window. -/
theorem close_window [Finite V] {σ₀ σ : C → Perm V} (hσ : Family L g σ) {l : Fin T} (hl : ∀ i, i ≤ l) {c : C}
    (hc : T ≤ g c) (w : Window L g σ₀ l c) (href : ∀ d, ∀ x ∈ L.region w.a w.b, σ d x = σ₀ d x) :
    ∃ σ' : C → Perm V, Family L g σ' ∧ IsCircuit (σ' c) ∧ (∀ d, IsCircuit (σ d) → IsCircuit (σ' d)) ∧
      (∀ d, ∀ x ∉ L.region w.a w.b, σ' d x = σ d x) ∧ ∀ x y, (∃ d, σ' d x = y) ↔ ∃ d, σ d x = y := by
  classical
  set R := L.region w.a w.b with hR
  set E := L.entrance w.a with hE
  have hER : E ⊆ R := by
    intro x hx
    have hx : L.stage x = w.a := hx
    exact ⟨hx.ge, hx ▸ w.a_lt⟩
  let σ' : (w.Cmd → Bool) → C → Perm V := fun ε d => σ d * (σ₀ d)⁻¹ * w.win ε d
  have hoff : ∀ ε d, ∀ x ∉ R, σ' ε d x = σ d x := by
    intro ε d x hx
    simp only [σ', Perm.mul_apply, w.off ε d x hx]
    simp
  have hon : ∀ ε d, ∀ x ∈ R, σ' ε d x = w.win ε d x := by
    intro ε d x hx
    simp only [σ', Perm.mul_apply]
    have hmem : (σ₀ d)⁻¹ (w.win ε d x) ∈ R := by
      by_contra h
      have h1 := w.off ε d _ h
      rw [show σ₀ d ((σ₀ d)⁻¹ (w.win ε d x)) = w.win ε d x by simp] at h1
      have h2 := (w.win ε d).injective h1
      exact h (by rw [h2]; exact hx)
    rw [href d _ hmem]
    simp
  have hallow : ∀ ε d x, L.Allowed (g d) x (σ' ε d x) := by
    intro ε d x
    by_cases hx : x ∈ R
    · rw [hon ε d x hx]
      have h1 := w.stage_win ε d x hx
      have h2 : ∀ i, L.stage x ≠ L.pos i := fun i => by
        have := w.pos_lt i
        have := hx.1
        omega
      exact ⟨.inl ⟨by omega, fun m _ => by omega⟩, fun i hi => absurd hi (h2 i), fun i hi => absurd hi (h2 i),
        fun i hi => absurd hi (h2 i), fun _ => w.word_win ε d x hx⟩
    · rw [hoff ε d x hx]
      exact hσ.allowed d x
  have hfam : ∀ ε, Family L g (σ' ε) := by
    refine fun ε => ⟨fun x d d' h => ?_, hallow ε⟩
    simp only at h
    by_cases hx : x ∈ R
    · rw [hon ε d x hx, hon ε d' x hx] at h
      exact w.inj ε x hx h
    · rw [hoff ε d x hx, hoff ε d' x hx] at h
      exact hσ.inj x h
  have harcs : ∀ ε x y, (∃ d, σ' ε d x = y) ↔ ∃ d, σ d x = y := by
    intro ε x y
    by_cases hx : x ∈ R
    · rw [exists_congr fun d => by rw [hon ε d x hx], w.arcs ε x hx y]
      exact exists_congr fun d => by rw [href d x hx]
    · exact exists_congr fun d => by rw [hoff ε d x hx]
  -- the walls of the window
  have hin : ∀ d, ∀ x ∉ R, σ d x ∈ R → σ d x ∈ E := by
    intro d x hx hy
    change L.stage (σ d x) = w.a
    have h1 : ¬ (w.a ≤ L.stage x ∧ L.stage x < w.b) := hx
    have h2 : w.a ≤ L.stage (σ d x) ∧ L.stage (σ d x) < w.b := hy
    have h0 := w.pos_lt l
    rcases (hσ.allowed d x).advance with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := h4 _ w.a_mem
      omega
    · omega
  have hnot : ∀ d, ∀ x ∈ R, σ d x ∉ E := by
    intro d x hx hy
    have h1 : L.stage (σ d x) = w.a := hy
    rw [href d x hx, w.stage_ref d x hx] at h1
    have := hx.1
    omega
  have hnot' : ∀ ε d, ∀ x ∈ R, σ' ε d x ∉ E := by
    intro ε d x hx hy
    have h1 : L.stage (σ' ε d x) = w.a := hy
    rw [hon ε d x hx, w.stage_win ε d x hx] at h1
    have := hx.1
    omega
  have hcross : ∀ ε d (e e' : E) y, L.stage y = w.b → Walk R (w.win ε d) e y → Walk R (σ₀ d) e' y →
      ret (σ' ε d) E e = ret (σ d) E e' := by
    intro ε d e e' y hy h1 h2
    refine ret_eq_of_crossing (R := R) (y := y) hER (hoff ε d) (hin d) (hnot d) (hnot' ε d) ?_
      (h1.congr fun x hx => (hon ε d x hx).symm) (h2.congr fun x hx => (href d x hx).symm)
    intro h
    have := h.2
    omega
  have hvisit : ∀ ε d v, ∃ e ∈ E, (σ' ε d).SameCycle v e := fun ε d v =>
    L.exists_visit (fun x => (hallow ε d x).advance) w.a_mem v
  -- the choice of the commands
  obtain ⟨ε, hε⟩ := fusion (ret (σ c) E) w.left w.right w.nodup (connected_of_digits (fun e : E => L.word e l) _
    (ret (σ c) E) (fun x y h => (w.connected x y h).mono fun _ _ h => .inr h)
    (fun x => .rel _ _ (.inl (sameCycle_apply_self _ _)))
    fun x => L.last_digit_ne hc (hσ.allowed c) hl w.a_mem (w.pos_lt l) x.2 (ret_walk x) (ret (σ c) E x).2)
  refine ⟨σ' ε, hfam ε, ?_, fun d hd => ?_, hoff ε, harcs ε⟩
  · refine isCircuit_of_ret (E := E) ?_ (hvisit ε c)
    have : ret (σ' ε c) E = ret (σ c) E * optSwaps w.left w.right ε w.cmds := by
      ext1 e
      obtain ⟨y, hy, h1, h2⟩ := w.cross_main ε e
      rw [Perm.mul_apply]
      refine hcross ε c e _ y hy h1 ?_
      convert h2
    rw [this]
    exact hε
  · by_cases hdc : d = c
    · subst hdc
      refine isCircuit_of_ret (E := E) ?_ (hvisit ε d)
      have : ret (σ' ε d) E = ret (σ d) E * optSwaps w.left w.right ε w.cmds := by
        ext1 e
        obtain ⟨y, hy, h1, h2⟩ := w.cross_main ε e
        rw [Perm.mul_apply]
        refine hcross ε d e _ y hy h1 ?_
        convert h2
      rw [this]
      exact hε
    · refine isCircuit_of_ret (E := E) ?_ (hvisit ε d)
      have : ret (σ' ε d) E = ret (σ d) E := by
        ext1 e
        obtain ⟨y, hy, h1, h2⟩ := w.cross_other ε d hdc e
        exact hcross ε d e e y hy h1 h2
      rw [this]
      exact hd.ret E

/-- **Termination** (Proposition 10.2 of the article). The factors `σ₀ c` decompose a set of arcs, following the rules of the levels. We assume
the extraction hypothesis at every decisive transition, and a window for each colour of group `≥ T`, these windows being
disjoint. Then the same set of arcs decomposes into Hamilton circuits, one for each colour. -/
theorem finish [Finite V] [Finite C] {σ₀ : C → Perm V} (hσ₀ : Family L g σ₀)
    (hE : ∀ j, L.Extraction g j (L.FreeArc g σ₀ j)) {l : Fin T} (hl : ∀ i, i ≤ l)
    (w : ∀ c, T ≤ g c → Window L g σ₀ l c)
    (hdisj : ∀ c hc c' hc', c ≠ c' → (w c hc).b ≤ (w c' hc').a ∨ (w c' hc').b ≤ (w c hc).a) :
    ∃ σ : C → Perm V, (∀ c, IsCircuit (σ c)) ∧ (∀ x, Function.Injective fun c => σ c x) ∧
      ∀ x y, (∃ c, σ c x = y) ↔ ∃ c, σ₀ c x = y := by
  classical
  have := Fintype.ofFinite C
  obtain ⟨σ₁, h1, h2, h3, h4⟩ := close_groups hσ₀ hE
  have key : ∀ S : Finset C, ∃ σ : C → Perm V, Family L g σ ∧ (∀ c, g c < T ∨ c ∈ S → IsCircuit (σ c)) ∧
      (∀ c hc, c ∉ S → ∀ d, ∀ x ∈ L.region (w c hc).a (w c hc).b, σ d x = σ₀ d x) ∧
      ∀ x y, (∃ c, σ c x = y) ↔ ∃ c, σ₀ c x = y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨σ₁, h1, fun c hc => h2 c (by simpa using hc), fun c hc _ d x hx => h3 d x fun i => ?_, h4⟩
      have := (w c hc).pos_lt i
      have := hx.1
      omega
    | insert c S hcS ih =>
      obtain ⟨σ, f1, f2, f3, f4⟩ := ih
      by_cases hc : T ≤ g c
      · obtain ⟨σ', k1, k2, k3, k4, k5⟩ := close_window f1 hl hc (w c hc) (f3 c hc hcS)
        refine ⟨σ', k1, fun d hd => ?_, fun d hd hdS e x hx => ?_, fun x y => (k5 x y).trans (f4 x y)⟩
        · rcases hd with hd | hd
          · exact k3 d (f2 d (.inl hd))
          · rcases Finset.mem_insert.1 hd with rfl | hd
            · exact k2
            · exact k3 d (f2 d (.inr hd))
        · have hdc : d ≠ c := fun h => hdS (h ▸ Finset.mem_insert_self c S)
          have hx' : x ∉ L.region (w c hc).a (w c hc).b := by
            intro h
            have := hdisj d hd c hc hdc
            have h5 : (w d hd).a ≤ L.stage x ∧ L.stage x < (w d hd).b := hx
            have h6 : (w c hc).a ≤ L.stage x ∧ L.stage x < (w c hc).b := h
            omega
          rw [k4 e x hx']
          exact f3 d hd (fun h => hdS (Finset.mem_insert_of_mem h)) e x hx
      · refine ⟨σ, f1, fun d hd => f2 d ?_, fun d hd hdS => f3 d hd fun h => hdS (Finset.mem_insert_of_mem h), f4⟩
        rcases hd with hd | hd
        · exact .inl hd
        · rcases Finset.mem_insert.1 hd with rfl | hd
          · exact .inl (not_le.1 hc)
          · exact .inr hd
  obtain ⟨σ, f1, f2, -, f4⟩ := key Finset.univ
  exact ⟨σ, fun c => f2 c (.inr (Finset.mem_univ c)), f1.inj, f4⟩

end Decomp
