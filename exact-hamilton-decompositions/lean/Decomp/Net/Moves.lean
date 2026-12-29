module

public import Decomp.Net.Defs
public import Decomp.Net.Swaps

@[expose] public section

/-!
# The commands of the copies act on the factors

For a window `j`, reference factors `S c` which follow the three designated matchings, and a setting `ε` of the commands: `mv ε c` permutes the
places of the colour `c` inside each copy, stage by stage; the new factor is `S c * mvP ε c`.

* `new_arc`, `old_arc`, `new_inj`: at every setting the three colours share the same arcs.
* `cross_aux`: an auxiliary colour crosses the window as before.
* `cross_main`: the principal colour crosses the window as before, after the optional transpositions of the commands at the entrance.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset Decomp.Place Decomp.Commutator Relation Equiv Equiv.Perm

noncomputable section

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {L : Layout T} {sd : ℕ → σ} {pt : V → σ} {ν : (Vertex → V) → ℝ}
  {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)} {G : SimpleGraph V} {l : Fin T} {mt : Fin 3 → V → V}

/-- The copies of the window `j`. -/
abbrev Cp (copies : L.Ty → Finset (Vertex → V)) (j : Fin L.r) : Type := {x : L.Ty × (Vertex → V) // x.1.1 = j ∧ x.2 ∈ copies x.1}

/-- The first stage of the phase of a copy. -/
def st0 {j : Fin L.r} (x : Cp copies j) : ℕ := 314 * x.1.1.2.1

section

variable (H : Placed (L.plan sd) pt ν cell copies) (hν : ∀ φ, ν φ ≠ 0 → Function.Injective φ)
include H

lemma sg_copy {τ : L.Ty} {φ : Vertex → V} (h : φ ∈ copies τ) (ζ : Vertex) : sg' cell (φ ζ) = L.wa τ.1 + 314 * τ.2.1 + stageOf ζ := by
  unfold sg'; rw [H.cell_copy τ φ h ζ]; rfl

lemma sg_cp {j : Fin L.r} (x : Cp copies j) (c : Fin 3) {t : ℕ} (ht : t ≤ 313) (w : Fin 10) : sg' cell (x.1.2 (commutator.place c t w)) = L.wa j + st0 x + t := by
  rw [sg_copy H x.2.2, x.2.1]
  change _ + commutator.stage (commutator.place c t w) = _
  rw [commutator.stage_place c t ht w]; rfl

include hν in
lemma cp_uniq {j : Fin L.r} {x x' : Cp copies j} {c : Fin 3} {t t' : ℕ} (ht : t ≤ 313) (ht' : t' ≤ 313) {w w' : Fin 10}
    (h : x.1.2 (commutator.place c t w) = x'.1.2 (commutator.place c t' w')) : x = x' ∧ t = t' ∧ w = w' := by
  obtain ⟨h1, h2⟩ := H.disjoint _ _ _ x.2.2 _ x'.2.2 _ _ h
  have hx : x = x' := Subtype.ext (Prod.ext h1 h2)
  subst hx
  have h3 := hν _ (H.supp _ _ x.2.2) h
  have h4 : t = t' := by rw [← commutator.stage_place c t ht w, ← commutator.stage_place c t' ht' w', h3]
  subst h4
  exact ⟨rfl, rfl, commutator.place_injective c t ht h3⟩

end

open Classical in
/-- The permutation of the places of the colour `c` inside the copies, for the setting `ε`. -/
def mv (j : Fin L.r) (ε : Cp copies j × Fin 9 → Bool) (c : Fin 3) (v : V) : V :=
  if h : ∃ x : Cp copies j × ℕ × Fin 10, x.2.1 < 313 ∧ x.1.1.2 (commutator.place c x.2.1 x.2.2) = v then
    h.choose.1.1.2 (commutator.place c h.choose.2.1 (commutator.act (fun s => ε (h.choose.1, s)) c h.choose.2.1 h.choose.2.2)) else v

section

variable (H : Placed (L.plan sd) pt ν cell copies) (hν : ∀ φ, ν φ ≠ 0 → Function.Injective φ) {j : Fin L.r} (ε : Cp copies j × Fin 9 → Bool)

/-- The vertex is on a wire of the colour `c` of a copy, before the last stage of the phase. -/
def OnC (copies : L.Ty → Finset (Vertex → V)) (j : Fin L.r) (c : Fin 3) (v : V) : Prop :=
  ∃ x : Cp copies j × ℕ × Fin 10, x.2.1 < 313 ∧ x.1.1.2 (commutator.place c x.2.1 x.2.2) = v

include H hν in
lemma mv_on (c : Fin 3) (x : Cp copies j) {t : ℕ} (ht : t < 313) (w : Fin 10) :
    mv j ε c (x.1.2 (commutator.place c t w)) = x.1.2 (commutator.place c t (commutator.act (fun s => ε (x, s)) c t w)) := by
  have h : ∃ x' : Cp copies j × ℕ × Fin 10, x'.2.1 < 313 ∧ x'.1.1.2 (commutator.place c x'.2.1 x'.2.2) = x.1.2 (commutator.place c t w) := ⟨(x, t, w), ht, rfl⟩
  unfold mv
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  obtain ⟨e1, e2, e3⟩ := cp_uniq H hν h1.le ht.le h2
  rw [e1, e2, e3]

lemma mv_off {c : Fin 3} {v : V} (h : ¬ OnC copies j c v) : mv j ε c v = v := dif_neg h

include H hν in
lemma mv_injective (c : Fin 3) : Function.Injective (mv j ε c) := by
  intro v v' h
  by_cases h1 : OnC copies j c v <;> by_cases h2 : OnC copies j c v'
  · obtain ⟨⟨x, t, w⟩, ht, rfl⟩ := h1
    obtain ⟨⟨x', t', w'⟩, ht', rfl⟩ := h2
    simp only at ht ht'
    rw [mv_on H hν ε c x ht, mv_on H hν ε c x' ht'] at h
    obtain ⟨rfl, rfl, e⟩ := cp_uniq H hν ht.le ht'.le h
    rw [(commutator.act _ c t).injective e]
  · obtain ⟨⟨x, t, w⟩, ht, rfl⟩ := h1
    simp only at ht
    rw [mv_on H hν ε c x ht, mv_off ε h2] at h
    exact absurd ⟨(x, t, _), ht, h⟩ h2
  · obtain ⟨⟨x, t, w⟩, ht, rfl⟩ := h2
    simp only at ht
    rw [mv_on H hν ε c x ht, mv_off ε h1] at h
    exact absurd ⟨(x, t, _), ht, h.symm⟩ h1
  · rwa [mv_off ε h1, mv_off ε h2] at h

/-- The same map, as a permutation. -/
def mvP (c : Fin 3) : Perm V := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (mv_injective H hν ε c))

include H in
lemma onC_inW {c : Fin 3} {v : V} (h : OnC copies j c v) : InW cell j v := by
  obtain ⟨⟨x, t, w⟩, ht, rfl⟩ := h
  simp only at ht
  unfold InW
  rw [sg_cp H x c ht.le w]
  have := x.1.1.2.1.2
  unfold st0
  constructor <;> omega

lemma mvP_out {c : Fin 3} {v : V} (h : ¬ InW cell j v) : mvP H hν ε c v = v := mv_off ε fun h' => h (onC_inW H h')

variable (N : Network G cell copies l mt) {S : Fin 3 → Perm V} (hS : ∀ v, InW cell j v → ∀ c, S c v = mt c v)
include H N hS

lemma S_cp (x : Cp copies j) (c : Fin 3) {t : ℕ} (ht : t < 313) (w : Fin 10) : S c (x.1.2 (commutator.place c t w)) = x.1.2 (commutator.place c (t + 1) w) := by
  rw [hS _ (onC_inW H ⟨(x, t, w), ht, rfl⟩), N.copy _ _ x.2.2 t ht]

/-- An arc at the setting `ε` is a designated arc of the same vertex. -/
lemma new_arc {v : V} (hv : InW cell j v) (c : Fin 3) : ∃ c', S c (mvP H hν ε c v) = mt c' v := by
  by_cases h : OnC copies j c v
  · obtain ⟨⟨x, t, w⟩, ht, rfl⟩ := h
    simp only at ht
    change ∃ c', S c (mv j ε c _) = _
    rw [mv_on H hν ε c x ht, S_cp H N hS x c ht]
    obtain ⟨c', w', e1, e2⟩ := (commutator.arcs_same (fun s => ε (x, s)) t ht (commutator.place c t w) _).1 ⟨c, w, rfl, rfl⟩
    refine ⟨c', ?_⟩
    simp only
    rw [← e1, N.copy _ _ x.2.2 t ht, e2]
  · exact ⟨c, by change S c (mv j ε c v) = _; rw [mv_off ε h, hS v hv]⟩

lemma old_arc {v : V} (hv : InW cell j v) (c : Fin 3) : ∃ c', S c' (mvP H hν ε c' v) = mt c v := by
  by_cases h : OnC copies j c v
  · obtain ⟨⟨x, t, w⟩, ht, rfl⟩ := h
    simp only at ht
    obtain ⟨c', w', e1, e2⟩ := (commutator.arcs_same (fun s => ε (x, s)) t ht (commutator.place c t w) (commutator.place c (t + 1) w)).2 ⟨c, w, rfl, rfl⟩
    refine ⟨c', ?_⟩
    change S c' (mv j ε c' _) = _
    simp only
    rw [N.copy _ _ x.2.2 t ht, ← e1, mv_on H hν ε c' x ht, S_cp H N hS x c' ht, e2]
  · exact ⟨c, by change S c (mv j ε c v) = _; rw [mv_off ε h, hS v hv]⟩

lemma new_inj {v : V} (hv : InW cell j v) : Function.Injective fun c => S c (mvP H hν ε c v) :=
  injective_of_range (N.disj j v hv) fun c => old_arc H hν ε N hS hv c

/-! ## Stages -/

/-- A factor which advances by one stage in the window. -/
def Adv (cell : V → L.Cell) (j : Fin L.r) (A : Perm V) : Prop := ∀ v, InW cell j v → sg' cell (A v) = sg' cell v + 1

omit H N hS in
lemma Adv.pow {A : Perm V} (h : Adv cell j A) (k : ℕ) (v : V) (h1 : L.wa j ≤ sg' cell v) (h2 : sg' cell v + k ≤ L.wa j + 1883) :
    sg' cell ((A ^ k) v) = sg' cell v + k ∧ Walk {v | InW cell j v} A v ((A ^ k) v) := by
  induction k with
  | zero => exact ⟨rfl, Walk.refl _⟩
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hw : InW cell j ((A ^ k) v) := ⟨by omega, by omega⟩
    rw [pow_succ', Perm.mul_apply]
    exact ⟨by rw [h _ hw, i1]; ring, i2.trans (Walk.step hw)⟩

omit H in
lemma adv_S (c : Fin 3) : Adv cell j (S c) := fun v hv => by rw [hS v hv, N.stage j v hv]

lemma adv_new (c : Fin 3) : Adv cell j (S c * mvP H hν ε c) := fun v hv => by
  obtain ⟨c', h⟩ := new_arc H hν ε N hS hv c
  rw [Perm.mul_apply, h, N.stage j v hv]

/-! ## Crossing a phase -/

/-- Along a copy, at the reference setting. -/
lemma pow_ref (x : Cp copies j) (c : Fin 3) (w : Fin 10) {t : ℕ} (ht : t ≤ 313) : (S c ^ t) (x.1.2 (commutator.place c 0 w)) = x.1.2 (commutator.place c t w) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ', Perm.mul_apply, ih (by omega), S_cp H N hS x c (by omega)]

/-- Along a copy, at the setting `ε`. -/
lemma pow_new (x : Cp copies j) (c : Fin 3) (w : Fin 10) {t : ℕ} (ht : t ≤ 313) :
    ((S c * mvP H hν ε c) ^ t) (x.1.2 (commutator.place c 0 w)) = x.1.2 (commutator.place c t (run (commutator.act (fun s => ε (x, s)) c) t w)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), Perm.mul_apply]
    change S c (mv j ε c _) = _
    rw [mv_on H hν ε c x (by omega), S_cp H N hS x c (by omega)]; rfl

/-- Outside of the copies, during a phase. -/
lemma pow_out (c : Fin 3) (f : Fin 6) {v : V} (hv : sg' cell v = L.wa j + 314 * f) (h : ∀ (x : Cp copies j) w, v ≠ x.1.2 (commutator.place c 0 w)) {t : ℕ} (ht : t ≤ 313) :
    ((S c * mvP H hν ε c) ^ t) v = (S c ^ t) v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), Perm.mul_apply, pow_succ', Perm.mul_apply]
    congr 1
    change mv j ε c _ = _
    refine mv_off ε ?_
    rintro ⟨⟨x, t', w⟩, ht', e⟩
    simp only at ht' e
    have f6 := f.2
    have h1 := ((adv_S N hS c).pow t v (by omega) (by omega)).1
    rw [← e, sg_cp H x c ht'.le w, hv] at h1
    have h2 := x.1.1.2.1.2
    unfold st0 at h1
    obtain rfl : t' = t := by omega
    rw [← pow_ref H N hS x c w ht'.le] at e
    exact h x w ((S c ^ t').injective e).symm

/-- From the last stage of a phase to the next one, nothing moves. -/
lemma step_between (c : Fin 3) {v : V} (f : Fin 6) (hv : sg' cell v = L.wa j + 314 * f + 313) : (S c * mvP H hν ε c) v = S c v := by
  rw [Perm.mul_apply]
  congr 1
  refine mv_off ε ?_
  rintro ⟨⟨x, t, w⟩, ht, rfl⟩
  simp only at ht hv
  rw [sg_cp H x c ht.le w] at hv
  unfold st0 at hv
  have h2 := x.1.1.2.1.2
  omega

/-- **An auxiliary colour crosses the window as before.** -/
lemma cross_aux {c : Fin 3} (hc : c ≠ 1) {v : V} (hv : sg' cell v = L.wa j) : ((S c * mvP H hν ε c) ^ 1883) v = (S c ^ 1883) v := by
  have phase : ∀ (f : Fin 6) (v : V), sg' cell v = L.wa j + 314 * f → ((S c * mvP H hν ε c) ^ 313) v = (S c ^ 313) v := by
    intro f v hv
    by_cases h : ∃ (x : Cp copies j) (w : Fin 10), v = x.1.2 (commutator.place c 0 w)
    · obtain ⟨x, w, rfl⟩ := h
      rw [pow_new H hν ε N hS x c w le_rfl, pow_ref H N hS x c w le_rfl, commutator.run_aux _ c hc]; rfl
    · push Not at h
      exact pow_out H hν ε N hS c f hv h le_rfl
  have key : ∀ f : ℕ, f < 6 → ((S c * mvP H hν ε c) ^ (314 * f)) v = (S c ^ (314 * f)) v := by
    intro f hf
    induction f with
    | zero => rfl
    | succ f ih =>
      have s1 := ((adv_S N hS c).pow (314 * f) v (by omega) (by omega)).1
      have s2 := ((adv_S N hS c).pow (314 * f + 313) v (by omega) (by omega)).1
      rw [show 314 * (f + 1) = 1 + (313 + 314 * f) by ring, pow_add, pow_add, Perm.mul_apply, Perm.mul_apply, ih (by omega),
        phase ⟨f, by omega⟩ _ (by rw [s1, hv]), pow_add _ 1, pow_add _ 313, Perm.mul_apply, Perm.mul_apply, pow_one, pow_one]
      refine step_between H hν ε N hS c ⟨f, by omega⟩ ?_
      rw [← Perm.mul_apply, ← pow_add, add_comm 313, s2, hv]; ring
  rw [show 1883 = 313 + 314 * 5 by norm_num, pow_add, pow_add, Perm.mul_apply, Perm.mul_apply, key 5 (by norm_num)]
  exact phase 5 _ (by rw [((adv_S N hS c).pow (314 * 5) v (by omega) (by omega)).1, hv]; rfl)

end

end

end Decomp.Net
