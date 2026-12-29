module

public import Decomp.Net.Moves

@[expose] public section

/-!
# The principal colour crosses a window

`cross_main`: after the choice `ε` of the commands, the principal colour crosses the window as the reference factor, after the product of the optional
transpositions of the commands, seen at the entrance. The commands are listed phase by phase.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset Decomp.Place Decomp.Commutator Relation Equiv Equiv.Perm

noncomputable section

section Lists

variable {ι W : Type*} [DecidableEq W]

lemma optSwaps_ends {a b a' b' : ι → W} {ε : ι → Bool} {l : List ι} (h1 : ∀ i ∈ l, a i = a' i) (h2 : ∀ i ∈ l, b i = b' i) :
    optSwaps a b ε l = optSwaps a' b' ε l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [optSwaps]
    rw [ih (fun j hj => h1 j (List.mem_cons_of_mem _ hj)) (fun j hj => h2 j (List.mem_cons_of_mem _ hj)), h1 i List.mem_cons_self, h2 i List.mem_cons_self]

end Lists

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {L : Layout T} {sd : ℕ → σ} {pt : V → σ} {ν : (Vertex → V) → ℝ}
  {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)} {G : SimpleGraph V} {l : Fin T} {mt : Fin 3 → V → V} {j : Fin L.r}

/-- The commands of a window: a copy and one of its nine commands. -/
abbrev Cm (copies : L.Ty → Finset (Vertex → V)) (j : Fin L.r) : Type := Cp copies j × Fin 9

/-- The two wires of a command, at the entrance of the phase. -/
def lV (i : Cm copies j) : V := i.1.1.2 (commutator.place 1 0 0)
def rV (i : Cm copies j) : V := i.1.1.2 (commutator.place 1 0 i.2.succ)

/-- The commands of a list of copies. -/
def flat (X : List (Cp copies j)) : List (Cm copies j) := X.flatMap fun x => (List.finRange 9).map fun s => (x, s)

lemma mem_flat {X : List (Cp copies j)} {i : Cm copies j} : i ∈ flat X ↔ i.1 ∈ X := by
  simp only [flat, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨x, hx, s, rfl⟩; exact hx
  · intro h; exact ⟨i.1, h, i.2, rfl⟩

lemma flat_nodup {X : List (Cp copies j)} (h : X.Nodup) : (flat X).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun x _ => (List.nodup_finRange 9).map fun s s' h => (Prod.mk.inj h).2, ?_⟩
  refine h.imp fun {x y} hxy => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_finRange, true_and]
  rintro _ ⟨s, rfl⟩ ⟨s', h⟩
  exact hxy (Prod.mk.inj h).1.symm

lemma flat_fix (ε : Cm copies j → Bool) {X : List (Cp copies j)} {v : V} (h : ∀ x ∈ X, ∀ w, v ≠ x.1.2 (commutator.place 1 0 w)) :
    optSwaps lV rV ε (flat X) v = v :=
  optSwaps_fix _ _ _ _ _ fun i hi => ⟨h _ (mem_flat.1 hi) _, h _ (mem_flat.1 hi) _⟩

section

variable (H : Placed (L.plan sd) pt ν cell copies) (hν : ∀ φ, ν φ ≠ 0 → Function.Injective φ) (ε : Cm copies j → Bool)

include H hν in
lemma flat_on {X : List (Cp copies j)} (hX : X.Nodup) {x : Cp copies j} (hx : x ∈ X) (w : Fin 10) :
    optSwaps lV rV ε (flat X) (x.1.2 (commutator.place 1 0 w)) =
      x.1.2 (commutator.place 1 0 (optSwaps (fun _ => 0) Fin.succ (fun s => ε (x, s)) (List.finRange 9) w)) := by
  induction X with
  | nil => simp at hx
  | cons y X ih =>
    obtain ⟨hy, hX⟩ := List.nodup_cons.1 hX
    have e : flat (y :: X) = (List.finRange 9).map (fun s => (y, s)) ++ flat X := by simp [flat]
    rw [e, optSwaps_append, Perm.mul_apply, optSwaps_list_map]
    by_cases hxy : x = y
    · subst hxy
      have inj : Function.Injective fun w => x.1.2 (commutator.place 1 0 w) :=
        (hν _ (H.supp _ _ x.2.2)).comp (commutator.place_injective 1 0 (Nat.zero_le _))
      rw [show optSwaps (fun s => lV (x, s)) (fun s => rV (x, s)) (fun s => ε (x, s)) (List.finRange 9) (x.1.2 (commutator.place 1 0 w)) = _ from
        optSwaps_inj inj (fun _ => 0) Fin.succ _ _ w]
      exact flat_fix ε fun y hy' w' h => hy ((cp_uniq H hν (Nat.zero_le _) (Nat.zero_le _) h).1 ▸ hy')
    · have fx : optSwaps (fun s => lV (y, s)) (fun s => rV (y, s)) (fun s => ε (y, s)) (List.finRange 9) (x.1.2 (commutator.place 1 0 w)) = x.1.2 (commutator.place 1 0 w) :=
        optSwaps_fix _ _ _ _ _ fun s _ => ⟨fun h => hxy (cp_uniq H hν (Nat.zero_le _) (Nat.zero_le _) h).1,
          fun h => hxy (cp_uniq H hν (Nat.zero_le _) (Nat.zero_le _) h).1⟩
      rw [fx]
      exact ih hX ((List.mem_cons.1 hx).resolve_left hxy)

/-- The copies of a phase. -/
def cps (copies : L.Ty → Finset (Vertex → V)) (j : Fin L.r) (f : Fin 6) : List (Cp copies j) :=
  (Set.toFinite {x : Cp copies j | x.1.1.2.1 = f}).toFinset.toList

lemma mem_cps {f : Fin 6} {x : Cp copies j} : x ∈ cps copies j f ↔ x.1.1.2.1 = f := by simp [cps]

lemma cps_nodup (f : Fin 6) : (cps copies j f).Nodup := Finset.nodup_toList _

/-- The commands of the phases before `f`, in physical order. -/
def cmds (copies : L.Ty → Finset (Vertex → V)) (j : Fin L.r) : ℕ → List (Cm copies j)
  | 0 => []
  | f + 1 => cmds copies j f ++ if h : f < 6 then flat (cps copies j ⟨f, h⟩) else []

lemma mem_cmds (f : ℕ) (i : Cm copies j) : i ∈ cmds copies j f ↔ (i.1.1.1.2.1 : ℕ) < f := by
  induction f with
  | zero => simp [cmds]
  | succ f ih =>
    rw [cmds, List.mem_append, ih]
    have h6 := i.1.1.1.2.1.2
    split_ifs with h
    · rw [mem_flat, mem_cps, Fin.ext_iff]; simp only; omega
    · simp only [List.not_mem_nil, or_false]; omega

lemma cmds_nodup (f : ℕ) : (cmds copies j f).Nodup := by
  induction f with
  | zero => exact List.nodup_nil
  | succ f ih =>
    rw [cmds]
    split_ifs with h
    · refine List.nodup_append.2 ⟨ih, flat_nodup (cps_nodup _), fun i hi i' hi' e => ?_⟩
      subst e
      rw [mem_cmds] at hi
      rw [mem_flat, mem_cps] at hi'
      rw [hi'] at hi; simp at hi
    · rw [List.append_nil]; exact ih

variable (N : Network G cell copies l mt) {S : Fin 3 → Perm V} (hS : ∀ v, InW cell j v → ∀ c, S c v = mt c v)

/-- The two wires of a command, at the entrance of the window. -/
def lE (S : Fin 3 → Perm V) (i : Cm copies j) : V := (S 1 ^ st0 i.1)⁻¹ (lV i)
def rE (S : Fin 3 → Perm V) (i : Cm copies j) : V := (S 1 ^ st0 i.1)⁻¹ (rV i)

include H N hS

lemma cross_phase (f : Fin 6) {v : V} (hv : sg' cell v = L.wa j + 314 * f) :
    ((S 1 * mvP H hν ε 1) ^ 313) v = (S 1 ^ 313) (optSwaps lV rV ε (flat (cps copies j f)) v) := by
  by_cases h : ∃ (x : Cp copies j) (w : Fin 10), v = x.1.2 (commutator.place 1 0 w)
  · obtain ⟨x, w, rfl⟩ := h
    have hx : x ∈ cps copies j f := by
      rw [mem_cps, Fin.ext_iff]
      rw [sg_cp H x 1 (Nat.zero_le _) w] at hv
      unfold st0 at hv; omega
    rw [pow_new H hν ε N hS x 1 w le_rfl, commutator.run_main, flat_on H hν ε (cps_nodup _) hx, pow_ref H N hS x 1 _ le_rfl]
  · push Not at h
    rw [pow_out H hν ε N hS 1 f hv h le_rfl, flat_fix ε fun x _ w => h x w]

lemma pull (f : Fin 6) (u : V) : optSwaps lV rV ε (flat (cps copies j f)) ((S 1 ^ (314 * (f : ℕ))) u) = (S 1 ^ (314 * (f : ℕ))) (optSwaps (lE S) (rE S) ε (flat (cps copies j f)) u) := by
  rw [← optSwaps_inj (S 1 ^ (314 * (f : ℕ))).injective]
  refine congrArg (fun P : Perm V => P _) (optSwaps_ends (fun i hi => ?_) fun i hi => ?_)
  all_goals
    rw [mem_flat, mem_cps] at hi
    simp only [lE, rE, st0, hi]
    exact ((S 1 ^ (314 * (f : ℕ))).apply_symm_apply _).symm

/-- **The principal colour crosses the window.** -/
lemma cross_main {v : V} (hv : sg' cell v = L.wa j) :
    ((S 1 * mvP H hν ε 1) ^ 1883) v = (S 1 ^ 1883) (optSwaps (lE S) (rE S) ε (cmds copies j 6) v) := by
  set A := S 1 * mvP H hν ε 1 with hA
  have advA := adv_new H hν ε N hS 1
  have key : ∀ f : ℕ, f < 6 → (A ^ (314 * f)) v = (S 1 ^ (314 * f)) (optSwaps (lE S) (rE S) ε (cmds copies j f) v) ∧
      (A ^ (314 * f + 313)) v = (S 1 ^ (314 * f + 313)) (optSwaps (lE S) (rE S) ε (cmds copies j (f + 1)) v) := by
    have half : ∀ f : ℕ, ∀ hf : f < 6, (A ^ (314 * f)) v = (S 1 ^ (314 * f)) (optSwaps (lE S) (rE S) ε (cmds copies j f) v) →
        (A ^ (314 * f + 313)) v = (S 1 ^ (314 * f + 313)) (optSwaps (lE S) (rE S) ε (cmds copies j (f + 1)) v) := by
      intro f hf h
      have s1 := (advA.pow (314 * f) v (by omega) (by omega)).1
      rw [add_comm, pow_add, Perm.mul_apply, cross_phase H hν ε N hS ⟨f, hf⟩ (by rw [s1, hv]), h, pull H ε N hS ⟨f, hf⟩, pow_add, Perm.mul_apply, cmds,
        dif_pos hf, optSwaps_append, Perm.mul_apply]
    intro f hf
    induction f with
    | zero => exact ⟨rfl, half 0 (by norm_num) rfl⟩
    | succ f ih =>
      have h0 := (ih (by omega)).2
      have s2 := (advA.pow (314 * f + 313) v (by omega) (by omega)).1
      have h1 : (A ^ (314 * (f + 1))) v = (S 1 ^ (314 * (f + 1))) (optSwaps (lE S) (rE S) ε (cmds copies j (f + 1)) v) := by
        rw [show 314 * (f + 1) = 1 + (314 * f + 313) by ring, pow_add A 1, pow_add (S 1) 1, Perm.mul_apply, Perm.mul_apply, pow_one, pow_one,
          step_between H hν ε N hS 1 ⟨f, by omega⟩ (by rw [s2, hv]; ring), h0]
      exact ⟨h1, half (f + 1) hf h1⟩
  exact (key 5 (by norm_num)).2

omit N hS in
/-- All the stages of a window have the same number of vertices. -/
lemma card_stage {o : ℕ} (ho : o ≤ 1883) : #(univ.filter fun v => sg' cell v = L.wa j + o) = 3 ^ T * 30 * L.u := by
  have hK := L.wa_end j
  have h1 := vs_card H (s := ⟨L.wa j + o, by omega⟩) (fun x hx e => by
    have := L.sh_win x hx j
    rw [e] at this; simp only at this; omega) univ
  rw [card_univ, Layout.card_pairs] at h1
  rw [← h1]
  congr 1
  ext v
  simp only [vs, Layout.cellsAt, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h; exact ⟨(cell v).2, Prod.ext (Fin.ext h.symm) rfl⟩
  · rintro ⟨w, h⟩; unfold sg'; rw [← h]

/-- Going back to the entrance. -/
lemma back (c : Fin 3) {o : ℕ} (ho : o ≤ 1883) {v : V} (hv : sg' cell v = L.wa j + o) : sg' cell ((S c ^ o)⁻¹ v) = L.wa j := by
  have h1 : (univ.filter fun v => sg' cell v = L.wa j + 0).image (S c ^ o) = univ.filter fun v => sg' cell v = L.wa j + o := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      have hu := (mem_filter.1 hu).2
      rw [add_zero] at hu
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [((adv_S N hS c).pow o u hu.ge (by omega)).1, hu]
    · rw [card_image_of_injective _ (S c ^ o).injective, card_stage H ho, card_stage H (j := j) (o := 0) (by norm_num)]
  have h2 : v ∈ (univ.filter fun v => sg' cell v = L.wa j + 0).image (S c ^ o) := by rw [h1]; exact mem_filter.2 ⟨mem_univ _, hv⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.1 h2
  have e : (S c ^ o)⁻¹ ((S c ^ o) u) = u := by simp
  rw [e]
  exact (mem_filter.1 hu).2

end

end

end Decomp.Net
