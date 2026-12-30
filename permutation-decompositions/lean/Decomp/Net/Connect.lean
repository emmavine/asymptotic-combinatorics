module

public import Decomp.Net.Packets

@[expose] public section

/-!
# The commands connect the principal trajectories

`connected_entries`: two entries of a window with the same digit `l` are connected by the transpositions of the commands. The entries through a copy are
connected by its nine commands; two copies of different passes linked at the junction have a common entry; the links connect all the copies.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset Decomp.Place Decomp.Commutator Relation

noncomputable section

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {a β D F Cₑ C₁ Cm : ℝ} {nn : ℕ → ℕ} {n : ℕ} {sd : ℕ → σ} {i₀ j₀ : σ}
  {G : SimpleGraph V} {d M : ℕ} {pt : V → σ} {I J : Finset V} {ν : (Vertex → V) → ℝ} {L : Layout T} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}

variable (E : Setup a β D F Cₑ C₁ Cm nn n sd i₀ j₀ G d M pt I J ν L cell copies) {j : Fin L.r} {P : V → V}

/-- The trajectory of the entry `v` runs through the copy `x`. -/
def Thr (P : V → V) {l : Fin T} {e : ZMod 3} : Pk copies l j 0 e ⊕ Pk copies l j 1 e → V → Prop
  | .inl x, v => ∃ w, P^[314 * (ph 0 x.1.1.2 : ℕ)] v = x.2.1 (commutator.place 1 0 w)
  | .inr x, v => ∃ w, P^[314 * (ph 1 x.1.1.2 : ℕ)] v = x.2.1 (commutator.place 1 0 w)

include E

/-- Two entries through one copy. -/
lemma star (h : Run cell j P 0 1883) {f : Fin 6} {z : Word T} {φ : Vertex → V} (hφ : φ ∈ copies (j, f, z)) {v v' : Ent cell j} {w w' : Fin 10}
    (h1 : P^[314 * (f : ℕ)] v = φ (commutator.place 1 0 w)) (h2 : P^[314 * (f : ℕ)] v' = φ (commutator.place 1 0 w')) : EqvGen (Cmds cell copies P j) v v' := by
  have f6 := f.2
  obtain ⟨u, hu, hu'⟩ := h.it_surj E.placed.placed (o := 0) (k := 314 * f) le_rfl (by omega) (v := φ (commutator.place 1 0 0)) (by
    rw [(cp_stage E hφ 1 (Nat.zero_le _) 0).1]; simp)
  have key : ∀ (v : Ent cell j) (w : Fin 10), P^[314 * (f : ℕ)] v = φ (commutator.place 1 0 w) → EqvGen (Cmds cell copies P j) ⟨u, hu⟩ v := by
    intro v w h1
    induction w using Fin.cases with
    | zero =>
      have : u = v := h.it_inj le_rfl (by omega) hu v.2 (hu'.trans h1.symm)
      rw [show (⟨u, hu⟩ : Ent cell j) = v from Subtype.ext this]
      exact .refl _
    | succ s => exact .rel _ _ ⟨f, z, φ, s, hφ, hu', h1⟩
  exact .trans _ _ _ (.symm _ _ (key v w h1)) (key v' w' h2)

lemma thr_star (h : Run cell j P 0 1883) {l : Fin T} {e : ZMod 3} (x : Pk copies l j 0 e ⊕ Pk copies l j 1 e) {v v' : Ent cell j} (h1 : Thr P x v) (h2 : Thr P x v') :
    EqvGen (Cmds cell copies P j) v v' := by
  rcases x with x | x
  · obtain ⟨w, h1⟩ := h1; obtain ⟨w', h2⟩ := h2; exact star E h x.2.2 h1 h2
  · obtain ⟨w, h1⟩ := h1; obtain ⟨w', h2⟩ := h2; exact star E h x.2.2 h1 h2

lemma thr_exists (h : Run cell j P 0 1883) {l : Fin T} {e : ZMod 3} (x : Pk copies l j 0 e ⊕ Pk copies l j 1 e) : ∃ v : Ent cell j, Thr P x v := by
  have key : ∀ (b : Fin 2) (x : Pk copies l j b e), ∃ v : Ent cell j, ∃ w, P^[314 * (ph b x.1.1.2 : ℕ)] v = x.2.1 (commutator.place 1 0 w) := fun b x => by
    have f6 := (ph b x.1.1.2).2
    obtain ⟨u, hu, hu'⟩ := h.it_surj E.placed.placed (o := 0) (k := 314 * (ph b x.1.1.2 : ℕ)) le_rfl (by omega) (v := x.2.1 (commutator.place 1 0 0)) (by
      rw [(cp_stage E x.2.2 1 (Nat.zero_le _) 0).1]; simp)
    exact ⟨⟨u, hu⟩, 0, hu'⟩
  rcases x with x | x
  exacts [key 0 x, key 1 x]

/-- **All the entries with the same digit are connected.** -/
theorem connected_entries (h : Run cell j P 0 1883) (hc : ∀ v, L.wa j ≤ sg' cell v → sg' cell v < L.wa j + 941 → (cell (P v)).2 = (cell v).2) (l : Fin T)
    (hlink : ∀ e, ∃ A, Linked cell copies P l j e A ∧ ∀ v w, A v w → P v = w) (v v' : Ent cell j) (hv : (cell v).2.1 l = (cell v').2.1 l) :
    EqvGen (Cmds cell copies P j) v v' := by
  set e := (cell v).2.1 l with he
  obtain ⟨A, h1, h2⟩ := hlink e
  have h0 : Run cell j P 0 941 := ⟨by norm_num, fun v h1 h2 => h.stage v h1 (by omega), fun v v' h1 h2 => h.inj v v' h1 (by omega)⟩
  -- every entry runs through a copy of the first pass
  have ex : ∀ v : Ent cell j, (cell v).2.1 l = e → ∃ x : Pk copies l j 0 e, Thr P (.inl x : Pk copies l j 0 e ⊕ Pk copies l j 1 e) v := by
    intro v hv
    set i := (cell v).2.2.1 with hi
    have i3 := i.2
    have pi : (ph 0 i : ℕ) = i := by simp [ph]
    have hs := h0.it_stage (o := 0) (k := 314 * i) le_rfl (by omega) v.2
    have hcl := h0.it_cls (fun v h1 h2 => hc v h1 h2) (o := 0) (k := 314 * i) le_rfl (by omega) v.2
    obtain ⟨φ, hφ, w, hw⟩ := lot_full E (j := j) (f := ph 0 i) 1 (t := 0) (Nat.zero_le _) (v := P^[314 * (i : ℕ)] v) (by rw [hs, pi]; ring) (by rw [hcl, lot_ph, dl_one, add_zero])
    rw [hcl] at hφ
    exact ⟨⟨⟨((cell v).2.1, i), hv⟩, ⟨φ, hφ⟩⟩, w, by simp only [pi]; exact hw.symm⟩
  -- linked copies have a common entry
  have common : ∀ x y : Pk copies l j 0 e ⊕ Pk copies l j 1 e, Lk cell P A x y → ∃ v : Ent cell j, Thr P x v ∧ Thr P y v := by
    rintro _ _ ⟨p, q, rfl, rfl, w, b, b', hb, ⟨hb1, hb2⟩, hA⟩
    have i3 := p.1.1.2.2
    have q3 := q.1.1.2.2
    have p0 : (ph 0 p.1.1.2 : ℕ) = p.1.1.2 := by simp [ph]
    have p1 : (ph 1 q.1.1.2 : ℕ) = 3 + q.1.1.2 := by simp [ph]
    obtain ⟨u, hu, hu'⟩ := h.it_surj E.placed.placed (o := 0) (k := 314 * (p.1.1.2 : ℕ)) le_rfl (by omega) (v := p.2.1 (commutator.place 1 0 w)) (by
      rw [(pk_cell E p w).1]; simp)
    refine ⟨⟨u, hu⟩, ⟨w, by rw [p0]; exact hu'⟩, w, ?_⟩
    have e1 : P^[941] u = b := by
      rw [show 941 = (941 - 314 * (p.1.1.2 : ℕ)) + 314 * (p.1.1.2 : ℕ) by omega, Function.iterate_add_apply, hu']; exact hb.symm
    have e2 : P^[942] u = b' := by rw [Function.iterate_succ_apply', e1]; exact h2 _ _ hA
    rw [p1, show 314 * (3 + (q.1.1.2 : ℕ)) = 314 * (q.1.1.2 : ℕ) + 942 by ring, Function.iterate_add_apply, e2]
    exact hb2
  have key : ∀ x y : Pk copies l j 0 e ⊕ Pk copies l j 1 e, EqvGen (Lk cell P A) x y → ∀ v v' : Ent cell j, Thr P x v → Thr P y v' → EqvGen (Cmds cell copies P j) v v' := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      intro v v' k1 k2
      obtain ⟨u, k3, k4⟩ := common x y hxy
      exact .trans _ _ _ (thr_star E h x k1 k3) (thr_star E h y k4 k2)
    | refl x => exact fun v v' k1 k2 => thr_star E h x k1 k2
    | symm x y _ ih => exact fun v v' k1 k2 => .symm _ _ (ih v' v k2 k1)
    | trans x y z _ _ ih1 ih2 =>
      intro v v' k1 k2
      obtain ⟨u, hu⟩ := thr_exists E h y
      exact .trans _ _ _ (ih1 v u k1 hu) (ih2 u v' hu k2)
  obtain ⟨x, hx⟩ := ex v rfl
  obtain ⟨x', hx'⟩ := ex v' hv.symm
  exact key _ _ (h1 _ _) v v' hx hx'

end

end Decomp.Net
