module

public import ArcMarginals.Blocks.Direct.Statement

@[expose] public section

/-!
# Contraction of the chains of a partial matching without cycle
-/

namespace Blocks.Direct

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A partial matching without cycle: `β` is the matching, `exit w` the end of the chain through `w`, and `τ`
joins the two ends of each chain. -/
structure Contraction (F : Finset (V × V)) where
  β : {x // x ∈ F.image Prod.fst} ≃ {y // y ∈ F.image Prod.snd}
  arc : ∀ x, Arc F x.1 (β x).1
  exit : V → {x // x ∉ F.image Prod.fst}
  exit_self : ∀ x, x ∉ F.image Prod.fst → (exit x).1 = x
  exit_arc : ∀ x y, Arc F x y → exit x = exit y
  path : ∀ w, Relation.ReflTransGen (Arc F) w (exit w).1
  τ : {y // y ∉ F.image Prod.snd} ≃ {x // x ∉ F.image Prod.fst}
  τ_eq : ∀ y, τ y = exit y.1

lemma mem_dom {F : Finset (V × V)} {x : V} : x ∈ F.image Prod.fst ↔ ∃ y, Arc F x y := by
  unfold Arc
  simp

lemma mem_img {F : Finset (V × V)} {y : V} : y ∈ F.image Prod.snd ↔ ∃ x, Arc F x y := by
  unfold Arc
  simp

lemma exists_contraction (F : Finset (V × V)) (hm : ∀ p ∈ F, ∀ q ∈ F, (p.1 = q.1 ↔ p.2 = q.2))
    (hac : ∀ x, ¬ Relation.TransGen (Arc F) x x) : Nonempty (Contraction F) := by
  classical
  -- the matching
  have hsucc : ∀ x : {x // x ∈ F.image Prod.fst}, ∃ y, Arc F x.1 y := fun x => mem_dom.1 x.2
  choose f0 hf0 using hsucc
  have huniq : ∀ {x y y'}, Arc F x y → Arc F x y' → y = y' := fun h h' => (hm _ h _ h').1 rfl
  have huniq' : ∀ {x x' y}, Arc F x y → Arc F x' y → x = x' := fun h h' => (hm _ h _ h').2 rfl
  set g : {x // x ∈ F.image Prod.fst} → {y // y ∈ F.image Prod.snd} :=
    fun x => ⟨f0 x, mem_img.2 ⟨_, hf0 x⟩⟩ with hg
  have gbij : Function.Bijective g := by
    constructor
    · intro x x' e
      have e' : f0 x = f0 x' := congrArg Subtype.val e
      exact Subtype.ext (huniq' (hf0 x) (e' ▸ hf0 x'))
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := mem_img.1 hy
      have hxd : x ∈ F.image Prod.fst := mem_dom.2 ⟨_, hx⟩
      exact ⟨⟨x, hxd⟩, Subtype.ext (huniq (hf0 ⟨x, hxd⟩) hx)⟩
  set β := Equiv.ofBijective g gbij with hβ
  have harc : ∀ x, Arc F x.1 (β x).1 := fun x => hf0 x
  -- following the arcs
  set f : V → V := fun x => if h : x ∈ F.image Prod.fst then (β ⟨x, h⟩).1 else x with hf
  have fpos : ∀ x (h : x ∈ F.image Prod.fst), f x = (β ⟨x, h⟩).1 := fun x h => dif_pos h
  have fneg : ∀ x, x ∉ F.image Prod.fst → f x = x := fun x h => dif_neg h
  have farc : ∀ x, x ∈ F.image Prod.fst → Arc F x (f x) := fun x h => fpos x h ▸ harc ⟨x, h⟩
  have trans : ∀ (k : ℕ) (w), (∀ j ≤ k, f^[j] w ∈ F.image Prod.fst) →
      Relation.TransGen (Arc F) w (f^[k + 1] w) := by
    intro k
    induction k with
    | zero => intro w h; exact Relation.TransGen.single (farc w (h 0 le_rfl))
    | succ k ih =>
      intro w h
      rw [Function.iterate_succ_apply' f (k + 1)]
      exact (ih w fun j hj => h j (by omega)).tail (farc _ (h (k + 1) le_rfl))
  have leaves : ∀ w, ∃ k, f^[k] w ∉ F.image Prod.fst := by
    intro w
    by_contra hcon
    push Not at hcon
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => f^[k] w
    have key : ∀ i j : ℕ, i < j → f^[i] w = f^[j] w → False := by
      intro i j hlt e
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have h := trans d (f^[i] w) fun l _ => by
        rw [← Function.iterate_add_apply]; exact hcon _
      rw [← Function.iterate_add_apply, show d + 1 + i = i + d + 1 by omega, ← e] at h
      exact hac _ h
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h e
    · exact key j i h e.symm
  set exit : V → {x // x ∉ F.image Prod.fst} :=
    fun w => ⟨f^[Nat.find (leaves w)] w, Nat.find_spec (leaves w)⟩ with hexit
  have hmin : ∀ w, ∀ j < Nat.find (leaves w), f^[j] w ∈ F.image Prod.fst := fun w j hj =>
    not_not.1 (Nat.find_min (leaves w) hj)
  have stable : ∀ (d : ℕ) (z), z ∉ F.image Prod.fst → f^[d] z = z := by
    intro d z hz
    exact Function.iterate_fixed (fneg z hz) d
  have exit_of : ∀ w k, f^[k] w ∉ F.image Prod.fst → (exit w).1 = f^[k] w := by
    intro w k hk
    have hle : Nat.find (leaves w) ≤ k := Nat.find_min' (leaves w) hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    conv_rhs => rw [hd, Nat.add_comm, Function.iterate_add_apply]
    exact (stable d _ (Nat.find_spec (leaves w))).symm
  have exit_self : ∀ x, x ∉ F.image Prod.fst → (exit x).1 = x := fun x hx => by
    rw [exit_of x 0 (by simpa using hx)]
    rfl
  have exit_step : ∀ w, exit (f w) = exit w := by
    intro w
    apply Subtype.ext
    have h : f^[Nat.find (leaves (f w))] (f w) ∉ F.image Prod.fst := Nat.find_spec (leaves (f w))
    rw [← Function.iterate_succ_apply] at h
    rw [exit_of w _ h, Function.iterate_succ_apply]
  have exit_arc : ∀ x y, Arc F x y → exit x = exit y := by
    intro x y h
    have hx : x ∈ F.image Prod.fst := mem_dom.2 ⟨_, h⟩
    have e : f x = y := huniq (farc x hx) h
    rw [← e, exit_step]
  have path : ∀ w, Relation.ReflTransGen (Arc F) w (exit w).1 := by
    intro w
    show Relation.ReflTransGen (Arc F) w (f^[Nat.find (leaves w)] w)
    rcases h : Nat.find (leaves w) with _ | k
    · exact Relation.ReflTransGen.refl
    · exact (trans k w fun j hj => hmin w j (by omega)).to_reflTransGen
  -- joining the two ends
  set t : {y // y ∉ F.image Prod.snd} → {x // x ∉ F.image Prod.fst} := fun y => exit y.1 with ht
  have cancel : ∀ (k : ℕ) (u v : V), (∀ j < k, f^[j] u ∈ F.image Prod.fst) →
      (∀ j < k, f^[j] v ∈ F.image Prod.fst) → f^[k] u = f^[k] v → u = v := by
    intro k u v
    induction k with
    | zero => intro _ _ h; simpa using h
    | succ k ih =>
      intro hu hv h
      refine ih (fun j hj => hu j (by omega)) (fun j hj => hv j (by omega)) ?_
      have h1 := farc _ (hu k (by omega))
      have h2 := farc _ (hv k (by omega))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact huniq' h1 (h ▸ h2)
  have key : ∀ y1 y2 : {y // y ∉ F.image Prod.snd}, Nat.find (leaves y1.1) ≤ Nat.find (leaves y2.1) →
      t y1 = t y2 → y1 = y2 := by
    intro y1 y2 hle e
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have e' : f^[Nat.find (leaves y1.1)] y1.1 = f^[Nat.find (leaves y1.1)] (f^[d] y2.1) := by
      rw [← Function.iterate_add_apply, ← hd]
      exact congrArg Subtype.val e
    have h0 := cancel _ _ _ (hmin y1.1) (fun j hj => by
      rw [← Function.iterate_add_apply]
      exact hmin y2.1 _ (by omega)) e'
    rcases d with _ | d
    · exact Subtype.ext h0
    · have h1 := farc _ (hmin y2.1 d (by omega))
      rw [Function.iterate_succ_apply'] at h0
      exact absurd (mem_img.2 ⟨_, h0.symm ▸ h1⟩) y1.2
  have tinj : Function.Injective t := fun y1 y2 e => by
    rcases le_total (Nat.find (leaves y1.1)) (Nat.find (leaves y2.1)) with h | h
    · exact key y1 y2 h e
    · exact (key y2 y1 h e.symm).symm
  have hcard : Fintype.card {y // y ∉ F.image Prod.snd} = Fintype.card {x // x ∉ F.image Prod.fst} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr β]
  have tbij : Function.Bijective t := (Fintype.bijective_iff_injective_and_card t).2 ⟨tinj, hcard⟩
  exact ⟨⟨β, harc, exit, exit_self, exit_arc, path, Equiv.ofBijective t tbij, fun _ => rfl⟩⟩

variable {F : Finset (V × V)} (c : Contraction F)

lemma Contraction.exit_path {u z : V} (h : Relation.ReflTransGen (Arc F) u z) : c.exit u = c.exit z := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (c.exit_arc _ _ h)

/-- The contracted digraph of blocks is the block digraph of the path system `τ`. -/
lemma Contraction.graph_eq {S : Type} (row col : V → S) :
    contractedGraph row col F
      = blockGraph (fun x : {x // x ∉ F.image Prod.fst} => row x.1)
          (fun y : {y // y ∉ F.image Prod.snd} => col y.1) c.τ := by
  have key : ∀ s t : S, (∃ u z, IsChain F u z ∧ col u = s ∧ row z = t) ↔
      ∃ y : {y // y ∉ F.image Prod.snd}, col y.1 = s ∧ row (c.τ y).1 = t := by
    intro s t
    constructor
    · rintro ⟨u, z, h, rfl, rfl⟩
      have hu : u ∉ F.image Prod.snd := fun hu => by
        obtain ⟨w, hw⟩ := mem_img.1 hu
        exact h.start w hw
      have hz : z ∉ F.image Prod.fst := fun hz => by
        obtain ⟨w, hw⟩ := mem_dom.1 hz
        exact h.stop w hw
      refine ⟨⟨u, hu⟩, rfl, ?_⟩
      rw [c.τ_eq, c.exit_path h.path, c.exit_self z hz]
    · rintro ⟨y, rfl, rfl⟩
      refine ⟨y.1, (c.τ y).1, ⟨fun w hw => y.2 (mem_img.2 ⟨w, hw⟩),
        fun w hw => (c.τ y).2 (mem_dom.2 ⟨w, hw⟩), ?_⟩, rfl, rfl⟩
      rw [c.τ_eq]
      exact c.path _
  unfold contractedGraph blockGraph
  congr 1
  funext s t
  exact propext (key s t)

end Blocks.Direct
