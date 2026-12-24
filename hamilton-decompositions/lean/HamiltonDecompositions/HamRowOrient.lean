module

public import HamiltonDecompositions.HamRowBest
public import HamiltonDecompositions.AcyclicCells

/-!
# Coloured matchings: orientations, and the removal of the monochromatic vertices

A vertex has two half-edges `(v, 0)`, `(v, 1)`, of colours `c v 0`, `c v 1`; a matching joins half-edges of the same
colour. `card_orient` expresses the number of matchings giving one cycle by the orientations and Eulerian circuits.
`card_onecycle_erase` removes a vertex whose two half-edges have the same colour.
-/

@[expose] public section

namespace HamiltonDecompositions.Row

open Finset Equiv
open HamiltonDecompositions.LH (Cl del del_mem del_v del_u del_of inv_of_mem ne_of_mem)
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem swap_mul_mem')
open scoped Classical

noncomputable section

/-! ## Orientations -/

section orient

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] (c : E → Fin 2 → V)

/-- The colour-preserving matchings. -/
def cms : Finset (Perm (E × Fin 2)) := (mOn univ).filter fun σ => ∀ x, c (σ x).1 (σ x).2 = c x.1 x.2

/-- The matching and the vertices make one cycle. -/
def One1 (σ : Perm (E × Fin 2)) : Prop :=
  ∀ U : Finset E, U.Nonempty → (∀ v ∈ U, ∀ ε, (σ (v, ε)).1 ∈ U) → U = univ

def tl (o : E → Fin 2) (v : E) : V := c v (o v).rev
def hd (o : E → Fin 2) (v : E) : V := c v (o v)

/-- The half-edges `(v, o v)` are matched with half-edges of the other kind. -/
def Comp (σ : Perm (E × Fin 2)) (o : E → Fin 2) : Prop := ∀ v, (σ (v, o v)).2 = (o (σ (v, o v)).1).rev

theorem mem_cms {σ : Perm (E × Fin 2)} : σ ∈ cms c ↔
    (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ ∀ x, c (σ x).1 (σ x).2 = c x.1 x.2 := by
  unfold cms
  rw [mem_filter, mem_mOn, and_assoc]
  simp

theorem rev_ne (a : Fin 2) : a.rev ≠ a := by revert a; decide
theorem eq_rev_of_ne {a b : Fin 2} (h : a ≠ b) : a = b.rev := by revert a b; decide

/-- The matching of an orientation and a permutation of the vertices. -/
def mkF (o : E → Fin 2) (π : Perm E) (x : E × Fin 2) : E × Fin 2 :=
  if x.2 = o x.1 then (π x.1, (o (π x.1)).rev) else (π.symm x.1, o (π.symm x.1))

theorem mkF_out (o : E → Fin 2) (π : Perm E) (v : E) : mkF o π (v, o v) = (π v, (o (π v)).rev) := by
  unfold mkF; rw [if_pos rfl]

theorem mkF_in (o : E → Fin 2) (π : Perm E) (v : E) : mkF o π (v, (o v).rev) = (π.symm v, o (π.symm v)) := by
  unfold mkF; rw [if_neg (rev_ne _)]

theorem mkF_mkF (o : E → Fin 2) (π : Perm E) (x : E × Fin 2) : mkF o π (mkF o π x) = x := by
  obtain ⟨v, ε⟩ := x
  by_cases h : ε = o v
  · subst h
    rw [mkF_out, mkF_in, π.symm_apply_apply]
  · have := eq_rev_of_ne h
    subst this
    rw [mkF_in, mkF_out, π.apply_symm_apply]

def mk (o : E → Fin 2) (π : Perm E) : Perm (E × Fin 2) :=
  ⟨mkF o π, mkF o π, mkF_mkF o π, mkF_mkF o π⟩

theorem mk_apply (o : E → Fin 2) (π : Perm E) (x : E × Fin 2) : mk o π x = mkF o π x := rfl

theorem comp_mk (o : E → Fin 2) (π : Perm E) : Comp (mk o π) o := fun v => by
  rw [mk_apply, mkF_out]

theorem mk_fst (o : E → Fin 2) (π : Perm E) (v : E) : (mk o π (v, o v)).1 = π v := by
  rw [mk_apply, mkF_out]

/-- A compatible matching comes from a permutation. -/
theorem exists_mk {σ : Perm (E × Fin 2)} (hinv : ∀ x, σ (σ x) = x) {o : E → Fin 2} (h : Comp σ o) :
    ∃ π : Perm E, σ = mk o π := by
  have hout : ∀ v, σ (v, o v) = ((σ (v, o v)).1, (o (σ (v, o v)).1).rev) := fun v => Prod.ext rfl (h v)
  have hinj : Function.Injective fun v => (σ (v, o v)).1 := by
    intro v w e
    have e' : (σ (v, o v)).1 = (σ (w, o w)).1 := e
    have : σ (v, o v) = σ (w, o w) := by rw [hout v, hout w, e']
    exact congrArg Prod.fst (σ.injective this)
  set π : Perm E := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj) with hπ
  have hπv : ∀ v, π v = (σ (v, o v)).1 := fun v => rfl
  refine ⟨π, Equiv.ext fun x => ?_⟩
  obtain ⟨v, ε⟩ := x
  rw [mk_apply]
  by_cases hε : ε = o v
  · subst hε
    rw [mkF_out, hπv]; exact hout v
  · have := eq_rev_of_ne hε
    subst this
    rw [mkF_in]
    have h1 := hout (π.symm v)
    rw [← hπv, π.apply_symm_apply] at h1
    rw [← h1, hinv]

theorem one1_mk (o : E → Fin 2) (π : Perm E) : One1 (mk o π) ↔ HamiltonDecompositions.LH.One univ π π := by
  have key : ∀ U : Finset E, (∀ v ∈ U, ∀ ε, (mk o π (v, ε)).1 ∈ U) ↔ Cl π U := by
    intro U
    constructor
    · intro h v hv
      rw [← mk_fst o]; exact h v hv _
    · intro h v hv ε
      by_cases hε : ε = o v
      · subst hε; rw [mk_fst]; exact h v hv
      · have := eq_rev_of_ne hε
        subst this
        rw [mk_apply, mkF_in]
        rw [← image_of_cl h] at hv
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
        rw [π.symm_apply_apply]; exact hw
  unfold One1 HamiltonDecompositions.LH.One
  constructor
  · intro h T _ hne hcl _
    exact h T hne ((key T).2 hcl)
  · intro h U hne hU
    exact h U (subset_univ _) hne ((key U).1 hU) ((key U).1 hU)

variable {c}

theorem mk_mem (o : E → Fin 2) (π : Perm E) : mk o π ∈ cms c ↔ ∀ v, tl c o (π v) = hd c o v := by
  rw [mem_cms]
  constructor
  · rintro ⟨_, _, h⟩ v
    have := h (v, o v)
    rwa [mk_apply, mkF_out] at this
  · intro h
    refine ⟨mkF_mkF o π, fun x => ?_, fun x => ?_⟩
    · obtain ⟨v, ε⟩ := x
      rw [mk_apply]
      by_cases hε : ε = o v
      · subst hε
        rw [mkF_out]
        intro e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [e1] at e2
        exact rev_ne _ e2
      · have := eq_rev_of_ne hε
        subst this
        rw [mkF_in]
        intro e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [e1] at e2
        exact rev_ne _ e2.symm
    · obtain ⟨v, ε⟩ := x
      rw [mk_apply]
      by_cases hε : ε = o v
      · subst hε
        rw [mkF_out]; exact h v
      · have := eq_rev_of_ne hε
        subst this
        rw [mkF_in]
        have := h (π.symm v)
        rw [π.apply_symm_apply] at this
        exact this.symm

theorem card_circ_eq (o : E → Fin 2) :
    (circ univ (tl c o) (hd c o)).card = (((cms c).filter One1).filter fun σ => Comp σ o).card := by
  refine card_bij (fun π _ => mk o π) (fun π hπ => ?_) (fun π _ π' _ e => ?_) (fun σ hσ => ?_)
  · obtain ⟨_, hmap, hone⟩ := mem_circ.1 hπ
    refine mem_filter.2 ⟨mem_filter.2 ⟨(mk_mem o π).2 fun v => (hmap v (mem_univ _)).2, (one1_mk o π).2 hone⟩,
      comp_mk o π⟩
  · ext v
    rw [← mk_fst o π, ← mk_fst o π', e]
  · obtain ⟨hσ, hcomp⟩ := mem_filter.1 hσ
    obtain ⟨hσ, hone⟩ := mem_filter.1 hσ
    obtain ⟨π, rfl⟩ := exists_mk (mem_cms c |>.1 hσ).1 hcomp
    exact ⟨π, mem_circ.2 ⟨fun a ha => absurd (mem_univ a) ha,
      fun a _ => ⟨mem_univ _, (mk_mem o π).1 hσ a⟩, (one1_mk o π).1 hone⟩, rfl⟩

/-- A matching giving one cycle has exactly two compatible orientations. -/
theorem card_comp [Nonempty E] {σ : Perm (E × Fin 2)} (hinv : ∀ x, σ (σ x) = x) (hfix : ∀ x, σ x ≠ x)
    (hone : One1 σ) : (univ.filter fun o => Comp σ o).card = 2 := by
  -- existence
  have hex : ∃ o, Comp σ o := by
    obtain ⟨v0⟩ := ‹Nonempty E›
    set fl : Perm (E × Fin 2) := Equiv.prodCongr (Equiv.refl E) Fin.revPerm with hfl
    have fl_app : ∀ x, fl x = (x.1, x.2.rev) := fun x => rfl
    have fl2 : fl⁻¹ = fl := by
      refine inv_eq_of_mul_eq_one_right (Equiv.ext fun x => ?_)
      rw [Perm.mul_apply, fl_app, fl_app, Fin.rev_rev]; rfl
    set ρ : Perm (E × Fin 2) := fl * σ with hρ
    have σinv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (Equiv.ext fun x => hinv x)
    have conj : fl * ρ * fl⁻¹ = ρ⁻¹ := by
      have h1 : ρ⁻¹ = σ * fl := by rw [hρ, mul_inv_rev, σinv, fl2]
      have h2 : fl * fl = 1 := by
        conv_lhs => arg 2; rw [← fl2]
        exact mul_inv_cancel fl
      rw [h1, hρ, fl2, ← mul_assoc, h2, one_mul]
    have flz : ∀ (n : ℤ) x, fl ((ρ ^ n) x) = (ρ ^ (-n)) (fl x) := by
      intro n x
      have h := conj_zpow (i := n) (a := fl) (b := ρ)
      rw [conj, inv_zpow'] at h
      have := congrArg (fun p : Perm (E × Fin 2) => p (fl x)) h
      simp only [Perm.mul_apply, fl2] at this
      have e : fl (fl x) = x := by rw [fl_app, fl_app, Fin.rev_rev]
      rw [e] at this
      exact this.symm
    have flne : ∀ x, fl x ≠ x := fun x e => rev_ne x.2 (congrArg Prod.snd e)
    have no : ∀ x y, ρ.SameCycle x y → y ≠ fl x := by
      intro x y ⟨n, hn⟩ e
      rw [e] at hn
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
      · apply flne ((ρ ^ m) x)
        rw [flz, ← hn, ← Perm.mul_apply, ← zpow_add, show -m + 2 * m = m by ring]
      · have h1 : fl ((ρ ^ m) x) = ρ ((ρ ^ m) x) := by
          rw [flz, ← hn, ← Perm.mul_apply, ← zpow_add, show -m + (2 * m + 1) = 1 + m by ring,
            zpow_add, zpow_one, Perm.mul_apply]
        rw [hρ, Perm.mul_apply] at h1
        exact hfix _ (fl.injective h1).symm
    set O := univ.filter (ρ.SameCycle (v0, 0)) with hO
    have memO : ∀ x, x ∈ O ↔ ρ.SameCycle (v0, 0) x := fun x => by rw [hO, mem_filter]; simp
    have hρO : ∀ x ∈ O, ρ x ∈ O := fun x hx => (memO _).2 (Perm.sameCycle_apply_right.2 ((memO _).1 hx))
    have hρO' : ∀ x ∈ O, ρ⁻¹ x ∈ O := fun x hx => (memO _).2 (Perm.sameCycle_apply_right.1 (by rw [show ρ (ρ⁻¹ x) = x from ρ.apply_symm_apply x]; exact (memO _).1 hx))
    set U := O.image Prod.fst with hU
    have hUu : U = univ := by
      refine hone U ⟨v0, mem_image.2 ⟨(v0, 0), (memO _).2 (Perm.SameCycle.refl _ _), rfl⟩⟩ fun v hv ε => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      by_cases hε : ε = x.2
      · subst hε
        refine mem_image.2 ⟨ρ x, hρO x hx, ?_⟩
        rfl
      · have := eq_rev_of_ne hε
        subst this
        refine mem_image.2 ⟨ρ⁻¹ x, hρO' x hx, ?_⟩
        have : ρ⁻¹ x = σ (x.1, x.2.rev) := by
          rw [hρ, mul_inv_rev, σinv, fl2, Perm.mul_apply, fl_app]
        rw [this]
    set o : E → Fin 2 := fun v => if (v, 0) ∈ O then 0 else 1 with ho
    have hoO : ∀ v, (v, o v) ∈ O := by
      intro v
      have : v ∈ U := hUu ▸ mem_univ v
      obtain ⟨⟨w, δ⟩, hx, e⟩ := mem_image.1 this
      have e' : w = v := e
      subst e'
      by_cases h0 : (w, (0 : Fin 2)) ∈ O
      · simp only [ho, if_pos h0]; exact h0
      · simp only [ho, if_neg h0]
        have : δ = 1 := by
          rcases fin2_cases δ with rfl | rfl
          exacts [absurd hx h0, rfl]
        exact this ▸ hx
    refine ⟨o, fun v => ?_⟩
    have h1 := (memO _).1 (hρO _ (hoO v))
    set w := (σ (v, o v)).1 with hw
    have h2 : ρ (v, o v) = (w, (σ (v, o v)).2.rev) := rfl
    by_contra hne
    have h3 : (σ (v, o v)).2 = o w := by
      have := eq_rev_of_ne hne
      rwa [Fin.rev_rev] at this
    rw [h2, h3] at h1
    have h4 := (memO _).1 (hoO w)
    exact no _ _ (h4.symm.trans h1) rfl
  obtain ⟨o0, h0⟩ := hex
  obtain ⟨π, hπ⟩ := exists_mk hinv h0
  have h1 : Comp σ (fun v => (o0 v).rev) := by
    intro v
    have : σ (v, (o0 v).rev) = (π.symm v, o0 (π.symm v)) := by rw [hπ, mk_apply, mkF_in]
    rw [this, Fin.rev_rev]
  have uniq : ∀ o o', Comp σ o → Comp σ o' → ∀ v0, o v0 = o' v0 → o = o' := by
    intro o o' ho ho' v0 e0
    obtain ⟨π, hπ⟩ := exists_mk hinv ho
    set U := univ.filter fun v => o v = o' v with hU
    have hUu : U = univ := by
      refine hone U ⟨v0, mem_filter.2 ⟨mem_univ _, e0⟩⟩ fun v hv ε => ?_
      have hv' := (mem_filter.1 hv).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      by_cases hε : ε = o v
      · subst hε
        have a := ho v
        have b := ho' v
        rw [← hv', a] at b
        exact Fin.rev_injective b
      · have := eq_rev_of_ne hε
        subst this
        have a : σ (v, (o v).rev) = (π.symm v, o (π.symm v)) := by rw [hπ, mk_apply, mkF_in]
        set w := π.symm v with hw
        -- the partner of `(w, o w)` is `(v, rev (o v))`
        have b : σ (w, o w) = (v, (o v).rev) := by rw [← a, hinv]
        rw [a]
        by_contra hne
        have d : o' w = (o w).rev := eq_rev_of_ne (Ne.symm hne)
        obtain ⟨π', hπ'⟩ := exists_mk hinv ho'
        have e : σ (w, (o' w).rev) = (π'.symm w, o' (π'.symm w)) := by rw [hπ', mk_apply, mkF_in]
        rw [d, Fin.rev_rev, b] at e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [← e1, ← hv'] at e2
        exact rev_ne _ e2
    funext v
    exact (mem_filter.1 (show v ∈ U from hUu ▸ mem_univ v)).2
  have : (univ.filter fun o => Comp σ o) = {o0, fun v => (o0 v).rev} := by
    ext o
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, ho⟩
      obtain ⟨v0⟩ := ‹Nonempty E›
      by_cases e : o v0 = o0 v0
      · exact Or.inl (uniq _ _ ho h0 v0 e)
      · exact Or.inr (uniq _ _ ho h1 v0 (eq_rev_of_ne e))
    · rintro (rfl | rfl)
      exacts [⟨mem_univ _, h0⟩, ⟨mem_univ _, h1⟩]
  rw [this, card_pair]
  intro e
  obtain ⟨v0⟩ := ‹Nonempty E›
  exact rev_ne _ (congrFun e v0).symm

theorem two_mul_card [Nonempty E] :
    2 * ((cms c).filter One1).card = ∑ o : E → Fin 2, (circ univ (tl c o) (hd c o)).card := by
  rw [sum_congr rfl fun o _ => card_circ_eq (c := c) o]
  have e : ∑ o : E → Fin 2, (((cms c).filter One1).filter fun σ => Comp σ o).card
      = ∑ σ ∈ (cms c).filter One1, (univ.filter fun o => Comp σ o).card := by
    simp only [card_filter (fun σ => Comp σ _), card_filter (fun o => Comp _ o)]
    exact sum_comm
  rw [e, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun σ hσ => ?_
  obtain ⟨hσ, hone⟩ := mem_filter.1 hσ
  obtain ⟨h1, h2, _⟩ := (mem_cms c).1 hσ
  rw [card_comp h1 h2 hone]

/-- The orientations where every colour has as many heads as tails. -/
def Bal (c : E → Fin 2 → V) (o : E → Fin 2) : Prop := ∀ j, deg univ (tl c o) j = deg univ (hd c o) j

/-- **One cycle and orientations.** -/
theorem card_orient [Nonempty E] (r : V) (kc : V → ℕ)
    (hk : ∀ j, (univ.filter fun x : E × Fin 2 => c x.1 x.2 = j).card = 2 * kc j) (hr : 0 < kc r) :
    (2 * ((cms c).filter One1).card : ℤ) =
      (∏ j, ((kc j - 1).factorial : ℤ)) *
        ∑ o ∈ univ.filter (Bal c), (lap univ (tl c o) (hd c o) r).det := by
  have h := congrArg (fun m : ℕ => (m : ℤ)) (two_mul_card (c := c))
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at h
  rw [h, mul_sum, sum_filter]
  refine sum_congr rfl fun o _ => ?_
  split_ifs with hb
  swap
  · rw [Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro π hπ
    obtain ⟨_, hmap, _⟩ := mem_circ.1 hπ
    apply hb
    intro j
    refine card_bij' (fun v _ => π.symm v) (fun v _ => π v) (fun v hv => ?_) (fun v hv => ?_)
      (fun v _ => π.apply_symm_apply v) (fun v _ => π.symm_apply_apply v)
    · have h2 := (hmap (π.symm v) (mem_univ _)).2
      rw [π.apply_symm_apply] at h2
      exact mem_filter.2 ⟨mem_univ _, h2.symm.trans (mem_filter.1 hv).2⟩
    · exact mem_filter.2 ⟨mem_univ _, ((hmap v (mem_univ _)).2).trans (mem_filter.1 hv).2⟩
  have hdeg : ∀ j, deg univ (tl c o) j = kc j := by
    intro j
    have h2 : deg univ (tl c o) j + deg univ (hd c o) j = 2 * kc j := by
      rw [← hk j]
      unfold deg
      rw [card_filter, card_filter, card_filter, Fintype.sum_prod_type, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [Fin.sum_univ_two]
      unfold tl hd
      rcases fin2_cases (o v) with e | e <;> rw [e]
      · rw [show (0 : Fin 2).rev = 1 from rfl, add_comm]
      · rw [show (1 : Fin 2).rev = 0 from rfl]
    have := hb j
    omega
  rw [card_circ r univ _ _ hb (by rw [hdeg]; exact hr), mul_comm]
  congr 1
  unfold fac
  push_cast
  exact prod_congr rfl fun j _ => by rw [hdeg]

end orient

/-! ## The removal of a monochromatic vertex -/

section erase

variable {N : ℕ} {V : Type*} [DecidableEq V] (c : Fin N → Fin 2 → V)

/-- The half-edges of the vertices of `W`. -/
def halves (W : Finset (Fin N)) : Finset (Fin N × Fin 2) := W ×ˢ univ

/-- The colour-preserving matchings of the half-edges of `W` giving one cycle. -/
def hcs (W : Finset (Fin N)) : Finset (Perm (Fin N × Fin 2)) :=
  (mOn (halves W)).filter fun σ => (∀ x, c (σ x).1 (σ x).2 = c x.1 x.2) ∧
    ∀ U : Finset (Fin N), U ⊆ W → U.Nonempty → (∀ v ∈ U, ∀ ε, (σ (v, ε)).1 ∈ U) → U = W

/-- The half-edges of `W` of the colour `j`. -/
def col (W : Finset (Fin N)) (j : V) : Finset (Fin N × Fin 2) := (halves W).filter fun x => c x.1 x.2 = j

theorem rmv_halves (W : Finset (Fin N)) (v : Fin N) : rmv (halves W) v = halves (W.erase v) := by
  ext ⟨w, ε⟩
  unfold halves
  simp only [mem_sdiff, mem_product, mem_univ, and_true, mem_erase, mem_insert, mem_singleton, Prod.mk.injEq]
  rcases fin2_cases ε with rfl | rfl <;> simp [and_comm]

theorem rmv_col (W : Finset (Fin N)) (v : Fin N) (j : V) : rmv (col c W j) v = col c (W.erase v) j := by
  unfold col
  rw [← rmv_halves]
  ext x
  simp only [mem_sdiff, mem_filter]
  tauto

variable {c}

theorem one_erase {W : Finset (Fin N)} {v : Fin N} (hv : v ∈ W) (hW : (W.erase v).Nonempty)
    {σ : Perm (Fin N × Fin 2)} (h : σ ∈ mOn (halves W)) (hl : σ (v, 0) ≠ (v, 1)) :
    (∀ U : Finset (Fin N), U ⊆ W → U.Nonempty → (∀ w ∈ U, ∀ ε, (σ (w, ε)).1 ∈ U) → U = W) ↔
    (∀ U : Finset (Fin N), U ⊆ W.erase v → U.Nonempty → (∀ w ∈ U, ∀ ε, (del σ (v, 0) (v, 1) (w, ε)).1 ∈ U) →
      U = W.erase v) := by
  have hinv := inv_of_mem h
  have v0 : ((v, 0) : Fin N × Fin 2) ∈ halves W := by simp [halves, hv]
  have v1 : ((v, 1) : Fin N × Fin 2) ∈ halves W := by simp [halves, hv]
  have hne : ((v, 0) : Fin N × Fin 2) ≠ (v, 1) := by simp
  have d0 := del_v h v0 v1 hne hl
  have d1 := del_u h v0 v1 hne hl
  have dz : ∀ z : Fin N × Fin 2, z.1 ≠ v → z ≠ σ (v, 0) → z ≠ σ (v, 1) → del σ (v, 0) (v, 1) z = σ z := by
    intro z hz e1 e2
    exact del_of h v0 v1 hne hl (fun e => hz (by rw [e])) (fun e => hz (by rw [e])) e1 e2
  have n0 : (σ (v, 0)).1 ≠ v := by
    intro e
    rcases fin2_cases (σ (v, 0)).2 with e' | e'
    · exact ne_of_mem h v0 (Prod.ext e e')
    · exact hl (Prod.ext e e')
  have n1 : (σ (v, 1)).1 ≠ v := by
    intro e
    rcases fin2_cases (σ (v, 1)).2 with e' | e'
    · have : σ (v, 1) = (v, 0) := Prod.ext e e'
      exact hl (by rw [← this, hinv])
    · exact ne_of_mem h v1 (Prod.ext e e')
  have back : ∀ z ε, (z : Fin N × Fin 2) = σ (v, ε) → σ z = (v, ε) := by rintro z ε rfl; exact hinv _
  -- a stable set of `σ` gives a stable set of the new matching
  have down : ∀ U : Finset (Fin N), U ⊆ W → U.Nonempty → (∀ w ∈ U, ∀ ε, (σ (w, ε)).1 ∈ U) →
      (U.erase v).Nonempty ∧ U.erase v ⊆ W.erase v ∧
        ∀ w ∈ U.erase v, ∀ ε, (del σ (v, 0) (v, 1) (w, ε)).1 ∈ U.erase v := by
    intro U hUW hUne hcl
    refine ⟨?_, erase_subset_erase _ hUW, fun w hw ε => ?_⟩
    · obtain ⟨w, hw⟩ := hUne
      by_cases e : w = v
      · subst e
        exact ⟨_, mem_erase.2 ⟨n0, hcl w hw 0⟩⟩
      · exact ⟨w, mem_erase.2 ⟨e, hw⟩⟩
    obtain ⟨a, b⟩ := mem_erase.1 hw
    by_cases hvU : v ∈ U
    · by_cases e1 : ((w, ε) : Fin N × Fin 2) = σ (v, 0)
      · rw [e1, d0]; exact mem_erase.2 ⟨n1, hcl v hvU 1⟩
      by_cases e2 : ((w, ε) : Fin N × Fin 2) = σ (v, 1)
      · rw [e2, d1]; exact mem_erase.2 ⟨n0, hcl v hvU 0⟩
      rw [dz _ a e1 e2]
      refine mem_erase.2 ⟨fun e => ?_, hcl w b ε⟩
      rcases fin2_cases (σ (w, ε)).2 with e' | e'
      · exact e1 (by rw [← (Prod.ext e e' : σ (w, ε) = (v, 0)), hinv])
      · exact e2 (by rw [← (Prod.ext e e' : σ (w, ε) = (v, 1)), hinv])
    · have a' : ∀ δ, ((w, ε) : Fin N × Fin 2) ≠ σ (v, δ) := by
        intro δ e
        have := hcl w b ε
        rw [back _ _ e] at this
        exact hvU this
      rw [dz _ a (a' 0) (a' 1)]
      refine mem_erase.2 ⟨fun e => hvU ?_, hcl w b ε⟩
      rw [← e]; exact hcl w b ε
  -- a stable set which contains all the other vertices contains `v`
  have full : ∀ U : Finset (Fin N), U ⊆ W → (∀ w ∈ U, ∀ ε, (σ (w, ε)).1 ∈ U) → U.erase v = W.erase v →
      U = W := by
    intro U hUW hcl e
    have h0 : (σ (v, 0)).1 ∈ U := by
      have : (σ (v, 0)).1 ∈ W := by
        have := mOn_apply_mem h v0
        simp only [halves, mem_product] at this
        exact this.1
      have : (σ (v, 0)).1 ∈ U.erase v := e ▸ mem_erase.2 ⟨n0, this⟩
      exact (mem_erase.1 this).2
    have hvU : v ∈ U := by
      have := hcl _ h0 (σ (v, 0)).2
      rwa [Prod.mk.eta, hinv] at this
    rw [← insert_erase hvU, e, insert_erase hv]
  constructor
  · intro H U hUW hUne hcl
    have hvU : v ∉ U := fun e => (mem_erase.1 (hUW e)).1 rfl
    by_cases h0 : (σ (v, 0)).1 ∈ U
    · have h1 : (σ (v, 1)).1 ∈ U := by
        have := hcl _ h0 (σ (v, 0)).2
        rwa [Prod.mk.eta, d0] at this
      have key := H (insert v U) (insert_subset hv (hUW.trans (erase_subset _ _))) (insert_nonempty _ _)
        fun w hw ε => by
          rcases mem_insert.1 hw with rfl | hw
          · rcases fin2_cases ε with rfl | rfl
            exacts [mem_insert_of_mem h0, mem_insert_of_mem h1]
          by_cases e1 : ((w, ε) : Fin N × Fin 2) = σ (v, 0)
          · rw [back _ _ e1]; exact mem_insert_self _ _
          by_cases e2 : ((w, ε) : Fin N × Fin 2) = σ (v, 1)
          · rw [back _ _ e2]; exact mem_insert_self _ _
          have := hcl w hw ε
          rw [dz _ (fun e => hvU (e ▸ hw)) e1 e2] at this
          exact mem_insert_of_mem this
      rw [← key, erase_insert hvU]
    · have h1 : (σ (v, 1)).1 ∉ U := by
        intro h1
        have := hcl _ h1 (σ (v, 1)).2
        rw [Prod.mk.eta, d1] at this
        exact h0 this
      have key := H U (hUW.trans (erase_subset _ _)) hUne fun w hw ε => by
        have := hcl w hw ε
        rwa [dz _ (fun e => hvU (e ▸ hw)) (fun e => h0 (by rw [← e]; exact hw))
          (fun e => h1 (by rw [← e]; exact hw))] at this
      exact absurd (key ▸ hv) hvU
  · intro H U hUW hUne hcl
    obtain ⟨a, b, d⟩ := down U hUW hUne hcl
    exact full U hUW hcl (H _ b a d)

/-- **Removal of a monochromatic vertex.** -/
theorem card_hcs_erase {W : Finset (Fin N)} {v : Fin N} (hv : v ∈ W) (hW : (W.erase v).Nonempty)
    (hmono : c v 1 = c v 0) :
    (hcs c W).card = ((col c W (c v 0)).card - 2) * (hcs c (W.erase v)).card := by
  have v0 : ((v, 0) : Fin N × Fin 2) ∈ halves W := by simp [halves, hv]
  have v1 : ((v, 1) : Fin N × Fin 2) ∈ halves W := by simp [halves, hv]
  have hne : ((v, 0) : Fin N × Fin 2) ≠ (v, 1) := by simp
  have hcard : (rmv (col c W (c v 0)) v).card = (col c W (c v 0)).card - 2 := by
    rw [card_sdiff_of_subset (by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [mem_filter.2 ⟨v0, rfl⟩, mem_filter.2 ⟨v1, hmono⟩]), card_pair hne]
  rw [← hcard, card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin N × Fin 2) => σ (v, 0))
    (t := rmv (col c W (c v 0)) v)]
  swap
  · intro σ hσ
    obtain ⟨hσ, hc, hone⟩ := mem_filter.1 (mem_coe.1 hσ)
    have hl : σ (v, 0) ≠ (v, 1) := by
      intro e
      have hinv := inv_of_mem hσ
      have e1 : σ (v, 1) = (v, 0) := by rw [← e, hinv]
      have := hone {v} (singleton_subset_iff.2 hv) (singleton_nonempty _) fun w hw ε => by
        rw [mem_singleton] at hw ⊢
        subst hw
        rcases fin2_cases ε with rfl | rfl
        · rw [e]
        · rw [e1]
      obtain ⟨u, hu⟩ := hW
      obtain ⟨huv, huW⟩ := mem_erase.1 hu
      rw [← this, mem_singleton] at huW
      exact huv huW
    rw [mem_coe, mem_sdiff, mem_insert, mem_singleton, not_or, col, mem_filter]
    exact ⟨⟨mOn_apply_mem hσ v0, hc _⟩, ne_of_mem hσ v0, hl⟩
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hxS, hx'⟩ := mem_sdiff.1 hx
  obtain ⟨hxS, hxc⟩ := mem_filter.1 hxS
  rw [mem_insert, mem_singleton, not_or] at hx'
  have hswap : ∀ p q : Fin N × Fin 2, c p.1 p.2 = c q.1 q.2 → ∀ z, c (swap p q z).1 (swap p q z).2 = c z.1 z.2 := by
    intro p q e z
    rw [swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, e]
    · rw [h2, e]
    · rfl
  refine card_bij' (fun σ _ => del σ (v, 0) (v, 1)) (fun τ _ => ins τ v x) (fun σ hσ => ?_) (fun τ hτ => ?_)
    (fun σ hσ => ?_) (fun τ hτ => ?_)
  · obtain ⟨hσ, hσx⟩ := mem_filter.1 hσ
    obtain ⟨hσ, hc, hone⟩ := mem_filter.1 hσ
    have hl : σ (v, 0) ≠ (v, 1) := by rw [hσx]; exact hx'.2
    have hm := del_mem hσ v0 v1 hne hl
    rw [show halves W \ {(v, 0), (v, 1)} = halves (W.erase v) from rmv_halves W v] at hm
    refine mem_filter.2 ⟨hm, fun z => ?_, (one_erase hv hW hσ hl).1 hone⟩
    have e1 : c (σ (v, 0)).1 (σ (v, 0)).2 = c (v, (1 : Fin 2)).1 (v, (1 : Fin 2)).2 := (hc _).trans hmono.symm
    unfold del
    rw [Perm.mul_apply, hswap (v, 0) (v, 1) hmono.symm, Perm.mul_apply, Perm.mul_apply, hswap _ _ e1, hc,
      hswap _ _ e1]
  · obtain ⟨hτ, hc, hone⟩ := mem_filter.1 hτ
    rw [← rmv_halves] at hτ
    obtain ⟨hρ, hρv⟩ := swap_mul_mem' hne v0 v1 hτ
    set ρ := swap ((v, 0) : Fin N × Fin 2) (v, 1) * τ with hρd
    have hinv := inv_of_mem hρ
    have hι : ∀ z, ins τ v x z = swap x (v, 1) (ρ (swap x (v, 1) z)) := fun z => rfl
    have hιmem : ins τ v x ∈ mOn (halves W) := by
      rw [mem_mOn]
      refine ⟨fun z => ?_, fun z => ?_⟩
      · rw [hι, hι, swap_apply_self, hinv, swap_apply_self]
      · rw [hι, Ne, swap_apply_eq_iff, ← Ne, (mem_mOn.1 hρ).2, swap_apply_def]
        split_ifs with h1 h2
        · rw [h1]; exact ⟨fun _ => hxS, fun _ => v1⟩
        · rw [h2]; exact ⟨fun _ => v1, fun _ => hxS⟩
        · rfl
    have hιv : ins τ v x (v, 0) = x := by
      rw [hι, swap_apply_of_ne_of_ne (Ne.symm hx'.1) hne, hρv, swap_apply_right]
    have hl : ins τ v x (v, 0) ≠ (v, 1) := by rw [hιv]; exact hx'.2
    have hdel : del (ins τ v x) (v, 0) (v, 1) = τ := by
      unfold del
      rw [hιv]
      ext1 z
      simp only [Perm.mul_apply, hι, swap_apply_self, hρd]
    have ex : c x.1 x.2 = c (v, (1 : Fin 2)).1 (v, (1 : Fin 2)).2 := hxc.trans hmono.symm
    refine mem_filter.2 ⟨mem_filter.2 ⟨hιmem, fun z => ?_, ?_⟩, hιv⟩
    · rw [hι, hswap _ _ ex, hρd, Perm.mul_apply, hswap (v, 0) (v, 1) hmono.symm, hc, hswap _ _ ex]
    · exact (one_erase hv hW hιmem hl).2 (by rw [hdel]; exact hone)
  · obtain ⟨_, hσx⟩ := mem_filter.1 hσ
    ext1 z
    unfold ins del
    rw [hσx]
    simp only [Perm.mul_apply, swap_apply_self]
  · have hτ' := (mem_filter.1 hτ).1
    rw [← rmv_halves] at hτ'
    obtain ⟨_, hρv⟩ := swap_mul_mem' hne v0 v1 hτ'
    have hιv : ins τ v x (v, 0) = x := by
      change swap x (v, 1) ((swap ((v, 0) : Fin N × Fin 2) (v, 1) * τ) (swap x (v, 1) (v, 0))) = x
      rw [swap_apply_of_ne_of_ne (Ne.symm hx'.1) hne, hρv, swap_apply_right]
    unfold del
    rw [hιv]
    ext1 z
    unfold ins
    simp only [Perm.mul_apply, swap_apply_self]

end erase

end

end HamiltonDecompositions.Row
