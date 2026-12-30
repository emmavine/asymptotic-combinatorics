module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-! Boundary growth for aperiodic sumsets in a finite abelian group. -/

namespace PositivePermanents.Blocks

open Finset
open scoped Classical Pointwise

noncomputable section

variable {G : Type} [AddCommGroup G] {A T P : Finset G}

/-- A translation into the set is already a period, by finiteness. -/
def periods (A : Finset G) : AddSubgroup G where
  carrier := {u | ∀ a ∈ A, a + u ∈ A}
  zero_mem' := by intro a ha; simpa using ha
  add_mem' := by
    intro x y hx hy a ha
    rw [← add_assoc]
    exact hy _ (hx a ha)
  neg_mem' := by
    intro x hx a ha
    have h : A + {x} ⊆ A := by
      intro b hb
      obtain ⟨c,hc,z,hz,rfl⟩ := mem_add.mp hb
      rw [mem_singleton.mp hz]
      exact hx c hc
    have he := eq_of_subset_of_card_le h (card_add_singleton A x).ge
    obtain ⟨c,hc,z,hz,hcz⟩ := mem_add.mp (he.symm ▸ ha : a ∈ A + {x})
    rw [← hcz,mem_singleton.mp hz,add_neg_cancel_right]
    exact hc

theorem mem_periods {x : G} : x ∈ periods A ↔ ∀ a ∈ A, a + x ∈ A := Iff.rfl

def Aperiodic (A : Finset G) : Prop := ∀ u ∈ periods A, u = 0

theorem Aperiodic.shift (ha : Aperiodic A) (z : G) : Aperiodic (A + {z}) := by
  intro u hu
  apply ha
  intro a ha'
  obtain ⟨b,hb,c,hc,h⟩ := mem_add.mp (mem_periods.mp hu (a+z)
    (add_mem_add ha' (mem_singleton_self _)))
  rw [mem_singleton.mp hc,add_right_comm a] at h
  exact add_right_cancel h ▸ hb

namespace Growth

def boundary (T P : Finset G) := (P + T).card - P.card

def Good (U T P : Finset G) : Prop :=
  P ⊆ U ∧ P.Nonempty ∧ (P + T).card < U.card

structure Atom (U T P : Finset G) : Prop where
  good : Good U T P
  minimal : ∀ X, Good U T X → boundary T P ≤ boundary T X
  smallest : ∀ X, Good U T X → boundary T X ≤ boundary T P → P.card ≤ X.card

variable {U : Finset G}

theorem atom_exists (h : Good U T A) : ∃ P, Atom U T P := by
  let V := U.powerset.filter (Good U T)
  have he (X : Finset G) : X ∈ V ↔ Good U T X := by
    unfold V
    rw [mem_filter,mem_powerset]
    exact and_iff_right_of_imp fun h => h.1
  obtain ⟨P,hP,hp⟩ := exists_min_image V (boundary T) ⟨A,(he _).mpr h⟩
  let W := V.filter (fun X => boundary T X ≤ boundary T P)
  obtain ⟨R,hR,hr⟩ := exists_min_image W card ⟨P,mem_filter.mpr ⟨hP,le_rfl⟩⟩
  obtain ⟨hv,hl⟩ := mem_filter.mp hR
  refine ⟨R,(he _).mp hv,fun X hx => hl.trans (hp X ((he _).mpr hx)),?_⟩
  intro X hx h'
  exact hr X (mem_filter.mpr ⟨(he _).mpr hx,h'.trans hl⟩)

theorem subset_sum (h : (0 : G) ∈ T) : P ⊆ P + T := by
  intro p hp
  simpa only [add_zero] using add_mem_add hp h

theorem boundary_eq (ht : T.Nonempty) (P : Finset G) :
    (P+T).card = P.card + boundary T P :=
  (Nat.add_sub_of_le (card_le_card_add_right ht)).symm

variable [Fintype G] {H : AddSubgroup G}

def elems (H : AddSubgroup G) : Finset G := univ.filter (· ∈ H)

@[simp] theorem mem_elems {x : G} : x ∈ elems H ↔ x ∈ H := by simp [elems]

theorem plus_closed (hp : P ⊆ elems H) (ht : T ⊆ elems H) : P + T ⊆ elems H := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  exact mem_elems.mpr (H.add_mem (mem_elems.mp (hp hx)) (mem_elems.mp (ht hy)))

theorem neg_closed (hp : P ⊆ elems H) : -P ⊆ elems H := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_neg.mp hz
  exact mem_elems.mpr (H.neg_mem (mem_elems.mp (hp hx)))

theorem Atom.size (ha : Atom (elems H) T P) (ht : T ⊆ elems H) (ht' : T.Nonempty) :
    2 * P.card + boundary T P ≤ (elems H).card := by
  obtain ⟨hp,hn,hc⟩ := ha.good
  let R := -(elems H \ (P + T))
  have hr : R.card = (elems H).card - (P+T).card := by
    unfold R
    rw [card_neg,card_sdiff_of_subset (plus_closed hp ht)]
  have hs : R + T ⊆ elems H \ (-P) := by
    intro z hz
    refine mem_sdiff.mpr ⟨plus_closed (neg_closed sdiff_subset) ht hz,?_⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_neg.mp hx
    intro h
    obtain ⟨p,hp',he⟩ := mem_neg.mp h
    have hb' : p + y = b := by
      rw [← neg_inj,neg_add,he,add_neg_cancel_right]
    exact (mem_sdiff.mp hb).2 (hb' ▸ add_mem_add hp' hy)
  have hs' := card_le_card hs
  rw [card_sdiff_of_subset (neg_closed hp),card_neg] at hs'
  have hn' := card_pos.mpr hn
  have hg : Good (elems H) T R :=
    ⟨neg_closed sdiff_subset,card_pos.mp (by omega),by omega⟩
  have he := boundary_eq ht' P
  have hf := boundary_eq ht' R
  have hi := ha.smallest R hg (by omega)
  omega

theorem Atom.rigid (ha : Atom U T P) (ht : T.Nonempty)
    (hs : 2 * P.card + boundary T P ≤ U.card)
    (hA : A ⊆ U) (hc : A.card = P.card) (he : (A+T).card = (P+T).card)
    (hi : (P ∩ A).Nonempty) : P = A := by
  obtain ⟨hp,_,hg⟩ := ha.good
  have hI : Good U T (P ∩ A) :=
    ⟨inter_subset_left.trans hp,hi,
      (card_le_card (add_subset_add_right inter_subset_left)).trans_lt hg⟩
  have hk := ha.minimal _ hI
  have hsub := card_le_card (inter_add_subset (s₁:=P) (s₂:=A) (t:=T))
  have hu := card_union_add_card_inter (P+T) (A+T)
  rw [← union_add] at hu
  have hv := card_union_add_card_inter P A
  have hn := card_pos.mpr hi
  have hp' := boundary_eq ht P
  have hi' := boundary_eq ht (P ∩ A)
  have hv' := boundary_eq ht (P ∪ A)
  have hV : Good U T (P ∪ A) := ⟨union_subset hp hA,ha.good.2.1.mono subset_union_left,by omega⟩
  have hl := ha.minimal _ hV
  have hle := ha.smallest _ hI (by omega)
  exact (eq_of_subset_of_card_le inter_subset_left hle).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

theorem atom_lower (ha : Atom (elems (AddSubgroup.closure (↑T : Set G))) T P)
    (ht : 0 ∈ T) : T.card ≤ 2 * boundary T P := by
  let H := AddSubgroup.closure (↑T : Set G)
  have he : T ⊆ elems H := fun _ h => mem_elems.mpr (AddSubgroup.subset_closure h)
  have hn : T.Nonempty := ⟨0,ht⟩
  have hp : Good (elems H) T P := ha.good
  have hs := ha.size he hn
  obtain ⟨t,ht',htp⟩ : ∃ t ∈ T, P ≠ P + {t} := by
    by_contra! h
    have hu : H ≤ periods P := (AddSubgroup.closure_le _).mpr (by
      intro t ht' p hp'
      exact (h t ht').symm ▸ add_mem_add hp' (mem_singleton_self t))
    obtain ⟨p,hp'⟩ := hp.2.1
    have hsub : elems H ⊆ P := by
      intro z hz
      have hh := hu (H.sub_mem (mem_elems.mp hz) (mem_elems.mp (hp.1 hp')))
      simpa using mem_periods.mp hh p hp'
    exact (not_lt_of_ge ((card_le_card hsub).trans (card_le_card_add_right hn))) hp.2.2
  have ht'' : ({t} : Finset G) ⊆ T := singleton_subset_iff.mpr ht'
  have hc : ((P + {t}) + T).card = (P+T).card := by
    rw [add_right_comm,card_add_singleton]
  have hi : P ∩ (P + {t}) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hi'
    exact htp (ha.rigid hn hs (plus_closed hp.1 (ht''.trans he)) (card_add_singleton _ _) hc hi')
  have hu := card_union_add_card_inter P (P + {t})
  rw [hi,card_empty,card_add_singleton] at hu
  have hv := card_le_card (union_subset (subset_sum (P:=P) ht) (add_subset_add_left ht''))
  have hw := card_le_card_add_left (t:=T) hp.2.1
  have hb := boundary_eq hn P
  omega

theorem normalized (ha : Aperiodic (A + T)) (ht : 0 ∈ T) (hc : 1 < T.card) :
    T.card ≤ 2 * boundary T A := by
  let H := AddSubgroup.closure (↑T : Set G)
  have he : T ⊆ elems H := fun _ h => mem_elems.mpr (AddSubgroup.subset_closure h)
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ T, w ≠ 0 := by
    by_contra! h
    have hsub : T ⊆ {0} := fun x hx => mem_singleton.mpr (h x hx)
    exact (not_lt_of_ge ((card_le_card hsub).trans_eq (card_singleton _))) hc
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ A + T, z + w ∉ A + T := by
    by_contra! h
    exact hw' (ha w h)
  obtain ⟨a,ha',t,ht',rfl⟩ := mem_add.mp hz
  let X := (elems H).filter (fun x => a + x ∈ A)
  have hx : X ⊆ elems H := filter_subset _ _
  have hx' : X.Nonempty := ⟨0,mem_filter.mpr ⟨mem_elems.mpr H.zero_mem,by simpa using ha'⟩⟩
  have hadd {y : G} (hy : y ∈ X + T) : a + y ∈ A + T := by
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_add.mp hy
    rw [← add_assoc]
    exact add_mem_add (mem_filter.mp hx).2 ht
  have hg : Good (elems H) T X := by
    refine ⟨hx,hx',?_⟩
    by_contra! h
    have hu := eq_of_subset_of_card_le (plus_closed hx he) h
    have hh : t + w ∈ X + T := by
      rw [hu]
      exact mem_elems.mpr (H.add_mem (mem_elems.mp (he ht')) (mem_elems.mp (he hw)))
    exact hz' (by rw [add_assoc]; exact hadd hh)
  have hb : ((X + T) \ X).card ≤ ((A+T) \ A).card := by
    apply card_le_card_of_injOn (fun x => a + x) _ (add_right_injective a).injOn
    intro x h
    obtain ⟨hx',hx''⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨hadd hx',fun h' => hx'' (mem_filter.mpr ⟨plus_closed hx he hx',h'⟩)⟩
  rw [card_sdiff_of_subset (subset_sum ht),card_sdiff_of_subset (subset_sum ht)] at hb
  obtain ⟨P,hP⟩ := atom_exists hg
  exact (atom_lower hP ht).trans (Nat.mul_le_mul_left _ ((hP.minimal X hg).trans hb))

end Growth

/-- Adding a flexible factor costs at least half the size of that factor. -/
theorem sumset_growth [Fintype G] (ha : Aperiodic (A+T)) (ht : T.Nonempty) :
    2*A.card + (if 1 < T.card then T.card else 0) ≤ 2*(A+T).card := by
  have h := card_le_card_add_right (s:=A) ht
  split
  · rename_i hc
    obtain ⟨t,ht⟩ := ht
    have hn : (0 : G) ∈ T + {-t} := by
      simpa only [add_neg_cancel] using add_mem_add ht (mem_singleton_self (-t))
    have hh := ha.shift (-t)
    rw [add_assoc] at hh
    have he := Growth.normalized hh hn (by rwa [card_add_singleton])
    rw [Growth.boundary,← add_assoc,card_add_singleton,card_add_singleton] at he
    omega
  omega

end

end PositivePermanents.Blocks
