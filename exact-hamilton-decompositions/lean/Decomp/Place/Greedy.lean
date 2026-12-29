module

public import Decomp.Place.Load

@[expose] public section

/-!
# Spaced choices, and the exact number of the copies

Each demand can be satisfied outside of any small set; then all demands can be satisfied by sets which are far from each other.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset Realization

noncomputable section

/-- **Spaced choices.** `bl v` is the ball around `v`. -/
theorem greedy {ι E V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V] [Nonempty E] (verts : E → Finset V) (bl : V → Finset V) {b Λ : ℕ}
    (sym : ∀ u v, u ∈ bl v ↔ v ∈ bl u) (hΛ : ∀ v, #(bl v) ≤ Λ) (hb : ∀ e, #(verts e) ≤ b) (fam : ι → E → Prop)
    (h : ∀ i, ∀ Z : Finset V, #Z ≤ Fintype.card ι * (b * Λ) → ∃ e, fam i e ∧ Disjoint (verts e) Z) :
    ∃ f : ι → E, (∀ i, fam i (f i)) ∧ ∀ i j, i ≠ j → ∀ u ∈ verts (f i), ∀ v ∈ verts (f j), v ∉ bl u := by
  classical
  have key : ∀ S : Finset ι, ∃ f : ι → E, (∀ i ∈ S, fam i (f i)) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ u ∈ verts (f i), ∀ v ∈ verts (f j), v ∉ bl u := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary E, by simp, by simp⟩
    | insert i S hi ih =>
      obtain ⟨f, f1, f2⟩ := ih
      obtain ⟨e, e1, e2⟩ := h i (S.biUnion fun j => (verts (f j)).biUnion bl) (by
        refine (card_biUnion_le_card_mul _ _ (b * Λ) fun j _ => (card_biUnion_le_card_mul _ _ Λ fun v _ => hΛ v).trans (Nat.mul_le_mul_right _ (hb _))).trans ?_
        exact Nat.mul_le_mul_right _ (card_le_univ S))
      have far : ∀ j ∈ S, ∀ u ∈ verts e, ∀ v ∈ verts (f j), u ∉ bl v := fun j hj u hu v hv c =>
        disjoint_left.1 e2 hu (mem_biUnion.2 ⟨j, hj, mem_biUnion.2 ⟨v, hv, c⟩⟩)
      have ne : ∀ j ∈ S, j ≠ i := fun j hj c => hi (c ▸ hj)
      refine ⟨Function.update f i e, fun j hj => ?_, fun j hj k hk hjk u hu v hv => ?_⟩
      · rcases mem_insert.1 hj with rfl | hj
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (ne j hj)]; exact f1 j hj
      · rcases mem_insert.1 hj with rfl | hj' <;> rcases mem_insert.1 hk with rfl | hk'
        · exact absurd rfl hjk
        · rw [Function.update_self] at hu; rw [Function.update_of_ne (ne k hk')] at hv
          exact fun c => far k hk' u hu v hv ((sym _ _).1 c)
        · rw [Function.update_self] at hv; rw [Function.update_of_ne (ne j hj')] at hu
          exact far j hj' v hv u hu
        · rw [Function.update_of_ne (ne j hj')] at hu; rw [Function.update_of_ne (ne k hk')] at hv
          exact f2 j hj' k hk' hjk u hu v hv
  obtain ⟨f, f1, f2⟩ := key univ
  exact ⟨f, fun i => f1 i (mem_univ i), fun i j => f2 i (mem_univ i) j (mem_univ j)⟩

/-- Among many disjoint sets, one avoids a small set. -/
lemma exists_disjoint {E V : Type} [DecidableEq V] (K : Finset E) (verts : E → Finset V) (hK : ∀ e ∈ K, ∀ f ∈ K, ∀ v, v ∈ verts e → v ∈ verts f → e = f)
    (Z : Finset V) (hZ : #Z < #K) : ∃ e ∈ K, Disjoint (verts e) Z := by
  classical
  by_contra c
  push Not at c
  refine absurd (card_le_card_of_forall_subsingleton (fun e v => v ∈ verts e) (s := K) (t := Z) (fun e he => ?_) fun v _ e he f hf => ?_) (not_le.2 hZ)
  · obtain ⟨v, v1, v2⟩ := not_disjoint_iff.1 (c e he)
    exact ⟨v, v2, v1⟩
  · exact hK e he.1 f hf.1 v he.2 hf.2

variable {V σ B : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B] [Nonempty B]
  {ν : (B → V) → ℝ} {R : Plan σ B} {pt : V → σ}

/-- The vertices of a candidate. -/
abbrev vts (e : Cnd R ν) : Finset V := univ.image e.2.1

/-- A family of disjoint candidates. -/
def Pack (K : Finset (Cnd R ν)) : Prop := ∀ e ∈ K, ∀ f ∈ K, ∀ v, v ∈ vts e → v ∈ vts f → e = f

/-- The candidates of a type. -/
def ofTy (K : Finset (Cnd R ν)) (t : R.Ty) : Finset (Cnd R ν) := K.filter fun e => e.1 = t

/-- The vertices of a family. -/
def occ (K : Finset (Cnd R ν)) : Finset V := K.biUnion vts

lemma occ_card (K : Finset (Cnd R ν)) : #(occ K) ≤ #K * Fintype.card B := card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le

/-- **The exact number of the copies.** Few copies are deleted or added, and these copies are far from each other. `dev` bounds the total deviation. -/
theorem retouch_copies (bl : V → Finset V) {Λ dev : ℕ} (sym : ∀ u v, u ∈ bl v ↔ v ∈ bl u) (hΛ : ∀ v, #(bl v) ≤ Λ) (self : ∀ v, v ∈ bl v)
    (K : Finset (Cnd R ν)) (hK : Pack K) (hdev : ∑ t, ((#(ofTy K t) - R.qT t) + (R.qT t - #(ofTy K t))) ≤ dev)
    (big : ∀ t, dev * (Fintype.card B * Λ) < R.qT t)
    (add : ∀ Z : Finset V, #Z ≤ dev * (Fintype.card B * Λ) + #K * Fintype.card B → ∃ φ, ν φ ≠ 0 ∧ Disjoint (univ.image φ) Z) :
    ∃ Rem Add : Finset (Cnd R ν), Rem ⊆ K ∧ (∀ e ∈ Add, Disjoint (vts e) (occ K)) ∧ Pack ((K \ Rem) ∪ Add) ∧
      (∀ t, #(ofTy ((K \ Rem) ∪ Add) t) = R.qT t) ∧ #(Rem ∪ Add) ≤ dev ∧
      ∀ e ∈ Rem ∪ Add, ∀ f ∈ Rem ∪ Add, e ≠ f → ∀ u ∈ vts e, ∀ v ∈ vts f, v ∉ bl u := by
  classical
  set ι := (Σ t : R.Ty, Fin (#(ofTy K t) - R.qT t)) ⊕ (Σ t : R.Ty, Fin (R.qT t - #(ofTy K t))) with hι
  have cι : Fintype.card ι ≤ dev := by
    refine le_trans (le_of_eq ?_) hdev
    simp only [hι, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_add_distrib]
  rcases isEmpty_or_nonempty (Cnd R ν) with hE | hE
  · -- no candidate: there is no type
    have noT : IsEmpty R.Ty := ⟨fun t => by
      obtain ⟨φ, hφ, -⟩ := add ∅ (by simp)
      exact hE.elim (t, ⟨φ, hφ⟩)⟩
    exact ⟨∅, ∅, by simp, by simp, fun e => hE.elim e, fun t => noT.elim t, by simp, fun e => hE.elim e⟩
  set fam : ι → Cnd R ν → Prop := fun i e => Sum.elim (fun z : Σ t : R.Ty, Fin (#(ofTy K t) - R.qT t) => e ∈ ofTy K z.1)
    (fun z : Σ t : R.Ty, Fin (R.qT t - #(ofTy K t)) => e.1 = z.1 ∧ Disjoint (vts e) (occ K)) i with hfam
  obtain ⟨f, f1, f2⟩ := greedy (ι := ι) (vts : Cnd R ν → Finset V) bl sym hΛ (fun e => card_image_le) fam (by
    intro i Z hZ
    have hZ' : #Z ≤ dev * (Fintype.card B * Λ) := hZ.trans (Nat.mul_le_mul_right _ cι)
    rcases i with ⟨t, i⟩ | ⟨t, i⟩
    · obtain ⟨e, he, hd⟩ := exists_disjoint (ofTy K t) vts (fun e he f hf => hK e (mem_filter.1 he).1 f (mem_filter.1 hf).1) Z (by
        have := i.2; have := big t; omega)
      exact ⟨e, he, hd⟩
    · obtain ⟨φ, hφ, hd⟩ := add (Z ∪ occ K) ((card_union_le _ _).trans (Nat.add_le_add hZ' (occ_card K)))
      rw [disjoint_union_right] at hd
      exact ⟨(t, ⟨φ, hφ⟩), ⟨rfl, hd.2⟩, hd.1⟩)
  have ne : ∀ e : Cnd R ν, (vts e).Nonempty := fun e => univ_nonempty.image _
  have inj : Function.Injective f := by
    intro i j hij
    by_contra c
    obtain ⟨v, hv⟩ := ne (f i)
    exact f2 i j c v hv v (hij ▸ hv) (self v)
  set Rem : Finset (Cnd R ν) := (univ : Finset (Σ t : R.Ty, Fin (#(ofTy K t) - R.qT t))).image fun z => f (.inl z) with hRem
  set Add : Finset (Cnd R ν) := (univ : Finset (Σ t : R.Ty, Fin (R.qT t - #(ofTy K t)))).image fun z => f (.inr z) with hAdd
  have mR : ∀ e ∈ Rem, ∃ z, f (.inl z) = e := fun e he => by obtain ⟨z, -, h⟩ := mem_image.1 he; exact ⟨z, h⟩
  have mA : ∀ e ∈ Add, ∃ z, f (.inr z) = e := fun e he => by obtain ⟨z, -, h⟩ := mem_image.1 he; exact ⟨z, h⟩
  have mRA : ∀ e ∈ Rem ∪ Add, ∃ i, f i = e := fun e he => by
    rcases mem_union.1 he with h | h
    · obtain ⟨z, h⟩ := mR e h; exact ⟨_, h⟩
    · obtain ⟨z, h⟩ := mA e h; exact ⟨_, h⟩
  have subR : Rem ⊆ K := fun e he => by obtain ⟨z, rfl⟩ := mR e he; exact (mem_filter.1 (f1 (.inl z))).1
  have dA : ∀ e ∈ Add, Disjoint (vts e) (occ K) := fun e he => by obtain ⟨z, rfl⟩ := mA e he; exact (f1 (.inr z)).2
  have far : ∀ e ∈ Rem ∪ Add, ∀ g ∈ Rem ∪ Add, e ≠ g → ∀ u ∈ vts e, ∀ v ∈ vts g, v ∉ bl u := by
    intro e he g hg heg
    obtain ⟨i, rfl⟩ := mRA e he
    obtain ⟨j, rfl⟩ := mRA g hg
    exact f2 i j fun c => heg (by rw [c])
  have AK : ∀ e ∈ Add, e ∉ K := fun e he c => by
    obtain ⟨v, hv⟩ := ne e
    exact disjoint_left.1 (dA e he) hv (mem_biUnion.2 ⟨e, c, hv⟩)
  refine ⟨Rem, Add, subR, dA, ?_, fun t => ?_, ?_, far⟩
  · intro e he g hg v hv hv'
    rcases mem_union.1 he with h | h <;> rcases mem_union.1 hg with h' | h'
    · exact hK e (mem_sdiff.1 h).1 g (mem_sdiff.1 h').1 v hv hv'
    · exact absurd (mem_biUnion.2 ⟨e, (mem_sdiff.1 h).1, hv⟩) (disjoint_left.1 (dA g h') hv')
    · exact absurd (mem_biUnion.2 ⟨g, (mem_sdiff.1 h').1, hv'⟩) (disjoint_left.1 (dA e h) hv)
    · by_contra c
      exact far e (mem_union_right _ h) g (mem_union_right _ h') c v hv v hv' (self v)
  · have cR : #(ofTy Rem t) = #(ofTy K t) - R.qT t := by
      have : ofTy Rem t = (univ : Finset (Fin (#(ofTy K t) - R.qT t))).image fun i => f (.inl ⟨t, i⟩) := by
        ext e
        simp only [ofTy, mem_filter, mem_image]
        constructor
        · rintro ⟨he, het⟩
          obtain ⟨⟨t', i⟩, rfl⟩ := mR e he
          have h1 : (f (.inl ⟨t', i⟩)).1 = t' := (mem_filter.1 (f1 (.inl ⟨t', i⟩))).2
          have h2 : t' = t := h1.symm.trans het
          subst h2
          exact ⟨i, mem_univ _, rfl⟩
        · rintro ⟨i, -, rfl⟩
          exact ⟨mem_image.2 ⟨⟨t, i⟩, mem_univ _, rfl⟩, (mem_filter.1 (f1 (.inl ⟨t, i⟩))).2⟩
      rw [this, card_image_of_injective _ fun i j h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj (inj h))).2, card_univ, Fintype.card_fin]
    have cA : #(ofTy Add t) = R.qT t - #(ofTy K t) := by
      have : ofTy Add t = (univ : Finset (Fin (R.qT t - #(ofTy K t)))).image fun i => f (.inr ⟨t, i⟩) := by
        ext e
        simp only [ofTy, mem_filter, mem_image]
        constructor
        · rintro ⟨he, het⟩
          obtain ⟨⟨t', i⟩, rfl⟩ := mA e he
          have h1 : (f (.inr ⟨t', i⟩)).1 = t' := (f1 (.inr ⟨t', i⟩)).1
          have h2 : t' = t := h1.symm.trans het
          subst h2
          exact ⟨i, mem_univ _, rfl⟩
        · rintro ⟨i, -, rfl⟩
          exact ⟨mem_image.2 ⟨⟨t, i⟩, mem_univ _, rfl⟩, (f1 (.inr ⟨t, i⟩)).1⟩
      rw [this, card_image_of_injective _ fun i j h => eq_of_heq (Sigma.mk.inj (Sum.inr.inj (inj h))).2, card_univ, Fintype.card_fin]
    have e1 : ofTy ((K \ Rem) ∪ Add) t = (ofTy K t \ ofTy Rem t) ∪ ofTy Add t := by
      ext e; simp only [ofTy, mem_filter, mem_union, mem_sdiff]; tauto
    have s1 : ofTy Rem t ⊆ ofTy K t := filter_subset_filter _ subR
    rw [e1, card_union_of_disjoint, card_sdiff_of_subset s1, cR, cA]
    · omega
    · refine disjoint_left.2 fun e he he' => AK e (mem_filter.1 he').1 (mem_filter.1 (mem_sdiff.1 he).1).1
  · refine le_trans ?_ cι
    rw [← card_univ (α := ι)]
    refine (card_le_card (t := (univ : Finset ι).image f) fun e he => ?_).trans card_image_le
    obtain ⟨i, h⟩ := mRA e he
    exact mem_image.2 ⟨i, mem_univ _, h⟩

end

end Decomp.Place
