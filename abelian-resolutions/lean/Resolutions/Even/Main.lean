module

public import Resolutions.Even.Cover
public import Resolutions.Final.Main

/-!
# The lines of `PG(2d, 2)` (`StepEven`, section 8.4)
-/

@[expose] public section

namespace Resolutions.EvenP

open Finset
open scoped Classical

section Col
variable {α : Type} [Fintype α] [DecidableEq α]
variable {E : Finset (Finset α)} {q : ℕ}

abbrev Num (E : Finset (Finset α)) (q : ℕ) :=
  Σ P : {P // IsColouring E P ∧ P.card = q}, (Fin q ≃ {C // C ∈ P.1})

theorem card_num (E : Finset (Finset α)) (q : ℕ) : Nat.card (Num E q) = numColourings E q * q.factorial := by
  unfold numColourings Num
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  have each : ∀ P : {P // IsColouring E P ∧ P.card = q}, Fintype.card (Fin q ≃ {C // C ∈ P.1}) = q.factorial := by
    intro P
    have c : Fintype.card {C // C ∈ P.1} = q := by rw [Fintype.card_coe]; exact P.2.2
    have e : Fin q ≃ {C // C ∈ P.1} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, c])
    rw [Fintype.card_equiv e, Fintype.card_fin]
  rw [sum_congr rfl fun P _ => each P, sum_const, card_univ, smul_eq_mul]

theorem get (x : Num E q) (t : {e // e ∈ E}) : ∃ C, C ∈ x.1.1 ∧ t.1 ∈ C := (x.1.2.1.2 t.1 t.2).exists

noncomputable def gg (x : Num E q) (t : {e // e ∈ E}) : Fin q :=
  x.2.symm ⟨(get x t).choose, (get x t).choose_spec.1⟩

theorem mem_iff (x : Num E q) (i : Fin q) (t : Finset α) : t ∈ (x.2 i).1 ↔ ∃ h : t ∈ E, gg x ⟨t, h⟩ = i := by
  constructor
  · intro h
    have tE := (x.1.2.1.1 _ (x.2 i).2).2.1 h
    refine ⟨tE, ?_⟩
    unfold gg
    rw [Equiv.symm_apply_eq]
    have s := (get x ⟨t, tE⟩).choose_spec
    exact Subtype.ext ((x.1.2.1.2 t tE).unique s ⟨(x.2 i).2, h⟩)
  · rintro ⟨tE, h⟩
    unfold gg at h
    rw [Equiv.symm_apply_eq] at h
    have s := (get x ⟨t, tE⟩).choose_spec.2
    have v := congrArg Subtype.val h
    change (get x ⟨t, tE⟩).choose = _ at v
    exact v ▸ s

theorem gg_inj : Function.Injective (gg (E := E) (q := q)) := by
  intro x y h
  have same : ∀ i, (x.2 i).1 = (y.2 i).1 := fun i => by
    ext t
    rw [mem_iff, mem_iff, h]
  obtain ⟨P, e⟩ := x
  obtain ⟨R, e'⟩ := y
  have PR : P = R := by
    refine Subtype.ext (Finset.ext fun A => ⟨fun hA => ?_, fun hA => ?_⟩)
    · have := same (e.symm ⟨A, hA⟩)
      change (e _).1 = (e' _).1 at this
      rw [Equiv.apply_symm_apply] at this
      change A = _ at this
      rw [this]; exact (e' _).2
    · have := same (e'.symm ⟨A, hA⟩)
      change (e _).1 = (e' _).1 at this
      rw [Equiv.apply_symm_apply] at this
      change _ = A at this
      rw [← this]; exact (e _).2
  subst PR
  have : e = e' := Equiv.ext fun i => Subtype.ext (same i)
  rw [this]

theorem families_le (S : Fin q → Finset α) (ne : ∀ i, (S i).Nonempty) :
    numFamilies E S ≤ numColourings E q * q.factorial := by
  rw [← card_num]
  have key : ∀ f : {f // IsFamily E S f}, ∃ x : Num E q, gg x = f.1 := by
    rintro ⟨f, hf⟩
    have nonempty : ∀ i, ∃ t : {e // e ∈ E}, f t = i := fun i => by
      obtain ⟨v, hv⟩ := ne i
      obtain ⟨t, h, -⟩ := (hf i v).1 hv
      exact ⟨t, h.1⟩
    set cl : Fin q → Finset (Finset α) := FinalP.cls f with hcl
    have inj : Function.Injective cl := by
      intro i j h
      obtain ⟨t, a⟩ := nonempty i
      have : t.1 ∈ cl j := h ▸ FinalP.mem_cls.2 ⟨t.2, a⟩
      obtain ⟨_, b⟩ := FinalP.mem_cls.1 this
      exact a.symm.trans b
    have col : IsColouring E (univ.image cl) := by
      refine ⟨fun A hA => ?_, fun t ht => ?_⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hA
        refine ⟨?_, fun t ht => (FinalP.mem_cls.1 ht).1, fun t ht t' ht' d => ?_⟩
        · obtain ⟨t, a⟩ := nonempty i
          exact ⟨t.1, FinalP.mem_cls.2 ⟨t.2, a⟩⟩
        obtain ⟨tE, a⟩ := FinalP.mem_cls.1 ht
        obtain ⟨tE', a'⟩ := FinalP.mem_cls.1 ht'
        refine disjoint_left.2 fun v b b' => d ?_
        by_cases m : v ∈ S i
        · exact congrArg Subtype.val (((hf i v).1 m).unique (y₁ := ⟨t, tE⟩) (y₂ := ⟨t', tE'⟩) ⟨a, b⟩ ⟨a', b'⟩)
        · exact absurd b ((hf i v).2 m ⟨t, tE⟩ a)
      · refine ⟨cl (f ⟨t, ht⟩), ⟨mem_image_of_mem _ (mem_univ _), FinalP.mem_cls.2 ⟨ht, rfl⟩⟩, fun A hA => ?_⟩
        obtain ⟨i, -, rfl⟩ := mem_image.1 hA.1
        obtain ⟨_, b⟩ := FinalP.mem_cls.1 hA.2
        rw [← b]
    have cq : (univ.image cl).card = q := by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    set e0 : Fin q → {A // A ∈ univ.image cl} := fun i => ⟨cl i, mem_image_of_mem _ (mem_univ i)⟩ with he0
    have bij : Function.Bijective e0 := by
      refine ⟨fun i j h => inj (congrArg Subtype.val h), ?_⟩
      rintro ⟨A, hA⟩
      obtain ⟨i, -, a⟩ := mem_image.1 hA
      exact ⟨i, Subtype.ext a⟩
    refine ⟨⟨⟨_, col, cq⟩, Equiv.ofBijective e0 bij⟩, funext fun t => ?_⟩
    have h : t.1 ∈ ((Equiv.ofBijective e0 bij) (f t)).1 := FinalP.mem_cls.2 ⟨t.2, rfl⟩
    obtain ⟨_, a⟩ := (mem_iff ⟨⟨_, col, cq⟩, Equiv.ofBijective e0 bij⟩ (f t) t.1).1 h
    exact a
  choose g hg using key
  refine Nat.card_le_card_of_injective g fun a b h => Subtype.ext ?_
  rw [← hg a, ← hg b, h]

theorem colourings_le [AddCommGroup α] {K D : ℕ} {V : Finset α} (hd : ∀ v ∈ V, deg E v = D) (qD : q ≤ D + K) :
    numColourings E q * q.factorial ≤ Nat.card {f : {e // e ∈ E} → Fin q // IsPacking K V E f} := by
  rw [← card_num]
  have pack : ∀ x : Num E q, IsPacking K V E (gg x) := by
    intro x
    have disj : ∀ t t' : {e // e ∈ E}, t ≠ t' → gg x t = gg x t' → Disjoint t.1 t'.1 := by
      intro t t' ne h
      have a : t.1 ∈ (x.2 (gg x t)).1 := (mem_iff _ _ _).2 ⟨t.2, rfl⟩
      have b : t'.1 ∈ (x.2 (gg x t)).1 := (mem_iff _ _ _).2 ⟨t'.2, h.symm⟩
      exact (x.1.2.1.1 _ (x.2 _).2).2.2 _ a _ b fun c => ne (Subtype.ext c)
    refine ⟨disj, fun v hv => ?_⟩
    set T : Finset {e // e ∈ E} := univ.filter fun t => v ∈ t.1 with hT
    have cT : T.card = D := by
      rw [← hd v hv]
      unfold Resolutions.deg
      refine card_bij (fun t _ => t.1) (fun t ht => mem_filter.2 ⟨t.2, (mem_filter.1 ht).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) fun t ht => ?_
      obtain ⟨a, b⟩ := mem_filter.1 ht
      exact ⟨⟨t, a⟩, mem_filter.2 ⟨mem_univ _, b⟩, rfl⟩
    have cI : (T.image (gg x)).card = D := by
      rw [card_image_of_injOn, cT]
      intro t ht t' ht' h
      by_contra ne
      exact disjoint_left.1 (disj t t' ne h) (mem_filter.1 (mem_coe.1 ht)).2 (mem_filter.1 (mem_coe.1 ht')).2
    have sub : (univ.filter fun i => ∀ t, gg x t = i → v ∉ t.1) ⊆ univ \ T.image (gg x) := by
      intro i hi
      refine mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩
      obtain ⟨t, ht, a⟩ := mem_image.1 h
      exact (mem_filter.1 hi).2 t a (mem_filter.1 ht).2
    have h := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, cI] at h
    refine le_trans (le_of_eq ?_) (h.trans (by omega))
    congr
  exact Nat.card_le_card_of_injective (fun x => ⟨gg x, pack x⟩) fun a b h =>
    gg_inj (congrArg (fun z : {f // IsPacking K V E f} => z.1) h)

end Col

/-- At least `D + 3` classes are necessary. -/
theorem many_classes {W : Type} [AddCommGroup W] [DecidableEq W] {V : Finset W} {E : Finset (Finset W)} {D : ℕ}
    (hN : V.card = 2 * D + 1) (N3 : (2 * D + 1) % 3 = 1) (D3 : 3 ≤ D) (z : (0 : W) ∉ V) (sV : ∑ v ∈ V, v = 0)
    (trip : ∀ t ∈ E, t ⊆ V ∧ t.card = 3 ∧ ∑ x ∈ t, x = 0) (cE : E.card * 3 = V.card * D)
    {P : Finset (Finset (Finset W))} (hP : IsColouring E P) : D + 3 ≤ P.card := by
  have small : ∀ C ∈ P, C.card * 3 + 4 ≤ V.card := by
    intro C hC
    obtain ⟨-, sub, disj⟩ := hP.1 C hC
    have d : (C : Set (Finset W)).PairwiseDisjoint id := fun t ht t' ht' ne => disj t ht t' ht' ne
    set cov := C.biUnion id with hcov
    have cc : cov.card = C.card * 3 := by
      rw [hcov, card_biUnion d, sum_congr rfl fun t ht => show (id t).card = 3 from (trip t (sub ht)).2.1, sum_const,
        smul_eq_mul]
    have cs : ∑ v ∈ cov, v = 0 := by
      rw [hcov, sum_biUnion d]
      exact sum_eq_zero fun t ht => (trip t (sub ht)).2.2
    have cV : cov ⊆ V := biUnion_subset.2 fun t ht => (trip t (sub ht)).1
    have rs : ∑ v ∈ V \ cov, v = 0 := by
      have h := sum_sdiff (f := fun v : W => v) cV
      rw [cs, add_zero, sV] at h
      exact h
    have cr := card_sdiff_add_card_eq_card cV
    have ne1 : (V \ cov).card ≠ 1 := by
      intro h
      obtain ⟨a, ha⟩ := card_eq_one.1 h
      rw [ha, sum_singleton] at rs
      have : a ∈ V \ cov := ha ▸ mem_singleton_self a
      exact z (rs ▸ (mem_sdiff.1 this).1)
    omega
  have part : E = P.biUnion id := by
    ext t
    rw [mem_biUnion]
    constructor
    · intro h
      exact (hP.2 t h).exists
    · rintro ⟨C, hC, h⟩
      exact (hP.1 C hC).2.1 h
  have dP : (P : Set (Finset (Finset W))).PairwiseDisjoint id := by
    intro C hC C' hC' ne
    refine disjoint_left.2 fun t h h' => ne ?_
    exact (hP.2 t ((hP.1 C hC).2.1 h)).unique ⟨hC, h⟩ ⟨hC', h'⟩
  have sE : E.card = ∑ C ∈ P, C.card := by
    conv_lhs => rw [part]
    exact card_biUnion dP
  have bound : E.card * 3 + P.card * 4 ≤ P.card * V.card := by
    have h := sum_le_sum small
    rw [sum_add_distrib, ← sum_mul, ← sE, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
    exact h
  by_contra c
  have c' : P.card ≤ D + 2 := by omega
  rw [cE, hN] at bound
  have D3' : 4 ≤ 2 * D + 1 := by omega
  have h := Nat.mul_le_mul_right (2 * D - 3) c'
  have e : P.card * (2 * D - 3) + P.card * 4 = P.card * (2 * D + 1) := by
    rw [← Nat.mul_add]; congr 1; omega
  have f : (D + 2) * (2 * D - 3) + 6 = (2 * D + 1) * D := by
    obtain ⟨k, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
    have : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
    rw [this]; ring
  omega

end Resolutions.EvenP
