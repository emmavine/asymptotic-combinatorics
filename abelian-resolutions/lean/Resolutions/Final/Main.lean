module

public import Resolutions.Steps

/-!
# The zero-sum theorem and the two geometries (`StepZeroSum`, `StepGeometries`)
-/

@[expose] public section

namespace Resolutions.FinalP

open Finset
open scoped Classical

section
variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

/-- The blocks through a point are disjoint outside it. -/
theorem two_deg {K : ℕ} {V : Finset W} {E : Finset (Finset W)} (S : ZeroSumSystem K V E) (v : W) :
    2 * deg E v + 1 ≤ Fintype.card W := by
  set A := E.filter (fun t => v ∈ t) with hA
  have third : ∀ t ∈ E, v ∈ t → ∀ w ∈ t.erase v, t = insert v (insert w {-(v + w)}) := by
    intro t ht hv w hw
    obtain ⟨-, c, z⟩ := S.triple t ht
    have one : ((t.erase v).erase w).card = 1 := by
      rw [card_erase_of_mem hw, card_erase_of_mem hv, c]
    obtain ⟨u, hu⟩ := card_eq_one.1 one
    have e : t = insert v (insert w {u}) := by
      rw [← hu, insert_erase hw, insert_erase hv]
    have um : u ∈ (t.erase v).erase w := hu ▸ mem_singleton_self u
    obtain ⟨uw, um'⟩ := mem_erase.1 um
    have uv := (mem_erase.1 um').1
    have wv := (mem_erase.1 hw).1
    have sum : v + (w + u) = 0 := by
      have h := z
      rw [e, sum_insert (by simp [Ne.symm wv, Ne.symm uv]), sum_insert (by simp [Ne.symm uw]), sum_singleton] at h
      exact h
    have : u = -(v + w) := eq_neg_of_add_eq_zero_right (by rw [add_assoc]; exact sum)
    rw [e, this]
  have d : (A : Set (Finset W)).PairwiseDisjoint fun t => t.erase v := by
    intro t ht t' ht' ne
    refine disjoint_left.2 fun w hw hw' => ne ?_
    obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨a', b'⟩ := mem_filter.1 (mem_coe.1 ht')
    exact (third t a b w hw).trans (third t' a' b' w hw').symm
  have c : (A.biUnion fun t => t.erase v).card = 2 * deg E v := by
    rw [card_biUnion d]
    have : ∀ t ∈ A, (t.erase v).card = 2 := fun t ht => by
      obtain ⟨a, b⟩ := mem_filter.1 ht
      rw [card_erase_of_mem b, (S.triple t a).2.1]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
    rfl
  have sub : (A.biUnion fun t => t.erase v) ⊆ univ.erase v := by
    intro w hw
    obtain ⟨t, -, h⟩ := mem_biUnion.1 hw
    exact mem_erase.2 ⟨(mem_erase.1 h).1, mem_univ _⟩
  have h := card_le_card sub
  rw [c, card_erase_of_mem (mem_univ v), card_univ] at h
  have : 0 < Fintype.card W := Fintype.card_pos
  omega

end

theorem stepZeroSum : StepZeroSum := by
  intro upper core exch
  obtain ⟨c, c0, Ck, core⟩ := core
  refine ⟨min c (1 / 4), lt_min c0 (by norm_num), fun K => ?_⟩
  obtain ⟨Cp, n1, ex⟩ := exch Ck K
  obtain ⟨C1, n2, lo⟩ := core Cp K
  obtain ⟨C2, n3, up⟩ := upper K
  refine ⟨max (max C1 C2) 0, max (max n1 n2) (max n3 (K + 1)), fun W _ _ _ ι _ V E U hn sys gaps bal => ?_⟩
  have h1 : n1 ≤ Fintype.card W := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h2 : n2 ≤ Fintype.card W := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h3 : n3 ≤ Fintype.card W := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have h4 : K + 1 ≤ Fintype.card W := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set n := Fintype.card W with hn'
  have set' : Setting K V E U := ⟨sys, gaps, fun i => (bal i).1⟩
  obtain ⟨pos, low⟩ := lo W V E h2 (ex W V E h1 sys) ι U set' (fun i => (bal i).2)
  refine ⟨pos, ?_⟩
  have pack : ∀ f : {e // e ∈ E} → ι, IsFamily E (fun i => V \ U i) f → IsPacking K V E f := by
    intro f hf
    refine ⟨fun t t' ne q => ?_, fun v hv => ?_⟩
    · refine disjoint_left.2 fun v a b => ne ?_
      by_cases m : v ∈ V \ U (f t)
      · exact ((hf (f t) v).1 m).unique ⟨rfl, a⟩ ⟨q.symm, b⟩
      · exact absurd a ((hf (f t) v).2 m t rfl)
    · refine le_trans (card_le_card fun i hi => ?_) (gaps.name_le v hv)
      have h := (mem_filter.1 hi).2
      refine mem_filter.2 ⟨mem_univ _, by_contra fun q => ?_⟩
      obtain ⟨t, a, -⟩ := (hf i v).1 (mem_sdiff.2 ⟨hv, q⟩)
      exact h t a.1 a.2
  have mono : numFamilies E (fun i => V \ U i) ≤ Nat.card {f : {e // e ∈ E} → ι // IsPacking K V E f} :=
    Nat.card_le_card_of_injective (fun f => ⟨f.1, pack f.1 f.2⟩) fun a b h =>
      Subtype.ext (congrArg (fun z : {f // IsPacking K V E f} => z.1) h)
  have two : 2 * Fintype.card ι ≤ n + 2 * K := by
    have Vne : V.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro q
      have := sys.points
      rw [q, compl_empty, card_univ] at this
      omega
    obtain ⟨v, hv⟩ := Vne
    have a := gaps.name v hv
    have b := gaps.name_le v hv
    have d := two_deg sys v
    omega
  have high := up W ι V E h3 sys two (lt_of_lt_of_le pos mono)
  have logm : Real.log (numFamilies E fun i => V \ U i) ≤
      Real.log (Nat.card {f : {e // e ∈ E} → ι // IsPacking K V E f}) :=
    Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast mono)
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have P0 : (0 : ℝ) ≤ (n : ℝ) ^ (2 - min c (1 / 4)) := by positivity
  have e1 : (n : ℝ) ^ (2 - c) ≤ (n : ℝ) ^ (2 - min c (1 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le n1' (by linarith [min_le_left c (1 / 4)])
  have e2 : (n : ℝ) ^ (2 - 1 / 4 : ℝ) ≤ (n : ℝ) ^ (2 - min c (1 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le n1' (by linarith [min_le_right c (1 / 4)])
  have a1 : C1 * (n : ℝ) ^ (2 - c) ≤ max (max C1 C2) 0 * (n : ℝ) ^ (2 - min c (1 / 4)) :=
    mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) e1 (by positivity) (le_max_right _ _)
  have a2 : C2 * (n : ℝ) ^ (2 - 1 / 4 : ℝ) ≤ max (max C1 C2) 0 * (n : ℝ) ^ (2 - min c (1 / 4)) :=
    mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) e2 (by positivity) (le_max_right _ _)
  rw [abs_le]
  constructor <;> linarith

/-! ## From families to resolutions -/

section Res
variable {α : Type} [Fintype α] [DecidableEq α]
variable {V : Finset α} {E : Finset (Finset α)} {D : ℕ}

def cls (f : {e // e ∈ E} → Fin D) (i : Fin D) : Finset (Finset α) := (univ.filter fun t => f t = i).image Subtype.val

theorem mem_cls {f : {e // e ∈ E} → Fin D} {i : Fin D} {t : Finset α} : t ∈ cls f i ↔ ∃ h : t ∈ E, f ⟨t, h⟩ = i := by
  unfold cls
  rw [mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s.2, (mem_filter.1 hs).2⟩
  · rintro ⟨h, q⟩; exact ⟨⟨t, h⟩, mem_filter.2 ⟨mem_univ _, q⟩, rfl⟩

theorem card_classes (sub : ∀ t ∈ E, t ⊆ V) (Vne : V.Nonempty) (hd : ∀ v ∈ V, deg E v = D)
    {P : Finset (Finset (Finset α))} (hP : IsResolution V E P) : P.card = D := by
  obtain ⟨v, hv⟩ := Vne
  rw [← hd v hv]
  unfold Resolutions.deg
  have mem : ∀ t ∈ E.filter (fun t => v ∈ t), t ∈ E ∧ v ∈ t := fun t ht => mem_filter.1 ht
  choose C hC uniq using fun t : {t // t ∈ E.filter (fun t => v ∈ t)} => hP.2 t.1 (mem t.1 t.2).1
  symm
  refine card_bij (fun t ht => C ⟨t, ht⟩) (fun t ht => (hC ⟨t, ht⟩).1) (fun a ha b hb q => ?_) fun Q hQ => ?_
  · have x := (hC ⟨a, ha⟩).2
    have y := (hC ⟨b, hb⟩).2
    rw [← q] at y
    exact ((hP.1 _ (hC ⟨a, ha⟩).1).2 v hv).unique ⟨x, (mem a ha).2⟩ ⟨y, (mem b hb).2⟩
  · obtain ⟨t, ⟨tQ, vt⟩, -⟩ := (hP.1 Q hQ).2 v hv
    have tm : t ∈ E.filter (fun t => v ∈ t) := mem_filter.2 ⟨(hP.1 Q hQ).1 tQ, vt⟩
    exact ⟨t, tm, (uniq ⟨t, tm⟩ Q ⟨hQ, tQ⟩).symm⟩

/-- A numbering of the classes of a resolution gives a family. -/
theorem card_families (sub : ∀ t ∈ E, t ⊆ V) (Vne : V.Nonempty) (hd : ∀ v ∈ V, deg E v = D) :
    numFamilies E (fun _ : Fin D => V) = numResolutions V E * D.factorial := by
  have get : ∀ (P : {P // IsResolution V E P}) (t : {e // e ∈ E}), ∃ C, C ∈ P.1 ∧ t.1 ∈ C := fun P t =>
    (P.2.2 t.1 t.2).exists
  choose C CP tC using get
  have fam : ∀ x : Σ P : {P // IsResolution V E P}, (Fin D ≃ {C // C ∈ P.1}),
      IsFamily E (fun _ => V) fun t => x.2.symm ⟨C x.1 t, CP x.1 t⟩ := by
    rintro ⟨P, e⟩ i v
    have key : ∀ t : {e // e ∈ E}, e.symm ⟨C P t, CP P t⟩ = i ↔ t.1 ∈ (e i).1 := by
      intro t
      constructor
      · intro h
        have : e i = ⟨C P t, CP P t⟩ := by rw [← h, Equiv.apply_symm_apply]
        rw [this]; exact tC P t
      · intro h
        rw [Equiv.symm_apply_eq]
        exact Subtype.ext ((P.2.2 t.1 t.2).unique ⟨CP P t, tC P t⟩ ⟨(e i).2, h⟩)
    refine ⟨fun hv => ?_, fun hv t _ m => hv (sub t.1 t.2 m)⟩
    obtain ⟨t, ⟨a, b⟩, u⟩ := (P.2.1 _ (e i).2).2 v hv
    have tE := (P.2.1 _ (e i).2).1 a
    refine ⟨⟨t, tE⟩, ⟨(key _).2 a, b⟩, fun s hs => Subtype.ext (u s.1 ⟨(key _).1 hs.1, hs.2⟩)⟩
  set g : (Σ P : {P // IsResolution V E P}, (Fin D ≃ {C // C ∈ P.1})) → {f // IsFamily E (fun _ : Fin D => V) f} :=
    fun x => ⟨_, fam x⟩ with hg
  have rec' : ∀ x i, (x.2 i).1 = cls (g x).1 i := by
    rintro ⟨P, e⟩ i
    ext t
    rw [mem_cls]
    constructor
    · intro h
      have tE := (P.2.1 _ (e i).2).1 h
      refine ⟨tE, ?_⟩
      show e.symm _ = i
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext ((P.2.2 t tE).unique ⟨CP P ⟨t, tE⟩, tC P ⟨t, tE⟩⟩ ⟨(e i).2, h⟩)
    · rintro ⟨tE, h⟩
      change e.symm _ = i at h
      rw [Equiv.symm_apply_eq] at h
      have := congrArg Subtype.val h
      change C P ⟨t, tE⟩ = _ at this
      rw [← this]; exact tC P ⟨t, tE⟩
  have inj : Function.Injective g := by
    rintro ⟨P, e⟩ ⟨Q, e'⟩ h
    have same : ∀ i, (e i).1 = (e' i).1 := fun i => by
      rw [rec' ⟨P, e⟩ i, rec' ⟨Q, e'⟩ i, h]
    have PQ : P = Q := by
      refine Subtype.ext (Finset.ext fun A => ⟨fun hA => ?_, fun hA => ?_⟩)
      · have := same (e.symm ⟨A, hA⟩)
        rw [Equiv.apply_symm_apply] at this
        change A = _ at this
        rw [this]; exact (e' _).2
      · have := same (e'.symm ⟨A, hA⟩)
        rw [Equiv.apply_symm_apply] at this
        change _ = A at this
        rw [← this]; exact (e _).2
    subst PQ
    have : e = e' := Equiv.ext fun i => Subtype.ext (same i)
    rw [this]
  have surj : Function.Surjective g := by
    rintro ⟨f, hf⟩
    have nonempty : ∀ i, ∃ t : {e // e ∈ E}, f t = i := fun i => by
      obtain ⟨v, hv⟩ := Vne
      obtain ⟨t, h, -⟩ := (hf i v).1 hv
      exact ⟨t, h.1⟩
    have res : IsResolution V E (univ.image (cls f)) := by
      refine ⟨fun A hA => ?_, fun t ht => ?_⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hA
        refine ⟨fun t ht => (mem_cls.1 ht).1, fun v hv => ?_⟩
        obtain ⟨t, h, u⟩ := (hf i v).1 hv
        refine ⟨t.1, ⟨mem_cls.2 ⟨t.2, h.1⟩, h.2⟩, fun s hs => ?_⟩
        obtain ⟨sE, q⟩ := mem_cls.1 hs.1
        exact congrArg Subtype.val (u ⟨s, sE⟩ ⟨q, hs.2⟩)
      · refine ⟨cls f (f ⟨t, ht⟩), ⟨mem_image_of_mem _ (mem_univ _), mem_cls.2 ⟨ht, rfl⟩⟩, fun A hA => ?_⟩
        obtain ⟨i, -, rfl⟩ := mem_image.1 hA.1
        obtain ⟨_, q⟩ := mem_cls.1 hA.2
        rw [← q]
    set e0 : Fin D → {A // A ∈ univ.image (cls f)} := fun i => ⟨cls f i, mem_image_of_mem _ (mem_univ i)⟩ with he0
    have bij : Function.Bijective e0 := by
      constructor
      · intro i j h
        obtain ⟨t, q⟩ := nonempty i
        have h' : cls f i = cls f j := congrArg Subtype.val h
        have : t.1 ∈ cls f j := h' ▸ mem_cls.2 ⟨t.2, q⟩
        obtain ⟨_, q'⟩ := mem_cls.1 this
        exact q.symm.trans q'
      · rintro ⟨A, hA⟩
        obtain ⟨i, -, q⟩ := mem_image.1 hA
        exact ⟨i, Subtype.ext q⟩
    refine ⟨⟨⟨_, res⟩, Equiv.ofBijective e0 bij⟩, Subtype.ext (funext fun t => ?_)⟩
    show (Equiv.ofBijective e0 bij).symm _ = f t
    rw [Equiv.symm_apply_eq]
    refine Subtype.ext ?_
    exact (res.2 t.1 t.2).unique ⟨CP ⟨_, res⟩ t, tC ⟨_, res⟩ t⟩
      ⟨mem_image_of_mem _ (mem_univ _), mem_cls.2 ⟨t.2, rfl⟩⟩
  have card := Nat.card_eq_of_bijective g ⟨inj, surj⟩
  unfold numFamilies numResolutions
  rw [← card, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  have each : ∀ P : {P // IsResolution V E P}, Fintype.card (Fin D ≃ {C // C ∈ P.1}) = D.factorial := by
    intro P
    have c : Fintype.card {C // C ∈ P.1} = D := by rw [Fintype.card_coe]; exact card_classes sub Vne hd P.2
    have e : Fin D ≃ {C // C ∈ P.1} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, c])
    rw [Fintype.card_equiv e, Fintype.card_fin]
  rw [sum_congr rfl fun P _ => each P, sum_const, card_univ, smul_eq_mul]

end Res

/-! ## The two geometries -/

/-- The estimate for the zero-sum triples of a set `V` of `N` points with `N` or `N + 1` elements in the group. -/
theorem geometry {c C0 : ℝ} (c0 : 0 < c) {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] (V : Finset W) (N D : ℕ)
    (hN : V.card = N) (N3 : 3 ≤ N) (hD : 2 * D + 1 = N) (nN : N ≤ Fintype.card W) (nN' : Fintype.card W ≤ N + 1)
    (hd : ∀ v ∈ V, deg (zeroTriples V) v = D) (pos : 0 < numFamilies (zeroTriples V) (fun _ : Fin D => V \ ∅))
    (est : |Real.log (numFamilies (zeroTriples V) fun _ : Fin D => V \ ∅) -
      (zeroTriples V).card * (Real.log (Fintype.card W / 2) - 3)| ≤ C0 * (Fintype.card W : ℝ) ^ (2 - c)) :
    Estimate (min c (1 / 2)) (4 * max C0 0 + 3) N (numResolutions V (zeroTriples V)) := by
  set E := zeroTriples V with hE
  have trip : ∀ t ∈ E, t ⊆ V ∧ t.card = 3 := fun t ht => mem_powersetCard.1 (mem_filter.1 ht).1
  have Vne : V.Nonempty := card_pos.1 (by omega)
  simp only [sdiff_empty] at pos est
  have fam := card_families (V := V) (E := E) (D := D) (fun t ht => (trip t ht).1) Vne hd
  have R0 : 0 < numResolutions V E := by
    rw [fam] at pos
    exact Nat.pos_of_mul_pos_right pos
  -- the number of blocks
  have cE : E.card * 3 = N * D := by
    have s : ∑ v ∈ V, deg E v = ∑ e ∈ E, e.card := by
      unfold Resolutions.deg
      have a : ∀ v : W, (E.filter fun t => v ∈ t).card = ∑ e ∈ E, if v ∈ e then 1 else 0 := fun v => card_filter _ _
      rw [sum_congr rfl fun v _ => a v, sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 (trip e he).1]
      rfl
    rw [sum_congr rfl hd, sum_congr rfl fun e he => (trip e he).2, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      hN] at s
    exact s.symm
  have N3R : (3 : ℝ) ≤ N := by exact_mod_cast N3
  have N0 : (0 : ℝ) < N := by linarith
  have DR : 2 * (D : ℝ) + 1 = N := by exact_mod_cast hD
  have cER : (E.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 6 := by
    have h : (E.card : ℝ) * 3 = (N : ℝ) * D := by exact_mod_cast cE
    have : (D : ℝ) = ((N : ℝ) - 1) / 2 := by linarith
    rw [this] at h
    linear_combination h / 3
  set n := Fintype.card W with hn
  have nR : (N : ℝ) ≤ n := by exact_mod_cast nN
  have nR' : (n : ℝ) ≤ N + 1 := by exact_mod_cast nN'
  -- the logarithms
  have lf : Real.log (numFamilies E fun _ : Fin D => V) =
      Real.log (numResolutions V E) + Real.log D.factorial := by
    rw [fam, Nat.cast_mul, Real.log_mul (by exact_mod_cast R0.ne') (by exact_mod_cast D.factorial_ne_zero)]
  have f0 : 0 ≤ Real.log (D.factorial : ℝ) := Real.log_natCast_nonneg _
  set q := min c (1 / 2) with hq
  set P := (N : ℝ) ^ (2 - q) with hP
  have N1 : (1 : ℝ) ≤ N := by linarith
  have NP : (N : ℝ) ≤ P := by
    have := Real.rpow_le_rpow_of_exponent_le N1 (show (1 : ℝ) ≤ 2 - q by linarith [min_le_right c (1 / 2)])
    rwa [Real.rpow_one] at this
  have P32 : (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ P := by
    have e : (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 + 1 / 2 : ℝ) := by
      rw [Real.rpow_add N0, Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le N1 (by linarith [min_le_right c (1 / 2)])
  have fle : Real.log (D.factorial : ℝ) ≤ P := by
    have h : (D.factorial : ℝ) ≤ (D : ℝ) ^ D := by exact_mod_cast D.factorial_le_pow
    have a := Real.log_le_log (by exact_mod_cast D.factorial_pos) h
    rw [Real.log_pow] at a
    have D1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have l : Real.log D ≤ Real.log N := Real.log_le_log (by linarith) (by linarith)
    have r := Real.log_le_rpow_div N0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    have r' : Real.log N ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      refine r.trans (le_of_eq (by ring))
    have b : (D : ℝ) * Real.log D ≤ (N / 2) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul (by linarith) (l.trans r') (Real.log_nonneg D1) (by positivity)
    have e : (N / 2 : ℝ) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) = N * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
    linarith
  have ln1 : Real.log (N / 2) ≤ Real.log (n / 2) := Real.log_le_log (by positivity) (by linarith)
  have ln2 : Real.log (n / 2) - Real.log (N / 2) ≤ 1 / N := by
    have n0 : (0 : ℝ) < n := by linarith
    rw [← Real.log_div (by positivity) (by positivity)]
    have e : (n / 2 : ℝ) / (N / 2) = n / N := by field_simp
    rw [e]
    refine (Real.log_le_sub_one_of_pos (div_pos n0 N0)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ N0, add_mul, one_div_mul_cancel N0.ne']
    linarith
  have E0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  have shift : (E.card : ℝ) * (Real.log (n / 2) - Real.log (N / 2)) ≤ P := by
    refine (mul_le_mul_of_nonneg_left ln2 E0).trans (le_trans ?_ NP)
    rw [mul_one_div, div_le_iff₀ N0, cER]
    nlinarith
  have shift0 : 0 ≤ (E.card : ℝ) * (Real.log (n / 2) - Real.log (N / 2)) := mul_nonneg E0 (by linarith)
  have pw : (n : ℝ) ^ (2 - c) ≤ 4 * P := by
    have n1 : (1 : ℝ) ≤ n := by linarith
    have a : (n : ℝ) ^ (2 - c) ≤ (n : ℝ) ^ (2 - q) :=
      Real.rpow_le_rpow_of_exponent_le n1 (by linarith [min_le_left c (1 / 2)])
    have q2 : q ≤ 1 / 2 := min_le_right _ _
    have b : (n : ℝ) ^ (2 - q) ≤ (2 * N : ℝ) ^ (2 - q) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) N0.le] at b
    have d : (2 : ℝ) ^ (2 - q) ≤ 4 := by
      have h : 0 ≤ q := le_min c0.le (by norm_num)
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show 2 - q ≤ ((2 : ℕ) : ℝ) by
        push_cast; linarith)
      rw [Real.rpow_natCast] at this
      norm_num at this ⊢
      exact this
    exact a.trans (b.trans (mul_le_mul_of_nonneg_right d (by positivity)))
  have C0P : C0 * (n : ℝ) ^ (2 - c) ≤ max C0 0 * (4 * P) :=
    mul_le_mul (le_max_left _ _) pw (by positivity) (le_max_right _ _)
  unfold Estimate
  rw [← cER, ← hP]
  rw [lf, abs_le] at est
  have split : (E.card : ℝ) * (Real.log (n / 2) - 3) =
      E.card * (Real.log (N / 2) - 3) + E.card * (Real.log (n / 2) - Real.log (N / 2)) := by ring
  have M0 : 0 ≤ max C0 0 * P := mul_nonneg (le_max_right _ _) (by positivity)
  have P0 : 0 ≤ P := by positivity
  rw [abs_le]
  constructor <;> linarith [est.1, est.2]

/-- The lines of a space in which every point has the same number of lines. -/
theorem deg_lines {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] (V : Finset W) {D : ℕ}
    (v : W) (hv : v ∈ V) (N : ℕ) (hN : V.card = N) (hD : 2 * D + 1 = N)
    (partner : ∀ w ∈ V.erase v, -(v + w) ∈ V ∧ -(v + w) ≠ v ∧ -(v + w) ≠ w) : deg (zeroTriples V) v = D := by
  set E := zeroTriples V with hE
  set A := E.filter (fun t => v ∈ t) with hA
  have trip : ∀ t ∈ E, t ⊆ V ∧ t.card = 3 ∧ ∑ x ∈ t, x = 0 := fun t ht => by
    obtain ⟨a, b⟩ := mem_filter.1 ht
    exact ⟨(mem_powersetCard.1 a).1, (mem_powersetCard.1 a).2, b⟩
  have third : ∀ t ∈ E, v ∈ t → ∀ w ∈ t.erase v, t = insert v (insert w {-(v + w)}) := by
    intro t ht hv' w hw
    obtain ⟨-, c, z⟩ := trip t ht
    have one : ((t.erase v).erase w).card = 1 := by
      rw [card_erase_of_mem hw, card_erase_of_mem hv', c]
    obtain ⟨u, hu⟩ := card_eq_one.1 one
    have e : t = insert v (insert w {u}) := by
      rw [← hu, insert_erase hw, insert_erase hv']
    have um : u ∈ (t.erase v).erase w := hu ▸ mem_singleton_self u
    obtain ⟨uw, um'⟩ := mem_erase.1 um
    have uv := (mem_erase.1 um').1
    have wv := (mem_erase.1 hw).1
    have sum : v + (w + u) = 0 := by
      have h := z
      rw [e, sum_insert (by simp [Ne.symm wv, Ne.symm uv]), sum_insert (by simp [Ne.symm uw]), sum_singleton] at h
      exact h
    have : u = -(v + w) := eq_neg_of_add_eq_zero_right (by rw [add_assoc]; exact sum)
    rw [e, this]
  have d : (A : Set (Finset W)).PairwiseDisjoint fun t => t.erase v := by
    intro t ht t' ht' ne
    refine disjoint_left.2 fun w hw hw' => ne ?_
    obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨a', b'⟩ := mem_filter.1 (mem_coe.1 ht')
    exact (third t a b w hw).trans (third t' a' b' w hw').symm
  have cover : (A.biUnion fun t => t.erase v) = V.erase v := by
    ext w
    constructor
    · intro hw
      obtain ⟨t, ht, h⟩ := mem_biUnion.1 hw
      obtain ⟨wv, wt⟩ := mem_erase.1 h
      exact mem_erase.2 ⟨wv, (trip t (mem_filter.1 ht).1).1 wt⟩
    · intro hw
      obtain ⟨wv, wV⟩ := mem_erase.1 hw
      obtain ⟨uV, uv, uw⟩ := partner w hw
      set u := -(v + w) with hu
      have n1 : v ∉ ({w, u} : Finset W) := by simp [Ne.symm wv, Ne.symm uv]
      have n2 : w ∉ ({u} : Finset W) := by simp [Ne.symm uw]
      have tE : insert v (insert w {u}) ∈ E := by
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · exact hv
          rcases mem_insert.1 hx with rfl | hx
          · exact wV
          rw [mem_singleton.1 hx]; exact uV
        · rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_singleton]
        · rw [sum_insert n1, sum_insert n2, sum_singleton, ← add_assoc, hu, add_neg_cancel]
      exact mem_biUnion.2 ⟨_, mem_filter.2 ⟨tE, mem_insert_self _ _⟩,
        mem_erase.2 ⟨wv, mem_insert_of_mem (mem_insert_self _ _)⟩⟩
  have c : (A.biUnion fun t => t.erase v).card = 2 * deg E v := by
    rw [card_biUnion d]
    have : ∀ t ∈ A, (t.erase v).card = 2 := fun t ht => by
      obtain ⟨a, b⟩ := mem_filter.1 ht
      rw [card_erase_of_mem b, (trip t a).2.1]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
    rfl
  rw [cover, card_erase_of_mem hv, hN] at c
  omega

theorem stepGeometries : StepGeometries := by
  intro main
  obtain ⟨c, c0, main⟩ := main
  obtain ⟨C0, n0, h⟩ := main 2
  refine ⟨min c (1 / 2), lt_min c0 (by norm_num), 4 * max C0 0 + 3, n0 + 2, fun d hd => ?_⟩
  have d2 : 2 ≤ d := by omega
  constructor
  · set W := Fin (2 * d) → ZMod 2 with hW
    set V := pgPoints (2 * d) with hV
    have cW : Fintype.card W = 2 ^ (2 * d) := by
      show Fintype.card (Fin (2 * d) → ZMod 2) = _
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have cV : V.card = 2 ^ (2 * d) - 1 := by
      rw [hV]; unfold pgPoints
      rw [card_erase_of_mem (mem_univ _), card_univ]
      exact congrArg (· - 1) cW
    have big : 16 ≤ 2 ^ (2 * d) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 4 ≤ 2 * d by omega)
      simpa using this
    have le : n0 ≤ 2 ^ (2 * d) := by
      have a := (2 * d).lt_two_pow_self
      omega
    have three : 3 ∣ 2 ^ (2 * d) - 1 := by
      rw [pow_mul]
      have h1 : (2 ^ 2) ^ d % 3 = 1 := by rw [Nat.pow_mod]; simp
      omega
    set D := (2 ^ (2 * d) - 2) / 2 with hD
    have even : 2 ∣ 2 ^ (2 * d) := dvd_pow_self 2 (by omega)
    have DN : 2 * D + 1 = 2 ^ (2 * d) - 1 := by omega
    have two : ∀ w : W, w + w = 0 := fun w => funext fun i => CharTwo.add_self_eq_zero (w i)
    have mV : ∀ w : W, w ∈ V ↔ w ≠ 0 := fun w => by simp [hV, pgPoints, W]
    have degs : ∀ v ∈ V, deg (zeroTriples V) v = D := by
      intro v hv
      refine deg_lines V v hv _ cV DN fun w hw => ?_
      obtain ⟨wv, wV⟩ := mem_erase.1 hw
      have v0 := (mV v).1 hv
      have w0 := (mV w).1 wV
      have neg : -(v + w) = v + w := neg_eq_of_add_eq_zero_left (two _)
      rw [neg, mV]
      refine ⟨fun q => wv ?_, fun q => w0 (add_left_cancel (q.trans (add_zero v).symm)),
        fun q => v0 (add_right_cancel (q.trans (zero_add w).symm))⟩
      have : v + w = v + v := q.trans (two v).symm
      exact add_left_cancel this
    have sys : ZeroSumSystem 2 V (zeroTriples V) := by
      refine ⟨fun t ht => ?_, ?_, fun v hv => ?_, Or.inr two⟩
      · obtain ⟨a, b⟩ := mem_filter.1 ht
        exact ⟨(mem_powersetCard.1 a).1, (mem_powersetCard.1 a).2, b⟩
      · rw [card_compl, cW, cV]; omega
      · rw [cW, degs v hv]; omega
    have gaps : Gaps 2 V (zeroTriples V) (fun _ : Fin D => ∅) := by
      refine ⟨fun _ => empty_subset _, fun _ => by simp, fun v hv => ?_, fun v _ => by simp⟩
      simp [degs v hv]
    have bal : ∀ _i : Fin D, Balanced (V \ ∅) := by
      intro _
      rw [sdiff_empty]
      refine ⟨cV ▸ three, ?_⟩
      have z : ∑ w : W, w = 0 := by
        have : Nontrivial (Fin (2 * d)) := Fin.nontrivial_iff_two_le.2 (by omega)
        funext i
        rw [Finset.sum_apply, Pi.zero_apply]
        obtain ⟨j, ji⟩ := exists_ne i
        refine sum_involution (fun w _ => w + Pi.single j 1) (fun w _ => ?_) (fun w _ _ q => ?_)
          (fun _ _ => mem_univ _) (fun w _ => ?_)
        · rw [Pi.add_apply, Pi.single_eq_of_ne ji.symm, add_zero]
          exact CharTwo.add_self_eq_zero _
        · have := congrFun q j
          rw [Pi.add_apply, Pi.single_eq_same] at this
          exact one_ne_zero (add_left_cancel (this.trans (add_zero _).symm))
        · rw [add_assoc, two, add_zero]
      have e := sum_erase (univ : Finset W) (f := fun w : W => w) (a := 0) rfl
      exact e.trans z
    obtain ⟨pos, est⟩ := h W (Fin D) V (zeroTriples V) (fun _ => ∅) (by rw [cW]; exact le) sys gaps bal
    have r := geometry (c := c) (C0 := C0) c0 V (2 ^ (2 * d) - 1) D cV (by omega) DN (by rw [cW]; omega) (by rw [cW]; omega) degs pos est
    exact r
  · set W := Fin d → ZMod 3 with hW
    have cW : Fintype.card W = 3 ^ d := by
      show Fintype.card (Fin d → ZMod 3) = _
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have cV : (univ : Finset W).card = 3 ^ d := by rw [card_univ, cW]
    have big : 9 ≤ 3 ^ d := by
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) d2
      simpa using this
    have le : n0 ≤ 3 ^ d := by
      have a := d.lt_two_pow_self
      have b := Nat.pow_le_pow_left (show 2 ≤ 3 by norm_num) d
      omega
    have three : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
    have odd : 3 ^ d % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
    set D := (3 ^ d - 1) / 2 with hD
    have DN : 2 * D + 1 = 3 ^ d := by omega
    have tri : ∀ w : W, w + w + w = 0 := fun w => funext fun i => by
      have : ∀ a : ZMod 3, a + a + a = 0 := by decide
      exact this (w i)
    have two : ∀ w : W, w + w = 0 → w = 0 := fun w q => by
      have := tri w
      rwa [q, zero_add] at this
    have degs : ∀ v ∈ (univ : Finset W), deg (zeroTriples univ) v = D := by
      intro v hv
      refine deg_lines univ v hv _ cV DN fun w hw => ?_
      obtain ⟨wv, -⟩ := mem_erase.1 hw
      refine ⟨mem_univ _, fun q => wv ?_, fun q => wv ?_⟩
      · have h3 : v + v + w = 0 := by
          have : -(v + w) + (v + w) = 0 := neg_add_cancel _
          rw [q, ← add_assoc] at this
          exact this
        exact add_left_cancel (h3.trans (tri v).symm)
      · have h3 : w + w + v = 0 := by
          have : -(v + w) + (v + w) = 0 := neg_add_cancel _
          rw [q, add_comm v w, ← add_assoc] at this
          exact this
        exact (add_left_cancel (h3.trans (tri w).symm)).symm
    have sys : ZeroSumSystem 2 (univ : Finset W) (zeroTriples univ) := by
      refine ⟨fun t ht => ?_, by simp, fun v hv => ?_, Or.inl ?_⟩
      · obtain ⟨a, b⟩ := mem_filter.1 ht
        exact ⟨(mem_powersetCard.1 a).1, (mem_powersetCard.1 a).2, b⟩
      · rw [cW, degs v hv]; omega
      · have : (univ.filter fun w : W => w + w = 0) ⊆ {0} := fun w hw =>
          mem_singleton.2 (two w (mem_filter.1 hw).2)
        exact (card_le_card this).trans (by simp)
    have gaps : Gaps 2 (univ : Finset W) (zeroTriples univ) (fun _ : Fin D => ∅) := by
      refine ⟨fun _ => empty_subset _, fun _ => by simp, fun v hv => ?_, fun v _ => by simp⟩
      simp [degs v hv]
    have bal : ∀ _i : Fin D, Balanced ((univ : Finset W) \ ∅) := by
      intro _
      rw [sdiff_empty]
      refine ⟨cV ▸ three, ?_⟩
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      funext i
      rw [Finset.sum_apply, Pi.zero_apply]
      have s := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : W)) (fun w : W => w i)
      simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same] at s
      rw [sum_add_distrib, sum_const, card_univ, cW, nsmul_eq_mul] at s
      have z : ((3 ^ d : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 three
      rw [z, zero_mul, add_zero] at s
      -- the sum over all vectors of a coordinate
      have t := Equiv.sum_comp (Equiv.neg W) (fun w : W => w i)
      have t' : -(∑ w : W, w i) = ∑ w : W, w i := by
        rw [← sum_neg_distrib]; exact t
      have q : ∀ a : ZMod 3, -a = a → a = 0 := by decide
      exact q _ t'
    obtain ⟨pos, est⟩ := h W (Fin D) univ (zeroTriples univ) (fun _ => ∅) (by rw [cW]; exact le) sys gaps bal
    have r := geometry (c := c) (C0 := C0) c0 univ (3 ^ d) D cV (by omega) DN (by rw [cW]) (by rw [cW]; omega) degs pos est
    exact r

end Resolutions.FinalP
