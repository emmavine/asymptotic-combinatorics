module

public import ArcMarginals.Realization.Families.Cycles

@[expose] public section

/-!
# Family III: the bridges, and the frame
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Families

open Finset Relation ArcMarginals Toolbox Toolbox.Skel Toolbox.Paths Realization.Network
  Realization.RoutingMain Realization.System

open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {a B D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ}
  {lev : ι → ZMod k} {P : ι → ι → ℝ} {Γ : SimpleGraph ι} {h m : ℕ} {V1 A Z : Finset ι}

/-- The points of the cycles. -/
noncomputable def cpts (C : Cyc lev P m V1) : Finset ι :=
  letI := C.ne
  (univ.image fun p : Σ j, ZMod (C.s j) => C.L p.1 p.2) ∪ univ.image fun p : Σ j, ZMod (C.s j) => C.R p.1 p.2

/-- The ends of family III. -/
noncomputable def S3 (C : Cyc lev P m V1) (A Z : Finset ι) : Finset ι := A ∪ Z ∪ cpts C

variable (C : Cyc lev P m V1)

lemma L_cpts (j : Fin m) (i : ZMod (C.s j)) : C.L j i ∈ cpts C := by
  letI := C.ne
  exact mem_union_left _ (mem_image.2 ⟨⟨j, i⟩, mem_univ _, rfl⟩)

lemma R_cpts (j : Fin m) (i : ZMod (C.s j)) : C.R j i ∈ cpts C := by
  letI := C.ne
  exact mem_union_right _ (mem_image.2 ⟨⟨j, i⟩, mem_univ _, rfl⟩)

lemma L_S3 (j : Fin m) (i : ZMod (C.s j)) : C.L j i ∈ S3 C A Z := mem_union_right _ (L_cpts C j i)

lemma R_S3 (j : Fin m) (i : ZMod (C.s j)) : C.R j i ∈ S3 C A Z := mem_union_right _ (R_cpts C j i)

lemma cpts_sub : cpts C ⊆ V1 := by
  letI := C.ne
  intro x hx
  rcases mem_union.1 hx with h | h <;> obtain ⟨p, -, rfl⟩ := mem_image.1 h
  exacts [C.memL _ _, C.memR _ _]

/-- The bridges to be drawn. -/
abbrev Br (C : Cyc lev P m V1) (A Z : Finset ι) : Type :=
  (Σ j : Fin m, {i : ZMod (C.s j) // i ≠ 0 ∧ i ≠ 1}) ⊕ {j : Fin m // j.val + 1 < m} ⊕ {x // x ∈ A} ⊕ {x // x ∈ Z}

noncomputable instance (C : Cyc lev P m V1) (A Z : Finset ι) : Fintype (Br C A Z) := by
  letI := C.ne
  unfold Br
  infer_instance

variable (fa : {x // x ∈ A} → Fin m) (fz : {x // x ∈ Z} → Fin m)

def bstart : Br C A Z → ι
  | .inl p => C.R p.1 p.2.1
  | .inr (.inl j) => C.R j.1 0
  | .inr (.inr (.inl x)) => x.1
  | .inr (.inr (.inr z)) => C.R (fz z) 1

def bend : Br C A Z → ι
  | .inl p => C.L p.1 (p.2.1 + 1)
  | .inr (.inl j) => C.L ⟨j.1.val + 1, j.2⟩ 1
  | .inr (.inr (.inl x)) => C.L (fa x) 2
  | .inr (.inr (.inr z)) => z.1

lemma bstart_S (d : Br C A Z) : bstart C fz d ∈ S3 C A Z := by
  rcases d with p | j | x | z
  · exact R_S3 C _ _
  · exact R_S3 C _ _
  · exact mem_union_left _ (mem_union_left _ x.2)
  · exact R_S3 C _ _

lemma bend_S (d : Br C A Z) : bend C fa d ∈ S3 C A Z := by
  rcases d with p | j | x | z
  · exact L_S3 C _ _
  · exact L_S3 C _ _
  · exact L_S3 C _ _
  · exact mem_union_left _ (mem_union_right _ z.2)

/-- What the marks and the cycles must satisfy. -/
structure Apart (C : Cyc lev P m V1) (A Z : Finset ι) (fa : {x // x ∈ A} → Fin m)
    (fz : {x // x ∈ Z} → Fin m) : Prop where
  A_far : ∀ x ∈ A, x ∉ cpts C
  Z_far : ∀ x ∈ Z, x ∉ cpts C
  AZ : ∀ x ∈ A, x ∉ Z
  injA : Function.Injective fa
  injZ : Function.Injective fz

variable {C fa fz}
variable (H : Rank a B D cd nn n h k lev P Γ) (ap : Apart C A Z fa fz)

include H in
lemma one_ne_s (j : Fin m) : (1 : ZMod (C.s j)) ≠ 0 ∧ (2 : ZMod (C.s j)) ≠ 1 := by
  haveI := C.ne j
  have s2 : 2 ≤ C.s j := by
    have := (C.ne j).out
    have := Nat.even_iff.1 (C.even j)
    omega
  haveI : Fact (1 < C.s j) := ⟨by omega⟩
  refine ⟨one_ne_zero, fun c => one_ne_zero (α := ZMod (C.s j)) ?_⟩
  have e : (2 : ZMod (C.s j)) = 1 + 1 := by norm_num
  rw [e] at c
  exact add_left_cancel (c.trans (add_zero 1).symm)

omit H ap in
lemma sig_eq {s : Fin m → ℕ} {j j' : Fin m} {i : ZMod (s j)} {i' : ZMod (s j')}
    (e : (⟨j, i⟩ : Σ j, ZMod (s j)) = ⟨j', i'⟩) :
    j = j' ∧ (i = 0 ↔ i' = 0) ∧ (i = 1 ↔ i' = 1) ∧ (i = 2 ↔ i' = 2) := by
  obtain ⟨rfl, q⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl := eq_of_heq q
  exact ⟨rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

include H ap

lemma bstart_inj : Function.Injective (bstart (A := A) (Z := Z) C fz) := by
  have key : ∀ j i j' i', C.R j i = C.R j' i' →
      j = j' ∧ (i = 0 ↔ i' = 0) ∧ (i = 1 ↔ i' = 1) ∧ (i = 2 ↔ i' = 2) :=
    fun j i j' i' e => sig_eq (C.injR (a₁ := ⟨j, i⟩) (a₂ := ⟨j', i'⟩) e)
  have notA : ∀ (x : {x // x ∈ A}) j i, x.1 ≠ C.R j i := fun x j i e => ap.A_far _ x.2 (e ▸ R_cpts C j i)
  have o0 : ∀ j : Fin m, (1 : ZMod (C.s j)) ≠ 0 := fun j => (one_ne_s H j).1
  rintro (⟨j, i, hi⟩ | j | x | z) (⟨j', i', hi'⟩ | j' | x' | z') e <;>
    simp only [bstart] at e
  · have c : (⟨j, i⟩ : Σ j, ZMod (C.s j)) = ⟨j', i'⟩ := C.injR (a₁ := ⟨j, i⟩) (a₂ := ⟨j', i'⟩) e
    obtain ⟨rfl, q⟩ := Sigma.mk.inj_iff.1 c
    obtain rfl := eq_of_heq q
    rfl
  · exact absurd ((key _ _ _ _ e).2.1.2 rfl) hi.1
  · exact absurd e.symm (notA _ _ _)
  · exact absurd ((key _ _ _ _ e).2.2.1.2 rfl) hi.2
  · exact absurd ((key _ _ _ _ e).2.1.1 rfl) hi'.1
  · rw [Subtype.ext (key _ _ _ _ e).1]
  · exact absurd e.symm (notA _ _ _)
  · exact absurd ((key _ _ _ _ e).2.1.1 rfl) (o0 _)
  · exact absurd e (notA _ _ _)
  · exact absurd e (notA _ _ _)
  · rw [Subtype.ext e]
  · exact absurd e (notA _ _ _)
  · exact absurd ((key _ _ _ _ e).2.2.1.1 rfl) hi'.2
  · exact absurd ((key _ _ _ _ e).2.1.2 rfl) (o0 _)
  · exact absurd e.symm (notA _ _ _)
  · rw [ap.injZ (key _ _ _ _ e).1]

lemma bend_inj : Function.Injective (bend (A := A) (Z := Z) C fa) := by
  have key : ∀ j i j' i', C.L j i = C.L j' i' →
      j = j' ∧ (i = 0 ↔ i' = 0) ∧ (i = 1 ↔ i' = 1) ∧ (i = 2 ↔ i' = 2) :=
    fun j i j' i' e => sig_eq (C.injL (a₁ := ⟨j, i⟩) (a₂ := ⟨j', i'⟩) e)
  have notZ : ∀ (z : {x // x ∈ Z}) j i, z.1 ≠ C.L j i := fun z j i e => ap.Z_far _ z.2 (e ▸ L_cpts C j i)
  have i1 : ∀ (j : Fin m) (i : ZMod (C.s j)), i ≠ 0 → i + 1 ≠ 1 := fun j i c e =>
    c (add_right_cancel (e.trans (zero_add 1).symm))
  have i2 : ∀ (j : Fin m) (i : ZMod (C.s j)), i ≠ 1 → i + 1 ≠ 2 := fun j i c e =>
    c (add_right_cancel (b := (1 : ZMod (C.s j))) (e.trans (by norm_num)))
  have two1 : ∀ j : Fin m, (1 : ZMod (C.s j)) ≠ 2 := fun j => (one_ne_s H j).2.symm
  rintro (⟨j, i, hi⟩ | j | x | z) (⟨j', i', hi'⟩ | j' | x' | z') e <;>
    simp only [bend] at e
  · have c : (⟨j, i + 1⟩ : Σ j, ZMod (C.s j)) = ⟨j', i' + 1⟩ :=
      C.injL (a₁ := ⟨j, i + 1⟩) (a₂ := ⟨j', i' + 1⟩) e
    obtain ⟨rfl, q⟩ := Sigma.mk.inj_iff.1 c
    obtain rfl := add_right_cancel (eq_of_heq q)
    rfl
  · exact absurd ((key _ _ _ _ e).2.2.1.2 rfl) (i1 _ _ hi.1)
  · exact absurd ((key _ _ _ _ e).2.2.2.2 rfl) (i2 _ _ hi.2)
  · exact absurd e.symm (notZ _ _ _)
  · exact absurd ((key _ _ _ _ e).2.2.1.1 rfl) (i1 _ _ hi'.1)
  · have c' := congrArg Fin.val (key _ _ _ _ e).1
    simp only at c'
    rw [Subtype.ext (Fin.ext (show j.1.val = j'.1.val by omega))]
  · exact absurd ((key _ _ _ _ e).2.2.1.1 rfl).symm (two1 _)
  · exact absurd e.symm (notZ _ _ _)
  · exact absurd ((key _ _ _ _ e).2.2.2.1 rfl) (i2 _ _ hi'.2)
  · exact absurd ((key _ _ _ _ e).2.2.1.2 rfl).symm (two1 _)
  · rw [ap.injA (key _ _ _ _ e).1]
  · exact absurd e.symm (notZ _ _ _)
  · exact absurd e (notZ _ _ _)
  · exact absurd e (notZ _ _ _)
  · exact absurd e (notZ _ _ _)
  · rw [Subtype.ext e]

lemma start_ne_end (d d' : Br C A Z) : bstart C fz d ≠ bend C fa d' := by
  have RL : ∀ j i j' i', C.R j i ≠ C.L j' i' := fun j i j' i' e => by
    have h1 := congrArg lev e
    rw [C.levR, C.levL] at h1
    exact H.walk.two h1
  have notA : ∀ (x : {x // x ∈ A}) j i, x.1 ≠ C.L j i := fun x j i e => ap.A_far _ x.2 (e ▸ L_cpts C j i)
  have notZ : ∀ (z : {x // x ∈ Z}) j i, C.R j i ≠ z.1 := fun z j i e => ap.Z_far _ z.2 (e ▸ R_cpts C j i)
  have AZ : ∀ (x : {x // x ∈ A}) (z : {x // x ∈ Z}), x.1 ≠ z.1 := fun x z e => ap.AZ _ x.2 (e ▸ z.2)
  rcases d with p | j | x | z <;> rcases d' with p' | j' | x' | z' <;> simp only [bstart, bend]
  exacts [RL _ _ _ _, RL _ _ _ _, RL _ _ _ _, notZ _ _ _, RL _ _ _ _, RL _ _ _ _, RL _ _ _ _, notZ _ _ _,
    notA _ _ _, notA _ _ _, notA _ _ _, AZ _ _, RL _ _ _ _, RL _ _ _ _, RL _ _ _ _, notZ _ _ _]

/-! ## The demands -/

omit ap

/-- The length of the bridge from `x` to `y`: at least `2T`, and of the right residue. -/
noncomputable def blen (lev : ι → ZMod k) (B D : ℝ) (n : ℕ) (x y : ι) : ℕ := k * (2 * Tm B D n) + (lev y - lev x).val

lemma blen_spec (x y : ι) : 2 * Tm B D n ≤ blen lev B D n x y ∧ blen lev B D n x y ≤ Lm k B D n ∧
    lev y = lev x + (blen lev B D n x y : ZMod k) := by
  have k2 := H.k2
  haveI : NeZero k := ⟨by omega⟩
  have v := ZMod.val_lt (lev y - lev x)
  refine ⟨?_, ?_, ?_⟩
  · unfold blen; nlinarith
  · unfold blen Lm; nlinarith
  · unfold blen
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
    ring

variable [Nonempty ι]

noncomputable def demIII (d : Br C A Z) : Demand (fam lev P) (S3 C A Z) (Lm k B D n) :=
  bridgeDemand (mats H.walk) 0 (x := bstart C fz d) (y := bend C fa d) (bstart_S C fz d) (bend_S C fa d)
    (len := blen lev B D n (bstart C fz d) (bend C fa d)) (T := Tm B D n) (l := lsize lev) H.lpos
    (fun _ hs x y => H.maxP hs x y)
    (H.lowP (le_trans (by omega) (blen_spec H _ _).1) (blen_spec H _ _).2.2) (blen_spec H _ _).2.1

include ap

lemma demIII_mult : Mult (demIII (C := C) (fa := fa) (fz := fz) H) 1 := by
  intro x
  refine card_le_one.2 fun p hp q hq => ?_
  have h1 := (mem_filter.1 hp).2
  have h2 := (mem_filter.1 hq).2
  obtain ⟨d, e⟩ := p
  obtain ⟨d', e'⟩ := q
  have e1 := h1.trans h2.symm
  cases e <;> cases e'
  · change bend C fa d = bend C fa d' at e1
    rw [bend_inj H ap e1]
  · change bend C fa d = bstart C fz d' at e1
    exact absurd e1.symm (start_ne_end H ap _ _)
  · change bstart C fz d = bend C fa d' at e1
    exact absurd e1 (start_ne_end H ap _ _)
  · change bstart C fz d = bstart C fz d' at e1
    rw [bstart_inj H ap e1]

/-! ## The frame -/

/-- A simple path as a sequence. -/
structure Seq (P : ι → ι → ℝ) (x y : ι) (V : Finset ι) where
  e : ℕ
  w : ℕ → ι
  w0 : w 0 = x
  we : w e = y
  chain : ∀ i < e, P (w i) (w (i + 1)) ≠ 0
  inj : ∀ i i', i ≤ e → i' ≤ e → w i = w i' → i = i'
  mem : ∀ i ≤ e, w i ∈ V

omit H ap [Nonempty ι] in
lemma seq_of_path {M : ι → ι → ℝ} {x y : ι} {V : Finset ι} {p : List ι} (hp : PathIn M x y V p) :
    Nonempty (Seq M x y V) := by
  have pos : p ≠ [] := fun c => by
    have h1 := hp.head
    rw [c] at h1
    simp at h1
  have l := List.length_pos_iff.2 pos
  have get : ∀ i (hi : i < p.length), p.getD i x = p[i] := fun i hi => List.getD_eq_getElem _ _ hi
  refine ⟨⟨p.length - 1, fun i => p.getD i x, ?_, ?_, fun i hi => ?_, fun i i' h1 h2 c => ?_, fun i hi => ?_⟩⟩
  · have h1 := hp.head
    rw [List.head?_eq_getElem?] at h1
    change p.getD 0 x = x
    rw [List.getD_eq_getElem?_getD, h1]; rfl
  · have h1 := hp.last
    rw [List.getLast?_eq_getElem?] at h1
    change p.getD _ x = y
    rw [List.getD_eq_getElem?_getD, h1]; rfl
  · change M (p.getD i x) (p.getD (i + 1) x) ≠ 0
    rw [get i (by omega), get (i + 1) (by omega)]
    exact List.isChain_iff_getElem.1 hp.chain i (by omega)
  · change p.getD i x = p.getD i' x at c
    rw [get i (by omega), get i' (by omega)] at c
    exact hp.nodup.getElem_inj_iff.1 c
  · change p.getD i x ∈ V
    rw [get i (by omega)]
    exact hp.sub _ (List.getElem_mem _)

omit H ap [Nonempty ι] in
lemma reach_of_seq {r : ι → ι → Prop} (w : ℕ → ι) (e : ℕ) (h : ∀ i < e, r (w i) (w (i + 1))) :
    ∀ i j, i ≤ j → j ≤ e → ReflTransGen r (w i) (w j) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact .refl
  | succ j _ ih => intro hj; exact (ih (by omega)).tail (h j (by omega))

/-- What the two families give. -/
structure Net (lev : ι → ZMod k) (P : ι → ι → ℝ) (A Z : Finset ι) (V : Finset ι) (R : Finset (ι × ι)) : Prop where
  frame : Nonempty (Frame lev R P)
  subA : A ⊆ exits R
  offA : ∀ x ∈ A, x ∉ entries R
  subZ : Z ⊆ entries R
  offZ : ∀ x ∈ Z, x ∉ exits R
  touched : touchedBy R ⊆ V

theorem net_exists (ω : ∀ d, (demIII (C := C) (fa := fa) (fz := fz) H d).Om) {BS : Finset ι}
    {N : ι → ι → Prop} {J μ : ℕ} (ok : Success (demIII (C := C) (fa := fa) (fz := fz) H) BS N J μ ω) :
    ∃ R, Net lev P A Z (V1 ∪ allPts (demIII (C := C) (fa := fa) (fz := fz) H) ω) R := by
  letI := C.ne
  have path : ∀ d : Br C A Z, Nonempty (Seq P (bstart C fz d) (bend C fa d)
      (pts (demIII (C := C) (fa := fa) (fz := fz) H) ω d)) := by
    intro d
    have h := bridge_path (mats H.walk) 0 (bstart_S C fz d) (bend_S C fa d) H.lpos
      (fun _ hs x y => H.maxP hs x y)
      (H.lowP (le_trans (by omega) (blen_spec H (bstart C fz d) (bend C fa d)).1) (blen_spec H _ _).2.2)
      (blen_spec H _ _).2.1 (blen_spec H _ _).1 ω ok d rfl
    obtain ⟨p, hp⟩ := h
    exact seq_of_path hp
  obtain ⟨sq⟩ := Classical.nonempty_pi.2 path
  have pos : ∀ d, 1 ≤ (sq d).e := by
    intro d
    rcases Nat.eq_zero_or_pos (sq d).e with z | z
    · have h1 := (sq d).we
      rw [z, (sq d).w0] at h1
      exact absurd h1 (start_ne_end H ap d d)
    · exact z
  have inS : ∀ d i, i ≤ (sq d).e → (sq d).w i ∈ S3 C A Z →
      (sq d).w i = bstart C fz d ∨ (sq d).w i = bend C fa d := by
    intro d i hi hS
    obtain ⟨c, τ, l, q⟩ := (mem_pts _).1 ((sq d).mem i hi)
    obtain ⟨-, h2⟩ := ok.visit_S l (q ▸ hS)
    rw [← q, h2]
    cases c
    exacts [Or.inr rfl, Or.inl rfl]
  -- a point which is not the last one of its path
  have notlast : ∀ d i, i < (sq d).e → (sq d).w i ∈ S3 C A Z → (sq d).w i = bstart C fz d := by
    intro d i hi hS
    rcases inS d i hi.le hS with q | q
    · exact q
    · have := (sq d).inj _ _ hi.le le_rfl (q.trans (sq d).we.symm)
      omega
  have notfirst : ∀ d i, i < (sq d).e → (sq d).w (i + 1) ∈ S3 C A Z → (sq d).w (i + 1) = bend C fa d := by
    intro d i hi hS
    rcases inS d (i + 1) (by omega) hS with q | q
    · have := (sq d).inj _ _ (show i + 1 ≤ (sq d).e by omega) (Nat.zero_le _) (q.trans (sq d).w0.symm)
      omega
    · exact q
  have meet : ∀ d d' i i', i ≤ (sq d).e → i' ≤ (sq d').e → (sq d).w i = (sq d').w i' → d ≠ d' →
      (sq d).w i ∈ S3 C A Z := by
    intro d d' i i' hi hi' c ne
    exact ok.disjoint ne ((sq d).mem i hi) (c ▸ (sq d').mem i' hi')
  set R : Finset (ι × ι) := (univ.image fun p : Σ j, ZMod (C.s j) => (C.L p.1 p.2, C.R p.1 p.2)) ∪
    univ.biUnion fun d => (range (sq d).e).image fun i => ((sq d).w i, (sq d).w (i + 1)) with hR
  have memR : ∀ u v, (u, v) ∈ R ↔ (∃ j i, u = C.L j i ∧ v = C.R j i) ∨
      ∃ d i, i < (sq d).e ∧ u = (sq d).w i ∧ v = (sq d).w (i + 1) := by
    intro u v
    rw [hR, mem_union]
    refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨p, -, e⟩ := mem_image.1 h
      exact ⟨p.1, p.2, (Prod.ext_iff.1 e).1.symm, (Prod.ext_iff.1 e).2.symm⟩
    · obtain ⟨j, i, rfl, rfl⟩ := h
      exact mem_image.2 ⟨⟨j, i⟩, mem_univ _, rfl⟩
    · obtain ⟨d, -, h⟩ := mem_biUnion.1 h
      obtain ⟨i, hi, e⟩ := mem_image.1 h
      exact ⟨d, i, mem_range.1 hi, (Prod.ext_iff.1 e).1.symm, (Prod.ext_iff.1 e).2.symm⟩
    · obtain ⟨d, i, hi, rfl, rfl⟩ := h
      exact mem_biUnion.2 ⟨d, mem_univ _, mem_image.2 ⟨i, mem_range.2 hi, rfl⟩⟩
  have parc : ∀ d i, i < (sq d).e → ((sq d).w i, (sq d).w (i + 1)) ∈ R := fun d i hi =>
    (memR _ _).2 (Or.inr ⟨d, i, hi, rfl, rfl⟩)
  -- a point of a path which is not the last one is no `L`
  have notL : ∀ d i, i < (sq d).e → ∀ j i', C.L j i' ≠ (sq d).w i := by
    intro d i hi j i' c
    have h1 := notlast d i hi (c ▸ L_S3 C j i')
    rw [← c] at h1
    have RL : ∀ j i j' i', C.R j i ≠ C.L j' i' := fun j i j' i' e => by
      have h1 := congrArg lev e
      rw [C.levR, C.levL] at h1
      exact H.walk.two h1
    rcases d with p | q | x | z <;> simp only [bstart] at h1
    · exact RL _ _ _ _ h1.symm
    · exact RL _ _ _ _ h1.symm
    · exact ap.A_far _ x.2 (h1 ▸ L_cpts C j i')
    · exact RL _ _ _ _ h1.symm
  have notR : ∀ d i, i < (sq d).e → ∀ j i', C.R j i' ≠ (sq d).w (i + 1) := by
    intro d i hi j i' c
    have h1 := notfirst d i hi (c ▸ R_S3 C j i')
    rw [← c] at h1
    have RL : ∀ j i j' i', C.R j i ≠ C.L j' i' := fun j i j' i' e => by
      have h1 := congrArg lev e
      rw [C.levR, C.levL] at h1
      exact H.walk.two h1
    rcases d with p | q | x | z <;> simp only [bend] at h1
    · exact RL _ _ _ _ h1
    · exact RL _ _ _ _ h1
    · exact RL _ _ _ _ h1
    · exact ap.Z_far _ z.2 (h1 ▸ R_cpts C j i')
  have out : ∀ u v v', (u, v) ∈ R → (u, v') ∈ R → v = v' := by
    intro u v v' h1 h2
    rcases (memR _ _).1 h1 with ⟨j, i, e1, f1⟩ | ⟨d, i, hi, e1, f1⟩ <;>
      rcases (memR _ _).1 h2 with ⟨j', i', e2, f2⟩ | ⟨d', i', hi', e2, f2⟩
    · have c := C.injL (a₁ := ⟨j, i⟩) (a₂ := ⟨j', i'⟩) (e1.symm.trans e2)
      rw [f1, f2]
      exact congrArg (fun p : Σ j, ZMod (C.s j) => C.R p.1 p.2) c
    · exact absurd (e1.symm.trans e2) (notL d' i' hi' _ _)
    · exact absurd (e2.symm.trans e1) (notL d i hi _ _)
    · have c := e1.symm.trans e2
      by_cases dd : d = d'
      · subst dd
        have := (sq d).inj _ _ hi.le hi'.le c
        rw [f1, f2, this]
      · have hS := meet d d' i i' hi.le hi'.le c dd
        have a1 := notlast d i hi hS
        have a2 := notlast d' i' hi' (c ▸ hS)
        exact absurd (bstart_inj H ap (a1.symm.trans (c.trans a2))) dd
  have inn : ∀ u u' v, (u, v) ∈ R → (u', v) ∈ R → u = u' := by
    intro u u' v h1 h2
    rcases (memR _ _).1 h1 with ⟨j, i, e1, f1⟩ | ⟨d, i, hi, e1, f1⟩ <;>
      rcases (memR _ _).1 h2 with ⟨j', i', e2, f2⟩ | ⟨d', i', hi', e2, f2⟩
    · have c := C.injR (a₁ := ⟨j, i⟩) (a₂ := ⟨j', i'⟩) (f1.symm.trans f2)
      rw [e1, e2]
      exact congrArg (fun p : Σ j, ZMod (C.s j) => C.L p.1 p.2) c
    · exact absurd (f1.symm.trans f2) (notR d' i' hi' _ _)
    · exact absurd (f2.symm.trans f1) (notR d i hi _ _)
    · have c := f1.symm.trans f2
      by_cases dd : d = d'
      · subst dd
        have := (sq d).inj _ _ (show i + 1 ≤ (sq d).e by omega) (show i' + 1 ≤ (sq d).e by omega) c
        rw [e1, e2, show i = i' by omega]
      · have hS := meet d d' (i + 1) (i' + 1) (by omega) (by omega) c dd
        have a1 := notfirst d i hi hS
        have a2 := notfirst d' i' hi' (c ▸ hS)
        exact absurd (bend_inj H ap (a1.symm.trans (c.trans a2))) dd
  have supp : ∀ p ∈ R, P p.1 p.2 ≠ 0 := by
    rintro ⟨u, v⟩ hp
    rcases (memR _ _).1 hp with ⟨j, i, rfl, rfl⟩ | ⟨d, i, hi, rfl, rfl⟩
    · exact C.coupled j i
    · exact (sq d).chain i hi
  have wiring : PartialWiring lev R := by
    refine ⟨fun p hp q hq => ⟨fun e => ?_, fun e => ?_⟩, fun p hp => H.walk.step _ _ (supp p hp)⟩
    · exact out p.1 p.2 q.2 hp (e ▸ hq)
    · exact inn p.1 q.1 p.2 hp (e ▸ hq)
  -- the chains
  have along : ∀ d i j, i ≤ j → j ≤ (sq d).e → ReflTransGen (Arc R) ((sq d).w i) ((sq d).w j) :=
    fun d => reach_of_seq (sq d).w (sq d).e fun i hi => parc d i hi
  have full : ∀ d, ReflTransGen (Arc R) (bstart C fz d) (bend C fa d) := fun d => by
    have h := along d 0 (sq d).e (Nat.zero_le _) le_rfl
    rwa [(sq d).w0, (sq d).we] at h
  have frame : Frame lev R P := by
    refine ⟨m, C.s, C.ne, C.L, C.R, wiring, supp, C.even, C.injL, ?_, C.swapped, ?_, ?_, ?_⟩
    · exact fun j i => (memR _ _).2 (Or.inl ⟨j, i, rfl, rfl⟩)
    · intro j i h0 h1
      set d : Br C A Z := .inl ⟨j, ⟨i, h0, h1⟩⟩ with hd
      have h := reach_of_seq (r := fun u v => (u, v) ∈ R ∧ ∀ j' i', C.L j' i' ≠ u) (sq d).w (sq d).e
        (fun t ht => ⟨parc d t ht, notL d t ht⟩) 0 (sq d).e (Nat.zero_le _) le_rfl
      rwa [(sq d).w0, (sq d).we] at h
    · intro j j' jj
      have hj : j.val + 1 < m := by have := j'.isLt; omega
      have e : (⟨j.val + 1, hj⟩ : Fin m) = j' := Fin.ext jj.symm
      have h := full (.inr (.inl ⟨j, hj⟩))
      simp only [bstart, bend] at h
      rwa [e] at h
    · intro x hx
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.1 hx
      rcases (memR _ _).1 hp with ⟨j, i, rfl, rfl⟩ | ⟨d, i, hi, rfl, rfl⟩
      · exact Or.inl ⟨j, i, .refl⟩
      have up := along d 0 i (Nat.zero_le _) hi.le
      rw [(sq d).w0] at up
      have down := along d i (sq d).e hi.le le_rfl
      rw [(sq d).we] at down
      rcases d with p | q | x | z <;> simp only [bstart, bend] at up down
      · exact Or.inr ⟨_, _, up⟩
      · exact Or.inr ⟨_, _, up⟩
      · exact Or.inl ⟨_, _, down⟩
      · exact Or.inr ⟨_, _, up⟩
  refine ⟨R, ⟨frame⟩, fun x hx => ?_, fun x hx hc => ?_, fun x hx => ?_, fun x hx hc => ?_, fun x hx => ?_⟩
  · set d : Br C A Z := .inr (.inr (.inl ⟨x, hx⟩)) with hd
    have h := parc d 0 (pos d)
    rw [(sq d).w0] at h
    exact mem_image.2 ⟨_, h, rfl⟩
  · obtain ⟨⟨u, v⟩, hp, e⟩ := mem_image.1 hc
    change v = x at e
    have xS : x ∈ S3 C A Z := mem_union_left _ (mem_union_left _ hx)
    rcases (memR _ _).1 hp with ⟨j, i, -, f⟩ | ⟨d, i, hi, -, f⟩
    · exact ap.A_far _ hx (e ▸ f ▸ R_cpts C j i)
    · have c : (sq d).w (i + 1) = x := f.symm.trans e
      have h1 := notfirst d i hi (c ▸ xS)
      rw [c] at h1
      rcases d with p | q | y | z <;> simp only [bend] at h1
      · exact ap.A_far _ hx (h1 ▸ L_cpts C _ _)
      · exact ap.A_far _ hx (h1 ▸ L_cpts C _ _)
      · exact ap.A_far _ hx (h1 ▸ L_cpts C _ _)
      · exact ap.AZ _ hx (h1 ▸ z.2)
  · set d : Br C A Z := .inr (.inr (.inr ⟨x, hx⟩)) with hd
    have p1 := pos d
    have h := parc d ((sq d).e - 1) (by omega)
    rw [show (sq d).e - 1 + 1 = (sq d).e by omega, (sq d).we] at h
    exact mem_image.2 ⟨_, h, rfl⟩
  · obtain ⟨⟨u, v⟩, hp, e⟩ := mem_image.1 hc
    change u = x at e
    have xS : x ∈ S3 C A Z := mem_union_left _ (mem_union_right _ hx)
    rcases (memR _ _).1 hp with ⟨j, i, f, -⟩ | ⟨d, i, hi, f, -⟩
    · exact ap.Z_far _ hx (e ▸ f ▸ L_cpts C j i)
    · have c : (sq d).w i = x := f.symm.trans e
      have h1 := notlast d i hi (c ▸ xS)
      rw [c] at h1
      rcases d with p | q | y | z <;> simp only [bstart] at h1
      · exact ap.Z_far _ hx (h1 ▸ R_cpts C _ _)
      · exact ap.Z_far _ hx (h1 ▸ R_cpts C _ _)
      · exact ap.AZ _ y.2 (h1 ▸ hx)
      · exact ap.Z_far _ hx (h1 ▸ R_cpts C _ _)
  · have both : ∀ u v, (u, v) ∈ R → u ∈ V1 ∪ allPts (demIII (C := C) (fa := fa) (fz := fz) H) ω ∧
        v ∈ V1 ∪ allPts (demIII (C := C) (fa := fa) (fz := fz) H) ω := by
      intro u v hp
      rcases (memR _ _).1 hp with ⟨j, i, rfl, rfl⟩ | ⟨d, i, hi, rfl, rfl⟩
      · exact ⟨mem_union_left _ (C.memL _ _), mem_union_left _ (C.memR _ _)⟩
      · exact ⟨mem_union_right _ (mem_biUnion.2 ⟨d, mem_univ _, (sq d).mem i hi.le⟩),
          mem_union_right _ (mem_biUnion.2 ⟨d, mem_univ _, (sq d).mem (i + 1) (by omega)⟩)⟩
    rcases mem_union.1 hx with h | h <;> obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.1 h
    exacts [(both u v hp).1, (both u v hp).2]

end Realization.Families
