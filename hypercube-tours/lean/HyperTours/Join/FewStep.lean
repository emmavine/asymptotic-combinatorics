module

public import HyperTours.Join.Contacts
public import HyperTours.Join.Resample
public import HyperTours.Join.Finite
public import HyperTours.Skeleton

/-!
# `FewStep` (article, Lemma 7.2): level by level, then switches
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace HyperTours
namespace Join

variable {d b : ℕ}

lemma parNb_symm {e f : Sym2 (Cube d)} (h : e ∈ parNb f) : f ∈ parNb e := by
  obtain ⟨hne, hi⟩ := mem_erase.1 h
  obtain ⟨i, -, rfl⟩ := mem_image.1 hi
  refine mem_erase.2 ⟨Ne.symm hne, mem_image.2 ⟨i, mem_univ _, ?_⟩⟩
  have inv : Function.Involutive (flipAt (d := d) i) := fun x => by
    unfold flipAt
    rw [Function.update_self, Function.update_idem, Bool.not_not, Function.update_eq_self]
  rw [Sym2.map_map, inv.comp_self, Sym2.map_id, id]

/-- The marks of the horizontal edges of layer `y`. -/
def lay (y : Cube b) (Y : Sym2 (Cube (d + b)) → ℝ) : Sym2 (Cube d) → ℝ :=
  fun e => Y (inLayer y e)

lemma inLayer_layer {y y' : Cube b} {e e' : Sym2 (Cube d)} (h : inLayer y e = inLayer y' e') :
    y = y' := by
  have h1 : Fin.append e.out.1 y ∈ inLayer y' e' := h ▸ Sym2.mem_map.2 ⟨_, e.out_fst_mem, rfl⟩
  obtain ⟨w, -, hw⟩ := Sym2.mem_map.1 h1
  exact (append_inj.1 hw).2.symm

lemma inLayer_injective (y : Cube b) : Function.Injective (inLayer (d := d) y) := by
  refine Sym2.map.injective fun u u' h => (append_inj.1 h).1

variable (P : Params) (s β C : ℝ)

/-- What a layer has to deliver. -/
def Gd (R : Finset (Sym2 (Cube d))) (Z : Sym2 (Cube d) → ℝ) (M : Finset (Sym2 (Cube d))) :
    Prop :=
  GoodFactor P d R Z M ∧ ∑ e ∈ M \ R, wt s d Z e ≤ β * 2 ^ d ∧
    ∑ e ∈ M \ R, wt s d Z e ^ P.a ≤ C * 2 ^ d

open Classical in
noncomputable def gset (R : Finset (Sym2 (Cube d))) (Z : Sym2 (Cube d) → ℝ) :
    Finset (Finset (Sym2 (Cube d))) := univ.filter fun M => Gd P s β C R Z M

/-- The fixed rule. -/
noncomputable def pickM (G : Finset (Finset (Sym2 (Cube d)))) : Finset (Sym2 (Cube d)) :=
  if h : G.Nonempty then h.choose else ∅

lemma mem_gset {R : Finset (Sym2 (Cube d))} {Z : Sym2 (Cube d) → ℝ} {M} :
    M ∈ gset P s β C R Z ↔ Gd P s β C R Z M := by
  classical
  simp [gset]

lemma pickM_spec {R : Finset (Sym2 (Cube d))} {Z : Sym2 (Cube d) → ℝ}
    (h : (gset P s β C R Z).Nonempty) : Gd P s β C R Z (pickM (gset P s β C R Z)) := by
  unfold pickM
  rw [dif_pos h]
  exact (mem_gset P s β C).1 h.choose_spec

lemma measurable_ncard {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (p : Ω → ι → Prop)
    (h : ∀ i, MeasurableSet {x | p x i}) : Measurable fun x => ({i | p x i}.ncard : ℝ) := by
  classical
  have : (fun x => ({i | p x i}.ncard : ℝ))
      = fun x => ∑ i, {x | p x i}.indicator (fun _ => (1:ℝ)) x := by
    funext x
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter]
    push_cast
    exact sum_congr rfl fun i _ => by simp [Set.indicator_apply]
  rw [this]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (h i)

lemma measurableSet_eligible (R : Finset (Sym2 (Cube d))) (e : Sym2 (Cube d)) :
    MeasurableSet {Z : Sym2 (Cube d) → ℝ | Eligible P d R Z e} := by
  have h2 : ∀ f, MeasurableSet {Z : Sym2 (Cube d) → ℝ |
      ({e' | e' ∈ parNb f ∧ Z e' ≤ P.h0 d}.ncard : ℝ) ≤ (d : ℝ) ^ (2 * P.θ)} := by
    intro f
    refine measurableSet_le (measurable_ncard
      (fun (Z : Sym2 (Cube d) → ℝ) e' => e' ∈ parNb f ∧ Z e' ≤ P.h0 d) fun e' => ?_)
      measurable_const
    exact (MeasurableSet.const (e' ∈ parNb f)).inter
      (measurableSet_le (measurable_pi_apply e') measurable_const)
  have : {Z : Sym2 (Cube d) → ℝ | Eligible P d R Z e}
      = {_Z | e ∈ (Q d).edgeSet ∧ e ∉ R} ∩ {Z | Z e ≤ P.h0 d} ∩ ⋂ f ∈ parNb e,
        {Z | ({e' | e' ∈ parNb f ∧ Z e' ≤ P.h0 d}.ncard : ℝ) ≤ (d : ℝ) ^ (2 * P.θ)} := by
    ext Z
    simp only [Eligible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [this]
  exact ((MeasurableSet.const _).inter
    (measurableSet_le (measurable_pi_apply e) measurable_const)).inter
    ((parNb e).measurableSet_biInter fun f _ => h2 f)

lemma measurable_wt (e : Sym2 (Cube d)) : Measurable fun Z => wt s d Z e := by
  unfold wt
  exact (((measurable_pi_apply e).max measurable_const).const_mul _).pow_const _

lemma measurableSet_Gd (R M : Finset (Sym2 (Cube d))) :
    MeasurableSet {Z | Gd P s β C R Z M} := by
  have h1 : MeasurableSet {Z : Sym2 (Cube d) → ℝ |
      ({e | e ∈ M \ R ∧ ¬ Eligible P d R Z e}.ncard : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-P.τ - 3)} := by
    refine measurableSet_le (measurable_ncard
      (fun Z e => e ∈ M \ R ∧ ¬ Eligible P d R Z e) fun e => ?_) measurable_const
    exact (MeasurableSet.const (e ∈ M \ R)).inter (measurableSet_eligible P R e).compl
  have : {Z | Gd P s β C R Z M}
      = {_Z | IsTwoFactor (Q d) M ∧ R ⊆ M ∧
          (numShort M (P.ℓ d) : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-P.τ - 3)}
        ∩ {Z | ({e | e ∈ M \ R ∧ ¬ Eligible P d R Z e}.ncard : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-P.τ - 3)}
        ∩ {Z | ∑ e ∈ M \ R, wt s d Z e ≤ β * 2 ^ d}
        ∩ {Z | ∑ e ∈ M \ R, wt s d Z e ^ P.a ≤ C * 2 ^ d} := by
    ext Z
    simp only [Gd, GoodFactor, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [this]
  refine (((MeasurableSet.const _).inter h1).inter ?_).inter ?_
  · exact measurableSet_le (Finset.measurable_sum _ fun e _ => measurable_wt s e) measurable_const
  · exact measurableSet_le (Finset.measurable_sum _ fun e _ => (measurable_wt s e).pow_const _)
      measurable_const

lemma fm_gset (R : Finset (Sym2 (Cube d))) : FM (gset P s β C R) := by
  refine FM.finset fun M => ?_
  simp only [mem_gset]
  exact measurableSet_Gd P s β C R M

/-! ## The process -/

/-- Contacts chosen so far, and the factors. -/
abbrev St (d b : ℕ) := Finset (Contact d b) × (Cube b → Finset (Sym2 (Cube d)))

/-- The hypotheses of `Contacts` at level `h`. -/
def Cond (h : ℕ) (D : (Cube b → Finset (Sym2 (Cube d))) × (Cube b → Finset (Sym2 (Cube d))) ×
    (Cube b → Finset (Sym2 (Cube d)))) : Prop :=
  ∀ y, level y = h → Admissible P d (D.2.1 y) ∧ IsTwoFactor (Q d) (D.1 y) ∧ D.2.1 y ⊆ D.1 y ∧
    D.2.2 y ⊆ D.1 y \ D.2.1 y ∧
    (∀ f ∈ (Q d).edgeSet, (#(parNb f ∩ D.2.2 y) : ℝ) ≤ (d : ℝ) ^ (2 * P.θ)) ∧
    (numShort (D.1 y) (P.ℓ d) : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-P.τ - 3) ∧
    (#((D.1 y \ D.2.1 y) \ D.2.2 y) : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-P.τ - 3)

/-- The conclusion of `Contacts`. -/
structure Sel (h : ℕ) (D : (Cube b → Finset (Sym2 (Cube d))) × (Cube b → Finset (Sym2 (Cube d))) ×
    (Cube b → Finset (Sym2 (Cube d))))
    (sel : (Sym2 (Cube (d + b)) → ℝ) → Finset (Contact d b)) : Prop where
  meas : ∀ c, MeasurableSet {Y | c ∈ sel Y}
  loc : ∀ Y Y', (∀ (u : Cube d) (y z : Cube b), level y = h → level z + 1 = h →
    Y (vert u y z) = Y' (vert u y z)) → sel Y = sel Y'
  props : ∀ Y, (∀ c ∈ sel Y, level c.1 = h ∧ (Q b).Adj c.1 c.2.2 ∧ level c.2.2 + 1 = h ∧
      c.2.1 ∈ D.2.2 c.1 ∧ (∀ u ∈ c.2.1, Y (vert u c.1 c.2.2) ≤ P.h1 d) ∧
      (∀ u ∈ c.2.1, P.ℓ d < ((gr (D.1 c.1)).connectedComponentMk u).supp.ncard)) ∧
    (∀ c ∈ sel Y, ∀ c' ∈ sel Y, c.2.2 = c'.2.2 → ∀ u, u ∈ c.2.1 → u ∈ c'.2.1 → c = c') ∧
    (∀ c ∈ sel Y, ∀ c' ∈ sel Y, c.1 = c'.1 → ∀ u u', u ∈ c.2.1 → u' ∈ c'.2.1 →
      (gr (D.1 c.1)).Reachable u u' → c = c') ∧
    (∀ z, Admissible P d (reservedBy (sel Y) z))
  mean : ∫ Y, ∑ y ∈ univ.filter (fun y => level y = h), (unserved D.1 (sel Y) y : ℝ)
      ∂marks (d + b)
    ≤ 4 * #(univ.filter fun y : Cube b => level y = h) * (2 ^ d * (d : ℝ) ^ (-P.τ - 2))

/-- What is needed from `Contacts` for one size. -/
def HasSel (d b : ℕ) : Prop :=
  ∀ h : ℕ, b ≤ 3 * h → h ≤ b → ∀ D : (Cube b → Finset (Sym2 (Cube d))) ×
    (Cube b → Finset (Sym2 (Cube d))) × (Cube b → Finset (Sym2 (Cube d))),
    Cond P h D → ∃ sel, Sel P h D sel

open Classical in
noncomputable def selF (h : ℕ) (D : (Cube b → Finset (Sym2 (Cube d))) ×
    (Cube b → Finset (Sym2 (Cube d))) × (Cube b → Finset (Sym2 (Cube d))))
    (Y : Sym2 (Cube (d + b)) → ℝ) : Finset (Contact d b) :=
  if H : ∃ sel, b ≤ 3 * h ∧ Sel P h D sel then H.choose Y else ∅

lemma selF_cases (h : ℕ) (D : (Cube b → Finset (Sym2 (Cube d))) ×
    (Cube b → Finset (Sym2 (Cube d))) × (Cube b → Finset (Sym2 (Cube d)))) :
    (∃ sel, b ≤ 3 * h ∧ Sel P h D sel ∧ selF P h D = sel) ∨ selF P h D = fun _ => ∅ := by
  classical
  by_cases H : ∃ sel, b ≤ 3 * h ∧ Sel P h D sel
  · refine Or.inl ⟨H.choose, H.choose_spec.1, H.choose_spec.2, funext fun Y => ?_⟩
    unfold selF; rw [dif_pos H]
  · refine Or.inr (funext fun Y => ?_)
    unfold selF; rw [dif_neg H]

lemma fm_selF (h : ℕ) (D : (Cube b → Finset (Sym2 (Cube d))) ×
    (Cube b → Finset (Sym2 (Cube d))) × (Cube b → Finset (Sym2 (Cube d)))) :
    FM (selF P h D) := by
  rcases selF_cases P h D with ⟨sel, -, hs, e⟩ | e
  · rw [e]; exact FM.finset hs.meas
  · rw [e]; exact FM.const _

/-- The factors at level `h`. -/
noncomputable def newM (h : ℕ) (x : St d b) (Y : Sym2 (Cube (d + b)) → ℝ) (y : Cube b) :
    Finset (Sym2 (Cube d)) :=
  if level y = h then pickM (gset P s β C (reservedBy x.1 y) (lay y Y)) else x.2 y

open Classical in
noncomputable def elig (R M : Finset (Sym2 (Cube d))) (Z : Sym2 (Cube d) → ℝ) :
    Finset (Sym2 (Cube d)) := (M \ R).filter fun e => Eligible P d R Z e

noncomputable def dat (h : ℕ) (x : St d b) (Y : Sym2 (Cube (d + b)) → ℝ) :
    (Cube b → Finset (Sym2 (Cube d))) × (Cube b → Finset (Sym2 (Cube d))) ×
      (Cube b → Finset (Sym2 (Cube d))) :=
  (newM P s β C h x Y, fun y => reservedBy x.1 y,
    fun y => if level y = h then elig P (reservedBy x.1 y) (newM P s β C h x Y y) (lay y Y)
      else ∅)

noncomputable def step (h : ℕ) (x : St d b) (Y : Sym2 (Cube (d + b)) → ℝ) : St d b :=
  (x.1 ∪ selF P h (dat P s β C h x Y) Y, newM P s β C h x Y)

/-- The state after the levels `b, b-1, ..., b-j+1`. -/
noncomputable def st : ℕ → (Sym2 (Cube (d + b)) → ℝ) → St d b
  | 0, _ => (∅, fun _ => ∅)
  | j + 1, Y => step P s β C (b - j) (st j Y) Y

lemma measurable_lay (y : Cube b) : Measurable (lay (d := d) y) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma fm_newM (h : ℕ) (x : St d b) : FM (newM P s β C h x) := by
  refine FM.pi fun y => ?_
  unfold newM
  split_ifs
  · refine FM.comp (fun a => ?_) pickM
    exact measurable_lay y (fm_gset P s β C _ a)
  · exact FM.const _

lemma fm_elig (R M : Finset (Sym2 (Cube d))) : FM (elig P R M) := by
  refine FM.finset fun e => ?_
  classical
  simp only [elig, mem_filter]
  exact (MeasurableSet.const _).inter (measurableSet_eligible P R e)

lemma fm_step (h : ℕ) (x : St d b) : FM (step P s β C h x) := by
  have hM := fm_newM P s β C h x
  have hE : FM (fun Y y => if level y = h then
      elig P (reservedBy x.1 y) (newM P s β C h x Y y) (lay y Y) else ∅) := by
    refine FM.pi fun y => ?_
    split_ifs
    swap
    · exact FM.const _
    refine FM.bind (f := fun Y => newM P s β C h x Y y) (hM.comp fun M => M y)
      (g := fun M Y => elig P (reservedBy x.1 y) M (lay y Y)) fun M a => ?_
    exact measurable_lay y (fm_elig P _ M a)
  have hD : FM (dat P s β C h x) := hM.pair ((FM.const _).pair hE)
  have hS : FM (fun Y => selF P h (dat P s β C h x Y) Y) :=
    FM.bind hD (g := fun D Y => selF P h D Y) fun D => fm_selF P h D
  exact (hS.comp fun S => x.1 ∪ S).pair hM

lemma fm_st (j : ℕ) : FM (st (d := d) (b := b) P s β C j) := by
  induction j with
  | zero => exact FM.const _
  | succ j ih =>
    exact FM.bind ih (g := fun x Y => step P s β C (b - j) x Y) fun x => fm_step P s β C _ x

/-! ## The coordinates which are used -/

/-- Horizontal edges of level `h`. -/
def T1 (h : ℕ) : Finset (Sym2 (Cube (d + b))) :=
  (univ.filter fun y : Cube b => level y = h).biUnion fun y => univ.image (inLayer y)

/-- Vertical edges from level `h` to level `h - 1`. -/
def T2 (h : ℕ) : Finset (Sym2 (Cube (d + b))) :=
  (univ.filter fun p : Cube d × Cube b × Cube b => level p.2.1 = h ∧ level p.2.2 + 1 = h).image
    fun p => vert p.1 p.2.1 p.2.2

/-- The coordinates of the levels above `b - j`. -/
def Past (j : ℕ) : Finset (Sym2 (Cube (d + b))) :=
  (range j).biUnion fun i => T1 (b - i) ∪ T2 (b - i)

lemma past_succ (j : ℕ) : Past (d := d) (b := b) (j + 1) = Past j ∪ (T1 (b - j) ∪ T2 (b - j)) := by
  unfold Past
  rw [range_add_one, biUnion_insert, union_comm]

lemma mem_T1 {h : ℕ} {y : Cube b} (hy : level y = h) (e : Sym2 (Cube d)) :
    inLayer y e ∈ T1 (d := d) (b := b) h :=
  mem_biUnion.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩, mem_image_of_mem _ (mem_univ _)⟩

lemma mem_T2 {h : ℕ} {y z : Cube b} (hy : level y = h) (hz : level z + 1 = h) (u : Cube d) :
    vert u y z ∈ T2 (d := d) (b := b) h :=
  mem_image.2 ⟨(u, y, z), mem_filter.2 ⟨mem_univ _, hy, hz⟩, rfl⟩

lemma T1_cases {h : ℕ} {f : Sym2 (Cube (d + b))} (hf : f ∈ T1 (d := d) (b := b) h) :
    ∃ y e, level y = h ∧ f = inLayer y e := by
  obtain ⟨y, hy, he⟩ := mem_biUnion.1 hf
  obtain ⟨e, -, rfl⟩ := mem_image.1 he
  exact ⟨y, e, (mem_filter.1 hy).2, rfl⟩

lemma T2_cases {h : ℕ} {f : Sym2 (Cube (d + b))} (hf : f ∈ T2 (d := d) (b := b) h) :
    ∃ u y z, level y = h ∧ level z + 1 = h ∧ f = vert u y z := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hf
  obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2
  exact ⟨_, _, _, h1, h2, rfl⟩

lemma inLayer_ne_vert' {y : Cube b} {e : Sym2 (Cube d)} {u : Cube d} {y' z' : Cube b}
    (h : y' ≠ z') : inLayer y e ≠ vert u y' z' := inLayer_ne_vert h

lemma T1_T1 {h h' : ℕ} (hne : h ≠ h') : Disjoint (T1 (d := d) (b := b) h) (T1 h') := by
  refine disjoint_left.2 fun f hf hf' => ?_
  obtain ⟨y, e, hy, rfl⟩ := T1_cases hf
  obtain ⟨y', e', hy', he⟩ := T1_cases hf'
  exact hne (by rw [← hy, ← hy', inLayer_layer he])

lemma T1_T2 (h h' : ℕ) : Disjoint (T1 (d := d) (b := b) h) (T2 h') := by
  refine disjoint_left.2 fun f hf hf' => ?_
  obtain ⟨y, e, -, rfl⟩ := T1_cases hf
  obtain ⟨u, y', z', h1, h2, he⟩ := T2_cases hf'
  exact inLayer_ne_vert' (fun hh => by rw [hh] at h1; omega) he

lemma T2_T2 {h h' : ℕ} (hne : h ≠ h') : Disjoint (T2 (d := d) (b := b) h) (T2 h') := by
  refine disjoint_left.2 fun f hf hf' => ?_
  obtain ⟨u, y, z, h1, h2, rfl⟩ := T2_cases hf
  obtain ⟨u', y', z', h3, h4, he⟩ := T2_cases hf'
  apply hne
  unfold vert at he
  rcases Sym2.eq_iff.1 he with ⟨e1, -⟩ | ⟨e1, e2⟩
  · rw [← h1, ← h3, (append_inj.1 e1).2]
  · have a1 := (append_inj.1 e1).2
    have a2 := (append_inj.1 e2).2
    rw [a1] at h1
    rw [a2] at h2
    omega

lemma past_T1 {j : ℕ} (hj : j ≤ b) : Disjoint (Past (d := d) (b := b) j) (T1 (b - j)) := by
  unfold Past
  rw [disjoint_biUnion_left]
  intro i hi
  rw [mem_range] at hi
  rw [disjoint_union_left]
  exact ⟨T1_T1 (by omega), (T1_T2 _ _).symm⟩

lemma past_T2 {j : ℕ} (hj : j ≤ b) :
    Disjoint (Past (d := d) (b := b) j ∪ T1 (b - j)) (T2 (b - j)) := by
  rw [disjoint_union_left]
  refine ⟨?_, T1_T2 _ _⟩
  unfold Past
  rw [disjoint_biUnion_left]
  intro i hi
  rw [mem_range] at hi
  rw [disjoint_union_left]
  exact ⟨T1_T2 _ _, T2_T2 (by omega)⟩

lemma selF_loc (h : ℕ) (D) {Y Y' : Sym2 (Cube (d + b)) → ℝ}
    (H : ∀ f ∈ T2 (d := d) (b := b) h, Y f = Y' f) : selF P h D Y = selF P h D Y' := by
  rcases selF_cases P h D with ⟨sel, -, hs, e⟩ | e
  · rw [e]
    exact hs.loc _ _ fun u y z hy hz => H _ (mem_T2 hy hz u)
  · rw [e]

lemma newM_loc (h : ℕ) (x : St d b) {Y Y' : Sym2 (Cube (d + b)) → ℝ}
    (H : ∀ f ∈ T1 (d := d) (b := b) h, Y f = Y' f) :
    newM P s β C h x Y = newM P s β C h x Y' ∧ dat P s β C h x Y = dat P s β C h x Y' := by
  have hl : ∀ y : Cube b, level y = h → lay y Y = lay (d := d) y Y' := fun y hy =>
    funext fun e => H _ (mem_T1 hy e)
  have hM : newM P s β C h x Y = newM P s β C h x Y' := by
    funext y
    unfold newM
    split_ifs with hy
    · rw [hl y hy]
    · rfl
  refine ⟨hM, ?_⟩
  unfold dat
  rw [hM]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  dsimp only
  split_ifs with hy
  · rw [hl y hy]
  · rfl

/-- The state after `j` levels only depends on the coordinates of these levels. -/
lemma st_loc (j : ℕ) {Y Y' : Sym2 (Cube (d + b)) → ℝ}
    (H : ∀ f ∈ Past (d := d) (b := b) j, Y f = Y' f) : st P s β C j Y = st P s β C j Y' := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [past_succ] at H
    have h0 := ih fun f hf => H f (mem_union_left _ hf)
    have h1 := newM_loc P s β C (b - j) (st P s β C j Y) (Y := Y) (Y' := Y') fun f hf =>
      H f (mem_union_right _ (mem_union_left _ hf))
    have h2 := selF_loc P (b - j) (dat P s β C (b - j) (st P s β C j Y) Y') (Y := Y) (Y' := Y')
      fun f hf => H f (mem_union_right _ (mem_union_right _ hf))
    change step P s β C (b - j) (st P s β C j Y) Y = step P s β C (b - j) (st P s β C j Y') Y'
    rw [← h0]
    unfold step
    rw [h1.1, h1.2, h2]

/-! ## Invariants -/

/-- What holds, for every value of the marks, after `j` levels. -/
structure Inv (j : ℕ) (x : St d b) (Y : Sym2 (Cube (d + b)) → ℝ) : Prop where
  lev : ∀ c ∈ x.1, b < level c.1 + j ∧ level c.2.2 + 1 = level c.1 ∧ (Q b).Adj c.1 c.2.2
  src : ∀ c ∈ x.1, c.2.1 ∈ x.2 c.1 ∧ c.2.1 ∉ reservedBy x.1 c.1
  marks : ∀ c ∈ x.1, ∀ u ∈ c.2.1, Y (vert u c.1 c.2.2) ≤ P.h1 d
  long : ∀ c ∈ x.1, ∀ u ∈ c.2.1, P.ℓ d < ((gr (x.2 c.1)).connectedComponentMk u).supp.ncard
  adm : ∀ z, Admissible P d (reservedBy x.1 z)
  disj : ∀ c ∈ x.1, ∀ c' ∈ x.1, c.2.2 = c'.2.2 → ∀ u, u ∈ c.2.1 → u ∈ c'.2.1 → c = c'
  one : ∀ c ∈ x.1, ∀ c' ∈ x.1, c.1 = c'.1 → ∀ u u', u ∈ c.2.1 → u' ∈ c'.2.1 →
    (gr (x.2 c.1)).Reachable u u' → c = c'

lemma reservedBy_union (A B : Finset (Contact d b)) (z : Cube b) :
    reservedBy (A ∪ B) z = reservedBy A z ∪ reservedBy B z := by
  unfold reservedBy
  rw [filter_union, image_union]

lemma reservedBy_empty_of {A : Finset (Contact d b)} {z : Cube b} (h : ∀ c ∈ A, c.2.2 ≠ z) :
    reservedBy A z = ∅ := by
  unfold reservedBy
  rw [filter_eq_empty_iff.2 fun c hc => h c hc, image_empty]

/-- What the new contacts satisfy. -/
lemma new_props (h : ℕ) (D) (Y : Sym2 (Cube (d + b)) → ℝ) :
    (∀ c ∈ selF P h D Y, level c.1 = h ∧ (Q b).Adj c.1 c.2.2 ∧ level c.2.2 + 1 = h ∧
      c.2.1 ∈ D.2.2 c.1 ∧ (∀ u ∈ c.2.1, Y (vert u c.1 c.2.2) ≤ P.h1 d) ∧
      (∀ u ∈ c.2.1, P.ℓ d < ((gr (D.1 c.1)).connectedComponentMk u).supp.ncard)) ∧
    (∀ c ∈ selF P h D Y, ∀ c' ∈ selF P h D Y, c.2.2 = c'.2.2 → ∀ u, u ∈ c.2.1 → u ∈ c'.2.1 →
      c = c') ∧
    (∀ c ∈ selF P h D Y, ∀ c' ∈ selF P h D Y, c.1 = c'.1 → ∀ u u', u ∈ c.2.1 → u' ∈ c'.2.1 →
      (gr (D.1 c.1)).Reachable u u' → c = c') ∧
    (∀ z, Admissible P d (reservedBy (selF P h D Y) z)) := by
  rcases selF_cases P h D with ⟨sel, -, hs, e⟩ | e
  · rw [e]; exact hs.props Y
  · rw [e]
    refine ⟨by simp, by simp, by simp, fun z => ?_⟩
    rw [reservedBy_empty_of (by simp)]
    exact admissible_empty P d

lemma inv (j : ℕ) (hj : j ≤ b + 1) (Y : Sym2 (Cube (d + b)) → ℝ) :
    Inv P j (st (d := d) (b := b) P s β C j Y) Y := by
  induction j with
  | zero =>
    refine ⟨by simp [st], by simp [st], by simp [st], by simp [st], fun z => ?_, by simp [st],
      by simp [st]⟩
    rw [reservedBy_empty_of (by simp [st])]
    exact admissible_empty P d
  | succ j ih =>
    have I := ih (by omega)
    set x := st (d := d) (b := b) P s β C j Y with hx
    set h := b - j with hh
    set D := dat P s β C h x Y with hD
    obtain ⟨n1, n2, n3, n4⟩ := new_props P h D Y
    set N := selF P h D Y with hN
    set M' := newM P s β C h x Y with hM'
    have hst : st (d := d) (b := b) P s β C (j + 1) Y = (x.1 ∪ N, M') := rfl
    have D1 : D.1 = M' := rfl
    have oldlev : ∀ c ∈ x.1, h < level c.1 := fun c hc => by
      have := (I.lev c hc).1
      omega
    have oldM : ∀ c ∈ x.1, M' c.1 = x.2 c.1 := fun c hc => by
      have := oldlev c hc
      exact if_neg (by omega)
    have oldR : ∀ c ∈ x.1, reservedBy (x.1 ∪ N) c.1 = reservedBy x.1 c.1 := by
      intro c hc
      rw [reservedBy_union, reservedBy_empty_of (A := N), union_empty]
      intro c' hc' e
      have h1 := (n1 c' hc').2.2.1
      have := oldlev c hc
      rw [e] at h1
      omega
    have newR : ∀ c ∈ N, reservedBy (x.1 ∪ N) c.1 = reservedBy x.1 c.1 := by
      intro c hc
      rw [reservedBy_union, reservedBy_empty_of (A := N), union_empty]
      intro c' hc' e
      have h1 := (n1 c' hc').2.2.1
      have h2 := (n1 c hc).1
      rw [e] at h1
      omega
    have newE : ∀ c ∈ N, c.2.1 ∈ M' c.1 ∧ c.2.1 ∉ reservedBy x.1 c.1 := by
      intro c hc
      have h1 := (n1 c hc).2.2.2.1
      have h2 : D.2.2 c.1 = elig P (reservedBy x.1 c.1) (M' c.1) (lay c.1 Y) :=
        if_pos (n1 c hc).1
      rw [h2] at h1
      classical
      exact mem_sdiff.1 (mem_filter.1 h1).1
    rw [hst]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases mem_union.1 hc with hc | hc
      · have := I.lev c hc
        exact ⟨by omega, this.2⟩
      · have := n1 c hc
        exact ⟨by omega, by rw [this.1]; exact this.2.2.1, this.2.1⟩
    · intro c hc
      dsimp only
      rcases mem_union.1 hc with hc | hc
      · rw [oldM c hc, oldR c hc]; exact I.src c hc
      · rw [newR c hc]; exact newE c hc
    · intro c hc u hu
      rcases mem_union.1 hc with hc | hc
      · exact I.marks c hc u hu
      · exact (n1 c hc).2.2.2.2.1 u hu
    · intro c hc u hu
      dsimp only
      rcases mem_union.1 hc with hc | hc
      · rw [oldM c hc]; exact I.long c hc u hu
      · exact (n1 c hc).2.2.2.2.2 u hu
    · intro z
      dsimp only
      rw [reservedBy_union]
      by_cases hz : level z + 1 = h
      · rw [reservedBy_empty_of (A := x.1), empty_union]
        · exact n4 z
        intro c hc e
        have h1 := (I.lev c hc).2.1
        have := oldlev c hc
        rw [e] at h1
        omega
      · rw [reservedBy_empty_of (A := N), union_empty]
        · exact I.adm z
        intro c hc e
        exact hz (e ▸ (n1 c hc).2.2.1)
    · intro c hc c' hc' hz u hu hu'
      have cross : ∀ a ∈ x.1, ∀ a' ∈ N, a.2.2 ≠ a'.2.2 := by
        intro a ha a' ha' e
        have h1 := (I.lev a ha).2.1
        have h2 := (n1 a' ha').2.2.1
        have := oldlev a ha
        rw [e] at h1
        omega
      rcases mem_union.1 hc with hc | hc <;> rcases mem_union.1 hc' with hc' | hc'
      · exact I.disj c hc c' hc' hz u hu hu'
      · exact absurd hz (cross c hc c' hc')
      · exact absurd hz.symm (cross c' hc' c hc)
      · exact n2 c hc c' hc' hz u hu hu'
    · intro c hc c' hc' hy u u' hu hu' hr
      dsimp only at hr
      have cross : ∀ a ∈ x.1, ∀ a' ∈ N, a.1 ≠ a'.1 := by
        intro a ha a' ha' e
        have h1 := (n1 a' ha').1
        have := oldlev a ha
        rw [e] at this
        omega
      rcases mem_union.1 hc with hc | hc <;> rcases mem_union.1 hc' with hc' | hc'
      · rw [oldM c hc] at hr
        exact I.one c hc c' hc' hy u u' hu hu' hr
      · exact absurd hy (cross c hc c' hc')
      · exact absurd hy.symm (cross c' hc' c hc)
      · exact n3 c hc c' hc' hy u u' hu hu' (by rw [D1]; exact hr)

/-! ## The good events -/

/-- All layers of level `b - j` have a good factor. -/
def Good (j : ℕ) : Set (Sym2 (Cube (d + b)) → ℝ) :=
  {Y | ∀ y : Cube b, level y = b - j →
    (gset P s β C (reservedBy (st P s β C j Y).1 y) (lay y Y)).Nonempty}

/-- Few cycles of level `b - j` send no contact. -/
def Count (j : ℕ) : Set (Sym2 (Cube (d + b)) → ℝ) :=
  {Y | b ≤ 3 * (b - j) →
    ∑ y ∈ univ.filter (fun y : Cube b => level y = b - j),
      (unserved (st P s β C (j + 1) Y).2 (st P s β C (j + 1) Y).1 y : ℝ)
    ≤ 8 * #(univ.filter fun y : Cube b => level y = b - j) * (2 ^ d * (d : ℝ) ^ (-P.τ - 2))}

def Ev (j : ℕ) : Set (Sym2 (Cube (d + b)) → ℝ) :=
  ⋂ i ∈ range j, Good P s β C i ∩ Count P s β C i

lemma measurableSet_Good (j : ℕ) : MeasurableSet (Good (d := d) (b := b) P s β C j) := by
  have : Good (d := d) (b := b) P s β C j = ⋂ y ∈ univ.filter (fun y : Cube b => level y = b - j),
      {Y | (gset P s β C (reservedBy (st P s β C j Y).1 y) (lay y Y)).Nonempty} := by
    ext Y; simp [Good]
  rw [this]
  refine Finset.measurableSet_biInter _ fun y _ => ?_
  have h : FM (fun Y => gset P s β C (reservedBy (st (d := d) (b := b) P s β C j Y).1 y)
      (lay y Y)) := by
    refine FM.bind (fm_st P s β C j) (g := fun x Y => gset P s β C (reservedBy x.1 y) (lay y Y))
      fun x a => ?_
    exact measurable_lay y (fm_gset P s β C _ a)
  exact h.set fun G => G.Nonempty

lemma measurableSet_Count (j : ℕ) : MeasurableSet (Count (d := d) (b := b) P s β C j) :=
  (fm_st P s β C (j + 1)).set fun x => b ≤ 3 * (b - j) →
    ∑ y ∈ univ.filter (fun y : Cube b => level y = b - j), (unserved x.2 x.1 y : ℝ)
    ≤ 8 * #(univ.filter fun y : Cube b => level y = b - j) * (2 ^ d * (d : ℝ) ^ (-P.τ - 2))

lemma measurableSet_Ev (j : ℕ) : MeasurableSet (Ev (d := d) (b := b) P s β C j) :=
  Finset.measurableSet_biInter _ fun i _ =>
    (measurableSet_Good P s β C i).inter (measurableSet_Count P s β C i)

lemma Ev_succ (j : ℕ) : Ev (d := d) (b := b) P s β C (j + 1)
    = Ev P s β C j ∩ Good P s β C j ∩ Count P s β C j := by
  unfold Ev
  rw [range_add_one, set_biInter_insert, Set.inter_comm, Set.inter_assoc]

/-- The events of the first `j` levels only depend on their coordinates. -/
lemma dep_Good {i : ℕ} {Y Y' : Sym2 (Cube (d + b)) → ℝ}
    (H : ∀ f ∈ Past (d := d) (b := b) i ∪ T1 (b - i), Y f = Y' f) :
    Y ∈ Good P s β C i ↔ Y' ∈ Good P s β C i := by
  have h0 := st_loc P s β C i (Y := Y) (Y' := Y') fun f hf => H f (mem_union_left _ hf)
  refine forall₂_congr fun y hy => ?_
  have : lay y Y = lay (d := d) y Y' :=
    funext fun e => H _ (mem_union_right _ (mem_T1 hy e))
  rw [h0, this]

lemma dep_Count {i : ℕ} {Y Y' : Sym2 (Cube (d + b)) → ℝ}
    (H : ∀ f ∈ Past (d := d) (b := b) (i + 1), Y f = Y' f) :
    Y ∈ Count P s β C i ↔ Y' ∈ Count P s β C i := by
  unfold Count
  simp only [Set.mem_ofPred_eq]
  rw [st_loc P s β C (i + 1) H]

lemma past_mono {i j : ℕ} (h : i ≤ j) : Past (d := d) (b := b) i ⊆ Past j :=
  biUnion_subset_biUnion_of_subset_left _ (range_mono h)

lemma dep_Ev {j : ℕ} {Y Y' : Sym2 (Cube (d + b)) → ℝ}
    (H : ∀ f ∈ Past (d := d) (b := b) j, Y f = Y' f) :
    Y ∈ Ev P s β C j ↔ Y' ∈ Ev P s β C j := by
  simp only [Ev, Set.mem_iInter, Set.mem_inter_iff]
  refine forall₂_congr fun i hi => ?_
  rw [mem_range] at hi
  have h1 : Past (d := d) (b := b) (i + 1) ⊆ Past j := past_mono hi
  refine and_congr (dep_Good P s β C fun f hf => H f (h1 ?_))
    (dep_Count P s β C fun f hf => H f (h1 hf))
  rw [past_succ]
  rcases mem_union.1 hf with hf | hf
  exacts [mem_union_left _ hf, mem_union_right _ (mem_union_left _ hf)]

lemma piecewise_agree {S T : Finset (Sym2 (Cube (d + b)))} (h : Disjoint S T)
    (x z : Sym2 (Cube (d + b)) → ℝ) : ∀ f ∈ S, T.piecewise z x f = x f := fun _ hf =>
  piecewise_eq_of_notMem _ _ _ (disjoint_left.1 h hf)


end Join
end HyperTours
