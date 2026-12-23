module

public import RuskeySavage.Selection.ForestLaw

@[expose] public section

/-!
# Signs of the covariances of the degrees (the concentration lemma for one rank, first part)

`F` is a loopless acyclic set of edges and the weight of `S ⊆ F` is `∏_v φ_v(S ∩ δv)`. If every `φ_v` is
`GoodLocal` (a property stable under external fields on the edges and factors on the degree), then the degrees
of two distinct vertices are negatively correlated after multiplication by the signs of a bipartition.
All covariances are unnormalised.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset RuskeySavage SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Covariance of a finite weight -/

/-- `(∑ w) (∑ w f g) - (∑ w f) (∑ w g)`. -/
def wcov {Ω : Type*} (s : Finset Ω) (w f g : Ω → ℝ) : ℝ :=
  (∑ x ∈ s, w x) * (∑ x ∈ s, w x * (f x * g x)) - (∑ x ∈ s, w x * f x) * ∑ x ∈ s, w x * g x

lemma wcov_comm {Ω : Type*} (s : Finset Ω) (w f g : Ω → ℝ) : wcov s w f g = wcov s w g f := by
  unfold wcov
  rw [mul_comm (∑ x ∈ s, w x * f x)]
  congr 2
  exact sum_congr rfl fun _ _ => by rw [mul_comm (f _)]

/-- Indicator of the edge `e`. -/
def ie (e : Sym2 V) (S : Finset (Sym2 V)) : ℝ := if e ∈ S then 1 else 0

/-- Degree of `v` in `S ⊆ F`. -/
def dg (F : Finset (Sym2 V)) (v : V) (S : Finset (Sym2 V)) : ℝ := ((S ∩ inc F v).card : ℝ)

/-! ## The local property -/

/-- External fields `m` on the edges and a factor `g` on the degree. -/
def tilt (I : Finset (Sym2 V)) (φ : Finset (Sym2 V) → ℝ) (m : Sym2 V → Bool → ℝ) (g : ℕ → ℝ)
    (T : Finset (Sym2 V)) : ℝ :=
  φ T * (∏ e ∈ I, m e (decide (e ∈ T))) * g T.card

/-- Under all tilts, two distinct incidences are non positively correlated and every incidence is non
negatively correlated with the degree. -/
def GoodLocal (I : Finset (Sym2 V)) (φ : Finset (Sym2 V) → ℝ) : Prop :=
  ∀ (m : Sym2 V → Bool → ℝ) (g : ℕ → ℝ), (∀ e b, 0 ≤ m e b) → (∀ k, 0 ≤ g k) →
    (∀ e ∈ I, ∀ f ∈ I, e ≠ f → wcov I.powerset (tilt I φ m g) (ie e) (ie f) ≤ 0) ∧
    (∀ e ∈ I, 0 ≤ wcov I.powerset (tilt I φ m g) (ie e) (fun T => (T.card : ℝ)))

/-- `GoodLocal` is stable under a further factor on the degree. -/
lemma GoodLocal.degFactor {I : Finset (Sym2 V)} {φ : Finset (Sym2 V) → ℝ} (h : GoodLocal I φ)
    (g0 : ℕ → ℝ) (h0 : ∀ k, 0 ≤ g0 k) : GoodLocal I (fun T => φ T * g0 T.card) := by
  intro m g hm hg
  have : tilt I (fun T => φ T * g0 T.card) m g = tilt I φ m (fun k => g0 k * g k) := by
    funext T; unfold tilt; ring
  rw [this]
  exact h m _ hm fun k => mul_nonneg (h0 k) (hg k)

/-! ## Factorisation along a labelling of the vertices -/

/-- The weight. -/
def gw (F : Finset (Sym2 V)) (φ : V → Finset (Sym2 V) → ℝ) (S : Finset (Sym2 V)) : ℝ :=
  ∏ v, φ v (S ∩ inc F v)

lemma gw_nonneg {F : Finset (Sym2 V)} {φ : V → Finset (Sym2 V) → ℝ} (h : ∀ v T, 0 ≤ φ v T)
    (S : Finset (Sym2 V)) : 0 ≤ gw F φ S := prod_nonneg fun _ _ => h _ _

section Factor

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (F C : Finset (Sym2 V)) (c : V → κ)

/-- The edges outside `C` with both ends labelled `k`. -/
def lab (k : κ) : Finset (Sym2 V) := (F \ C).filter fun e => ∀ u ∈ e, c u = k

/-- The sum over the edges labelled `k`, the states `T` of the cut edges being fixed. -/
def part (φ : V → Finset (Sym2 V) → ℝ) (h : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) (T : Finset (Sym2 V))
    (k : κ) : ℝ :=
  ∑ R ∈ (lab F C c k).powerset, h T R * ∏ u ∈ univ.filter (fun u => c u = k), φ u ((R ∪ T) ∩ inc F u)

lemma factorize (hC : C ⊆ F) (hc : ∀ e ∈ F \ C, ∃ k, ∀ u ∈ e, c u = k)
    (φ : V → Finset (Sym2 V) → ℝ) (h : κ → Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    ∑ S ∈ F.powerset, gw F φ S * ∏ k, h k (S ∩ C) (S ∩ lab F C c k) =
      ∑ T ∈ C.powerset, ∏ k, part F C c φ (h k) T k := by
  unfold part
  simp_rw [prod_univ_sum]
  rw [sum_sigma']
  have labsub : ∀ k, lab F C c k ⊆ F \ C := fun k => filter_subset _ _
  have disj : ∀ k k' e, e ∈ lab F C c k → e ∈ lab F C c k' → k = k' := by
    intro k k' e h1 h2
    have a := (mem_filter.1 h1).2
    have b := (mem_filter.1 h2).2
    induction e using Sym2.ind with
    | h x y => rw [← a x (Sym2.mem_mk_left _ _), b x (Sym2.mem_mk_left _ _)]
  -- traces of `T ∪ ⋃ p`
  have tr : ∀ (T : Finset (Sym2 V)) (p : κ → Finset (Sym2 V)), T ⊆ C → (∀ k, p k ⊆ lab F C c k) →
      (T ∪ univ.biUnion p) ∩ C = T ∧ ∀ k, (T ∪ univ.biUnion p) ∩ lab F C c k = p k := by
    intro T p hT hp
    constructor
    · ext e
      simp only [mem_inter, mem_union, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨h1 | ⟨k, h1⟩, h2⟩
        · exact h1
        · exact absurd h2 (mem_sdiff.1 (labsub k (hp k h1))).2
      · exact fun h1 => ⟨Or.inl h1, hT h1⟩
    · intro k
      ext e
      simp only [mem_inter, mem_union, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨h1 | ⟨k', h1⟩, h2⟩
        · exact absurd (hT h1) (mem_sdiff.1 (labsub k h2)).2
        · rwa [disj k k' e h2 (hp k' h1)]
      · exact fun h1 => ⟨Or.inr ⟨k, h1⟩, hp k h1⟩
  have rebuild : ∀ S ⊆ F, (S ∩ C) ∪ univ.biUnion (fun k => S ∩ lab F C c k) = S := by
    intro S hS
    ext e
    simp only [mem_union, mem_inter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro (⟨h1, -⟩ | ⟨k, h1, -⟩) <;> exact h1
    · intro h1
      by_cases h2 : e ∈ C
      · exact Or.inl ⟨h1, h2⟩
      have h3 : e ∈ F \ C := mem_sdiff.2 ⟨hS h1, h2⟩
      obtain ⟨k, hk⟩ := hc e h3
      exact Or.inr ⟨k, h1, mem_filter.2 ⟨h3, hk⟩⟩
  refine sum_bij' (fun S _ => ⟨S ∩ C, fun k => S ∩ lab F C c k⟩)
    (fun q _ => q.1 ∪ univ.biUnion q.2) ?_ ?_ ?_ ?_ ?_
  · intro S _
    rw [mem_sigma, mem_powerset, Fintype.mem_piFinset]
    exact ⟨inter_subset_right, fun k => mem_powerset.2 inter_subset_right⟩
  · intro q hq
    rw [mem_sigma, mem_powerset, Fintype.mem_piFinset] at hq
    rw [mem_powerset]
    refine union_subset (hq.1.trans hC) (biUnion_subset.2 fun k _ => ?_)
    exact (mem_powerset.1 (hq.2 k)).trans ((labsub k).trans sdiff_subset)
  · intro S hS
    exact rebuild S (mem_powerset.1 hS)
  · intro q hq
    rw [mem_sigma, mem_powerset, Fintype.mem_piFinset] at hq
    obtain ⟨a, b⟩ := tr q.1 q.2 hq.1 (fun k => mem_powerset.1 (hq.2 k))
    obtain ⟨T, p⟩ := q
    exact Sigma.ext a (heq_of_eq (funext b))
  · intro S hS
    rw [mem_powerset] at hS
    change _ = ∏ k, (h k (S ∩ C) (S ∩ lab F C c k) *
      ∏ u ∈ univ.filter (fun u => c u = k), φ u (((S ∩ lab F C c k) ∪ (S ∩ C)) ∩ inc F u))
    rw [prod_mul_distrib, mul_comm]
    congr 1
    unfold gw
    rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := c) (fun _ _ => mem_univ _)]
    refine prod_congr rfl fun k _ => prod_congr rfl fun u hu => ?_
    have hu' := (mem_filter.1 hu).2
    congr 1
    ext e
    simp only [mem_inter, mem_union, mem_inc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      by_cases h4 : e ∈ C
      · exact Or.inr ⟨h1, h4⟩
      have h5 : e ∈ F \ C := mem_sdiff.2 ⟨h2, h4⟩
      obtain ⟨k', hk'⟩ := hc e h5
      have : k' = k := (hk' u h3).symm.trans hu'
      exact Or.inl ⟨h1, mem_filter.2 ⟨h5, this ▸ hk'⟩⟩
    · rintro ⟨(⟨h1, -⟩ | ⟨h1, -⟩), h2⟩ <;> exact ⟨h1, h2⟩

end Factor

/-! ## Bridges -/

section Forest

variable {F : Finset (Sym2 V)} (hl : IsLoopless F) (ha : IsAcyc F)
include hl ha

lemma bridge {a b : V} (h : s(a, b) ∈ F) : ¬ Reach (F.erase s(a, b)) a b := by
  have hac := (RuskeySavage.isAcyc_iff_isAcyclic hl).1 ha
  have hab : a ≠ b := fun q => hl _ h (Sym2.mk_isDiag_iff.2 q)
  have hadj : (edgeGraph F).Adj a b := by
    simp [edgeGraph, h, hab]
  have hb := (isAcyclic_iff_forall_adj_isBridge.1 hac) hadj
  rw [isBridge_iff] at hb
  intro hr
  apply hb
  refine hr.mono fun u v huv => ?_
  simp only [edgeGraph, fromEdgeSet_adj, coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff,
    deleteEdges_adj] at huv ⊢
  exact ⟨⟨huv.1.1, huv.2⟩, huv.1.2⟩

end Forest

lemma adj_of_mem {F : Finset (Sym2 V)} {a b : V} (h : s(a, b) ∈ F) (hab : a ≠ b) :
    (edgeGraph F).Adj a b := by
  simp [edgeGraph, h, hab]

lemma reach_closed {F : Finset (Sym2 V)} (hl : IsLoopless F) {e : Sym2 V} (he : e ∈ F) {x u v : V}
    (hu : u ∈ e) (hv : v ∈ e) (h : Reach F x u) : Reach F x v := by
  rcases eq_or_ne u v with rfl | huv
  · exact h
  have : e = s(u, v) := (Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩
  exact Reachable.trans h (adj_of_mem (this ▸ he) huv).reachable

/-! ## Separation by one edge -/

/-- `f` only reads the states of the edges of `E`. -/
def Reads (E : Finset (Sym2 V)) (f : Finset (Sym2 V) → ℝ) : Prop := ∀ S, f S = f (S ∩ E)

lemma two_state (a0 a1 b0 b1 m0 m1 n0 n1 : ℝ) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (p0 p1 r0 r1 : ℝ) (hp0 : p0 = a0 * m0) (hp1 : p1 = a1 * m1) (hr0 : r0 = b0 * n0) (hr1 : r1 = b1 * n1) :
    let Z := a0 * b0 + a1 * b1
    let fg := Z * (p0 * r0 + p1 * r1) - (p0 * b0 + p1 * b1) * (a0 * r0 + a1 * r1)
    let fI := Z * (p1 * b1) - (p0 * b0 + p1 * b1) * (a1 * b1)
    let gI := Z * (a1 * r1) - (a1 * b1) * (a0 * r0 + a1 * r1)
    let II := Z * (a1 * b1) - (a1 * b1) * (a1 * b1)
    fg * II = fI * gI ∧ 0 ≤ II ∧ (II = 0 → fg = 0) := by
  intro Z fg fI gI II
  have e1 : II = (a0 * b0) * (a1 * b1) := by simp only [II, Z]; ring
  have e2 : fg = (a0 * b0) * (a1 * b1) * ((m1 - m0) * (n1 - n0)) := by
    simp only [fg, Z, hp0, hp1, hr0, hr1]; ring
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp only [fg, fI, gI, II, Z, hp0, hp1, hr0, hr1]; ring
  · rw [e1]; exact mul_nonneg (mul_nonneg ha0 hb0) (mul_nonneg ha1 hb1)
  · rw [e2, ← e1, h, zero_mul]

section Sep

variable {F : Finset (Sym2 V)} (hl : IsLoopless F) {φ : V → Finset (Sym2 V) → ℝ} (hφ : ∀ v T, 0 ≤ φ v T)

open Classical in
/-- The side of a vertex once the edge `e` is removed. -/
noncomputable def side (F : Finset (Sym2 V)) (e : Sym2 V) (a : V) : V → Bool :=
  fun u => decide (Reach (F.erase e) a u)

include hl in
lemma side_const (e : Sym2 V) (a : V) : ∀ f ∈ F \ {e}, ∃ k, ∀ u ∈ f, side F e a u = k := by
  classical
  intro f hf
  rw [mem_sdiff, mem_singleton] at hf
  have hf' : f ∈ F.erase e := mem_erase.2 ⟨hf.2, hf.1⟩
  have hl' : IsLoopless (F.erase e) := fun g hg => hl g (mem_of_mem_erase hg)
  induction f using Sym2.ind with
  | h x y =>
    refine ⟨side F e a x, fun u hu => ?_⟩
    have hx : x ∈ s(x, y) := Sym2.mem_mk_left _ _
    unfold side
    exact decide_eq_decide.2 ⟨fun h => reach_closed hl' hf' hu hx h, fun h => reach_closed hl' hf' hx hu h⟩

include hl in
/-- The sum of a product of one function of each side. -/
lemma sep_sum {e : Sym2 V} (he : e ∈ F) (a : V) (f g : Finset (Sym2 V) → ℝ)
    (hf : Reads (lab F {e} (side F e a) true ∪ {e}) f)
    (hg : Reads (lab F {e} (side F e a) false ∪ {e}) g) :
    ∑ S ∈ F.powerset, gw F φ S * (f S * g S) =
      part F {e} (side F e a) φ (fun T R => f (R ∪ T)) ∅ true *
          part F {e} (side F e a) φ (fun T R => g (R ∪ T)) ∅ false +
        part F {e} (side F e a) φ (fun T R => f (R ∪ T)) {e} true *
          part F {e} (side F e a) φ (fun T R => g (R ∪ T)) {e} false := by
  have key := factorize F {e} (side F e a) (singleton_subset_iff.2 he) (side_const hl e a) φ
    (fun k T R => if k then f (R ∪ T) else g (R ∪ T))
  have tr : ∀ (S E : Finset (Sym2 V)) (h : Finset (Sym2 V) → ℝ), Reads (E ∪ {e}) h →
      h ((S ∩ E) ∪ (S ∩ {e})) = h S := by
    intro S E h hh
    rw [← inter_union_distrib_left, ← hh]
  rw [show ({e} : Finset (Sym2 V)).powerset = {∅, {e}} by rw [← insert_empty_eq, powerset_insert]; rfl,
    sum_pair (singleton_ne_empty e).symm, Fintype.prod_bool, Fintype.prod_bool] at key
  simp only [Fintype.prod_bool, if_true, Bool.false_eq_true, if_false] at key
  rw [show (∑ S ∈ F.powerset, gw F φ S * (f S * g S)) = ∑ S ∈ F.powerset, gw F φ S *
      (f (S ∩ lab F {e} (side F e a) true ∪ S ∩ {e}) * g (S ∩ lab F {e} (side F e a) false ∪ S ∩ {e})) from
    sum_congr rfl fun S _ => by rw [tr S _ f hf, tr S _ g hg], key]

include hl hφ in
/-- **Conditional independence across an edge**, for the covariances. -/
lemma sep_cov {e : Sym2 V} (he : e ∈ F) (a : V) (f g : Finset (Sym2 V) → ℝ)
    (hf : Reads (lab F {e} (side F e a) true ∪ {e}) f)
    (hg : Reads (lab F {e} (side F e a) false ∪ {e}) g) :
    wcov F.powerset (gw F φ) f g * wcov F.powerset (gw F φ) (ie e) (ie e) =
        wcov F.powerset (gw F φ) f (ie e) * wcov F.powerset (gw F φ) (ie e) g ∧
      0 ≤ wcov F.powerset (gw F φ) (ie e) (ie e) ∧
      (wcov F.powerset (gw F φ) (ie e) (ie e) = 0 → wcov F.powerset (gw F φ) f g = 0) := by
  set c := side F e a with hc
  have one : ∀ E : Finset (Sym2 V), Reads (E ∪ {e}) (fun _ => (1 : ℝ)) := fun _ _ => rfl
  have I : ∀ E : Finset (Sym2 V), Reads (E ∪ {e}) (ie e) := by
    intro E S
    unfold ie
    simp [mem_inter]
  set A : (Finset (Sym2 V) → ℝ) → Finset (Sym2 V) → ℝ :=
    fun h T => part F {e} c φ (fun T R => h (R ∪ T)) T true with hA
  set B : (Finset (Sym2 V) → ℝ) → Finset (Sym2 V) → ℝ :=
    fun h T => part F {e} c φ (fun T R => h (R ∪ T)) T false with hB
  have S2 : ∀ f g, Reads (lab F {e} c true ∪ {e}) f → Reads (lab F {e} c false ∪ {e}) g →
      ∑ S ∈ F.powerset, gw F φ S * (f S * g S) = A f ∅ * B g ∅ + A f {e} * B g {e} :=
    fun f g hf hg => sep_sum hl he a f g hf hg
  have notin : ∀ k R, R ∈ (lab F {e} c k).powerset → e ∉ R := by
    intro k R hR q
    have := (mem_filter.1 (mem_powerset.1 hR q)).1
    exact (mem_sdiff.1 this).2 (mem_singleton_self e)
  have weightpos : ∀ (k : Bool) (T : Finset (Sym2 V)) (R : Finset (Sym2 V)),
      0 ≤ ∏ u ∈ univ.filter (fun u => c u = k), φ u ((R ∪ T) ∩ inc F u) :=
    fun _ _ _ => prod_nonneg fun _ _ => hφ _ _
  have nonneg : ∀ (k : Bool) (T : Finset (Sym2 V)),
      0 ≤ part F {e} c φ (fun _ _ => (1 : ℝ)) T k := fun k T =>
    sum_nonneg fun R _ => by rw [one_mul]; exact weightpos k T R
  -- the indicator of `e` is constant once the state of `e` is fixed
  have Ie : ∀ k, part F {e} c φ (fun T R => ie e (R ∪ T)) ∅ k = 0 ∧
      part F {e} c φ (fun T R => ie e (R ∪ T)) {e} k = part F {e} c φ (fun _ _ => (1 : ℝ)) {e} k := by
    intro k
    constructor
    · refine sum_eq_zero fun R hR => ?_
      have : ie e (R ∪ ∅) = 0 := by
        rw [union_empty]; exact if_neg (notin k R hR)
      change ie e (R ∪ ∅) * _ = 0
      rw [this, zero_mul]
    · refine sum_congr rfl fun R _ => ?_
      have : ie e (R ∪ {e}) = 1 := if_pos (mem_union_right _ (mem_singleton_self e))
      change ie e (R ∪ {e}) * _ = 1 * _
      rw [this]
  -- ratios
  have ratio : ∀ (h : Finset (Sym2 V) → ℝ) (k : Bool) (T : Finset (Sym2 V)),
      ∃ m, part F {e} c φ (fun T R => h (R ∪ T)) T k = part F {e} c φ (fun _ _ => (1 : ℝ)) T k * m := by
    intro h k T
    rcases eq_or_ne (part F {e} c φ (fun _ _ => (1 : ℝ)) T k) 0 with hz | hz
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      refine sum_eq_zero fun R hR => ?_
      have := (sum_eq_zero_iff_of_nonneg fun R _ => by
        rw [one_mul]; exact weightpos k T R).1 hz R hR
      rw [one_mul] at this
      rw [this, mul_zero]
    · exact ⟨_ / _, (mul_div_cancel₀ _ hz).symm⟩
  obtain ⟨m0, hm0⟩ := ratio f true ∅
  obtain ⟨m1, hm1⟩ := ratio f true {e}
  obtain ⟨n0, hn0⟩ := ratio g false ∅
  obtain ⟨n1, hn1⟩ := ratio g false {e}
  have key := two_state (part F {e} c φ (fun _ _ => (1 : ℝ)) ∅ true)
    (part F {e} c φ (fun _ _ => (1 : ℝ)) {e} true) (part F {e} c φ (fun _ _ => (1 : ℝ)) ∅ false)
    (part F {e} c φ (fun _ _ => (1 : ℝ)) {e} false) m0 m1 n0 n1 (nonneg _ _) (nonneg _ _) (nonneg _ _)
    (nonneg _ _) (A f ∅) (A f {e}) (B g ∅) (B g {e}) hm0 hm1 hn0 hn1
  have Z : ∑ S ∈ F.powerset, gw F φ S =
      A (fun _ => 1) ∅ * B (fun _ => 1) ∅ + A (fun _ => 1) {e} * B (fun _ => 1) {e} := by
    rw [← S2 _ _ (one _) (one _)]; simp
  have Sf : ∑ S ∈ F.powerset, gw F φ S * f S =
      A f ∅ * B (fun _ => 1) ∅ + A f {e} * B (fun _ => 1) {e} := by
    rw [← S2 _ _ hf (one _)]; simp
  have Sg : ∑ S ∈ F.powerset, gw F φ S * g S =
      A (fun _ => 1) ∅ * B g ∅ + A (fun _ => 1) {e} * B g {e} := by
    rw [← S2 _ _ (one _) hg]; simp
  have Sfg := S2 _ _ hf hg
  have SI : ∑ S ∈ F.powerset, gw F φ S * ie e S = A (fun _ => 1) {e} * B (fun _ => 1) {e} := by
    have := S2 _ _ (I (lab F {e} c true)) (one (lab F {e} c false))
    simp only [mul_one] at this
    rw [this]
    simp only [hA, hB, (Ie true).1, (Ie true).2, zero_mul, zero_add]
  have SfI : ∑ S ∈ F.powerset, gw F φ S * (f S * ie e S) = A f {e} * B (fun _ => 1) {e} := by
    have := S2 _ _ hf (I (lab F {e} c false))
    rw [this]
    simp only [hA, hB, (Ie false).1, (Ie false).2, mul_zero, zero_add]
  have SIg : ∑ S ∈ F.powerset, gw F φ S * (ie e S * g S) = A (fun _ => 1) {e} * B g {e} := by
    have := S2 _ _ (I (lab F {e} c true)) hg
    rw [this]
    simp only [hA, hB, (Ie true).1, (Ie true).2, zero_mul, zero_add]
  have SII : ∑ S ∈ F.powerset, gw F φ S * (ie e S * ie e S) =
      A (fun _ => 1) {e} * B (fun _ => 1) {e} := by
    rw [← SI]; refine sum_congr rfl fun S _ => ?_
    unfold ie; split_ifs <;> ring
  unfold wcov
  rw [Z, Sf, Sg, Sfg, SI, SfI, SIg, SII]
  exact key

end Sep

/-! ## The local law inside the forest -/

section Local

variable {F : Finset (Sym2 V)} (hl : IsLoopless F) (ha : IsAcyc F) {φ : V → Finset (Sym2 V) → ℝ}
  (hφ : ∀ v T, 0 ≤ φ v T)
include hl ha hφ

/-- The law of the edges at `w` is a tilt of `φ w` by external fields. -/
lemma local_tilt (w : V) : ∃ (K : ℝ) (m : Sym2 V → Bool → ℝ), 0 ≤ K ∧ (∀ e b, 0 ≤ m e b) ∧
    ∀ h : Finset (Sym2 V) → ℝ, ∑ S ∈ F.powerset, gw F φ S * h (S ∩ inc F w) =
      K * ∑ T ∈ (inc F w).powerset, tilt (inc F w) (φ w) m (fun _ => 1) T * h T := by
  classical
  set C := inc F w with hCdef
  have CF : C ⊆ F := filter_subset _ _
  set H := edgeGraph (F \ C) with hH
  set c : V → H.ConnectedComponent := H.connectedComponentMk with hcdef
  have hc : ∀ e ∈ F \ C, ∃ k, ∀ u ∈ e, c u = k := by
    intro e he
    have hl' : IsLoopless (F \ C) := fun g hg => hl g (mem_sdiff.1 hg).1
    induction e using Sym2.ind with
    | h x y =>
      refine ⟨c x, fun u hu => ?_⟩
      exact ConnectedComponent.sound (reach_closed hl' he (Sym2.mem_mk_left _ _) hu
        (Reachable.refl x)).symm
  -- `w` is alone in its component
  have wiso : ∀ u, c u = c w → u = w := by
    intro u h
    have r : H.Reachable w u := (ConnectedComponent.exact h).symm
    obtain ⟨p⟩ := r
    cases p with
    | nil => rfl
    | cons hadj _ =>
      rw [hH, edgeGraph, fromEdgeSet_adj] at hadj
      have := mem_sdiff.1 (mem_coe.1 hadj.1)
      exact absurd (mem_inc.2 ⟨this.1, Sym2.mem_mk_left _ _⟩) this.2
  have labw : lab F C c (c w) = ∅ := by
    rw [lab, filter_eq_empty_iff]
    intro e he hcon
    have hew : w ∈ e := by
      induction e using Sym2.ind with
      | h x y =>
        have := wiso x (hcon x (Sym2.mem_mk_left _ _))
        exact this ▸ Sym2.mem_mk_left _ _
    exact (mem_sdiff.1 he).2 (mem_inc.2 ⟨(mem_sdiff.1 he).1, hew⟩)
  -- the other end of an edge at `w`
  have other : ∀ e ∈ C, ∃ u, e = s(w, u) ∧ u ≠ w := by
    intro e he
    obtain ⟨heF, hw⟩ := mem_inc.1 he
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hw
    exact ⟨u, rfl, fun q => hl _ heF (Sym2.mk_isDiag_iff.2 q.symm)⟩
  have : Nonempty V := ⟨w⟩
  choose! o ho using other
  have uniq : ∀ e ∈ C, ∀ e' ∈ C, c (o e) = c (o e') → e = e' := by
    intro e he e' he' h
    by_contra hne
    have r : H.Reachable (o e) (o e') := ConnectedComponent.exact h
    have eF : s(w, o e) ∈ F := (ho e he).1 ▸ CF he
    have e'F : s(w, o e') ∈ F := (ho e' he').1 ▸ CF he'
    refine bridge hl ha eF (Reachable.symm ?_)
    have sub : F \ C ⊆ F.erase s(w, o e) := by
      intro g hg
      rw [mem_sdiff] at hg
      refine mem_erase.2 ⟨fun q => hg.2 ?_, hg.1⟩
      rw [q, ← (ho e he).1]; exact he
    have r1 : Reach (F.erase s(w, o e)) (o e) (o e') :=
      r.mono (fromEdgeSet_mono (by exact_mod_cast sub))
    have m : s(o e', w) ∈ F.erase s(w, o e) := by
      have sw : s(o e', w) = s(w, o e') := Sym2.eq_swap
      rw [sw]
      refine mem_erase.2 ⟨fun q => hne ?_, e'F⟩
      rw [(ho e he).1, (ho e' he').1, q]
    exact r1.trans (adj_of_mem m (ho e' he').2).reachable
  set Z : H.ConnectedComponent → Finset (Sym2 V) → ℝ :=
    fun k T => part F C c φ (fun _ _ => (1 : ℝ)) T k with hZ
  have Z0 : ∀ k T, 0 ≤ Z k T := fun k T => sum_nonneg fun R _ => by
    rw [one_mul]; exact prod_nonneg fun _ _ => hφ _ _
  have Zdep : ∀ k T T', (∀ u, c u = k → T ∩ inc F u = T' ∩ inc F u) → Z k T = Z k T' := by
    intro k T T' h
    refine sum_congr rfl fun R _ => ?_
    congr 1
    refine prod_congr rfl fun u hu => ?_
    rw [union_inter_distrib_right, union_inter_distrib_right, h u (mem_filter.1 hu).2]
  have Zw : ∀ T ⊆ C, Z (c w) T = φ w T := by
    intro T hT
    have : univ.filter (fun u => c u = c w) = {w} := by
      ext u
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => wiso u h.2, fun h => ⟨mem_univ _, h ▸ rfl⟩⟩
    change part F C c φ _ T (c w) = _
    unfold part
    rw [labw, powerset_empty, sum_singleton, one_mul, this, prod_singleton, empty_union,
      ← hCdef, inter_eq_left.2 hT]
  set img := C.image (fun e => c (o e)) with himg
  have imgw : c w ∉ img := by
    intro h
    obtain ⟨e, he, q⟩ := mem_image.1 h
    exact (ho e he).2 (wiso _ q)
  -- a vertex of the component of `o e` meets `C` only in `e`, if at all
  have meet : ∀ e ∈ C, ∀ u, c u = c (o e) → ∀ T ⊆ C,
      T ∩ inc F u = (if e ∈ T then ({e} : Finset (Sym2 V)) else ∅) ∩ inc F u := by
    intro e he u hu T hT
    have only : ∀ f ∈ C, u ∈ f → f = e := by
      intro f hf hu'
      have hu'' := hu'
      rw [(ho f hf).1, Sym2.mem_iff] at hu''
      rcases hu'' with rfl | hu''
      · exact absurd (mem_image.2 ⟨e, he, hu.symm⟩) imgw
      · exact uniq f hf e he (hu'' ▸ hu)
    ext f
    rw [mem_inter, mem_inter]
    refine and_congr_left fun hf => ?_
    have hf' := (mem_inc.1 hf).2
    split_ifs with h
    · rw [mem_singleton]
      exact ⟨fun hfT => only f (hT hfT) hf', fun q => q ▸ h⟩
    · simp only [notMem_empty, iff_false]
      intro hfT
      exact h (only f (hT hfT) hf' ▸ hfT)
  set m : Sym2 V → Bool → ℝ := fun e b => Z (c (o e)) (if b then {e} else ∅) with hm
  set K : ℝ := ∏ k ∈ (univ.erase (c w)) \ img, Z k ∅ with hK
  refine ⟨K, m, prod_nonneg fun _ _ => Z0 _ _, fun _ _ => Z0 _ _, fun h => ?_⟩
  have key := factorize F C c CF hc φ (fun k T _ => if k = c w then h T else 1)
  have L : ∀ S ∈ F.powerset, ∏ k, (if k = c w then h (S ∩ C) else (1 : ℝ)) = h (S ∩ C) := by
    intro S _
    rw [prod_ite_eq' univ (c w) (fun _ => h (S ∩ C)), if_pos (mem_univ _)]
  rw [sum_congr rfl fun S hS => by rw [L S hS]] at key
  rw [key, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hT
  have pa : ∀ k, part F C c φ (fun T _ => if k = c w then h T else 1) T k =
      (if k = c w then h T else 1) * Z k T := by
    intro k
    simp only [hZ, part, one_mul]
    rw [mul_sum]
  rw [prod_congr rfl fun k _ => pa k, prod_mul_distrib,
    prod_ite_eq' univ (c w) (fun _ => h T), if_pos (mem_univ _)]
  have sub : img ⊆ univ.erase (c w) := fun k hk =>
    mem_erase.2 ⟨fun q => imgw (q ▸ hk), mem_univ _⟩
  have Zsplit : ∏ k, Z k T = φ w T * (K * ∏ e ∈ C, m e (decide (e ∈ T))) := by
    rw [← mul_prod_erase univ (fun k => Z k T) (mem_univ (c w)), Zw T hT,
      ← prod_sdiff sub]
    congr 2
    · refine prod_congr rfl fun k hk => Zdep k T ∅ fun u hu => ?_
      rw [empty_inter]
      rw [eq_empty_iff_forall_notMem]
      intro f hf
      obtain ⟨hfT, hfu⟩ := mem_inter.1 hf
      have hfC := hT hfT
      have hu' := (mem_inc.1 hfu).2
      rw [(ho f hfC).1, Sym2.mem_iff] at hu'
      rw [mem_sdiff, mem_erase] at hk
      rcases hu' with rfl | hu'
      · exact hk.1.1 hu.symm
      · exact hk.2 (mem_image.2 ⟨f, hfC, hu' ▸ hu⟩)
    · rw [himg, prod_image fun e he e' he' q => uniq e he e' he' q]
      refine prod_congr rfl fun e he => ?_
      simp only [hm, decide_eq_true_eq]
      refine Zdep _ _ _ fun u hu => meet e he u hu T hT
  rw [Zsplit]
  unfold tilt
  ring

/-- Covariances of functions of the edges at one vertex. -/
lemma local_cov (w : V) (hg : GoodLocal (inc F w) (φ w)) :
    (∀ e ∈ inc F w, ∀ f ∈ inc F w, e ≠ f → wcov F.powerset (gw F φ) (ie e) (ie f) ≤ 0) ∧
    (∀ e ∈ inc F w, 0 ≤ wcov F.powerset (gw F φ) (ie e) (dg F w)) := by
  obtain ⟨K, m, K0, m0, key⟩ := local_tilt hl ha hφ w
  have trans : ∀ f g : Finset (Sym2 V) → ℝ,
      wcov F.powerset (gw F φ) (fun S => f (S ∩ inc F w)) (fun S => g (S ∩ inc F w)) =
        K ^ 2 * wcov (inc F w).powerset (tilt (inc F w) (φ w) m (fun _ => 1)) f g := by
    intro f g
    have z := key (fun _ => 1)
    simp only [mul_one] at z
    unfold wcov
    rw [z, key f, key g, key (fun T => f T * g T)]
    ring
  have ie' : ∀ e ∈ inc F w, ie e = fun S => ie e (S ∩ inc F w) := by
    intro e he
    funext S
    unfold ie
    simp [mem_inter, he]
  obtain ⟨h1, h2⟩ := hg m (fun _ => 1) m0 (fun _ => zero_le_one)
  constructor
  · intro e he f hf hne
    rw [ie' e he, ie' f hf, trans (ie e) (ie f)]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h1 e he f hf hne)
  · intro e he
    rw [ie' e he, show dg F w = fun S => ((S ∩ inc F w).card : ℝ) from rfl,
      trans (ie e) (fun T => (T.card : ℝ))]
    exact mul_nonneg (sq_nonneg _) (h2 e he)

end Local

/-! ## Along a path -/

section Paths

variable {F : Finset (Sym2 V)} (hl : IsLoopless F) (ha : IsAcyc F) {φ : V → Finset (Sym2 V) → ℝ}
  (hφ : ∀ v T, 0 ≤ φ v T)
include hl

lemma walk_mem {a b : V} (p : (edgeGraph F).Walk a b) : ∀ e ∈ p.edges, e ∈ F := by
  intro e he
  have h := p.edges_subset_edgeSet he
  rw [edgeGraph, edgeSet_fromEdgeSet] at h
  exact mem_coe.1 h.1

lemma reads_edge {e f : Sym2 V} (hf : f ∈ F) (hfe : f ≠ e) {a x : V} (hx : x ∈ f)
    (h : Reach (F.erase e) a x) : Reads (lab F {e} (side F e a) true ∪ {e}) (ie f) := by
  classical
  have m : f ∈ lab F {e} (side F e a) true := by
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨hf, by rwa [mem_singleton]⟩, fun u hu => ?_⟩
    have hl' : IsLoopless (F.erase e) := fun g hg => hl g (mem_of_mem_erase hg)
    exact decide_eq_true (reach_closed hl' (mem_erase.2 ⟨hfe, hf⟩) hx hu h)
  intro S
  unfold ie
  simp [mem_inter, m]

lemma reads_deg {e : Sym2 V} {a x : V} (k : Bool) (h : side F e a x = k) :
    Reads (lab F {e} (side F e a) k ∪ {e}) (dg F x) := by
  classical
  intro S
  unfold dg
  congr 2
  ext f
  simp only [mem_inter, mem_union, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    obtain ⟨hfF, hxf⟩ := mem_inc.1 h2
    by_cases hfe : f = e
    · exact Or.inr hfe
    refine Or.inl (mem_filter.2 ⟨mem_sdiff.2 ⟨hfF, by rwa [mem_singleton]⟩, fun u hu => ?_⟩)
    have hl' : IsLoopless (F.erase e) := fun g hg => hl g (mem_of_mem_erase hg)
    have hf' : f ∈ F.erase e := mem_erase.2 ⟨hfe, hfF⟩
    rw [← h]
    exact decide_eq_decide.2 ⟨fun r => reach_closed hl' hf' hu hxf r,
      fun r => reach_closed hl' hf' hxf hu r⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩

include ha

/-- Past the first edge of a path, the other vertices are on the other side. -/
lemma side_far {w w1 v : V} (h : s(w, w1) ∈ F) (p : (edgeGraph F).Walk w1 v)
    (hp : s(w, w1) ∉ p.edges) : side F s(w, w1) w v = false := by
  classical
  refine decide_eq_false fun r => bridge hl ha h ?_
  have q : Reach (F.erase s(w, w1)) w1 v := by
    refine ⟨p.transfer _ fun e he => ?_⟩
    rw [edgeGraph, edgeSet_fromEdgeSet]
    refine ⟨mem_coe.2 (mem_erase.2 ⟨fun q => hp (q ▸ he), walk_mem hl p e he⟩), ?_⟩
    have := p.edges_subset_edgeSet he
    exact (edgeGraph F).not_isDiag_of_mem_edgeSet this
  exact r.trans q.symm

include hφ

lemma path_edge (hg : ∀ v, GoodLocal (inc F v) (φ v)) {w v : V} (p : (edgeGraph F).Walk w v) :
    p.IsPath → ∀ w', s(w', w) ∈ F → s(w', w) ∉ p.edges →
      0 ≤ (-1 : ℝ) ^ p.length * wcov F.powerset (gw F φ) (ie s(w', w)) (dg F v) := by
  induction p with
  | nil =>
    intro _ w' hw' _
    rw [Walk.length_nil, pow_zero, one_mul]
    exact (local_cov hl ha hφ _ (hg _)).2 _ (mem_inc.2 ⟨hw', Sym2.mem_mk_right _ _⟩)
  | @cons w w1 v hadj p ih =>
    intro hp w' hw' hne
    rw [Walk.cons_isPath_iff] at hp
    have h2 : s(w, w1) ∈ F := walk_mem hl (Walk.cons hadj p) _ (by simp)
    have h2p : s(w, w1) ∉ p.edges := fun q => hp.2 (p.fst_mem_support_of_mem_edges q)
    rw [Walk.edges_cons, List.mem_cons, not_or] at hne
    have r1 : Reads (lab F {s(w, w1)} (side F s(w, w1) w) true ∪ {s(w, w1)}) (ie s(w', w)) :=
      reads_edge hl hw' hne.1 (Sym2.mem_mk_right _ _) (Reachable.refl w)
    have r2 : Reads (lab F {s(w, w1)} (side F s(w, w1) w) false ∪ {s(w, w1)}) (dg F v) :=
      reads_deg hl false (side_far hl ha h2 p h2p)
    obtain ⟨id, nn, zero⟩ := sep_cov hl hφ h2 w _ _ r1 r2
    have neg := (local_cov hl ha hφ w (hg w)).1 _ (mem_inc.2 ⟨hw', Sym2.mem_mk_right _ _⟩)
      _ (mem_inc.2 ⟨h2, Sym2.mem_mk_left _ _⟩) hne.1
    have rec' := ih hp.1 w h2 h2p
    rcases nn.eq_or_lt with q | q
    · rw [zero q.symm, mul_zero]
    have : 0 ≤ (-1 : ℝ) ^ (Walk.cons hadj p).length *
        wcov F.powerset (gw F φ) (ie s(w', w)) (dg F v) *
          wcov F.powerset (gw F φ) (ie s(w, w1)) (ie s(w, w1)) := by
      rw [mul_assoc, id, Walk.length_cons, pow_succ]
      have := mul_nonneg (neg_nonneg.2 neg) rec'
      linarith
    exact nonneg_of_mul_nonneg_left this q

/-- **Signs of the covariances** (the concentration lemma for one rank). -/
theorem deg_cov_nonpos (hg : ∀ v, GoodLocal (inc F v) (φ v)) (σ : V → ℝ) (σ1 : ∀ v, σ v * σ v = 1)
    (σa : ∀ u v, s(u, v) ∈ F → σ v = -σ u) {u v : V} (huv : u ≠ v) :
    σ u * σ v * wcov F.powerset (gw F φ) (dg F u) (dg F v) ≤ 0 := by
  classical
  by_cases hr : Reach F u v
  · obtain ⟨p, hp⟩ := hr.exists_isPath
    have sgn : ∀ {a b : V} (p : (edgeGraph F).Walk a b), σ b = (-1) ^ p.length * σ a := by
      intro a b p
      induction p with
      | nil => simp
      | @cons a a1 b hadj p ih =>
        have m : s(a, a1) ∈ F := walk_mem hl (Walk.cons hadj p) _ (by simp)
        rw [ih, σa a a1 m, Walk.length_cons, pow_succ]; ring
    have hs := sgn p
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w1 _ hadj p =>
      have h2 : s(u, w1) ∈ F := walk_mem hl (Walk.cons hadj p) _ (by simp)
      rw [Walk.cons_isPath_iff] at hp
      have h2p : s(u, w1) ∉ p.edges := fun q => hp.2 (p.fst_mem_support_of_mem_edges q)
      have r1 : Reads (lab F {s(u, w1)} (side F s(u, w1) u) true ∪ {s(u, w1)}) (dg F u) :=
        reads_deg hl true (decide_eq_true (Reachable.refl u))
      have r2 : Reads (lab F {s(u, w1)} (side F s(u, w1) u) false ∪ {s(u, w1)}) (dg F v) :=
        reads_deg hl false (side_far hl ha h2 p h2p)
      obtain ⟨id, nn, zero⟩ := sep_cov hl hφ h2 u _ _ r1 r2
      have pos := (local_cov hl ha hφ u (hg u)).2 _ (mem_inc.2 ⟨h2, Sym2.mem_mk_left _ _⟩)
      rw [wcov_comm] at pos
      have rec' := path_edge hl ha hφ hg p hp.1 u h2 h2p
      have e : σ u * σ v = (-1) ^ (p.length + 1) := by
        rw [hs, Walk.length_cons]
        linear_combination (-1 : ℝ) ^ (p.length + 1) * σ1 u
      rw [e]
      rcases nn.eq_or_lt with q | q
      · rw [zero q.symm, mul_zero]
      have : (-1 : ℝ) ^ (p.length + 1) * wcov F.powerset (gw F φ) (dg F u) (dg F v) *
          wcov F.powerset (gw F φ) (ie s(u, w1)) (ie s(u, w1)) ≤ 0 := by
        rw [mul_assoc, id, pow_succ]
        have := mul_nonneg pos rec'
        linarith
      exact nonpos_of_mul_nonpos_left this q
  · -- two different trees are independent
    have hr' : ¬ Reach F v u := fun h => hr h.symm
    set c : V → Bool := fun x => decide (Reach F u x) with hcdef
    have hc : ∀ e ∈ F \ ∅, ∃ k, ∀ x ∈ e, c x = k := by
      intro e he
      rw [sdiff_empty] at he
      induction e using Sym2.ind with
      | h a b =>
        refine ⟨c a, fun x hx => ?_⟩
        exact decide_eq_decide.2 ⟨fun h => reach_closed hl he hx (Sym2.mem_mk_left _ _) h,
          fun h => reach_closed hl he (Sym2.mem_mk_left _ _) hx h⟩
    have rd : ∀ (x : V) (k : Bool), c x = k → Reads (lab F ∅ c k) (dg F x) := by
      intro x k hx S
      unfold dg
      congr 2
      ext f
      simp only [mem_inter]
      refine ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, ?_⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      obtain ⟨hfF, hxf⟩ := mem_inc.1 h2
      refine mem_filter.2 ⟨by rwa [sdiff_empty], fun y hy => ?_⟩
      rw [← hx]
      exact decide_eq_decide.2 ⟨fun h => reach_closed hl hfF hy hxf h,
        fun h => reach_closed hl hfF hxf hy h⟩
    have S2 : ∀ f g : Finset (Sym2 V) → ℝ, Reads (lab F ∅ c true) f → Reads (lab F ∅ c false) g →
        ∑ S ∈ F.powerset, gw F φ S * (f S * g S) =
          part F ∅ c φ (fun _ R => f R) ∅ true * part F ∅ c φ (fun _ R => g R) ∅ false := by
      intro f g hf hg
      have key := factorize F ∅ c (empty_subset _) hc φ (fun k _ R => if k then f R else g R)
      rw [powerset_empty, sum_singleton, Fintype.prod_bool] at key
      simp only [Fintype.prod_bool, if_true, Bool.false_eq_true, if_false] at key
      rw [← key]
      exact sum_congr rfl fun S _ => by rw [← hf, ← hg]
    have one : ∀ k, Reads (lab F ∅ c k) (fun _ => (1 : ℝ)) := fun _ _ => rfl
    have ru := rd u true (decide_eq_true (Reachable.refl u))
    have rv := rd v false (decide_eq_false hr)
    have z := S2 _ _ (one true) (one false)
    have su := S2 _ _ ru (one false)
    have sv := S2 _ _ (one true) rv
    have suv := S2 _ _ ru rv
    simp only [mul_one, one_mul] at z su sv
    have : wcov F.powerset (gw F φ) (dg F u) (dg F v) = 0 := by
      unfold wcov
      rw [z, su, sv, suv]
      ring
    rw [this, mul_zero]

end Paths

end Combined.Draw
