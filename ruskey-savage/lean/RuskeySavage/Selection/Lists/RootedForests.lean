module

public import RuskeySavage.Selection.ForestReading
public import RuskeySavage.Selection.Lists.VertexProducts

@[expose] public section

/-!
# The local laws of a rooted forest, generically

For any `SForest F`: its edges form a forest, `loc` is a `LocalFamily` of `GoodLocal` laws, the product of the
kernels is `fweight`, the law is a vertex product, and the bits of the concentration lemma for one rank have non
positive covariances.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw.SForest

open Finset RuskeySavage Combined

variable {V : Type*} [Fintype V] [DecidableEq V] (F : SForest V)

lemma loopless : IsLoopless F.edges := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := mem_image.1 he
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (F.mem_nonroot.1 hj)
  rw [F.pe_of hu, Sym2.mk_isDiag_iff]
  intro c
  have := F.depth_par j u hu
  rw [← c] at this
  omega

lemma acyc : IsAcyc F.edges := by
  intro S hS ne
  set T := F.nonroot.filter fun j => F.pe j ∈ S with hT
  have Tne : T.Nonempty := by
    obtain ⟨e, he⟩ := ne
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (hS he)
    exact ⟨j, mem_filter.2 ⟨hj, he⟩⟩
  obtain ⟨j, hj, hmax⟩ := exists_max_image T F.depth Tne
  obtain ⟨jn, jS⟩ := mem_filter.1 hj
  refine ⟨j, ?_⟩
  unfold deg
  rw [card_eq_one]
  refine ⟨F.pe j, eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (F.mem_nonroot.1 jn)
    exact mem_filter.2 ⟨jS, by rw [F.pe_of hu]; exact Sym2.mem_mk_left _ _⟩
  · intro e he
    obtain ⟨eS, je⟩ := mem_filter.1 he
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (hS eS)
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (F.mem_nonroot.1 hi)
    rw [F.pe_of hu] at je
    rcases Sym2.mem_iff.1 je with c | c
    · rw [c]
    · have d := F.depth_par i u hu
      rw [← c] at d
      have := hmax i (mem_filter.2 ⟨hi, eS⟩)
      omega

lemma xw_nonneg (e : Sym2 V) : 0 ≤ F.xw e :=
  sum_nonneg fun j _ => by split_ifs; exacts [F.w_nonneg j, le_rfl]

lemma xw_le_one {e : Sym2 V} (he : e ∈ F.edges) : F.xw e ≤ 1 := by
  obtain ⟨j, hj, rfl⟩ := mem_image.1 he
  rw [F.xw_pe (F.mem_nonroot.1 hj)]
  exact F.w_le j

lemma par_of_reg {v : V} (h : 0 < F.q v) : F.par v ≠ none := fun c => h.ne' (F.root v c).2

lemma pe_mem_inc {v : V} (h : F.par v ≠ none) : F.pe v ∈ inc F.edges v := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h
  refine mem_inc.2 ⟨mem_image_of_mem _ (F.mem_nonroot.2 h), ?_⟩
  rw [F.pe_of hu]; exact Sym2.mem_mk_left _ _

/-- Nonnegativity, total mass, marginals, the covariance property and the support of `loc`. -/
lemma loc_props (v : V) :
    (∀ T, 0 ≤ F.loc v T) ∧ ∑ T ∈ (inc F.edges v).powerset, F.loc v T = 1 ∧
      (∀ e ∈ inc F.edges v,
        ∑ T ∈ (inc F.edges v).powerset, (if e ∈ T then F.loc v T else 0) = F.xw e) ∧
      GoodLocal (inc F.edges v) (F.loc v) ∧
      (∀ T, F.loc v T ≠ 0 →
        (0 < F.q v → 1 ≤ T.card ∧ T.card ≤ 2 ∧ (T.card = 2 → F.pe v ∈ T)) ∧
          (¬ 0 < F.q v → T.card ≤ 1)) := by
  have x0 : ∀ e ∈ inc F.edges v, 0 ≤ F.xw e := fun e _ => F.xw_nonneg e
  by_cases h : 0 < F.q v
  · have pn := F.par_of_reg h
    have hp := F.pe_mem_inc pn
    have h1 : F.xw (F.pe v) ≤ 1 := F.xw_le_one (mem_inc.1 hp).1
    have su : ∑ e ∈ inc F.edges v, F.xw e = 1 + F.q v := by rw [F.sum_inc, F.reg' h]
    have hex : 1 < ∑ e ∈ inc F.edges v, F.xw e := by rw [su]; linarith
    have hle : (∑ e ∈ inc F.edges v, F.xw e) - 1 ≤ F.xw (F.pe v) := by
      rw [su, F.xw_pe pn]; have := F.q_le v; linarith
    have e : F.loc v = regLaw (inc F.edges v) (F.pe v) F.xw := if_pos h
    rw [e]
    refine ⟨reg_nonneg _ _ _ hp x0 h1 hex hle, reg_sum _ _ _ hp h1 hex,
      fun e he => reg_marg _ _ _ hp h1 hex he, good_regular _ _ _ hp x0 h1 hex hle,
      fun T hT => ⟨fun _ => ?_, fun c => absurd h c⟩⟩
    refine ⟨(reg_card _ _ _ hp hT).1, (reg_card _ _ _ hp hT).2, fun c2 => ?_⟩
    obtain ⟨i, -, rfl⟩ := atoms_ne hT
    rcases i with _ | (y | y)
    · exact mem_singleton_self _
    · simp [regA] at c2
    · exact mem_insert_self _ _
  · have h1 : ∑ e ∈ inc F.edges v, F.xw e ≤ 1 := by rw [F.sum_inc]; exact F.ord' h
    have e : F.loc v = ordLaw (inc F.edges v) F.xw := if_neg h
    rw [e]
    exact ⟨ord_nonneg _ _ x0 h1, ord_sum _ _, fun e he => ord_marg _ _ he,
      good_ordinary _ _ (ord_nonneg _ _ x0 h1) (fun T hT => ord_card _ _ hT),
      fun T hT => ⟨fun c => absurd c h, fun _ => ord_card _ _ hT⟩⟩

lemma loc_family : LocalFamily F.edges F.xw F.loc :=
  ⟨fun v T => (F.loc_props v).1 T, fun v => (F.loc_props v).2.1, fun v => (F.loc_props v).2.2.1⟩

/-- The law of the edges of the forest. -/
noncomputable def law0 (S : Finset (Sym2 V)) : ℝ := fweight F.edges F.xw F.loc S

lemma law0_nonneg {S : Finset (Sym2 V)} : 0 ≤ F.law0 S := by
  refine div_nonneg (prod_nonneg fun v _ => (F.loc_props v).1 _) (prod_nonneg fun e he => ?_)
  unfold edgeP
  split_ifs
  exacts [F.xw_nonneg e, sub_nonneg.2 (F.xw_le_one he)]

lemma law0_sum : ∑ S ∈ F.edges.powerset, F.law0 S = 1 :=
  fweight_sum F.loopless F.acyc F.loc_family

lemma law0_local (v : V) (h : Finset (Sym2 V) → ℝ) :
    ∑ S ∈ F.edges.powerset, F.law0 S * h (S ∩ inc F.edges v) =
      ∑ T ∈ (inc F.edges v).powerset, F.loc v T * h T :=
  forest_local F.edges F.loopless F.acyc F.loc F.loc_family v h

lemma law0_support {S : Finset (Sym2 V)} (h : F.law0 S ≠ 0) (v : V) : F.loc v (S ∩ inc F.edges v) ≠ 0 := by
  intro c
  apply h
  unfold law0 fweight
  rw [prod_eq_zero (f := fun v => F.loc v (S ∩ inc F.edges v)) (mem_univ v) c, zero_div]

/-- **The product of the kernels is `fweight`.** -/
lemma kern_prod_law0 {S : Finset V} (hS : S ⊆ F.nonroot) :
    ∏ u, F.kern u (decide (u ∈ S)) S = F.law0 (S.image F.pe) := by
  have sn : ∀ j ∈ S, F.par j ≠ none := fun j hj => F.mem_nonroot.1 (hS hj)
  have nr : ∀ P C, ∀ j ∈ F.takenSet P C, F.par j ≠ none := by
    intro P C j hj c
    have := (mem_filter.1 hj).2
    rw [F.taken_root P C c] at this
    exact Bool.noConfusion this
  have iff : ∀ P C, (F.takenSet P C).image F.pe = S.image F.pe ↔ F.takenSet P C = S := by
    intro P C
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, e⟩ := mem_image.1 (h ▸ mem_image_of_mem F.pe hj)
      rwa [F.pe_inj (sn i hi) (nr P C j hj) e] at hi
    · intro hj
      have : F.pe j ∈ (F.takenSet P C).image F.pe := h.symm ▸ mem_image_of_mem _ hj
      obtain ⟨i, hi, e⟩ := mem_image.1 this
      rwa [F.pe_inj (nr P C i hi) (sn j hj) e] at hi
  have sub : S.image F.pe ⊆ F.edges := image_subset_image hS
  unfold law0
  rw [← F.edges_law sub, ← F.takenSet_law sn]
  refine sum_congr rfl fun P _ => sum_congr rfl fun C _ => ?_
  simp only [iff]

/-! ## The vertex-product form -/

noncomputable def own (e : Sym2 V) : V := e.out.1

/-- The inverse edge factors, given to one end. -/
noncomputable def fac (v : V) (e : Sym2 V) (b : Bool) : ℝ :=
  if e ∈ F.edges ∧ own e = v then (edgeP F.xw e (b = true))⁻¹ else 1

noncomputable def phi (v : V) (T : Finset (Sym2 V)) : ℝ :=
  F.loc v T * ∏ e ∈ inc F.edges v, F.fac v e (decide (e ∈ T))

lemma fac_nonneg (v : V) (e : Sym2 V) (b : Bool) : 0 ≤ F.fac v e b := by
  unfold fac
  split_ifs with c
  · refine inv_nonneg.2 ?_
    unfold edgeP
    split_ifs
    exacts [F.xw_nonneg e, sub_nonneg.2 (F.xw_le_one c.1)]
  · exact zero_le_one

lemma phi_nonneg (v : V) (T : Finset (Sym2 V)) : 0 ≤ F.phi v T :=
  mul_nonneg ((F.loc_props v).1 T) (prod_nonneg fun _ _ => F.fac_nonneg _ _ _)

lemma phi_good (v : V) : GoodLocal (inc F.edges v) (F.phi v) := by
  intro m g hm hg
  have e : tilt (inc F.edges v) (F.phi v) m g =
      tilt (inc F.edges v) (F.loc v) (fun e b => F.fac v e b * m e b) g := by
    funext T
    unfold tilt phi
    simp only [prod_mul_distrib]
    ring
  rw [e]
  exact (F.loc_props v).2.2.2.1 _ g (fun e b => mul_nonneg (F.fac_nonneg _ _ _) (hm e b)) hg

lemma gw_phi (S : Finset (Sym2 V)) : gw F.edges F.phi S = F.law0 S := by
  have own_mem : ∀ e : Sym2 V, own e ∈ e := fun e => Sym2.out_fst_mem e
  unfold gw law0 fweight
  simp only [phi, prod_mul_distrib]
  rw [div_eq_mul_inv]
  congr 1
  rw [← prod_inv_distrib, ← prod_fiberwise_of_maps_to (s := F.edges) (t := univ) (g := own)
    (fun _ _ => mem_univ _)]
  refine prod_congr rfl fun v _ => ?_
  have sub : F.edges.filter (fun e => own e = v) ⊆ inc F.edges v := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_inc.2 ⟨h1, h2 ▸ own_mem e⟩
  rw [← prod_subset sub]
  · refine prod_congr rfl fun e he => ?_
    have me := sub he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    simp only [fac, if_pos (And.intro h1 h2), mem_inter, me, and_true, decide_eq_true_eq]
  · intro e _ hn
    have : ¬ (e ∈ F.edges ∧ own e = v) := fun c => hn (mem_filter.2 c)
    simp only [fac, if_neg this]

/-! ## The bits -/

/-- `+1` on the announced parity. -/
def sig (v : V) : ℝ := if F.isP v then 1 else -1

noncomputable def rg (v : V) : ℝ := if 0 < F.q v then 1 else 0

/-- The bit of `v` when its degree is `c`. -/
noncomputable def bitc (v : V) (c : ℕ) : ℝ := (1 - F.sig v) / 2 + F.sig v * ((c : ℝ) - F.rg v)

noncomputable def bit (v : V) (S : Finset (Sym2 V)) : ℝ := F.bitc v (S ∩ inc F.edges v).card

lemma sig_sq (v : V) : F.sig v * F.sig v = 1 := by unfold sig; split_ifs <;> ring

lemma sig_edge (u v : V) (h : s(u, v) ∈ F.edges) : F.sig v = -F.sig u := by
  obtain ⟨j, hj, e⟩ := mem_image.1 h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (F.mem_nonroot.1 hj)
  rw [F.pe_of hp] at e
  have alt := F.isP_par j p hp
  have key : F.sig j = -F.sig p := by
    unfold sig
    rw [alt]
    cases F.isP p <;> simp
  rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [← a, ← b, key, neg_neg]
  · rw [← a, ← b]; exact key

lemma bit_01 {S : Finset (Sym2 V)} (h : F.law0 S ≠ 0) (v : V) : F.bit v S = 0 ∨ F.bit v S = 1 := by
  have c := (F.loc_props v).2.2.2.2 _ (F.law0_support h v)
  have two : ((S ∩ inc F.edges v).card : ℝ) - F.rg v = 0 ∨
      ((S ∩ inc F.edges v).card : ℝ) - F.rg v = 1 := by
    unfold rg
    by_cases r : 0 < F.q v
    · rw [if_pos r]
      obtain ⟨c1, c2, -⟩ := c.1 r
      have : (S ∩ inc F.edges v).card = 1 ∨ (S ∩ inc F.edges v).card = 2 := by omega
      rcases this with q | q <;> rw [q] <;> norm_num
    · rw [if_neg r]
      have c1 := c.2 r
      have : (S ∩ inc F.edges v).card = 0 ∨ (S ∩ inc F.edges v).card = 1 := by omega
      rcases this with q | q <;> rw [q] <;> norm_num
  unfold bit bitc sig
  rcases two with q | q <;> rw [q] <;> split_ifs <;> norm_num

/-- The total of the bits is constant. -/
lemma bit_total {S : Finset (Sym2 V)} (hS : S ⊆ F.edges) :
    ∑ v, F.bit v S = ∑ v, ((1 - F.sig v) / 2 - F.sig v * F.rg v) := by
  have signed : ∑ v, F.sig v * dg F.edges v S = 0 := by
    rw [signed_dg hS F.loopless]
    refine sum_eq_zero fun e he => ?_
    have heF := hS he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun c => F.loopless _ heF (Sym2.mk_isDiag_iff.2 c)
      rw [signed_edge hab univ (F.sig_edge a b heF)]
      simp
  have e : ∀ v, F.bit v S = ((1 - F.sig v) / 2 - F.sig v * F.rg v) + F.sig v * dg F.edges v S :=
    fun v => by unfold bit bitc dg; ring
  rw [sum_congr rfl fun v _ => e v, sum_add_distrib, signed, add_zero]

/-- Non positive covariances of the bits after any vertex factors. -/
lemma bit_cov (g : V → ℕ → ℝ) (g0 : ∀ v c, 0 ≤ g v c) {u v : V} (huv : u ≠ v) :
    wcov F.edges.powerset (gw F.edges (fun z T => F.phi z T * g z T.card)) (F.bit u) (F.bit v) ≤ 0 := by
  set ψ : V → Finset (Sym2 V) → ℝ := fun z T => F.phi z T * g z T.card with hψ
  have shift : wcov F.edges.powerset (gw F.edges ψ) (F.bit u) (F.bit v) =
      F.sig u * F.sig v * wcov F.edges.powerset (gw F.edges ψ) (dg F.edges u) (dg F.edges v) := by
    set cu := (1 - F.sig u) / 2 - F.sig u * F.rg u with hcu
    set cv := (1 - F.sig v) / 2 - F.sig v * F.rg v with hcv
    have eu : F.bit u = fun S => F.sig u * dg F.edges u S + cu := by
      funext S; simp only [bit, bitc, dg, hcu]; ring
    have ev : F.bit v = fun S => F.sig v * dg F.edges v S + cv := by
      funext S; simp only [bit, bitc, dg, hcv]; ring
    rw [← wcov_mul_mul, eu, ev]
    unfold wcov
    have a1 : ∀ (f : Finset (Sym2 V) → ℝ) (c : ℝ), ∑ S ∈ F.edges.powerset, gw F.edges ψ S * (f S + c) =
        (∑ S ∈ F.edges.powerset, gw F.edges ψ S * f S) + c * ∑ S ∈ F.edges.powerset, gw F.edges ψ S := by
      intro f c
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    have a2 : ∀ (f g : Finset (Sym2 V) → ℝ) (c d : ℝ),
        ∑ S ∈ F.edges.powerset, gw F.edges ψ S * ((f S + c) * (g S + d)) =
        (∑ S ∈ F.edges.powerset, gw F.edges ψ S * (f S * g S)) +
          d * (∑ S ∈ F.edges.powerset, gw F.edges ψ S * f S) +
          c * (∑ S ∈ F.edges.powerset, gw F.edges ψ S * g S) +
          c * d * ∑ S ∈ F.edges.powerset, gw F.edges ψ S := by
      intro f g c d
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [a1, a1, a2]; ring
  rw [shift]
  exact deg_cov_nonpos F.loopless F.acyc (fun z T => mul_nonneg (F.phi_nonneg z T) (g0 _ _))
    (fun z => (F.phi_good z).degFactor (g z) (g0 z)) F.sig F.sig_sq F.sig_edge huv

end Combined.Draw.SForest
