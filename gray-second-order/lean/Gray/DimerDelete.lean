module

public import Gray.MatchingModes

/-!
# Recursion for the partition functions of weighted matchings
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel.Dimer

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {w : Sym2 α → ℝ} {S T : Finset α} {x y : α}

def Z (G : SimpleGraph α) (w : Sym2 α → ℝ) (S : Finset α) :=
  weighted (restrictTo G S) w 1

def free (G : SimpleGraph α) (w : Sym2 α → ℝ) (U : Finset α) :=
  Z G w (univ \ U) / Z G w univ

def monomer (G : SimpleGraph α) (w : Sym2 α → ℝ) (x : α) := free G w {x}

lemma Z_sum (G : SimpleGraph α) (w : Sym2 α → ℝ) (S : Finset α) :
    Z G w S = ∑ M ∈ matchings (restrictTo G S), ∏ e ∈ M, w e := by
  simp [Z,weighted]

lemma Z_series (G : SimpleGraph α) (w : Sym2 α → ℝ) (S : Finset α) :
    Z G w S = ∑ k ∈ range (Fintype.card α / 2 + 1), coeffOn G w S k := by
  simp [Z,weighted_series,weightSum,coeffOn]

lemma coeffOn_large (G : SimpleGraph α) (w : Sym2 α → ℝ) (S : Finset α) {k : ℕ}
    (hk : Fintype.card α / 2 < k) : coeffOn G w S k = 0 := by
  have he : sized (restrictTo G S) k = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun M h => ?_
    have := matching_bound (mem_filter.mp h).1
    rw [(mem_sized.mp h).2] at this
    omega
  simp [coeffOn,coef,he]

lemma Z_succ (G : SimpleGraph α) (w : Sym2 α → ℝ) (S : Finset α) :
    Z G w S = (∑ k ∈ range (Fintype.card α / 2 + 1), coeffOn G w S (k+1)) + 1 := by
  rw [Z_series,← add_zero (∑ k ∈ range (Fintype.card α / 2 + 1), coeffOn G w S k),
    ← coeffOn_large G w S (Nat.lt_succ_self _),← sum_range_succ,sum_range_succ']
  simp [coeffOn,coef_zero]

theorem Z_delete (G : SimpleGraph α) (w : Sym2 α → ℝ) (hx : x ∈ S) :
    Z G w S = Z G w (S.erase x) +
      ∑ y ∈ insideNeighbors G S x, w s(x,y) * Z G w ((S.erase x).erase y) := by
  rw [Z_succ G w S,Z_succ G w (S.erase x)]
  simp_rw [coeffOn_succ G w hx,sum_add_distrib]
  rw [sum_comm (s := range _) (t := insideNeighbors G S x),add_right_comm]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [Z_series,mul_sum]

lemma one_le_Z (G : SimpleGraph α) (hw : ∀ e, 0 ≤ w e) (S : Finset α) :
    1 ≤ Z G w S := by
  rw [Z_series]
  simpa only [coeffOn,coef_zero] using
    (single_le_sum (f := coeffOn G w S) (fun k _ => coef_nonneg hw _ _)
      (mem_range.mpr (show 0 < Fintype.card α / 2 + 1 by omega)))

lemma Z_pos (G : SimpleGraph α) (hw : ∀ e, 0 ≤ w e) (S : Finset α) :
    0 < Z G w S := zero_lt_one.trans_le (one_le_Z G hw S)

lemma free_pos (G : SimpleGraph α) (hw : ∀ e, 0 ≤ w e) (U : Finset α) :
    0 < free G w U := div_pos (Z_pos _ hw _) (Z_pos _ hw _)

lemma Z_empty (G : SimpleGraph α) (w : Sym2 α → ℝ) : Z G w ∅ = 1 := by
  rw [Z_series,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · exact coef_zero _ _
  · intro j _ hj
    have hh : sized (restrictTo G ∅) j = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun M h => ?_
      have := matching_bound_on (mem_filter.mp h).1
      rw [(mem_sized.mp h).2,card_empty] at this
      omega
    simp [coeffOn,coef,hh]

lemma Z_mono (G : SimpleGraph α) (hw : ∀ e, 0 ≤ w e) (hst : S ⊆ T) :
    Z G w S ≤ Z G w T := by
  rw [Z_series,Z_series]
  exact sum_le_sum fun _ _ => coef_mono hw (induced_le G hst) _

lemma Z_all (G : SimpleGraph α) (w : Sym2 α → ℝ) (t : ℝ) :
    Z G (fun e => t * w e) univ = weighted G w t := by
  rw [Z_sum,restrict_univ,weighted]
  exact sum_congr rfl fun M _ => by rw [prod_mul_distrib,prod_const,mul_comm]

lemma monomer_eq (G : SimpleGraph α) (w : Sym2 α → ℝ) (x : α) :
    monomer G w x = Z G w (univ.erase x) / Z G w univ := by
  rw [monomer,free,sdiff_singleton_eq_erase]

lemma free_pair (G : SimpleGraph α) (w : Sym2 α → ℝ) (x y : α) :
    free G w {x,y} = Z G w ((univ.erase x).erase y) / Z G w univ := by
  have he : (univ : Finset α) \ {x,y} = (univ.erase x).erase y := by
    ext v
    simp
    tauto
  rw [free,he]

def prob (G : SimpleGraph α) (w : Sym2 α → ℝ)
    (E : Finset (Sym2 α) → Prop) [DecidablePred E] : ℝ :=
  (∑ M ∈ (matchings G).filter E, ∏ e ∈ M, w e) /
    (∑ M ∈ matchings G, ∏ e ∈ M, w e)

theorem free_event (G : SimpleGraph α) (w : Sym2 α → ℝ) (U : Finset α) :
    free G w U = prob G w (fun M => ∀ x ∈ U, RuskeySavage.deg M x = 0) := by
  have he : matchings (restrictTo G (univ \ U)) =
      (matchings G).filter (fun M => ∀ x ∈ U, RuskeySavage.deg M x = 0) := by
    ext M
    rw [mem_filter,mem_matchings,mem_matchings]
    constructor
    · rintro ⟨he,hd⟩
      have hh := fun e (h : e ∈ M) => edgeSet_mono (restrict_sub _ _) (he e h)
      refine ⟨⟨hh,hd⟩,fun v hv => ?_⟩
      exact (restrict_support (mem_edgeFamily.mpr hh)).mp (mem_edgeFamily.mpr he) v
        (by simp [hv])
    · rintro ⟨⟨he,hd⟩,hf⟩
      refine ⟨mem_edgeFamily.mp ((restrict_support (mem_edgeFamily.mpr he)).mpr ?_),hd⟩
      simpa using hf
  rw [free,Z_sum,he,Z_sum,restrict_univ,prob]

def marginal (G : SimpleGraph α) (w : Sym2 α → ℝ) (x y : α) : ℝ :=
  prob G w (fun M => s(x,y) ∈ M)

theorem marginal_eq (w : Sym2 α → ℝ) (h : G.Adj x y) :
    marginal G w x y = w s(x,y) * free G w {x,y} := by
  rw [marginal,prob,free_pair,Z_sum,Z_sum,restrict_univ,← mul_div_assoc,mul_sum]
  congr 1
  symm
  have hs {M} (hm : M ∈ matchings (restrictTo G ((univ.erase x).erase y))) :
      M ∈ sized (restrictTo G ((univ.erase x).erase y)) M.card := mem_filter.mpr ⟨hm,rfl⟩
  refine sum_bij (fun M _ => insert s(x,y) M) ?_ ?_ ?_ ?_
  · intro M hm
    have hh := (mem_sdiff.mp (sized_add (mem_univ x)
      (mem_insideNeighbors.mpr ⟨mem_univ y,h⟩) (hs hm))).1
    rw [restrict_univ] at hh
    exact mem_filter.mpr ⟨(mem_filter.mp hh).1,mem_insert_self _ _⟩
  · intro M hm N hn he
    have hh := congrArg (fun F : Finset (Sym2 α) => F.erase s(x,y)) he
    simpa only [erase_insert (sized_free (hs hm)),erase_insert (sized_free (hs hn))] using hh
  · intro M hm
    obtain ⟨hg,he⟩ := mem_filter.mp hm
    have h' := mem_matchings.mp hg
    have hz (v : α) (hv : v ∈ s(x,y)) : RuskeySavage.deg (M.erase s(x,y)) v = 0 :=
      RuskeySavage.deg_eq_zero_iff.mpr fun _ he' hv' =>
        (mem_erase.mp he').1 (RuskeySavage.eq_of_deg_le_one (h'.2 v)
          (mem_erase.mp he').2 he hv' hv)
    have hr : M.erase s(x,y) ∈ sized (restrictTo G univ) (M.erase s(x,y)).card := by
      rw [restrict_univ]
      exact mem_sized.mpr ⟨⟨fun _ h => h'.1 _ (mem_erase.mp h).2,
        fun v => (RuskeySavage.deg_le_of_subset (erase_subset _ _) v).trans (h'.2 v)⟩,rfl⟩
    exact ⟨_,(mem_filter.mp (sized_erase.mpr ⟨sized_erase.mpr
      ⟨hr,hz _ (Sym2.mem_mk_left _ _)⟩,hz _ (Sym2.mem_mk_right _ _)⟩)).1,insert_erase he⟩
  · intro M hm
    exact (prod_insert (sized_free (hs hm))).symm

end Gray3.DegreeModel.Dimer
