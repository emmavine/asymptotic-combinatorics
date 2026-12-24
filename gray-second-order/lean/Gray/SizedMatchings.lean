module

public import Gray.Masked

/-!
# Weighted matchings of a given size
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (deg deg_le_of_subset deg_eq_zero_iff deg_insert eq_of_deg_le_one)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

variable {α : Type} [Fintype α] [DecidableEq α] {G H : SimpleGraph α}
  {S T : Finset α} {x y : α} {M : Finset (Sym2 α)} {k j : ℕ} {w : Sym2 α → ℝ}

def sized (G : SimpleGraph α) (k : ℕ) := (matchings G).filter fun M => M.card = k

def coef (G : SimpleGraph α) (w : Sym2 α → ℝ) (k : ℕ) : ℝ :=
  ∑ M ∈ sized G k, ∏ e ∈ M, w e

def coeffOn (G : SimpleGraph α) (w : Sym2 α → ℝ) (S : Finset α) :=
  coef (restrictTo G S) w

lemma mem_sized : M ∈ sized G k ↔ RuskeySavage.IsMatchingOf G M ∧ M.card = k := by
  rw [sized,mem_filter,mem_matchings]

lemma coef_one (G : SimpleGraph α) (k : ℕ) :
    coef G (fun _ => 1) k = (sized G k).card := by simp [coef]

lemma sized_zero (G : SimpleGraph α) : sized G 0 = {∅} := by
  ext M
  rw [mem_sized,card_eq_zero,mem_singleton]
  refine and_iff_right_of_imp ?_
  rintro rfl
  exact ⟨by simp,fun v => by simp [deg]⟩

lemma coef_zero (G : SimpleGraph α) (w : Sym2 α → ℝ) : coef G w 0 = 1 := by
  simp [coef,sized_zero]

lemma sized_mono (h : G ≤ H) : sized G k ⊆ sized H k := by
  intro M hm
  obtain ⟨⟨he,hd⟩,hc⟩ := mem_sized.mp hm
  exact mem_sized.mpr ⟨⟨fun _ h' => edgeSet_mono h (he _ h'),hd⟩,hc⟩

lemma coef_nonneg (hw : ∀ e, 0 ≤ w e) (G : SimpleGraph α) (k : ℕ) :
    0 ≤ coef G w k :=
  sum_nonneg fun _ _ => prod_nonneg fun e _ => hw e

lemma coef_mono (hw : ∀ e, 0 ≤ w e) (h : G ≤ H) (k : ℕ) :
    coef G w k ≤ coef H w k :=
  sum_le_sum_of_subset_of_nonneg (sized_mono h) fun _ _ _ => prod_nonneg fun e _ => hw e

lemma coef_pos_iff (hw : ∀ e, 0 ≤ w e) :
    0 < coef G w k ↔ ∃ M ∈ sized G k, ∀ e ∈ M, 0 < w e := by
  constructor
  · intro h
    by_contra hn
    apply h.ne'
    apply sum_eq_zero
    intro M hm
    by_contra hp
    exact hn ⟨M, hm, fun e he => (hw e).lt_of_ne (prod_ne_zero_iff.mp hp e he).symm⟩
  · rintro ⟨M,hm,hp⟩
    exact sum_pos' (fun _ _ => prod_nonneg fun e _ => hw e) ⟨M,hm,prod_pos hp⟩

lemma coef_pos_down (hw : ∀ e, 0 ≤ w e) (hp : 0 < coef G w k) (hle : j ≤ k) :
    0 < coef G w j := by
  obtain ⟨M,hm,hpos⟩ := (coef_pos_iff hw).mp hp
  obtain ⟨⟨he,hd⟩,rfl⟩ := mem_sized.mp hm
  obtain ⟨N,hn,hc⟩ := exists_subset_card_eq hle
  exact (coef_pos_iff hw).mpr ⟨N,mem_sized.mpr ⟨⟨fun _ h => he _ (hn h),
    fun v => (deg_le_of_subset hn v).trans (hd v)⟩,hc⟩, fun _ h => hpos _ (hn h)⟩

omit [Fintype α] [DecidableEq α] in
lemma induced_le (G : SimpleGraph α) (h : S ⊆ T) : restrictTo G S ≤ restrictTo G T :=
  fun _ _ hh => ⟨hh.1,h hh.2.1,h hh.2.2⟩

lemma sized_erase : M ∈ sized (restrictTo G (S.erase x)) k ↔
    M ∈ sized (restrictTo G S) k ∧ deg M x = 0 := by
  have hsub := induced_le G (erase_subset x S)
  refine ⟨fun h => ⟨sized_mono hsub h,?_⟩,?_⟩
  · exact (restrict_support (mem_edgeFamily.mpr fun _ he =>
      edgeSet_mono (restrict_sub _ _) ((mem_sized.mp h).1.1 _ he))).mp
      (mem_edgeFamily.mpr (mem_sized.mp h).1.1) x (notMem_erase _ _)
  · rintro ⟨h,hx⟩
    obtain ⟨⟨he,hd⟩,hc⟩ := mem_sized.mp h
    have hh := mem_edgeFamily.mpr fun _ h' => edgeSet_mono (restrict_sub _ _) (he _ h')
    refine mem_sized.mpr ⟨⟨mem_edgeFamily.mp ((restrict_support hh).mpr ?_),hd⟩,hc⟩
    intro v hv
    by_cases h : v = x
    · exact h ▸ hx
    · exact (restrict_support hh).mp (mem_edgeFamily.mpr he) _ fun hm => hv (mem_erase.mpr ⟨h,hm⟩)

def insideNeighbors (G : SimpleGraph α) (S : Finset α) (x : α) := S.filter (G.Adj x)

omit [Fintype α] [DecidableEq α] in
lemma mem_insideNeighbors : y ∈ insideNeighbors G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

lemma sized_free (hm : M ∈ sized (restrictTo G ((S.erase x).erase y)) k) :
    s(x,y) ∉ M := by
  have hx := (sized_erase.mp (sized_erase.mp hm).1).2
  exact fun he => deg_eq_zero_iff.mp hx _ he (Sym2.mem_mk_left _ _)

lemma sized_add (hx : x ∈ S) (hy : y ∈ insideNeighbors G S x)
    (hm : M ∈ sized (restrictTo G ((S.erase x).erase y)) k) :
    insert s(x,y) M ∈ sized (restrictTo G S) (k+1) \
      sized (restrictTo G (S.erase x)) (k+1) := by
  have hf := sized_free hm
  obtain ⟨hmy,hy0⟩ := sized_erase.mp hm
  obtain ⟨hms,hx0⟩ := sized_erase.mp hmy
  obtain ⟨⟨he,hd⟩,hc⟩ := mem_sized.mp hms
  obtain ⟨hy,hxy⟩ := mem_insideNeighbors.mp hy
  rw [mem_sdiff,sized_erase]
  refine ⟨mem_sized.mpr ⟨⟨?_,?_⟩,(card_insert_of_notMem hf).trans (by rw [hc])⟩,?_⟩
  · intro e hmem
    rcases mem_insert.mp hmem with rfl | hin
    · exact (mem_edgeSet _).mpr ⟨hxy,hx,hy⟩
    · exact he _ hin
  · intro v
    rw [deg_insert hf]
    split
    next hv =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · simp [hx0]
      · simp [hy0]
    next => simpa using hd v
  · rintro ⟨_,h0⟩
    simp [deg_insert hf] at h0

lemma sized_remove
    (hm : M ∈ sized (restrictTo G S) (k+1) \ sized (restrictTo G (S.erase x)) (k+1)) :
    ∃ y ∈ insideNeighbors G S x, s(x,y) ∈ M ∧
      M.erase s(x,y) ∈ sized (restrictTo G ((S.erase x).erase y)) k := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hm
  have hx : deg M x ≠ 0 := fun h => hn (sized_erase.mpr ⟨hs,h⟩)
  obtain ⟨e,he,hxe⟩ := RuskeySavage.deg_pos_iff.mp (Nat.pos_of_ne_zero hx)
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hxe
  obtain ⟨⟨hg,hd⟩,hc⟩ := mem_sized.mp hs
  have hadj := (mem_edgeSet _).mp (hg _ he)
  have hz (v : α) (hv : v ∈ s(x,y)) : deg (M.erase s(x,y)) v = 0 := by
    refine deg_eq_zero_iff.mpr fun e h hve => ?_
    exact (mem_erase.mp h).1 (eq_of_deg_le_one (hd v) (mem_erase.mp h).2 he hve hv)
  refine ⟨y,mem_insideNeighbors.mpr ⟨hadj.2.2,hadj.1⟩,he,
    sized_erase.mpr ⟨sized_erase.mpr ⟨mem_sized.mpr ⟨⟨?_,?_⟩,?_⟩,
      hz x (Sym2.mem_mk_left _ _)⟩,hz y (Sym2.mem_mk_right _ _)⟩⟩
  · exact fun _ h => hg _ (mem_erase.mp h).2
  · exact fun v => (deg_le_of_subset (erase_subset _ _) v).trans (hd v)
  · rw [card_erase_of_mem he,hc,Nat.add_sub_cancel]

theorem coeffOn_succ (G : SimpleGraph α) (w : Sym2 α → ℝ) (hx : x ∈ S) (k : ℕ) :
    coeffOn G w S (k+1) = coeffOn G w (S.erase x) (k+1) +
      ∑ y ∈ insideNeighbors G S x, w s(x,y) * coeffOn G w ((S.erase x).erase y) k := by
  let R (y : α) := sized (restrictTo G ((S.erase x).erase y)) k
  have hs : sized (restrictTo G (S.erase x)) (k+1) ⊆ sized (restrictTo G S) (k+1) :=
    sized_mono (induced_le G (erase_subset _ _))
  unfold coeffOn coef
  rw [← sum_sdiff hs,add_comm]
  congr 1
  symm
  simp_rw [mul_sum]
  rw [sum_sigma' (insideNeighbors G S x) R (fun y M => w s(x,y) * ∏ e ∈ M, w e)]
  refine sum_bij (fun p _ => insert s(x,p.1) p.2) ?_ ?_ ?_ ?_
  · intro p hp
    exact sized_add hx (mem_sigma.mp hp).1 (mem_sigma.mp hp).2
  · rintro ⟨y,M⟩ hM ⟨z,N⟩ hN h
    obtain ⟨hy,hm⟩ := mem_sigma.mp hM
    obtain ⟨_,hn⟩ := mem_sigma.mp hN
    change insert s(x,y) M = insert s(x,z) N at h
    have hd := (mem_sized.mp (mem_sdiff.mp (sized_add hx hy hm)).1).1.2 x
    have hz : s(x,z) ∈ insert s(x,y) M := h.symm ▸ mem_insert_self _ _
    have he := eq_of_deg_le_one hd (mem_insert_self _ _) hz
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    change s(x,y) = s(x,z) at he
    obtain rfl := Sym2.congr_right.mp he
    have hh := congrArg (fun F : Finset (Sym2 α) => F.erase s(x,y)) h
    simp only [erase_insert (sized_free hm),erase_insert (sized_free hn)] at hh
    rw [hh]
  · intro M hm
    obtain ⟨y,hy,he,hn⟩ := sized_remove hm
    exact ⟨⟨y,M.erase s(x,y)⟩,mem_sigma.mpr ⟨hy,hn⟩,insert_erase he⟩
  · intro p hp
    exact (prod_insert (sized_free (mem_sigma.mp hp).2)).symm

end Gray3.DegreeModel
