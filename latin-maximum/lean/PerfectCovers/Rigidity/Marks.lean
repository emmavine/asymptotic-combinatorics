module

public import PerfectCovers.Rigidity.Intersection

@[expose] public section

/-! Missing labels force almost a full parallel class of marks in each part. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

variable {m : Fin 3 → G} {i j : Fin 3} {p q : Cell n}

def Missing (b : Coord n → G) (m : Fin 3 → G) : Prop :=
  ∀ i x, part b i x ≠ m i

def marks (L : Square n) (b : Coord n → G) (m : Fin 3 → G) (i : Fin 3) : Finset (Cell n) :=
  univ.filter fun p => defect L b p = b (vertex L p i) - m i

theorem missing_exists (b : Coord n → G) (hQ : n < Fintype.card G) : ∃ m, Missing b m := by
  have hex (i : Fin 3) : ∃ z, ∀ x, part b i x ≠ z := by
    by_contra! h
    have hc := Fintype.card_le_of_surjective _ (show Function.Surjective (part b i) from h)
    rw [Fintype.card_fin] at hc
    exact hQ.not_ge hc
  choose m hm using hex
  exact ⟨m,hm⟩

theorem mem_marks : p ∈ marks L b m i ↔ defect L b p = b (vertex L p i) - m i := by
  simp [marks]

theorem mark_nonzero (h : Missing b m) (hp : p ∈ marks L b m i) : defect L b p ≠ 0 := by
  rw [mem_marks.mp hp]
  exact sub_ne_zero.mpr (h i (index L i p))

theorem mark_pair : p ∈ marks L b m i ↔
    b (vertex L p (i+1)) = -m i - b (vertex L p (i+2)) := by
  rw [mem_marks,defect_decompose L b p i,add_assoc,sub_eq_add_neg,add_right_inj,
    eq_sub_iff_add_eq]

theorem label_inj (r : Regular L b) (hi : b (vertex L p i) = b (vertex L q i)) :
    index L i p = index L i q := r.inj i hi

theorem mark_inj (hL : IsLatin L) (r : Regular L b) (m : Fin 3 → G) (i : Fin 3) :
    Set.InjOn (index L (i+1)) (marks L b m i) := by
  intro p hp q hq h
  have hj : b (vertex L p (i+1)) = b (vertex L q (i+1)) := congrArg (part b (i+1)) h
  rw [mark_pair.mp hp,mark_pair.mp hq] at hj
  exact pair_unique hL (next_last_ne i) h (label_inj r (sub_right_inj.mp hj))

theorem marks_upper (hL : IsLatin L) (r : Regular L b) (m : Fin 3 → G) (i : Fin 3) :
    (marks L b m i).card ≤ n := by
  rw [← card_image_of_injOn (mark_inj hL r m i)]
  simpa using card_le_univ ((marks L b m i).image (index L (i+1)))

theorem marks_lower (hL : IsLatin L) (r : Regular L b) (hQ : Fintype.card G ≤ n+C)
    (m : Fin 3 → G) (i : Fin 3) : n ≤ (marks L b m i).card + C := by
  let S := univ.image (part b (i+1))
  let T := univ.image fun x => -m i - part b (i+2) x
  have hs : S.card = n := by
    unfold S
    rw [card_image_of_injective _ (r.inj _),card_univ,Fintype.card_fin]
  have ht : T.card = n := by
    have hi : Function.Injective (fun x => -m i - part b (i+2) x) :=
      fun x y h => r.inj _ (sub_right_inj.mp h)
    unfold T
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have hd : S ∩ T ⊆ (marks L b m i).image (fun p => b (vertex L p (i+1))) := by
    intro z hz
    obtain ⟨hzs,hzt⟩ := mem_inter.mp hz
    obtain ⟨x,_,hx⟩ := mem_image.mp hzs
    obtain ⟨y,_,hy⟩ := mem_image.mp hzt
    obtain ⟨p,hp,hq⟩ := pair_exists hL (next_last_ne i) x y
    have he : b (vertex L p (i+1)) = z := (congrArg (part b (i+1)) hp).trans hx
    refine mem_image.mpr ⟨p,mark_pair.mpr ?_,he⟩
    rw [he,show b (vertex L p (i+2)) = part b (i+2) y from congrArg (part b _) hq]
    exact hy.symm
  have he := (card_le_card hd).trans card_image_le
  have hu := card_le_univ (S ∪ T)
  have hc := card_union_add_card_inter S T
  omega

end

end PerfectCovers.Rigidity
