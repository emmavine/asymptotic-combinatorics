module

public import PerfectCovers.Upper.Assembly
public import NearTransversals.MatchMass

@[expose] public section

/-! Counting pointed perfect covers by their images under deletion. -/

namespace PerfectCovers.Upper

open NearTransversals Finset
open scoped Classical

noncomputable section

open OneBlock

variable {α : Type*} [DecidableEq α] {n m : ℕ}

/-- Only the deleted element needs to be recovered. The original set is then forced. -/
theorem deletion_count (A B : Finset (Finset α)) (m : ℕ)
    (hc : ∀ s ∈ A, s.card = m)
    (hd : ∀ s ∈ A, ∀ x ∈ s, s.erase x ∈ B)
    (hu : ∀ s ∈ A, ∀ x ∈ s, ∀ t ∈ A, ∀ y ∈ t, s.erase x = t.erase y → x = y) :
    m * A.card ≤ B.card := by
  let D : Finset (Σ _ : Finset α, α) := A.sigma (fun s => s)
  let f (z : Σ _ : Finset α, α) := z.1.erase z.2
  have he : D.card = m * A.card := by
    unfold D
    rw [card_sigma,sum_congr rfl hc,sum_const,smul_eq_mul,Nat.mul_comm]
  rw [← he]
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨s,x⟩ h
    obtain ⟨hs,hx⟩ := mem_sigma.mp h
    exact hd s hs x hx
  · rintro ⟨s,x⟩ h ⟨t,y⟩ h' heq
    obtain ⟨hs,hx⟩ := mem_sigma.mp h
    obtain ⟨ht,hy⟩ := mem_sigma.mp h'
    change s.erase x = t.erase y at heq
    have hxy := hu s hs x hx t ht y hy heq
    subst y
    have hst : s = t := (insert_erase hx).symm.trans
      ((congrArg (insert x) heq).trans (insert_erase hy))
    subst t
    rfl

theorem erase_projection {s : Finset α} (f : α → Fin n) (x : α)
    (h : (s.image f).card = s.card) :
    ((s.erase x).image f).card = (s.erase x).card :=
  card_image_iff.mpr ((card_image_iff.mp h).mono (coe_subset.mpr (erase_subset _ _)))

/-- The extra point has the missing coordinate of the partial injection. -/
theorem missing_projection {s t : Finset α} {x y : α} (f : α → Fin n)
    (hs : (s.image f).card = s.card) (ht : (t.image f).card = n)
    (hx : x ∈ s) (he : s.erase x = t.erase y) : f x = f y := by
  have hu : t.image f = univ := eq_univ_of_card _ (ht.trans (Fintype.card_fin _).symm)
  obtain ⟨z,hz,hfz⟩ := mem_image.mp (show f x ∈ t.image f by rw [hu]; exact mem_univ _)
  by_cases hzy : z = y
  · subst z
    exact hfz.symm
  have hm : z ∈ s.erase x := by rw [he]; exact mem_erase.mpr ⟨hzy,hz⟩
  obtain ⟨hne,hm'⟩ := mem_erase.mp hm
  exact False.elim (hne ((card_image_iff.mp hs) hm' hx hfz))

theorem latin_deletion : LatinDeletion := by
  intro n L
  refine deletion_count (transversals L n) (transversals L (n-1)) n
    (fun s hs => (mem_transversals.mp hs).1) ?_ ?_
  · intro s hs x hx
    obtain ⟨hc,hr,hc',hv⟩ := mem_transversals.mp hs
    refine mem_transversals.mpr ⟨?_,erase_projection _ x hr,erase_projection _ x hc',
      erase_projection _ x hv⟩
    rw [card_erase_of_mem hx,hc]
  · intro s hs x hx t ht y hy he
    obtain ⟨_,hr,hc,_⟩ := mem_transversals.mp hs
    obtain ⟨ht',hr',hc',_⟩ := mem_transversals.mp ht
    exact Prod.ext (missing_projection _ hr (hr'.trans ht') hx he)
      (missing_projection _ hc (hc'.trans ht') hx he)

theorem covered_points {E M : System n} (hE : IsSteiner E) (hm : 3*m = n)
    (hM : M ∈ matchFamilies E m) : M.biUnion id = univ := by
  obtain ⟨⟨hs,hc⟩,hd⟩ := mem_matchFamilies.mp hM
  apply eq_univ_of_card
  have ht (t) (ht : t ∈ M) : (id t).card = 3 := hE.1 _ (hs ht)
  rw [card_biUnion (t := id) hd,sum_congr rfl ht,sum_const,hc,smul_eq_mul,Nat.mul_comm,
    hm,Fintype.card_fin]

theorem missing_block {M N : System n} {a b : Finset (Fin n)}
    (hd : (M : Set (Finset (Fin n))).Pairwise Disjoint)
    (hn : N.biUnion id = univ) (ha : a ∈ M) (he : M.erase a = N.erase b) : a ⊆ b := by
  intro x hx
  obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp (show x ∈ N.biUnion id by rw [hn]; exact mem_univ _)
  by_cases h : t = b
  · subst t
    exact hxt
  have h' : t ∈ M.erase a := by rw [he]; exact mem_erase.mpr ⟨h,ht⟩
  obtain ⟨hne,hm⟩ := mem_erase.mp h'
  exact False.elim (disjoint_left.mp (hd hm ha hne) hxt hx)

theorem steiner_deletion : SteinerDeletion := by
  intro n hd E hE
  have hm := Nat.mul_div_cancel' hd
  rw [← matchFamilies_card,← matchFamilies_card]
  refine deletion_count _ _ _ (fun M hM => (mem_matchFamilies.mp hM).1.2) ?_ ?_
  · intro M hM a ha
    obtain ⟨⟨hs,hc⟩,hp⟩ := mem_matchFamilies.mp hM
    refine mem_matchFamilies.mpr ⟨⟨(erase_subset _ _).trans hs,?_⟩,
      hp.mono (coe_subset.mpr (erase_subset _ _))⟩
    rw [card_erase_of_mem ha,hc]
  · intro M hM a ha N hN b hb he
    exact Subset.antisymm
      (missing_block (mem_matchFamilies.mp hM).2 (covered_points hE hm hN) ha he)
      (missing_block (mem_matchFamilies.mp hN).2 (covered_points hE hm hM) hb he.symm)

end

end PerfectCovers.Upper
