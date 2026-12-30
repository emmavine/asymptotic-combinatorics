module

public import LatinPlexes.SliceRedistribution.Lower

@[expose] public section

/-! Every diagonal extends to a full one in the unrestricted array. -/

namespace LatinPlexes.SliceCounting

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {N : ℕ} {a b : Fin N} {i : Fin 3} {T : Array3 N}

open LatinPlexes.SliceRedistribution

variable {k h : ℕ} {D E : Finset (Entry N)}

theorem diagonal_mem :
    D ∈ diagonals N k ↔ D.card = k ∧ Diagonal D := by
  simp [diagonals]

theorem image_card (hd : Diagonal D) (i : Fin 3) : (D.image (axis i)).card = D.card := by
  fin_cases i
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2

theorem unused (f : Entry N → Fin N) (hf : (D.image f).card = D.card)
    (hk : D.card < N) : ∃ t, t ∉ D.image f := by
  have hh : (D.image f).card < (univ : Finset (Fin N)).card := by simpa [hf] using hk
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨x,hx⟩

theorem insert_card {f : Entry N → Fin N} {e : Entry N}
    (hf : (D.image f).card = D.card) (he : e ∉ D) (h : f e ∉ D.image f) :
    ((insert e D).image f).card = (insert e D).card := by
  rw [image_insert,card_insert_of_notMem h,hf,card_insert_of_notMem he]

theorem enlarge (hd : Diagonal D) (hk : D.card < N) :
    ∃ C : Finset (Entry N), D ⊆ C ∧ C.card = D.card + 1 ∧ Diagonal C := by
  obtain ⟨x,hx⟩ := unused _ hd.1 hk
  obtain ⟨y,hy⟩ := unused _ hd.2.1 hk
  obtain ⟨z,hz⟩ := unused _ hd.2.2 hk
  let e : Entry N := (x,y,z)
  have he : e ∉ D := fun h => hx (mem_image_of_mem Prod.fst h)
  exact ⟨insert e D,subset_insert _ _,card_insert_of_notMem he,insert_card hd.1 he hx,
    insert_card hd.2.1 he hy,insert_card hd.2.2 he hz⟩

theorem completion {D : Finset (Entry N)} (hd : Diagonal D) : ∃ E ∈ diagonals N N, D ⊆ E := by
  have hk : D.card ≤ N := by
    rw [← hd.1]
    simpa using card_le_univ (D.image Prod.fst)
  rcases hk.eq_or_lt with he | h
  · exact ⟨D,diagonal_mem.mpr ⟨he,hd⟩,Subset.rfl⟩
  obtain ⟨C,hc,hc',hC⟩ := enlarge hd h
  obtain ⟨E,hE,hCE⟩ := completion hC
  exact ⟨E,hE,hc.trans hCE⟩
termination_by N - D.card
decreasing_by omega

theorem full_gain (he : E ∈ diagonals N N) (i : Fin 3) (a b : Fin N) :
    ∏ e ∈ E, gain a b (axis i e) = (N:ℝ)^2 := by
  obtain ⟨hc,hd⟩ := diagonal_mem.mp he
  have hf := image_card hd i
  have ht : E.image (axis i) = univ := eq_univ_of_card _ (by rw [hf,hc,Fintype.card_fin])
  rw [← prod_image (card_image_iff.mp hf),ht]
  simp only [gain,prod_mul_distrib,pow_two]
  simp

end

end LatinPlexes.SliceCounting
