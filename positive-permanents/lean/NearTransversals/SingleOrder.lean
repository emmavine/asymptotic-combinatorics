module

public import NearTransversals.SingleSectors

@[expose] public section

/-! The congruence needed for the leftover linear factor. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {E : System n}

def pointDegree (E : System n) (x : Fin n) := (E.filter fun t => x ∈ t).card

-- The next three lemmas are adapted from abelian-resolutions, Resolutions.UpperSteiner.
theorem block_eq (S : IsSteiner E) {t t' : Finset (Fin n)} (ht : t ∈ E) (ht' : t' ∈ E) {v w : Fin n} (ne : v ≠ w) (hv : v ∈ t) (hw : w ∈ t)
    (hv' : v ∈ t') (hw' : w ∈ t') : t = t' := (S.2 v w ne).unique ⟨ht, hv, hw⟩ ⟨ht', hv', hw'⟩

/-- Each point is on `(N - 1) / 2` blocks. -/
theorem two_deg (S : IsSteiner E) (v : Fin n) : 2 * pointDegree E v + 1 = Fintype.card (Fin n) := by
  have cov : (E.filter fun t => v ∈ t).biUnion (fun t => t.erase v) = univ.erase v := by
    ext w
    simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨t, -, h, -⟩; exact h
    · intro h
      obtain ⟨t, ⟨h1, h2, h3⟩, -⟩ := S.2 v w h.symm
      exact ⟨t, ⟨h1, h2⟩, h, h3⟩
  have c : ((E.filter fun t => v ∈ t).biUnion fun t => t.erase v).card = pointDegree E v * 2 := by
    rw [card_biUnion]
    · have : ∀ t ∈ E.filter (fun t => v ∈ t), (t.erase v).card = 2 := fun t ht => by
        obtain ⟨h1, h2⟩ := mem_filter.1 ht
        rw [card_erase_of_mem h2, S.1 t h1]
      rw [sum_congr rfl this, sum_const, smul_eq_mul]; rfl
    · intro t ht t' ht' ne
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨h3, h4⟩ := mem_filter.1 ht'
      refine disjoint_left.2 fun w hw hw' => ne ?_
      obtain ⟨n1, w1⟩ := mem_erase.1 hw
      exact block_eq S h1 h3 n1 w1 h2 (mem_erase.1 hw').2 h4
  rw [cov, card_erase_of_mem (mem_univ v), card_univ] at c
  have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.2 ⟨v⟩
  omega

/-- There are `N (N - 1) / 6` blocks. -/
theorem card_blocks (S : IsSteiner E) : 6 * E.card = Fintype.card (Fin n) * (Fintype.card (Fin n) - 1) := by
  have h1 : ∑ v, pointDegree E v = 3 * E.card := by
    unfold pointDegree
    simp only [card_filter]
    rw [sum_comm]
    have h : ∀ t ∈ E, ∑ v, (if v ∈ t then 1 else 0) = 3 := fun t ht => by
      rw [sum_ite_mem, univ_inter, ← card_eq_sum_ones, S.1 t ht]
    rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ v : Fin n, 2 * pointDegree E v = Fintype.card (Fin n) * (Fintype.card (Fin n) - 1) := by
    rw [sum_congr rfl fun v _ => show 2 * pointDegree E v = Fintype.card (Fin n) - 1 by have := two_deg S v; omega, sum_const, card_univ, smul_eq_mul]
  rw [← mul_sum, h1] at h2
  omega


theorem order_residue (h : IsSteiner E) : n-3*(n/3) ≤ 1 := by
  have hc := card_blocks h
  rw [Fintype.card_fin] at hc
  by_contra! hh
  have he : n%3 = 2 := by omega
  have hf : (n-1)%3 = 1 := by omega
  have hg := congrArg (fun m => m%3) hc
  change 6*E.card%3 = n*(n-1)%3 at hg
  rw [Nat.mul_mod,Nat.mul_mod n,he,hf] at hg
  norm_num at hg

end

end NearTransversals.OneBlock
