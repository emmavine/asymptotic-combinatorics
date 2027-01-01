module

public import PerfectCovers.Holes.Skeleton
public import PerfectCovers.Upper.Deletion

@[expose] public section

/-! An injective deletion and a lower bound on the weight of its image. -/

namespace PerfectCovers.Holes

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {m k : ℕ} {w W : Array3 m} {R : ℝ} {S : Finset (Entry m)}

theorem mem_good :
    S ∈ goodDiagonals w R k ↔ S.card = k ∧ Diagonal S ∧
      ∀ t ∈ S, 1 ≤ R * w t.1 t.2.1 t.2.2 := by
  simp [goodDiagonals, diagonals, and_assoc]

theorem delete_good (hdom : ∀ i j k, w i j k ≤ R * W i j k) :
    m * (goodDiagonals w 1 m).card ≤ (goodDiagonals W R (m-1)).card := by
  refine Upper.deletion_count _ _ _ (fun S h => (mem_good.mp h).1) ?_ ?_
  · intro S hs t ht
    obtain ⟨hc,⟨hx,hy,hz⟩,hg⟩ := mem_good.mp hs
    refine mem_good.mpr ⟨?_,⟨Upper.erase_projection _ t hx,Upper.erase_projection _ t hy,
      Upper.erase_projection _ t hz⟩,?_⟩
    · rw [card_erase_of_mem ht,hc]
    · intro a ha
      have h := hg a (erase_subset _ _ ha)
      rw [one_mul] at h
      exact h.trans (hdom _ _ _)
  · intro S hs a ha T ht b hb he
    obtain ⟨_,⟨hx,hy,hz⟩,_⟩ := mem_good.mp hs
    obtain ⟨hc,⟨hx',hy',hz'⟩,_⟩ := mem_good.mp ht
    exact Prod.ext (Upper.missing_projection _ hx (hx'.trans hc) ha he)
      (Prod.ext (Upper.missing_projection (fun t : Entry m => t.2.1) hy (hy'.trans hc) ha he)
        (Upper.missing_projection (fun t : Entry m => t.2.2) hz (hz'.trans hc) ha he))

theorem pay_good (hw : Polystochastic W) (hR : 1 ≤ R) (k : ℕ) :
    ((goodDiagonals W R k).card : ℝ) ≤ R^k * permanent W k := by
  let f (S : Finset (Entry m)) := ∏ t ∈ S, W t.1 t.2.1 t.2.2
  have hf (S : Finset (Entry m)) : 0 ≤ f S := prod_nonneg fun _ _ => hw.nonneg _ _ _
  have hr : 0 < R := zero_lt_one.trans_le hR
  calc
    _ = ∑ _S ∈ goodDiagonals W R k, (1:ℝ) := by simp
    _ ≤ ∑ S ∈ goodDiagonals W R k, R^k * f S := by
      refine sum_le_sum ?_
      intro S hs
      obtain ⟨hc,_,hg⟩ := mem_good.mp hs
      have h : 1 ≤ ∏ t ∈ S, R * W t.1 t.2.1 t.2.2 := one_le_prod₀ hg
      rw [prod_mul_distrib,prod_const,hc] at h
      exact h
    _ ≤ ∑ S ∈ diagonals m k, R^k * f S :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun S _ _ => mul_nonneg (by positivity) (hf S))
    _ = R^k * permanent W k := by rw [← mul_sum]; rfl

theorem delete : Delete := by
  intro m hm w W hw R hR hd
  have hs : 0 ≤ permanent W (m-1) := sum_nonneg fun _ _ =>
    prod_nonneg fun _ _ => hw.nonneg _ _ _
  calc
    _ ≤ ((goodDiagonals W R (m-1)).card : ℝ) := by exact_mod_cast delete_good hd
    _ ≤ R^(m-1) * permanent W (m-1) := pay_good hw hR _
    _ ≤ R^m * permanent W (m-1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (Nat.sub_le m 1)) hs

end

end PerfectCovers.Holes
