module

public import SpectralFactors.Transfer.Statement

@[expose] public section

/-! Counting excluded vertices and incidences. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Transfer

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {C Q E : I → Edges V} {q : I → ℤ} {s t i : I} {m K D : ℝ}

@[simp] lemma gap_self (G : Edges V) : gap G G = ∅ := by simp [gap]

lemma gap_sub {J : Edges V} (h : G ⊆ J) (h' : H ⊆ J) : gap G H ⊆ J :=
  union_subset (sdiff_subset.trans h) (sdiff_subset.trans h')

lemma gap_one {J : Edges V} (h : ∀ a, a ≠ e → (a ∈ H ↔ a ∈ J)) :
    gap G H ⊆ insert e (gap G J) := by
  intro a ha
  by_cases he : a = e
  · exact mem_insert.mpr (.inl he)
  · exact mem_insert.mpr (.inr (by simpa only [gap,mem_union,mem_sdiff,h a he] using ha))

lemma star_insert (G : Edges V) (x : V) (e : Finset V) :
    starAt (insert e G) x ⊆ insert e (starAt G x) := by
  intro f hf
  simp only [mem_star,mem_insert] at hf ⊢
  tauto

lemma insert_degree (G : Edges V) (x : V) (e : Finset V) :
    deg (insert e G) x ≤ deg G x + 1 :=
  (card_le_card (star_insert G x e)).trans (card_insert_le _ _)

lemma notin_degree (G : Edges V) {x : V} (he : x ∉ e) :
    deg (insert e G) x ≤ deg G x := by
  apply card_le_card
  intro f hf
  obtain ⟨hf,hx⟩ := mem_star.mp hf
  rcases mem_insert.mp hf with rfl|hf
  · exact (he hx).elim
  · exact mem_star.mpr ⟨hf,hx⟩

def full (G : Edges V) (K : ℝ) :=
  univ.filter fun x => K ≤ 2*(deg G x : ℝ)

lemma full_size (hg : Simple G) (hc : (G.card : ℝ) ≤ m) (hk : 2 ≤ K) :
    ((full G K).card : ℝ) ≤ 4*m/K := by
  have hh (x : V) (hx : x ∈ full G K) : K ≤ 2*(deg G x : ℝ) :=
    (mem_filter.mp hx).2
  have hs := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum] at hs
  have hf : ((∑ x ∈ full G K, deg G x : ℕ) : ℝ) ≤ 2*(G.card : ℝ) := by
    exact_mod_cast hg.sum_le (full G K)
  rw [le_div_iff₀ (by linarith : 0 < K)]
  linarith

lemma safe_insert (hmax : ∀ x, (deg G x : ℝ) ≤ K) (hk : 2 ≤ K)
    (hs : ∀ x ∈ e, x ∉ full G K) (x : V) : (deg (insert e G) x : ℝ) ≤ K := by
  by_cases hx : x ∈ e
  · have hh : 2*(deg G x : ℝ) < K :=
      lt_of_not_ge (fun h => hs x hx (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hu : (deg (insert e G) x : ℝ) ≤ deg G x + 1 := by exact_mod_cast insert_degree G x e
    linarith
  · exact (Nat.cast_le.mpr (notin_degree G hx)).trans (hmax _)

lemma affected (G : Edges V) (T : Finset V) (hd : ∀ x, (deg G x : ℝ) ≤ D) :
    ((T.biUnion (starAt G)).card : ℝ) ≤ T.card * D := by
  have hh : ((T.biUnion (starAt G)).card : ℝ) ≤ ∑ x ∈ T, (deg G x : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  exact hh.trans ((sum_le_sum (s:=T) (fun x _ => hd x)).trans_eq
    (by rw [sum_const,nsmul_eq_mul]))

end Transfer

end

end SpectralFactors
