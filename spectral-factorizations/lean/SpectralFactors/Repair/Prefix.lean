module

public import SpectralFactors.Repair.Skeleton

@[expose] public section

/-! The ordinary colors and the regular complement of their union. -/

namespace SpectralFactors.Repair

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {G R : Edges V} {D d s : ℕ} {P J F Q : Fin D → Edges V}
    {T : Fin D → Finset V} {e : Finset V} {i : Fin D}

def marked (Q : Fin D → Edges V) := univ.biUnion Q

def full (J F : Fin D → Edges V) (i : Fin D) : Edges V := J i ∪ F i

structure Prefix (G : Edges V) (Q : Fin D → Edges V) : Prop where
  inside : ∀ i, Q i ⊆ G
  one : ∀ i, Regular (Q i) 1
  disjoint : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)

@[simp] lemma mem_marked : e ∈ marked Q ↔ ∃ i, e ∈ Q i := by simp [marked]

lemma mark_sub (Q : Fin D → Edges V) (i) : Q i ⊆ marked Q :=
  fun _ h => mem_marked.mpr ⟨i,h⟩

lemma mark_degree (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (x : V) :
    deg (marked Q) x = ∑ i, deg (Q i) x := by
  have he : starAt (marked Q) x = univ.biUnion fun i => starAt (Q i) x := by
    ext e
    simp [and_comm,and_left_comm]
  rw [deg,he,card_biUnion]
  · rfl
  intro i _ j _ hij
  exact (hd i j hij).mono (star_sub _ _) (star_sub _ _)

lemma Prefix.sub (h : Prefix G Q) : marked Q ⊆ G := by
  intro e he
  obtain ⟨i,hi⟩ := mem_marked.mp he
  exact h.inside i hi

lemma Prefix.regular (h : Prefix G Q) : Regular (marked Q) D := by
  intro x
  rw [mark_degree h.disjoint,sum_congr rfl (fun i _ => h.one i x)]
  simp

lemma Prefix.rest (h : Prefix G Q) (hr : Regular G d) (hd : D+s=d) :
    Regular (G \ marked Q) s := by
  intro x
  have hh := deg_sdiff h.sub x
  rw [hr x,h.regular x] at hh
  omega

variable [Fintype V] {b a ε p : ℝ}

lemma shorter_sub (hg : Nibble.Good G (G \ R) b P)
    (hh : Reopen.Holes R P J T d s a ε p) (i) : J i ⊆ G \ R :=
  (hh.keep i).trans (hg.1 i).1

lemma full_prefix (hr : R ⊆ G) (hg : Nibble.Good G (G \ R) b P)
    (hh : Reopen.Holes R P J T d s a ε p) (hf : Allocate.MatchingFamily R T F) :
    Prefix G (full J F) := by
  have hF (i) : F i ⊆ R := (hf.inside i).trans (induced_sub _ _)
  have hc (i j) : Disjoint (J i) (F j) :=
    sdiff_disjoint.mono (shorter_sub hg hh i) (hF j)
  constructor
  · intro i
    exact union_subset ((shorter_sub hg hh i).trans sdiff_subset) ((hF i).trans hr)
  · intro i x
    rw [full,deg_add (hc i i)]
    by_cases h : x ∈ T i
    · rw [(hh.uncovered i x).mp h,hf.one i x h,zero_add]
    have h₁ := (deg_mono (hh.keep i) x).trans ((hg.1 i).2 x)
    have h₂ := mt (hh.uncovered i x).mpr h
    have h₃ := deg_zero ((induced_carried _ _).sub (hf.inside i)) h
    omega
  intro i j h
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨(hg.2.1 i j h).mono (hh.keep i) (hh.keep j),hc i j⟩,
      disjoint_union_right.mpr ⟨(hc j i).symm,hf.disjoint i j h⟩⟩

lemma used_edges (hr : R ⊆ G) (hg : Nibble.Good G (G \ R) b P)
    (hh : Reopen.Holes R P J T d s a ε p) (hf : Allocate.MatchingFamily R T F) :
    R \ (G \ marked (full J F)) = marked F := by
  ext e
  constructor
  · intro he
    obtain ⟨hR,h⟩ := mem_sdiff.mp he
    have hc : e ∈ marked (full J F) := by
      by_contra hn
      exact h (mem_sdiff.mpr ⟨hr hR,hn⟩)
    obtain ⟨i,hi⟩ := mem_marked.mp hc
    exact mem_marked.mpr ⟨i,(mem_union.mp hi).resolve_left
      (fun he => (mem_sdiff.mp (shorter_sub hg hh i he)).2 hR)⟩
  intro he
  obtain ⟨i,hi⟩ := mem_marked.mp he
  exact mem_sdiff.mpr ⟨induced_sub _ _ (hf.inside i hi),fun h =>
    (mem_sdiff.mp h).2 (mem_marked.mpr ⟨i,mem_union_right _ hi⟩)⟩

lemma used_degree (hh : Reopen.Holes R P J T d s a ε p)
    (hf : Allocate.MatchingFamily R T F) (x : V) :
    (deg (marked F) x : ℝ) ≤ 8*p*d := by
  have he (i) (_ : i ∈ (univ : Finset (Fin D))) :
      deg (F i) x = if x ∈ T i then 1 else 0 := by
    split
    · exact hf.one i x ‹_›
    exact deg_zero ((induced_carried _ _).sub (hf.inside i)) ‹_›
  rw [mark_degree hf.disjoint,sum_congr rfl he,← sum_filter]
  simpa only [sum_const,smul_eq_mul,mul_one] using hh.vertex x
end

end SpectralFactors.Repair
