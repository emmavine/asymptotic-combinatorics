module

public import SpectralFactors.Reopen.Skeleton

@[expose] public section

/-! The matching partitions the vertices into blocks of size one or two. -/

namespace SpectralFactors.Reopen

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double

variable {V : Type} {H G R : Edges V} {e : Finset V} {x y : V}
    {D : ℕ} {P : Fin D → Edges V}

def block (H : Edges V) (x : V) : Finset V :=
  if h : (starAt H x).Nonempty then h.choose else {x}

lemma block_cases (H : Edges V) (x : V) :
    (block H x ∈ H ∧ x ∈ block H x) ∨ block H x = {x} := by
  unfold block
  split
  · rename_i h
    exact Or.inl (mem_star.mp h.choose_spec)
  exact Or.inr rfl

lemma self_block (H : Edges V) (x : V) : x ∈ block H x := by
  rcases block_cases H x with h | h
  · exact h.2
  rw [h]; simp

lemma block_card (hs : Simple H) (x : V) : (block H x).card ≤ 2 := by
  rcases block_cases H x with h | h
  · exact (hs _ h.1).le
  simp [h]

lemma block_eq (hd : ∀ x, deg H x ≤ 1) (he : e ∈ H) (hx : x ∈ e) : block H x = e := by
  have hh : e ∈ starAt H x := mem_star.mpr ⟨he,hx⟩
  have hn : (starAt H x).Nonempty := ⟨e,hh⟩
  rw [block,dif_pos hn]
  exact card_le_one.mp (hd x) _ hn.choose_spec _ hh

lemma distinct (hs : Simple H) (hh : H ⊆ G \ R) (hne : x ≠ y)
    (he : link x y ∈ R) : block H x ≠ block H y := by
  intro h
  have hy : y ∈ block H x := h.symm ▸ self_block H y
  rcases block_cases H x with h' | h'
  · have eq : link x y = block H x := eq_of_subset_of_card_le
      (link_subset.mpr ⟨h'.2,hy⟩) (by rw [link_card hne,hs _ h'.1])
    exact (mem_sdiff.mp (hh h'.1)).2 (eq ▸ he)
  rw [h',mem_singleton] at hy
  exact hne hy.symm

abbrev Key (V : Type) (D : ℕ) := Fin D × Finset V

def key (P : Fin D → Edges V) (i : Fin D) (x : V) : Key V D := (i,block (P i) x)

variable [Fintype V] (B : Rates (Key V D))

def sample (P : Fin D → Edges V) (i : Fin D) : Sample B.law V where
  key := key P i
  hit x ω := ω (key P i x) = true
  dep x := B.hit_dep (key P i x)

def twins (P : Fin D → Edges V) (i : Fin D) : Sample B.law (V × Bool) where
  key x := key P i x.1
  hit x ω := ω (key P i x.1) = true
  dep x := B.hit_dep (key P i x.1)

def core (P : Fin D → Edges V) (ω : B.law.Outcome) (i : Fin D) : Finset V :=
  (sample B P i).sel univ ω

@[simp] lemma mem_core {ω : B.law.Outcome} {i : Fin D} :
    x ∈ core B P ω i ↔ ω (key P i x) = true := by simp [core,sample]

lemma core_closed (hd : ∀ i x, deg (P i) x ≤ 1) (ω : B.law.Outcome) :
    ∀ i, ∀ e ∈ P i, ∀ x ∈ e, x ∈ core B P ω i → e ⊆ core B P ω i := by
  intro i e he x hx h y hy
  rw [mem_core,key,block_eq (hd i) he hx] at h
  rw [mem_core,key,block_eq (hd i) he hy]
  exact h

lemma sel_twins (P : Fin D → Edges V) (i : Fin D) (ω : B.law.Outcome) :
    (twins B P i).sel (tube univ) ω = tube (core B P ω i) := by
  ext x
  simp [twins]

lemma twin_blocks {i : Fin D} (hs : Simple (P i)) (j : Key V D) :
    ((twins B P i).bag (tube univ) j).card ≤ 4 := by
  let T := (twins B P i).bag (tube univ) j
  have h (x) (hx : x ∈ T) : x.1 ∈ j.2 ∧ j.2.card ≤ 2 := by
    have hh := ((twins B P i).mem_bag.mp hx).2
    change key P i x.1 = j at hh
    rw [← hh]
    exact ⟨self_block _ _,block_card hs _⟩
  have hh : T ⊆ tube j.2 := fun _ hx => mem_tube.mpr (h _ hx).1
  change T.card ≤ 4
  rcases T.eq_empty_or_nonempty with ht | ⟨x,hx⟩
  · simp [ht]
  exact (card_le_card hh).trans (by rw [tube_card]; have := (h x hx).2; omega)
end

end SpectralFactors.Reopen
