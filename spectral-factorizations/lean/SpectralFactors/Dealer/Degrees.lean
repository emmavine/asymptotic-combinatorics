module

public import SpectralFactors.Dealer.Sums

@[expose] public section

/-! Bounds on all labels simultaneously, also on a fixed restriction. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw SpectralFactors.Zero SpectralFactors.Zero.Frame Bits

namespace Dealer

variable {V I : Type} [Fintype V] [Fintype I] {G H S : Edges V} {e : Finset V}
variable {d R : ℕ} {u N m K : ℝ} {C Q E : I → Edges V} {W : I → Finset V → ℝ} {i j : I}

def Sharp (C : Edges V) (w : Finset V → ℝ) (H : Edges V) (R d : ℕ) :=
  ∀ x, |(deg C x:ℝ) - (∑ e ∈ starAt H x, w e) / rows R| ≤ 2*tiny R 100*per R d

lemma retain {X : Type} [DecidableEq X] {A B : Finset X} (hh : B ⊆ A) : A ∩ B = B := by
  ext e
  exact mem_inter.trans ⟨And.right,fun h => ⟨hh h,h⟩⟩

lemma Degree.whole {w : Finset V → ℝ} (h : Degree H w G R d) (hs : H ⊆ G) :
    Sharp H w G R d := by
  rw [Degree,retain hs] at h
  exact h

lemma Sharp.degree {w : Finset V → ℝ} (h : Sharp H w G R d) (hs : H ⊆ G) :
    Degree H w G R d := by
  rw [Degree,retain hs]
  exact h

lemma Estimate.whole {w : Finset V → ℝ} (h : Estimate H w G R N) (hs : H ⊆ G) :
    |(H.card:ℝ) - (∑ e ∈ G, w e) / rows R| ≤ 2*tiny R 100*(N/rows R) := by
  rwa [Estimate,retain hs] at h

namespace Deck

variable (q : Deck G E W R d)
include q

lemma full_upper (hs : H ⊆ G) (h : Sharp H (W i) G R d) (x : V) :
    (deg H x:ℝ) ≤ weight R * per R d := by
  have hh := q.deg_upper (Subset.refl G) (h.degree hs) x
  rwa [retain hs] at hh

theorem full_degrees (hi : Fintype.card I ≤ d) :
    Guard q.table.law d d (fun ω => ∀ i, Sharp (q.table.part ω i) (W i) G R d) := by
  have hh := indexed (fun i ω => Degree (q.table.part ω i) (W i) G R d)
    (fun i => q.degrees (Subset.refl G) i)
  rw [mul_one] at hh
  exact (hh.mono (real_card hi)).imp fun ω h i => (h i).whole (q.table.part_sub ω i)

theorem sub_degrees (hi : Fintype.card I ≤ d) (hs : S ⊆ G) :
    Guard q.table.law d d (fun ω => ∀ i, Degree (q.table.part ω i) (W i) S R d) := by
  have hh := indexed (fun i ω => Degree (q.table.part ω i) (W i) S R d)
    (fun i => q.degrees hs i)
  rw [mul_one] at hh
  exact hh.mono (real_card hi)

theorem sizes (hi : Fintype.card I ≤ d) (hn : small R ≤ G.card) :
    Guard q.table.law d d (fun ω => ∀ i, Estimate (q.table.part ω i) (W i) G R G.card) := by
  have hh := indexed (fun i ω => Estimate (q.table.part ω i) (W i) G R G.card)
    (fun i => q.counts (Subset.refl G) hn le_rfl i)
  rw [mul_one] at hh
  exact hh.mono (real_card hi)

end Deck

end Dealer

end

end SpectralFactors
