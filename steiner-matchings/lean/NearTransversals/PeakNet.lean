module

public import NearTransversals.PeakCount

@[expose] public section

/-! A finite maximal family of separated stationary directions, with optional symmetry. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {u z : Point n} {w : Array3 n} {ε : ℝ} {P : Point n → Prop}
    {A : Finset (Point n)}

structure Net (w : Array3 n) (ε : ℝ) (P : Point n → Prop) (A : Finset (Point n)) : Prop where
  good : ∀ u ∈ A, Peak w ε u ∧ P u ∧ Apart ε (center n) u
  apart : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → Apart ε u v

theorem Net.size (h : Net w ε P A) (hw : Polystochastic w) (hn : 0 < n) (hs : ε ≤ 1/100) :
    A.card ≤ 2*n := by
  have he := packing (U := fun x : A => x.val) (fun x => (h.good _ x.property).1)
    (fun x y hne => h.apart _ x.property _ y.property (fun e => hne (Subtype.ext e))) hw hn hs
  simpa only [Fintype.card_coe] using he

theorem Net.add (h : Net w ε P A) (hu : Peak w ε u) (hp : P u) (hc : Apart ε (center n) u)
    (hd : ∀ v ∈ A, Apart ε v u) : Net w ε P (insert u A) where
  good v hv := by
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨hu,hp,hc⟩
    · exact h.good _ hv
  apart v hv z hz hne := by
    rcases mem_insert.mp hv with rfl | hv' <;> rcases mem_insert.mp hz with rfl | hz'
    · exact False.elim (hne rfl)
    · exact (hd _ hz').flip
    · exact hd _ hv'
    · exact h.apart v hv' z hz' hne

theorem maximal_net (P : Point n → Prop) (hw : Polystochastic w) (hn : 0 < n) (hs : ε ≤ 1/100) :
    ∃ A, Net w ε P A ∧ ∀ B, Net w ε P B → B.card ≤ A.card := by
  let S := (range (2*n+1)).filter (fun j => ∃ A, Net w ε P A ∧ A.card = j)
  have he : Net w ε P ∅ := by constructor <;> simp
  have hh : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),∅,he,rfl⟩⟩
  obtain ⟨A,hA,hc⟩ := (mem_filter.mp (max'_mem S hh)).2
  refine ⟨A,hA,fun B hB => ?_⟩
  rw [hc]
  exact le_max' S B.card (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr (hB.size hw hn hs)),
    B,hB,rfl⟩)

theorem Net.witness (h : Net w ε P A) (hm : ∀ B, Net w ε P B → B.card ≤ A.card)
    (hu : Peak w ε u) (hp : P u) (hs : ε ≤ 1/100) :
    ∃ v, (v = center n ∨ v ∈ A) ∧ ¬ Apart ε v u := by
  by_contra! hh
  have hd : ∀ v ∈ A, Apart ε v u := fun v hv => hh v (Or.inr hv)
  have he : u ∉ A := by
    intro ht
    have hc := hd u ht 0
    rw [overlap_self hu.1.1,norm_one] at hc
    linarith
  have hc := hm _ (h.add hu hp (hh _ (Or.inl rfl)) hd)
  rw [card_insert_of_notMem he] at hc
  omega

structure RestrictedCover (w : Array3 n) (ε : ℝ) (P : Point n → Prop) (A : Finset (Point n)) :
    Prop extends Net w ε P A where
  covers : ∀ z, P z → High w ε z → ∃ v, (v = center n ∨ v ∈ A) ∧
    ∀ i : Fin 3, 1 - ‖overlap v z i‖ ^ 2 ≤ 256 * ε

def Approximation (w : Array3 n) (ε : ℝ) (P : Point n → Prop) :=
  ∀ z, P z → High w ε z → ∃ u, P u ∧ Peak w ε u ∧ ∀ i : Fin 3, distance u z i ≤ 10*√ε

theorem cover_of_approximation (ha : Approximation w ε P) (hw : Polystochastic w)
    (hn : 0 < n) (he : 0 ≤ ε) (hs : ε ≤ 1/100) : ∃ A, RestrictedCover w ε P A := by
  obtain ⟨A,h,hm⟩ := maximal_net P hw hn hs
  refine ⟨A,h,fun z hp hz => ?_⟩
  obtain ⟨u,hu,hu',hd⟩ := ha z hp hz
  obtain ⟨v,hv,hne⟩ := h.witness hm hu' hu hs
  have hv' : Peak w ε v := hv.elim (fun h => h.symm ▸ peak_center hw hn he)
    (fun hh => (h.good _ hh).1)
  refine ⟨v,hv,fun i => (distance_sine hv'.1.1 hz.1 i).trans ?_⟩
  have hb := (distance_triangle hv'.1.1 hu'.1.1 hz.1 i).trans
    (add_le_add (hv'.neighbors hu' hw hn he hne i) (hd i))
  refine (pow_le_pow_left₀ (distance_nonneg _ _ _) hb 2).trans_eq ?_
  rw [← add_mul,mul_pow,sq_sqrt he]
  ring

theorem tripartite_cover (ha : Approximation w ε (fun _ => True)) (hw : Polystochastic w)
    (hn : 0 < n) (he : 0 ≤ ε) (hs : ε ≤ 1/100) : ∃ A, Cover w ε A := by
  obtain ⟨A,h⟩ := cover_of_approximation ha hw hn he hs
  refine ⟨A,h.toNet.size hw hn hs,?_,h.apart,fun z hz hf => h.covers z trivial ⟨hz,hf⟩⟩
  intro u hu
  obtain ⟨hp,_,ha⟩ := h.good _ hu
  exact ⟨hp.zero_means hw hn hs ha,‖form w u‖,hp.1.2,hp.2⟩

end

end NearTransversals.Geometry
