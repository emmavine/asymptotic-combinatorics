module

public import ArrayPermanents.Packing.Rank

@[expose] public section

/-! One finite set of maximizers works at every finer threshold. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

open NearTransversals.Geometry (gap gap_sq gap_nonneg triangle)

variable {A : Finset (Bundle d n)}

structure Net (w : Weights d n) (ε : ℝ) (A : Finset (Bundle d n)) : Prop where
  center : origin d n ∈ A
  good : ∀ u ∈ A, Winner w ε u
  apart : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ i, corr u v i ≤ 1/4

structure Cover (w : Weights d n) (ε : ℝ) (A : Finset (Bundle d n)) : Prop
    extends Net w ε A where
  near : ∀ z, High w ε z → ∃ u ∈ A, Meets u z ∧ ‖form w z‖ ≤ ‖form w u‖

theorem Net.size (ha : Net w ε A) (h : Polystochastic w) (hn : 0 < n) (hd : 3 ≤ d)
    (he : small ε) : A.card ≤ 2*n := by
  let U := fun a : A => a.val
  have hp (a : A) : Peak w ε (U a) := (ha.good a a.property).peak (by omega) hn
  have ht := rank hp h hn hd he (fun a b hab => ha.apart _ a.property _ b.property
    (fun hx => hab (Subtype.ext hx)))
  simpa only [Fintype.card_coe] using ht

theorem Net.add (ha : Net w ε A) (hu : Winner w ε u)
    (hf : ∀ v ∈ A, ¬ Meets v u) : Net w ε (insert u A) where
  center := mem_insert_of_mem ha.center
  good v hv := by
    rcases mem_insert.mp hv with rfl | hv'
    · exact hu
    · exact ha.good _ hv'
  apart v hv z hz hne i := by
    rcases mem_insert.mp hv with rfl | hv' <;> rcases mem_insert.mp hz with rfl | hz'
    · exact False.elim (hne rfl)
    · rw [flip]
      exact le_of_not_ge (fun hx => hf z hz' ⟨i,hx⟩)
    · exact le_of_not_ge (fun hx => hf v hv' ⟨i,hx⟩)
    · exact ha.apart v hv' z hz' hne i

theorem maximal_net (h : Polystochastic w) (hn : 0 < n) (hd : 3 ≤ d) (he : small ε) :
    ∃ A, Net w ε A ∧ ∀ B, Net w ε B → B.card ≤ A.card := by
  let S := (range (2*n+1)).filter (fun j => ∃ A, Net w ε A ∧ A.card = j)
  have hc : Net w ε {origin d n} := by
    refine ⟨mem_singleton_self _,?_,?_⟩
    · simpa only [mem_singleton,forall_eq] using origin_winner h hd hn he.1
    · simp
  have hh : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),_,hc,card_singleton _⟩⟩
  obtain ⟨A,hA,hc'⟩ := (mem_filter.mp (max'_mem S hh)).2
  refine ⟨A,hA,fun B hB => ?_⟩
  rw [hc']
  exact le_max' S B.card (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr (hB.size h hn hd he)),
    B,hB,rfl⟩)

theorem Net.witness (ha : Net w ε A) (hm : ∀ B, Net w ε B → B.card ≤ A.card)
    (hu : Winner w ε u) (hd : 0 < d) : ∃ v ∈ A, Meets v u := by
  by_contra! hh
  have he : u ∉ A := by
    intro ht
    let i : Fin d := ⟨0,hd⟩
    apply hh u ht
    refine ⟨i,?_⟩
    rw [corr,herm_self,hu.good.1 i]
    norm_num
  have hc := hm _ (ha.add hu hh)
  rw [card_insert_of_notMem he] at hc
  omega

theorem cover (h : Polystochastic w) (hn : 0 < n) (hd : 3 ≤ d) (he : small ε) :
    ∃ A, Cover w ε A := by
  obtain ⟨A,ha,hm⟩ := maximal_net h hn hd he
  refine ⟨A,ha,?_⟩
  intro z hz
  obtain ⟨u,hu,hu',hz'⟩ := capture hz h hd hn he
  obtain ⟨v,hv,hv'⟩ := ha.witness hm hu (by omega)
  have hh := ha.good _ hv
  refine ⟨v,hv,?_,hz'.trans (hh.best _ hu.good.1 hv')⟩
  let j : Fin d := ⟨0,by omega⟩
  refine ⟨j,?_⟩
  have hc : gap (corr v z j) ≤ 66*√ε := by
    refine (triangle (hh.good.1 j) (hu.good.1 j) (hz.1 j)).trans ?_
    change gap (corr v u j) + gap (corr u z j) ≤ _
    linarith only [hh.good.close hu.good h hn hd he.1 hv' j,
      hu.good.close hz h hn hd he.1 hu' j]
  have hb := pow_le_pow_left₀ (gap_nonneg _) hc 2
  rw [gap_sq (show corr v z j ≤ 1 from hh.good.1.inner hz.1 j),mul_pow,sq_sqrt he.1] at hb
  linarith [he.2]

theorem Cover.refine (ha : Cover w ε A) (h : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ ε) (hz : High w t z) :
    ∃ u ∈ A, ‖form w z‖ ≤ ‖form w u‖ ∧ ∀ i, gap (corr u z i) ≤ 33*√t := by
  obtain ⟨u,hu,hm,hb⟩ := ha.near z ⟨hz.1,(sub_le_sub_left ht' _).trans hz.2⟩
  have hx : High w t u := ⟨(ha.good _ hu).good.1,hz.2.trans hb⟩
  exact ⟨u,hu,hb,hx.close hz h hn hd ht hm⟩

end Bundles

end

end ArrayPermanents
