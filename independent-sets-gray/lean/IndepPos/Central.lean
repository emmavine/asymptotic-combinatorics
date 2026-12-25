module

public import IndepPos.Matrix
public import IndepPos.Reinsert
public import Ruskey.Paths

/-!
# Signed sums, and lists of the truncated family with vertical edges
-/

@[expose] public section

namespace IndepPos

open Finset Realization

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Setup

variable {s : Setup V}

/-- The first available element, as a set. -/
def fst (s : Setup V) (S : Finset V) : Finset V := (s.av S).filter fun r => rk s.e (s.av S) r = 0

lemma fst_eq {S : Finset V} (h : (s.av S).Nonempty) :
    ∃ r ∈ s.av S, rk s.e (s.av S) r = 0 ∧ s.fst S = {r} := by
  obtain ⟨r, hr, hr0⟩ := exists_first s.inj h
  refine ⟨r, hr, hr0, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hr, hr0⟩, fun a ha => ?_⟩⟩
  rw [fst, mem_filter] at ha
  exact rk_injOn s.inj _ ha.1 hr (ha.2.trans hr0.symm)

/-- The truncation does not change the signed sum. -/
theorem signed_sum (s : Setup V) : ∑ S ∈ s.all, chi S = ∑ S ∈ s.Γ, chi S := by
  rw [← sum_sdiff (Γ_subset (s := s))]
  have key : ∀ S ∈ s.all \ s.Γ, ∃ r ∈ s.av S, rk s.e (s.av S) r = 0 ∧ symmDiff S (s.fst S) = tog r S ∧
      tog r S ∈ s.all \ s.Γ ∧ s.fst (tog r S) = s.fst S := by
    intro S hS
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hS
    have h1 := mem_all.1 h1
    have h3 : ∃ a ∈ S ∩ s.R, a ∉ s.kept S := by
      by_contra hc
      push Not at hc
      exact h2 (mem_Γ.2 ⟨h1, hc⟩)
    obtain ⟨a, ha, hak⟩ := h3
    have haa := inter_R_subset_av h1 ha
    obtain ⟨r, hr, hr0, hf⟩ := fst_eq ⟨a, haa⟩
    have hrR := av_subset S hr
    have hrk : r ∈ s.kept S := mem_filter.2 ⟨hr, by rw [hr0]; exact s.pos⟩
    have hav : s.av (tog r S) = s.av S := av_tog hrR S
    refine ⟨r, hr, hr0, by rw [hf]; rfl, mem_sdiff.2 ⟨mem_all.2 (h1.tog (av_subset_mob S hr)), fun hc => hak ?_⟩, ?_⟩
    · have h4 := (mem_Γ.1 hc).2
      rw [kept_congr hav] at h4
      have har : a ≠ r := by rintro rfl; exact hak hrk
      exact h4 (mem_inter.2 ⟨(mem_tog_of_ne har).2 (mem_inter.1 ha).1, (mem_inter.1 ha).2⟩)
    · unfold fst; rw [hav]
  have h0 : ∑ S ∈ s.all \ s.Γ, chi S = 0 := by
    refine sum_involution (fun S _ => symmDiff S (s.fst S)) (fun S hS => ?_) (fun S hS _ => ?_) (fun S hS => ?_)
      fun S hS => ?_
    · obtain ⟨r, -, -, h, -⟩ := key S hS
      rw [h, chi_tog, add_neg_cancel]
    · obtain ⟨r, -, -, h, -⟩ := key S hS
      rw [h]; exact tog_ne r S
    · obtain ⟨r, -, -, h, h', -⟩ := key S hS
      rw [h]; exact h'
    · obtain ⟨r, -, -, h, -, h'⟩ := key S hS
      rw [h, h', ← h]; exact symmDiff_symmDiff_cancel_right _ _
  rw [h0, zero_add]

/-! ## Lists -/

/-- Listing of the truncated family along moves of positive weight. -/
structure Listing (s : Setup V) (W : Finset V → V → ℝ) (l : List (Finset V)) : Prop where
  nodup : l.Nodup
  mem : ∀ S, S ∈ l ↔ S ∈ s.Γ
  chain : l.IsChain fun S T => ∃ x, T = tog x S ∧ W S x ≠ 0

lemma Listing.step {W : Finset V → V → ℝ} {l : List (Finset V)} (h : s.Listing W l) : l.IsChain Step :=
  h.chain.imp fun _ _ ⟨x, hx, _⟩ => ⟨x, hx⟩

/-- Each large block contains a vertical edge of the list. -/
lemma Listing.vertical {W : Finset V → V → ℝ} {l : List (Finset V)} (h : s.Listing W l) {μ τ : ℝ} {ζ : Finset V → ℝ}
    (hW : s.Weights μ τ ζ W) (hlen : 2 ≤ l.length) {X : Finset V} (hX : X ∈ s.base) (hw : s.θ < s.w X) :
    ∃ i, ∃ h : i + 1 < l.length, l[i] \ s.R = X ∧ ∃ r ∈ s.kept X, l[i + 1] = tog r l[i] := by
  have hkR := kept_subset_R (s := s) X
  have hSΓ : X ∪ s.kept X ∈ s.Γ := union_mem_Γ hX subset_rfl
  have hav : s.av (X ∪ s.kept X) = s.av X := av_union hkR
  have hne : (s.av X).Nonempty := card_pos.1 (by change 0 < s.w X; omega)
  obtain ⟨r, hr, hr0⟩ := exists_first s.inj hne
  have hrk : r ∈ s.kept X := mem_filter.2 ⟨hr, by rw [hr0]; exact s.pos⟩
  have hres : ∀ x, W (X ∪ s.kept X) x ≠ 0 → x ∈ s.kept X := by
    intro x hx
    have := hW.reserved (X ∪ s.kept X) x r (by unfold w; rw [hav]; exact hw.le) (by rw [hav]; exact hr)
      (mem_union_right _ hrk) (by rw [hav]; exact hr0) hx
    rwa [kept_congr hav] at this
  have hsd : ∀ x ∈ s.kept X, tog x (X ∪ s.kept X) \ s.R = X := by
    intro x hx
    rw [← union_sdiff_R hX hkR]
    ext a
    rw [mem_sdiff, mem_sdiff, union_sdiff_R hX hkR]
    refine and_congr_left fun ha => mem_tog_of_ne ?_
    rintro rfl; exact ha (hkR hx)
  obtain ⟨i, hi, hiS⟩ := List.getElem_of_mem ((h.mem _).2 hSΓ)
  have hch := List.isChain_iff_getElem.1 h.chain
  by_cases hi' : i + 1 < l.length
  · obtain ⟨x, hx, hx'⟩ := hch i hi'
    rw [hiS] at hx'
    exact ⟨i, hi', by rw [hiS]; exact union_sdiff_R hX hkR, x, hres x hx', hx⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨x, hx, hx'⟩ := hch j hi
    have e : l[j] = tog x (X ∪ s.kept X) := by rw [← hiS, hx, tog_tog]
    have hx2 : W (X ∪ s.kept X) x ≠ 0 := by
      rw [← hiS, hx, hW.symm]; exact hx'
    exact ⟨j, hi, by rw [e]; exact hsd x (hres x hx2), x, hres x hx2, hx⟩

/-- Graph of the moves of positive weight. -/
def Gr (s : Setup V) {μ τ : ℝ} {ζ : Finset V → ℝ} {W : Finset V → V → ℝ} (hW : s.Weights μ τ ζ W) :
    SimpleGraph s.Om where
  Adj S T := s.mat W S T ≠ 0
  symm := ⟨fun S T h => by rw [hW.mat_symm]; exact h⟩
  loopless := ⟨fun S h => by obtain ⟨x, hx, -⟩ := mat_ne h; exact tog_ne x _ hx⟩

lemma listing_of_chain {μ τ : ℝ} {ζ : Finset V → ℝ} {W : Finset V → V → ℝ} (hW : s.Weights μ τ ζ W) {l : List s.Om}
    (h1 : ∀ S, l.count S = 1) (h2 : l.IsChain (s.Gr hW).Adj) : s.Listing W (l.map Subtype.val) where
  nodup := (List.nodup_iff_count_le_one.2 fun S => (h1 S).le).map Subtype.val_injective
  mem S := by
    rw [List.mem_map]
    constructor
    · rintro ⟨T, -, rfl⟩; exact T.2
    · exact fun hS => ⟨⟨S, hS⟩, List.count_pos_iff.1 (by rw [h1]; exact one_pos), rfl⟩
  chain := List.isChain_map_of_isChain _ (fun S T h => by
    obtain ⟨x, hx, hx'⟩ := mat_ne h
    exact ⟨x, hx.symm, hx'⟩) h2

theorem listing_balanced {μ τ : ℝ} {ζ : Finset V → ℝ} {W : Finset V → V → ℝ} (hW : s.Weights μ τ ζ W)
    (h3 : 3 ≤ s.Γ.card) {σ : Equiv.Perm s.Om} (hσ : IsCircuit σ) (hσ' : ∀ S, s.mat W S (σ S) ≠ 0) :
    ∃ l, s.Listing W l ∧ ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, Step a b := by
  classical
  have hcard : 3 ≤ Fintype.card s.Om := by rw [Fintype.card_coe]; exact h3
  obtain ⟨x0⟩ : Nonempty s.Om := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p, hp, -⟩ := Applications.Counting.exists_isHamiltonianCycle (G := s.Gr hW) hσ hσ' hcard x0
  have h0 := (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.1 hp).2
  cases p with
  | nil => exact absurd rfl hp.isCycle.ne_nil
  | @cons _ y _ hadj q =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at h0
    refine ⟨q.support.map Subtype.val, listing_of_chain hW (fun S => by convert h0 S) q.isChain_adj_support, ?_⟩
    intro a ha b hb
    have e1 : q.support.getLast? = some x0 := by
      rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
    have e2 : q.support.head? = some y := by
      rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
    rw [List.getLast?_map, e1] at ha
    rw [List.head?_map, e2] at hb
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at ha hb
    obtain ⟨x, hx, -⟩ := mat_ne hadj
    exact ⟨x, by rw [← ha, ← hb, hx]⟩

theorem listing_gapOne {μ τ : ℝ} {ζ : Finset V → ℝ} {W : Finset V → V → ℝ} (hW : s.Weights μ τ ζ W)
    (h3 : 3 ≤ s.Γ.card) {σ : Equiv.Perm (Option s.Om)} (hσ : IsCircuit σ)
    (hσ' : ∀ S T, σ (some S) = some T → s.mat W S T ≠ 0) : ∃ l, s.Listing W l := by
  classical
  obtain ⟨x, y, p, hp⟩ := Ruskey.path_of_circuit (G := s.Gr hW) (by rw [Fintype.card_coe]; omega) hσ hσ'
  exact ⟨_, listing_of_chain hW (fun S => by convert hp S) p.isChain_adj_support⟩

end Setup

end IndepPos
