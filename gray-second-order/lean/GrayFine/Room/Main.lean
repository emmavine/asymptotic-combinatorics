module

public import GrayFine.Room.Abstract
public import GrayFine.Cycles.Pieces

/-!
# Lemma 5.2: the openings can be chosen with room

A cycle with one or two ordinary edges is special: its ordinary edges have their ends in `A`, or are disjoint. So a random choice among at most
three ordinary edges avoids every vertex outside `A ∪ B` with probability at least `1/3`.
-/

@[expose] public section

open SimpleGraph Finset Filter
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Rm

open GrayFine.Cycles (mem_ends supp_adj cube_no_triangle)

variable {d : ℕ} {B H : Finset (V d)} {R π P X₀ : SimpleGraph (V d)}

/-- The hypotheses on one layer. -/
structure Ctx (B H : Finset (V d)) (R π P X₀ : SimpleGraph (V d)) : Prop where
  sub : H ⊆ B
  leR : R ≤ Q d
  matR : ∀ v, deg R v ≤ 1
  disR : Disjoint (ends R) B
  pair : Pairing H π
  sat : Saturates B H (ends R) P
  ord : IsOrdinary B P π R X₀

/-- All edges. -/
abbrev YY (P X₀ R π : SimpleGraph (V d)) : SimpleGraph (V d) := P ⊔ X₀ ⊔ R ⊔ π

lemma yy_adj {u w : V d} : (YY P X₀ R π).Adj u w ↔ P.Adj u w ∨ X₀.Adj u w ∨ R.Adj u w ∨ π.Adj u w := by
  simp only [YY, sup_adj, or_assoc]

lemma two_nbrs {Y : SimpleGraph (V d)} {u w : V d} (h : deg Y u = 2) : ∃ w', w' ≠ w ∧ Y.Adj u w' := by
  obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.mp h
  have ha : Y.Adj u a := by have : a ∈ Y.neighborSet u := he ▸ Or.inl rfl; exact this
  have hb : Y.Adj u b := by have : b ∈ Y.neighborSet u := he ▸ Or.inr rfl; exact this
  by_cases h1 : a = w
  · exact ⟨b, fun h2 => hab (h1.trans h2.symm), hb⟩
  · exact ⟨a, h1, ha⟩

lemma deg_one_unique {G : SimpleGraph (V d)} {u a b : V d} (h : deg G u ≤ 1) (ha : G.Adj u a) (hb : G.Adj u b) : a = b :=
  (Set.ncard_le_one (Set.toFinite _)).mp h a ha b hb

namespace Ctx

variable (h : Ctx B H R π P X₀)
include h

lemma pi_mem {u w : V d} (hu : π.Adj u w) : u ∈ B := h.sub (h.pair.sub (mem_ends.mpr ⟨w, hu⟩))

lemma x_notMem {u w : V d} (hu : X₀.Adj u w) : u ∉ B := (h.ord.1 hu).2.1

lemma r_notMem {u w : V d} (hu : R.Adj u w) : u ∉ B := Finset.disjoint_left.mp h.disR (mem_ends.mpr ⟨w, hu⟩)

lemma p_other {u w : V d} (hu : P.Adj u w) (huB : u ∉ B) : u ∈ other B P ∧ w ∈ B := by
  refine ⟨mem_sdiff.mpr ⟨mem_ends.mpr ⟨w, hu⟩, huB⟩, ?_⟩
  by_contra hw
  exact huB ((h.sat.one u w hu).mpr hw)

/-- Every vertex outside `B` has an ordinary edge. -/
lemma x_nbr {u : V d} (hu : u ∉ B) : ∃ w, X₀.Adj u w := by
  have h1 := h.ord.2 u
  have h2 : 0 < deg X₀ u := by
    rw [h1, ordDeg, ite_eq_right hu]
    split <;> norm_num
  obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp h2
  exact ⟨w, hw⟩

lemma x_deg (u : V d) : deg X₀ u ≤ 2 := by
  rw [h.ord.2, ordDeg]
  split
  · norm_num
  · split <;> norm_num

end Ctx

/-- The ordinary edges of a cycle. -/
def ordE (X₀ : SimpleGraph (V d)) {Y : SimpleGraph (V d)} (c : Y.ConnectedComponent) : Finset (Sym2 (V d)) :=
  univ.filter fun e => e ∈ X₀.edgeSet ∧ ∀ v ∈ e, v ∈ c.supp

lemma ordE_iff {Y : SimpleGraph (V d)} {c : Y.ConnectedComponent} {e : Sym2 (V d)} :
    e ∈ ordE X₀ c ↔ e ∈ X₀.edgeSet ∧ ∀ v ∈ e, v ∈ c.supp := by
  unfold ordE
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

lemma mem_ordE {c : (YY P X₀ R π).ConnectedComponent} {u w : V d} (hu : u ∈ c.supp) (hw : X₀.Adj u w) : s(u, w) ∈ ordE X₀ c := by
  refine ordE_iff.mpr ⟨hw, fun v hv => ?_⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hu
  · exact (supp_adj (yy_adj.mpr (Or.inr (Or.inl hw)))).mp hu

namespace Ctx

variable (h : Ctx B H R π P X₀) {c : (YY P X₀ R π).ConnectedComponent} (hc : Closed (YY P X₀ R π) c)
include h hc

/-- Every cycle has an ordinary edge. -/
lemma ordE_nonempty : (ordE X₀ c).Nonempty := by
  obtain ⟨x, hx⟩ := c.nonempty_supp
  by_cases hxB : x ∈ B
  · have h1 := h.sat.degB x hxB
    have h2 : 0 < deg P x := by rw [h1]; split <;> norm_num
    obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp h2
    have hw' : P.Adj x w := hw
    have hwB : w ∉ B := (h.sat.one x w hw').mp hxB
    obtain ⟨z, hz⟩ := h.x_nbr hwB
    exact ⟨_, mem_ordE ((supp_adj (yy_adj.mpr (Or.inl hw'))).mp hx) hz⟩
  · obtain ⟨z, hz⟩ := h.x_nbr hxB
    exact ⟨_, mem_ordE hx hz⟩

/-- A cycle with one ordinary edge: its ends are in `A`. -/
lemma one_edge {u w : V d} (hu : u ∈ c.supp) (huB : u ∉ B) (huA : u ∉ other B P) (hE : ordE X₀ c ⊆ {s(u, w)}) : False := by
  obtain ⟨u', hne, hadj⟩ := two_nbrs (w := w) (hc u hu)
  have hX : ∀ a b, a ∈ c.supp → X₀.Adj a b → s(a, b) = s(u, w) := fun a b ha hab => mem_singleton.mp (hE (mem_ordE ha hab))
  rcases yy_adj.mp hadj with h1 | h1 | h1 | h1
  · exact huA (h.p_other h1 huB).1
  · have := hX u u' hu h1
    rcases Sym2.eq_iff.mp this with ⟨_, h2⟩ | ⟨h2, h3⟩
    · exact hne h2
    · exact h1.ne h3.symm
  · have hu' : u' ∈ c.supp := (supp_adj hadj).mp hu
    obtain ⟨z, hz⟩ := h.x_nbr (h.r_notMem h1.symm)
    rcases Sym2.eq_iff.mp (hX u' z hu' hz) with ⟨h2, _⟩ | ⟨h2, _⟩
    · exact h1.ne h2.symm
    · exact hne h2
  · exact huB (h.pi_mem h1)

/-- In a cycle with two ordinary edges, these edges have no common end outside `A ∪ B`. -/
lemma two_edges {v x z : V d} (hv : v ∈ c.supp) (hvA : v ∉ other B P) (hx : X₀.Adj v x) (hz : X₀.Adj v z)
    (hxz : x ≠ z) (hE : ordE X₀ c ⊆ {s(v, x), s(v, z)}) : False := by
  have hvB := h.x_notMem hx
  have hxB := h.x_notMem hx.symm
  have hzB := h.x_notMem hz.symm
  have hxc : x ∈ c.supp := (supp_adj (yy_adj.mpr (Or.inr (Or.inl hx)))).mp hv
  -- the vertices of the cycle outside `B`
  have hM : ∀ a ∈ c.supp, a ∉ B → a = v ∨ a = x ∨ a = z := by
    intro a ha haB
    obtain ⟨b, hb⟩ := h.x_nbr haB
    have h1 := hE (mem_ordE ha hb)
    rw [mem_insert, mem_singleton] at h1
    rcases h1 with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨h2, _⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h2)
  have hPv : ∀ b, ¬ P.Adj b v := fun b hb => hvA (h.p_other hb.symm hvB).1
  -- an extra edge gives a contradiction
  have hextra : ¬ Extra B P π x z := by
    intro he
    refine (h.ord.1 hx.symm).2.2.2.2.1 ⟨x, z, v, he, hvB, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · exact (h.ord.1 hx.symm).1
    · exact (h.ord.1 hz.symm).1
  obtain ⟨y, hyv, hadj⟩ := two_nbrs (w := v) (hc x hxc)
  have hyc : y ∈ c.supp := (supp_adj hadj).mp hxc
  rcases yy_adj.mp hadj with h1 | h1 | h1 | h1
  · -- through `B`
    obtain ⟨-, hyB⟩ := h.p_other h1 hxB
    obtain ⟨y', hy'x, hadj'⟩ := two_nbrs (w := x) (hc y hyc)
    have hy'c : y' ∈ c.supp := (supp_adj hadj').mp hyc
    rcases yy_adj.mp hadj' with h2 | h2 | h2 | h2
    · have hy'B : y' ∉ B := (h.sat.one y y' h2).mp hyB
      rcases hM y' hy'c hy'B with rfl | rfl | rfl
      · exact hPv y h2
      · exact hy'x rfl
      · exact hextra ⟨hxz, hxB, hzB, Or.inl ⟨y, hyB, h1, h2.symm⟩⟩
    · exact h.x_notMem h2 hyB
    · exact h.r_notMem h2 hyB
    · have hy'B := h.pi_mem h2.symm
      obtain ⟨y'', hy'', hadj''⟩ := two_nbrs (w := y) (hc y' hy'c)
      have hy''c : y'' ∈ c.supp := (supp_adj hadj'').mp hy'c
      rcases yy_adj.mp hadj'' with h3 | h3 | h3 | h3
      · have hy''B : y'' ∉ B := (h.sat.one y' y'' h3).mp hy'B
        rcases hM y'' hy''c hy''B with rfl | rfl | rfl
        · exact hPv y' h3
        · have := deg_one_unique (h.sat.deg_le y'' hxB) h1 h3.symm
          exact h2.ne this
        · exact hextra ⟨hxz, hxB, hzB, Or.inr ⟨y, y', h2, h1, h3.symm⟩⟩
      · exact h.x_notMem h3 hy'B
      · exact h.r_notMem h3 hy'B
      · exact hy'' (deg_one_unique (h.pair.matching y') h3 h2.symm)
  · -- another ordinary edge at `x`
    have h2 := hE (mem_ordE hxc h1)
    rw [mem_insert, mem_singleton] at h2
    rcases h2 with h2 | h2 <;> rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hx.ne h3.symm
    · exact hyv h4
    · exact hx.ne h3.symm
    · exact hxz h3
  · -- an edge of `R`: a triangle in the cube
    rcases hM y hyc (h.r_notMem h1.symm) with rfl | rfl | rfl
    · exact hyv rfl
    · exact h1.ne rfl
    · exact cube_no_triangle (h.ord.1 hx).1 (h.leR h1) (h.ord.1 hz.symm).1
  · exact hxB (h.pi_mem h1)

end Ctx

/-! ### The candidates -/

/-- At most three ordinary edges of a cycle. -/
def cand (X₀ : SimpleGraph (V d)) {Y : SimpleGraph (V d)} (c : Y.ConnectedComponent) : Finset (Sym2 (V d)) :=
  if h : 3 ≤ (ordE X₀ c).card then (exists_subset_card_eq h).choose else ordE X₀ c

lemma cand_sub {Y : SimpleGraph (V d)} (c : Y.ConnectedComponent) : cand X₀ c ⊆ ordE X₀ c := by
  unfold cand
  split
  · next h => exact (exists_subset_card_eq h).choose_spec.1
  · exact Subset.rfl

lemma cand_card {Y : SimpleGraph (V d)} (c : Y.ConnectedComponent) :
    (cand X₀ c).card = 3 ∨ ((cand X₀ c).card ≤ 2 ∧ cand X₀ c = ordE X₀ c) := by
  unfold cand
  split
  · next h => exact Or.inl (exists_subset_card_eq h).choose_spec.2
  · next h => exact Or.inr ⟨by omega, rfl⟩

lemma cand_nonempty (h : Ctx B H R π P X₀) {c : (YY P X₀ R π).ConnectedComponent} (hc : Closed (YY P X₀ R π) c) :
    (cand X₀ c).Nonempty := by
  rcases cand_card (X₀ := X₀) c with h1 | ⟨_, h1⟩
  · exact card_pos.mp (by omega)
  · rw [h1]; exact h.ordE_nonempty hc

/-- The edges of the candidates at a vertex. -/
lemma cand_at (h : Ctx B H R π P X₀) {c : (YY P X₀ R π).ConnectedComponent} (hc : Closed (YY P X₀ R π) c) {v : V d}
    (hvB : v ∉ B) (hvA : v ∉ other B P) : 3 * ((cand X₀ c).filter fun e => v ∈ e).card ≤ 2 * (cand X₀ c).card := by
  set F := (cand X₀ c).filter fun e => v ∈ e with hF
  -- the edges at `v`
  have hform : ∀ e ∈ F, ∃ w, X₀.Adj v w ∧ e = s(v, w) ∧ v ∈ c.supp := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    obtain ⟨h3, h4⟩ := ordE_iff.mp (cand_sub c h1)
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp h2
    exact ⟨w, h3, rfl, h4 v h2⟩
  have hF2 : F.card ≤ 2 := by
    have h1 : F ⊆ (univ.filter fun w => X₀.Adj v w).image fun w => s(v, w) := by
      intro e he
      obtain ⟨w, h1, h2, _⟩ := hform e he
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, h1⟩, h2.symm⟩
    refine (card_le_card h1).trans (card_image_le.trans (le_trans (le_of_eq ?_) (h.x_deg v)))
    rw [deg, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  rcases cand_card (X₀ := X₀) c with h1 | ⟨h1, h2⟩
  · omega
  · have hFsub : F ⊆ cand X₀ c := filter_subset _ _
    have hpos : 0 < (cand X₀ c).card := (cand_nonempty h hc).card_pos
    rcases Nat.lt_or_ge F.card 1 with h3 | h3
    · omega
    obtain ⟨e, he⟩ := card_pos.mp h3
    obtain ⟨x, hx, rfl, hv⟩ := hform e he
    rcases Nat.lt_or_ge (cand X₀ c).card 2 with h4 | h4
    · -- one candidate
      exfalso
      obtain ⟨a, ha⟩ := card_eq_one.mp (by omega : (cand X₀ c).card = 1)
      have h5 : s(v, x) = a := by
        have := hFsub he
        rw [ha] at this
        exact mem_singleton.mp this
      refine h.one_edge hc hv hvB hvA (w := x) ?_
      rw [← h2, ha, h5]
    · -- two candidates
      have h5 : F.card ≤ 1 := by
        by_contra h6
        have h7 : F = cand X₀ c := eq_of_subset_of_card_le hFsub (by omega)
        obtain ⟨e', he', hne⟩ := exists_mem_ne (by omega : 1 < F.card) s(v, x)
        obtain ⟨z, hz, rfl, _⟩ := hform e' he'
        have hxz : x ≠ z := fun h => hne (by rw [h])
        refine h.two_edges hc hv hvA hx hz hxz ?_
        rw [← h2]
        have h8 : ({s(v, x), s(v, z)} : Finset (Sym2 (V d))) ⊆ cand X₀ c := by
          intro a ha
          rw [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hFsub he
          · exact hFsub he'
        have h9 : ({s(v, x), s(v, z)} : Finset (Sym2 (V d))).card = 2 := card_pair (Ne.symm hne)
        exact (eq_of_subset_of_card_le h8 (by omega)).symm.subset
      omega

/-! ### The proof of the lemma -/

/-- The ends of an edge. -/
def endsOf (e : Sym2 (V d)) : Finset (V d) := univ.filter fun v => v ∈ e

lemma endsOf_card (e : Sym2 (V d)) : (endsOf e).card ≤ 2 := by
  induction e with | _ a b
  refine (card_le_card (t := {a, b}) fun v hv => ?_).trans card_le_two
  have := Sym2.mem_iff.mp (mem_filter.mp hv).2
  simpa using this

lemma room_anti {S S' : Finset (V d)} (h : S ⊆ S') (hS : HasRoom S') : HasRoom S := by
  intro v i
  refine (hS v i).trans (Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun t _ ht => ?_)))
  exact Finset.disjoint_of_subset_right h ht

/-- **Lemma 5.2.** -/
theorem room : Room := by
  refine eventually_atTop.mp ?_
  filter_upwards [exists_room, eventually_ge_atTop 1, Cycles.ev_const (a := 101 / 1000) (b := 203 / 1000) 1 (by norm_num),
    Cycles.ev_const (a := 203 / 1000) (b := 1) 200 (by norm_num)] with d hroom hd e1 e2
  intro B H gB gH R hR hRm hRB π hπ P hP gP X₀ hX
  have h : Ctx B H R π P X₀ := ⟨gH.sub, hR, hRm, hRB, hπ, hP, hX⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set Y := YY P X₀ R π
  let ι := {c : Y.ConnectedComponent // Closed Y c}
  let Ω : ι → Type := fun c => {a // a ∈ cand X₀ c.1}
  haveI : ∀ c : ι, Nonempty (Ω c) := fun c => (cand_nonempty h c.2).to_subtype
  let e : ∀ c : ι, Ω c → Finset (V d) := fun c a => endsOf a.1
  have hsupp : ∀ c : ι, ∀ u ∈ act e c, u ∈ c.1.supp := by
    intro c u hu
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hu
    exact (ordE_iff.mp (cand_sub c.1 a.2)).2 u (mem_filter.mp ha).2
  set D := ⌊2 * (d : ℝ) ^ (203 / 1000 : ℝ)⌋₊
  have hsparse : Sparse e (B ∪ other B P) D := by
    refine ⟨fun c c' hne => ?_, fun c => ?_, fun w => ?_, fun v hv c => ?_⟩
    · rw [Finset.disjoint_left]
      intro u hu hu'
      have h1 := hsupp c u hu
      have h2 := hsupp c' u hu'
      exact hne (Subtype.ext (h1.symm.trans h2))
    · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun a _ => endsOf_card a.1).trans ?_)
      rw [card_univ, Fintype.card_coe, smul_eq_mul]
      rcases cand_card (X₀ := X₀) c.1 with h1 | ⟨h1, _⟩ <;> omega
    · refine Nat.le_floor ?_
      have h1 : (nbrs (B ∪ other B P) w).card ≤ (nbrs B w).card + (nbrs (other B P) w).card := by
        refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
        rcases mem_union.mp (mem_filter.mp hi).2 with h2 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
      have h2 : ((nbrs (B ∪ other B P) w).card : ℝ) ≤ (nbrs B w).card + (nbrs (other B P) w).card := by exact_mod_cast h1
      have h3 := gB.nbr w
      have h4 := gP.nbr w
      linarith
    · rw [mem_union, not_or] at hv
      have h1 := cand_at h c.2 hv.1 hv.2
      have h2 : (univ.filter fun a : Ω c => v ∈ e c a).card = ((cand X₀ c.1).filter fun a => v ∈ a).card := by
        refine card_bij (fun a _ => a.1) (fun a ha => ?_) (fun a _ b _ hab => Subtype.ext hab) fun a ha => ?_
        · exact mem_filter.mpr ⟨a.2, (mem_filter.mp (mem_filter.mp ha).2).2⟩
        · obtain ⟨h3, h4⟩ := mem_filter.mp ha
          exact ⟨⟨a, h3⟩, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h4⟩⟩, rfl⟩
      have h3 : Fintype.card (Ω c) = (cand X₀ c.1).card := Fintype.card_coe _
      rw [h2, h3]
      exact h1
  have hD : 100 * D ≤ d := by
    have h1 : (D : ℝ) ≤ 2 * (d : ℝ) ^ (203 / 1000 : ℝ) := Nat.floor_le (by positivity)
    rw [Real.rpow_one] at e2
    have : (100 * (D : ℝ)) ≤ d := by linarith
    exact_mod_cast this
  obtain ⟨ω, hω⟩ := hroom ι Ω e (B ∪ other B P) D hsparse hD
  set R' : SimpleGraph (V d) := fromEdgeSet {a | ∃ c : ι, a = (ω c).1}
  have hmem (c : ι) : (ω c).1 ∈ X₀.edgeSet ∧ ∀ v ∈ (ω c).1, v ∈ c.1.supp := ordE_iff.mp (cand_sub c.1 (ω c).2)
  have hedge (a : Sym2 (V d)) : a ∈ R'.edgeSet ↔ ∃ c : ι, a = (ω c).1 := by
    rw [edgeSet_fromEdgeSet]
    constructor
    · exact fun h => h.1
    · intro h1
      refine ⟨h1, ?_⟩
      obtain ⟨c, rfl⟩ := h1
      exact not_isDiag_of_mem_edgeSet _ (hmem c).1
  refine ⟨R', ⟨?_, ?_, ?_⟩, room_anti ?_ hω⟩
  · intro u v huv
    obtain ⟨c, hc⟩ := (hedge s(u, v)).mp huv
    have := (hmem c).1
    rw [← hc] at this
    exact this
  · intro u v huv
    obtain ⟨c, hc⟩ := (hedge s(u, v)).mp huv
    have h1 : u ∈ c.1.supp := (hmem c).2 u (hc ▸ Sym2.mem_mk_left u v)
    have h2 : Y.connectedComponentMk u = c.1 := h1
    rw [h2]
    exact c.2
  · intro c hc
    refine ⟨(ω ⟨c, hc⟩).1, ⟨(hedge _).mpr ⟨_, rfl⟩, (hmem ⟨c, hc⟩).2⟩, ?_⟩
    rintro a ⟨ha, ha'⟩
    obtain ⟨c', rfl⟩ := (hedge a).mp ha
    have h1 : c' = ⟨c, hc⟩ := by
      obtain ⟨u, hu⟩ : ∃ u, u ∈ (ω c').1 := by
        induction (ω c').1 with | _ a b
        exact ⟨a, Sym2.mem_mk_left a b⟩
      have h2 := (hmem c').2 u hu
      exact Subtype.ext (h2.symm.trans (ha' u hu))
    rw [h1]
  · intro u hu
    obtain ⟨w, hw⟩ := mem_ends.mp hu
    obtain ⟨c, hc⟩ := (hedge s(u, w)).mp hw
    exact mem_biUnion.mpr ⟨c, mem_univ _, mem_filter.mpr ⟨mem_univ _, hc ▸ Sym2.mem_mk_left u w⟩⟩

end GrayFine.Rm
