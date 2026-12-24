module

public import GrayFine.Cycles.Words

/-!
# The cycles of a layer

`X` is a set of horizontal edges with degree one on `J` and two elsewhere, and `P` is a partial matching of `J`. The
cycles of `X ⊔ P` are represented by their sets of horizontal edges.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Cycles

variable {d : ℕ} {J : Finset (V d)} {P X : SimpleGraph (V d)}

/-- The horizontal edges of one layer. -/
structure Legal (J : Finset (V d)) (P X : SimpleGraph (V d)) : Prop where
  le : X ≤ Q d
  deg_eq : ∀ v, deg X v = if v ∈ J then 1 else 2
  disj : ∀ u v, X.Adj u v → ¬ P.Adj u v

/-- The jumps. -/
structure Jumps (J : Finset (V d)) (P : SimpleGraph (V d)) : Prop where
  matching : ∀ v, deg P v ≤ 1
  sub : ∀ u v, P.Adj u v → u ∈ J

/-- The horizontal parts of the cycles. -/
def cyc (P X : SimpleGraph (V d)) : Finset (SimpleGraph (V d)) :=
  univ.filter fun κ => ∃ c : (X ⊔ P).ConnectedComponent, Closed (X ⊔ P) c ∧ κ = inside X c.supp

/-- Number of edges. -/
def len (κ : SimpleGraph (V d)) : ℕ := κ.edgeSet.ncard

lemma mem_ends {R : SimpleGraph (V d)} {v : V d} : v ∈ ends R ↔ ∃ w, R.Adj v w := by simp [ends]

lemma Legal.pos (h : Legal J P X) (v : V d) : ∃ w, X.Adj v w := by
  have h1 := h.deg_eq v
  have h2 : 0 < deg X v := by rw [h1]; split <;> norm_num
  obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp h2
  exact ⟨w, hw⟩

lemma Legal.ends_inside (h : Legal J P X) (c : (X ⊔ P).ConnectedComponent) (v : V d) :
    v ∈ ends (inside X c.supp) ↔ v ∈ c.supp := by
  rw [mem_ends]
  constructor
  · rintro ⟨w, hw⟩
    exact hw.2.1
  · intro hv
    obtain ⟨w, hw⟩ := h.pos v
    exact ⟨w, hw, hv, (supp_adj (Or.inl hw)).mp hv⟩

lemma ends_card_supp (h : Legal J P X) (c : (X ⊔ P).ConnectedComponent) :
    (ends (inside X c.supp)).card = c.supp.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  exact h.ends_inside c v

lemma deg_eq_degree {α : Type} [Fintype α] (G : SimpleGraph α) (v : α) : deg G v = G.degree v := by
  rw [deg, Set.ncard_eq_toFinset_card', ← card_neighborFinset_eq_degree]
  rfl

lemma sum_deg {α : Type} [Fintype α] (G : SimpleGraph α) : ∑ v, deg G v = 2 * G.edgeSet.ncard := by
  simp_rw [deg_eq_degree]
  rw [sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
  rfl

/-- Handshake. -/
lemma Legal.shake (h : Legal J P X) {κ : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) :
    2 * len κ + (J ∩ ends κ).card = 2 * (ends κ).card := by
  obtain ⟨c, hc, rfl⟩ := (mem_filter.mp hκ).2
  rw [len, ← sum_deg]
  have h1 (v : V d) : deg (inside X c.supp) v = if v ∈ ends (inside X c.supp) then (if v ∈ J then 1 else 2) else 0 := by
    split
    · next hv =>
      rw [h.ends_inside] at hv
      have h2 : (inside X c.supp).neighborSet v = X.neighborSet v := by
        ext w
        exact ⟨fun h' => h'.1, fun h' => ⟨h', hv, (supp_adj (Or.inl h')).mp hv⟩⟩
      rw [← h.deg_eq v, deg, h2]
    · next hv =>
      rw [deg, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      exact fun w hw => hv (mem_ends.mpr ⟨w, hw⟩)
  simp_rw [h1]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have h2 : ∀ S : Finset (V d), ∑ v ∈ S, (if v ∈ J then 1 else 2) + (J ∩ S).card = 2 * S.card := by
    intro S
    have : ∀ v ∈ S, (if v ∈ J then 1 else 2) + (if v ∈ J then 1 else 0) = 2 := fun v _ => by split <;> rfl
    rw [inter_comm, ← filter_mem_eq_inter, card_filter, ← sum_add_distrib, sum_congr rfl this, sum_const, smul_eq_mul,
      mul_comm]
  exact h2 _

lemma Legal.ends_le (h : Legal J P X) {κ : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) : (ends κ).card ≤ 2 * len κ := by
  have h1 := h.shake hκ
  have h2 : (J ∩ ends κ).card ≤ (ends κ).card := card_le_card inter_subset_right
  omega

lemma Legal.len_le (h : Legal J P X) {κ : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) : len κ ≤ (ends κ).card := by
  have h1 := h.shake hκ
  omega

lemma Legal.disjoint (h : Legal J P X) {κ κ' : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) (hκ' : κ' ∈ cyc P X)
    (hne : κ ≠ κ') : Disjoint (ends κ) (ends κ') := by
  obtain ⟨c, hc, rfl⟩ := (mem_filter.mp hκ).2
  obtain ⟨c', hc', rfl⟩ := (mem_filter.mp hκ').2
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [h.ends_inside] at hv hv'
  exact hne (by rw [← hv, ← hv'])

lemma Legal.numClosed (h : Legal J P X) : numClosed (X ⊔ P) = (cyc P X).card := by
  rw [GrayFine.numClosed, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun c _ => inside X c.supp) (fun c hc => ?_) (fun c c' hc hc' he => ?_) fun κ hκ => ?_
  · exact mem_filter.mpr ⟨mem_univ _, c, hc, rfl⟩
  · apply ConnectedComponent.supp_injective
    ext v
    rw [← h.ends_inside, ← h.ends_inside, he]
  · obtain ⟨c, hc, rfl⟩ := (mem_filter.mp hκ).2
    exact ⟨c, hc, rfl⟩

lemma Legal.pairwise (h : Legal J P X) : ((cyc P X : Finset _) : Set (SimpleGraph (V d))).PairwiseDisjoint ends :=
  fun _ hκ _ hκ' hne => h.disjoint hκ hκ' hne

lemma Legal.sum_ends (h : Legal J P X) (S : Finset (V d)) : ∑ κ ∈ cyc P X, (S ∩ ends κ).card ≤ S.card := by
  rw [← card_biUnion fun κ hκ κ' hκ' hne => disjoint_of_subset_left inter_subset_right
    (disjoint_of_subset_right inter_subset_right (h.disjoint hκ hκ' hne))]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)

lemma Legal.nonempty (h : Legal J P X) {κ : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) : (ends κ).Nonempty := by
  obtain ⟨c, hc, rfl⟩ := (mem_filter.mp hκ).2
  obtain ⟨v, hv⟩ := c.nonempty_supp
  exact ⟨v, (h.ends_inside c v).mpr hv⟩

/-- A vertex of `J` on a cycle has a jump. -/
lemma Legal.jump (h : Legal J P X) {c : (X ⊔ P).ConnectedComponent} (hc : Closed (X ⊔ P) c) {v : V d} (hv : v ∈ c.supp)
    (hJ : v ∈ J) : ∃ w, P.Adj v w := by
  by_contra hn
  push Not at hn
  have h1 : (X ⊔ P).neighborSet v = X.neighborSet v := by
    ext w
    exact ⟨fun h' => h'.resolve_right (hn w), Or.inl⟩
  have h2 := hc v hv
  rw [deg, h1, ← deg, h.deg_eq, ite_eq_left hJ] at h2
  omega

lemma Legal.two_le_len (h : Legal J P X) (hP : Jumps J P) {κ : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) : 2 ≤ len κ := by
  by_contra hlt
  have h1 := h.ends_le hκ
  have h2 : 2 ≤ (ends κ).card := by
    obtain ⟨v, hv⟩ := h.nonempty hκ
    obtain ⟨w, hw⟩ := mem_ends.mp hv
    exact one_lt_card.mpr ⟨v, hv, w, mem_ends.mpr ⟨v, hw.symm⟩, hw.ne⟩
  have h3 := h.shake hκ
  have h4 : (J ∩ ends κ).card ≤ (ends κ).card := card_le_card inter_subset_right
  have h5 : (ends κ).card = 2 := by omega
  have h6' : (ends κ).card ≤ (J ∩ ends κ).card := by omega
  obtain ⟨c, hc, rfl⟩ := (mem_filter.mp hκ).2
  have h6 : J ∩ ends (inside X c.supp) = ends (inside X c.supp) := eq_of_subset_of_card_le inter_subset_right h6'
  obtain ⟨v, hv⟩ := h.nonempty hκ
  obtain ⟨w, hw⟩ := mem_ends.mp hv
  have hwe : w ∈ ends (inside X c.supp) := mem_ends.mpr ⟨v, hw.symm⟩
  obtain ⟨z, hz⟩ := h.jump hc hw.2.1 (mem_inter.mp (h6 ▸ hv)).1
  have hze : z ∈ ends (inside X c.supp) := (h.ends_inside c z).mpr ((supp_adj (Or.inr hz)).mp hw.2.1)
  have hzw : z ≠ w := fun he => h.disj _ _ hw.1 (he ▸ hz)
  have h7 : ({v, w, z} : Finset (V d)).card = 3 := by
    rw [card_eq_three]
    exact ⟨v, w, z, hw.1.ne, hz.ne, hzw.symm, rfl⟩
  have h8 : ({v, w, z} : Finset (V d)) ⊆ ends (inside X c.supp) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := card_le_card h8
  omega

lemma cube_no_triangle {a b c : V d} (h₁ : (Q d).Adj a b) (h₂ : (Q d).Adj b c) (h₃ : (Q d).Adj c a) : False := by
  obtain ⟨i, rfl⟩ := RuskeySavage.adj_iff_flip.mp h₁
  obtain ⟨j, rfl⟩ := RuskeySavage.adj_iff_flip.mp h₂
  obtain ⟨k, hk⟩ := RuskeySavage.adj_iff_flip.mp h₃
  have hs (l : Fin d) (v : V d) : ∏ i, sgn true (bitFlip l v i) = - ∏ i, sgn true (v i) := by
    have := chi_flip (fun _ => true) v l
    simpa [chi] using this
  have h := congrArg (fun v : V d => ∏ i, sgn true (v i)) hk
  simp only [hs, neg_neg] at h
  have h0 : ∏ i, sgn true (a i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by cases a i <;> norm_num [sgn]
  exact h0 (by linarith)

/-- A cycle with at most three horizontal edges has a jump. -/
lemma Legal.short_jump (h : Legal J P X) {κ : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) (hl : len κ ≤ 3) :
    (J ∩ ends κ).Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  have h1 := h.shake hκ
  rw [hn, card_empty] at h1
  obtain ⟨c, hc, rfl⟩ := (mem_filter.mp hκ).2
  have htwo (v : V d) (hv : v ∈ ends (inside X c.supp)) : ∃ a b, a ≠ b ∧ X.Adj v a ∧ X.Adj v b ∧
      a ∈ ends (inside X c.supp) ∧ b ∈ ends (inside X c.supp) := by
    have hJ : v ∉ J := fun hJ => by
      have : v ∈ J ∩ ends (inside X c.supp) := mem_inter.mpr ⟨hJ, hv⟩
      rw [hn] at this
      exact notMem_empty _ this
    have h2 := h.deg_eq v
    rw [ite_eq_right hJ, deg, Set.ncard_eq_two] at h2
    obtain ⟨a, b, hab, he⟩ := h2
    have ha : X.Adj v a := by have : a ∈ X.neighborSet v := he ▸ Or.inl rfl; exact this
    have hb : X.Adj v b := by have : b ∈ X.neighborSet v := he ▸ Or.inr rfl; exact this
    rw [h.ends_inside] at hv
    exact ⟨a, b, hab, ha, hb, (h.ends_inside c a).mpr ((supp_adj (Or.inl ha)).mp hv),
      (h.ends_inside c b).mpr ((supp_adj (Or.inl hb)).mp hv)⟩
  obtain ⟨v, hv⟩ := h.nonempty hκ
  obtain ⟨a, b, hab, ha, hb, hae, hbe⟩ := htwo v hv
  have h7 : ({v, a, b} : Finset (V d)).card = 3 := card_eq_three.mpr ⟨v, a, b, ha.ne, hb.ne, hab, rfl⟩
  have h8 : ({v, a, b} : Finset (V d)) = ends (inside X c.supp) := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by omega)
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  obtain ⟨x, y, hxy, hx, hy, hxe, hye⟩ := htwo a hae
  have hab' : X.Adj a b := by
    rw [← h8] at hxe hye
    simp only [mem_insert, mem_singleton] at hxe hye
    rcases hxe with rfl | rfl | rfl
    · rcases hye with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact (hy.ne rfl).elim
      · exact hy
    · exact (hx.ne rfl).elim
    · exact hx
  exact cube_no_triangle (h.le ha) (h.le hab') (h.le hb.symm)

/-! ### A collection of cycles -/

/-- The union of a set of graphs. -/
def un (D : Finset (SimpleGraph (V d))) : SimpleGraph (V d) where
  Adj a b := ∃ κ ∈ D, κ.Adj a b
  symm := ⟨fun _ _ ⟨κ, h, h'⟩ => ⟨κ, h, h'.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => h.ne rfl⟩

/-- The vertices of a collection. -/
def verts (D : Finset (SimpleGraph (V d))) : Finset (V d) := D.biUnion ends

lemma un_le (D : Finset (SimpleGraph (V d))) (hD : D ⊆ cyc P X) : un D ≤ X := by
  rintro a b ⟨κ, hκ, hab⟩
  obtain ⟨c, _, rfl⟩ := (mem_filter.mp (hD hκ)).2
  exact hab.1

/-- If all the cycles of a collection occur, the rest of `X` avoids their vertices. -/
lemma Legal.rest (h : Legal J P X) {D : Finset (SimpleGraph (V d))} (hD : D ⊆ cyc P X) :
    X \ un D ∈ holed (verts D) (J \ verts D) := by
  rw [holed, mem_filter]
  refine ⟨mem_univ _, sdiff_le.trans h.le, fun v => ?_⟩
  split
  · next hv =>
    obtain ⟨κ, hκ, hvκ⟩ := mem_biUnion.mp hv
    obtain ⟨c, _, rfl⟩ := (mem_filter.mp (hD hκ)).2
    rw [deg, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hw, hn⟩
    rw [h.ends_inside] at hvκ
    exact hn ⟨_, hκ, hw, hvκ, (supp_adj (Or.inl hw)).mp hvκ⟩
  · next hv =>
    have h1 : (X \ un D).neighborSet v = X.neighborSet v := by
      ext w
      refine ⟨fun h' => h'.1, fun h' => ⟨h', ?_⟩⟩
      rintro ⟨κ, hκ, hκ'⟩
      exact hv (mem_biUnion.mpr ⟨κ, hκ, mem_ends.mpr ⟨w, hκ'⟩⟩)
    rw [deg, h1, ← deg, h.deg_eq]
    simp only [mem_sdiff, hv, not_false_eq_true, and_true]

/-- The elements of a family in which all the cycles of `D` occur. -/
def hits (P : SimpleGraph (V d)) (𝒳 D : Finset (SimpleGraph (V d))) : Finset (SimpleGraph (V d)) :=
  𝒳.filter fun X => D ⊆ cyc P X

lemma hits_card {𝒳 : Finset (SimpleGraph (V d))} (h𝒳 : ∀ X ∈ 𝒳, Legal J P X) (D : Finset (SimpleGraph (V d))) :
    (hits P 𝒳 D).card ≤ (holed (verts D) (J \ verts D)).card := by
  refine card_le_card_of_injOn (fun X => X \ un D) (fun X hX => ?_) fun X hX X' hX' he => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hX
    exact (h𝒳 X h1).rest h2
  · have h1 := un_le D (mem_filter.mp hX).2
    have h2 := un_le D (mem_filter.mp hX').2
    have h3 : X \ un D ⊔ un D = X' \ un D ⊔ un D := congrArg (· ⊔ un D) he
    rwa [sdiff_sup_cancel h1, sdiff_sup_cancel h2] at h3

end GrayFine.Cycles
