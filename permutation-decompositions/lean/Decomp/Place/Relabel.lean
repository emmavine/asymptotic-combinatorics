module

public import Decomp.Place.Greedy

@[expose] public section

/-!
# The exact quotas of the free cells

The labels of a few vertices, which are far from each other, are changed such that every cell has its quota.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset

noncomputable section

lemma sum_tsub_eq {C : Type} (S : Finset C) (x y : C → ℕ) (h : ∑ c ∈ S, x c = ∑ c ∈ S, y c) : ∑ c ∈ S, (x c - y c) = ∑ c ∈ S, (y c - x c) := by
  have h1 : ∑ c ∈ S, (x c - y c) + ∑ c ∈ S, y c = ∑ c ∈ S, (y c - x c) + ∑ c ∈ S, x c := by
    rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun c _ => by omega
  omega

lemma card_sigma_side {C σ : Type} [Fintype C] [DecidableEq C] [DecidableEq σ] (side : C → σ) (k : C → ℕ) (s : σ) :
    Fintype.card {i : Σ c, Fin (k c) // side i.1 = s} = ∑ c ∈ univ.filter (fun c => side c = s), k c := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_sigma, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  split_ifs <;> simp

lemma card_sigma_fst {C : Type} [Fintype C] [DecidableEq C] (k : C → ℕ) (c : C) : #(univ.filter fun i : Σ c, Fin (k c) => i.1 = c) = k c := by
  rw [← Fintype.card_subtype, card_sigma_side (fun c => c) k c, filter_eq' univ c, if_pos (mem_univ _), sum_singleton]

/-- **Relabelling.** `cnt c` is the number of vertices with the label `c`. -/
theorem relabel {V C σ : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [DecidableEq σ] (pt : V → σ) (side : C → σ) (q : C → ℕ)
    (lab : V → C) (hside : ∀ v, side (lab v) = pt v) (total : ∀ s, #(univ.filter fun v => pt v = s) = ∑ c ∈ univ.filter (fun c => side c = s), q c)
    (bl : V → Finset V) {Λ dev : ℕ} (sym : ∀ u v, u ∈ bl v ↔ v ∈ bl u) (hΛ : ∀ v, #(bl v) ≤ Λ) (self : ∀ v, v ∈ bl v) (Z₀ : Finset V)
    (hdev : ∑ c, (#(univ.filter fun v => lab v = c) - q c) ≤ dev) (big : ∀ c, dev * Λ + #Z₀ ≤ q c) :
    ∃ (lab' : V → C) (X : Finset V), (∀ v, side (lab' v) = pt v) ∧ (∀ c, #(univ.filter fun v => lab' v = c) = q c) ∧ (∀ v ∉ X, lab' v = lab v) ∧
      Disjoint X Z₀ ∧ (∀ v ∈ X, #(univ.filter fun w => lab w = lab v) ≠ q (lab v) ∧ #(univ.filter fun w => lab w = lab' v) ≠ q (lab' v)) ∧
        ∀ u ∈ X, ∀ v ∈ X, u ≠ v → v ∉ bl u := by
  classical
  set cnt : C → ℕ := fun c => #(univ.filter fun v => lab v = c) with hcnt
  -- the sums over a side
  have sums : ∀ s, ∑ c ∈ univ.filter (fun c => side c = s), cnt c = ∑ c ∈ univ.filter (fun c => side c = s), q c := by
    intro s
    rw [← total s, card_eq_sum_card_fiberwise (f := lab) (t := univ.filter fun c => side c = s) fun v hv => by
      have : pt v = s := by simpa using hv
      simpa [hside] using this]
    refine sum_congr rfl fun c hc => ?_
    refine congrArg card ?_
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨by rw [← hside v, h]; exact (mem_filter.1 hc).2, h⟩, fun h => h.2⟩
  have cι : Fintype.card (Σ c, Fin (cnt c - q c)) ≤ dev := by
    rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hdev
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨lab, ∅, hside, fun c => ?_, fun _ _ => rfl, by simp, by simp, by simp⟩
    have h1 : #(univ.filter fun v => pt v = side c) = 0 := by simp
    rw [total (side c)] at h1
    have h2 := (sum_eq_zero_iff.1 h1) c (mem_filter.2 ⟨mem_univ _, rfl⟩)
    rw [h2]; simp
  obtain ⟨g, g1, g2⟩ := greedy (ι := Σ c, Fin (cnt c - q c)) (fun v : V => {v}) bl sym hΛ (b := 1) (fun v => by simp) (fun i v => lab v = i.1 ∧ v ∉ Z₀) (by
    intro i Z hZ
    have h1 : #Z ≤ dev * Λ := by rw [one_mul] at hZ; exact hZ.trans (Nat.mul_le_mul_right _ cι)
    obtain ⟨v, hv, hd⟩ := exists_disjoint (univ.filter fun v => lab v = i.1) (fun v : V => ({v} : Finset V)) (fun e _ f _ v h h' => by
      rw [mem_singleton] at h h'; exact h.symm.trans h') (Z ∪ Z₀) (by
        have a1 := i.2.pos
        have a2 := big i.1
        have a3 := card_union_le Z Z₀
        have a4 : cnt i.1 = #(univ.filter fun v => lab v = i.1) := rfl
        omega)
    rw [disjoint_singleton_left, mem_union, not_or] at hd
    exact ⟨v, ⟨(mem_filter.1 hv).2, hd.2⟩, disjoint_singleton_left.2 hd.1⟩)
  have inj : Function.Injective g := fun i j hij => by
    by_contra c
    exact g2 i j c (g i) (mem_singleton_self _) (g i) (by rw [hij]; exact mem_singleton_self _) (self _)
  -- the new labels
  have eqv : ∀ s, Nonempty ({i : Σ c, Fin (cnt c - q c) // side i.1 = s} ≃ {i : Σ c, Fin (q c - cnt c) // side i.1 = s}) := fun s =>
    ⟨Fintype.equivOfCardEq (by rw [card_sigma_side side (fun c => cnt c - q c), card_sigma_side side (fun c => q c - cnt c)]; exact sum_tsub_eq _ _ _ (sums s))⟩
  set e := Equiv.ofFiberEquiv (f := fun i : Σ c, Fin (cnt c - q c) => side i.1) (g := fun i : Σ c, Fin (q c - cnt c) => side i.1) fun s => (eqv s).some with he
  have e1 : ∀ i, side (e i).1 = side i.1 := fun i => Equiv.ofFiberEquiv_map (f := fun i : Σ c, Fin (cnt c - q c) => side i.1) (g := fun i : Σ c, Fin (q c - cnt c) => side i.1) _ i
  set lab' : V → C := fun v => if H : ∃ i, g i = v then (e H.choose).1 else lab v with hlab'
  have l1 : ∀ i, lab' (g i) = (e i).1 := by
    intro i
    have H : ∃ j, g j = g i := ⟨i, rfl⟩
    simp only [hlab', dif_pos H]
    rw [inj H.choose_spec]
  have l2 : ∀ v, (¬ ∃ i, g i = v) → lab' v = lab v := fun v H => dif_neg H
  refine ⟨lab', univ.image g, fun v => ?_, fun c => ?_, fun v hv => l2 v fun ⟨i, h⟩ => hv (mem_image.2 ⟨i, mem_univ _, h⟩), ?_, fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · by_cases H : ∃ i, g i = v
    · obtain ⟨i, rfl⟩ := H
      rw [l1, e1, ← hside, (g1 i).1]
    · rw [l2 v H, hside]
  · have split : (univ.filter fun v => lab' v = c) =
        ((univ.filter fun v => lab v = c) \ (univ.filter fun i : Σ c, Fin (cnt c - q c) => i.1 = c).image g) ∪ (univ.filter fun i => (e i).1 = c).image g := by
      ext v
      simp only [mem_union, mem_sdiff, mem_filter, mem_univ, true_and, mem_image]
      by_cases H : ∃ i, g i = v
      · obtain ⟨i, rfl⟩ := H
        rw [l1, (g1 i).1]
        constructor
        · exact fun h => .inr ⟨i, h, rfl⟩
        · rintro (⟨h, h'⟩ | ⟨j, h, hj⟩)
          · exact absurd ⟨i, h, rfl⟩ h'
          · rw [← inj hj]; exact h
      · rw [l2 v H]
        constructor
        · exact fun h => .inl ⟨h, fun ⟨i, _, hi⟩ => H ⟨i, hi⟩⟩
        · rintro (h | ⟨j, _, hj⟩)
          exacts [h.1, absurd ⟨j, hj⟩ H]
    have s1 : (univ.filter fun i : Σ c, Fin (cnt c - q c) => i.1 = c).image g ⊆ univ.filter fun v => lab v = c := fun v hv => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      exact mem_filter.2 ⟨mem_univ _, (g1 i).1.trans (mem_filter.1 hi).2⟩
    have c1 : #((univ.filter fun i : Σ c, Fin (cnt c - q c) => i.1 = c).image g) = cnt c - q c := by
      rw [card_image_of_injective _ inj, card_sigma_fst fun c => cnt c - q c]
    have c2 : #((univ.filter fun i => (e i).1 = c).image g) = q c - cnt c := by
      rw [card_image_of_injective _ inj, ← card_sigma_fst (fun c => q c - cnt c) c]
      refine card_bij (fun i _ => e i) (fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩) (fun i _ j _ h => e.injective h) fun j hj =>
        ⟨e.symm j, mem_filter.2 ⟨mem_univ _, by rw [e.apply_symm_apply]; exact (mem_filter.1 hj).2⟩, e.apply_symm_apply j⟩
    have dis : Disjoint ((univ.filter fun v => lab v = c) \ (univ.filter fun i : Σ c, Fin (cnt c - q c) => i.1 = c).image g) ((univ.filter fun i => (e i).1 = c).image g) := by
      refine disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv'
      obtain ⟨a1, a2⟩ := mem_sdiff.1 hv
      exact a2 (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, (g1 i).1.symm.trans (mem_filter.1 a1).2⟩, rfl⟩)
    rw [split, card_union_of_disjoint dis, card_sdiff_of_subset s1, c1, c2]
    change cnt c - (cnt c - q c) + (q c - cnt c) = q c
    omega
  · refine disjoint_left.2 fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact (g1 i).2
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    rw [l1, (g1 i).1]
    have a1 := i.2.pos
    have a2 := (e i).2.pos
    exact ⟨show cnt i.1 ≠ q i.1 by omega, show cnt (e i).1 ≠ q (e i).1 by omega⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hu
    obtain ⟨j, -, rfl⟩ := mem_image.1 hv
    exact g2 i j (fun c => huv (by rw [c])) _ (mem_singleton_self _) _ (mem_singleton_self _)

end

end Decomp.Place
