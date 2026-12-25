module

public import Marginals.Factor.Signs

@[expose] public section

/-! # Tools for the absorption: greedy colouring with capacities, partial involutions, the step of Hall -/

namespace Marginals.Factor
open Finset Marginals.Full

/-! ## Greedy colouring -/

/-- Colouring with `T` colours of capacity `R`; each item conflicts with at most `D` items. -/
theorem greedy_colouring {ι : Type*} [Fintype ι] [DecidableEq ι] (conf : ι → ι → Prop) [∀ i j, Decidable (conf i j)]
    (hsymm : ∀ i j, conf i j → conf j i) {D R T : ℕ} (hD : ∀ i, (univ.filter (conf i)).card ≤ D)
    (hT : D * R + Fintype.card ι < T * R) : ∃ col : ι → Fin T,
      (∀ i j, i ≠ j → conf i j → col i ≠ col j) ∧ ∀ c, (univ.filter fun i => col i = c).card ≤ R := by
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with rfl | h
    · omega
    · exact h
  have key : ∀ s : Finset ι, ∃ col : ι → Fin T, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → conf i j → col i ≠ col j) ∧
      ∀ c, (s.filter fun i => col i = c).card ≤ R := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hT0⟩, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨col, h1, h2⟩ := ih
      -- the forbidden colours
      let F₁ : Finset (Fin T) := (univ.filter (conf a)).image col
      let F₂ : Finset (Fin T) := univ.filter fun c => R ≤ (s.filter fun i => col i = c).card
      have hF₂ : F₂.card * R ≤ Fintype.card ι := by
        calc F₂.card * R = ∑ _c ∈ F₂, R := by simp
          _ ≤ ∑ c ∈ F₂, (s.filter fun i => col i = c).card := sum_le_sum fun c hc => (mem_filter.1 hc).2
          _ ≤ ∑ c, (s.filter fun i => col i = c).card :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          _ = s.card := (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
          _ ≤ _ := card_le_univ s
      have hF : (F₁ ∪ F₂).card < (univ : Finset (Fin T)).card := by
        rw [card_univ, Fintype.card_fin]
        have h3 : F₁.card ≤ D := card_image_le.trans (hD a)
        have h4 := card_union_le F₁ F₂
        by_contra hc
        push Not at hc
        have h5 : T * R ≤ (F₁.card + F₂.card) * R := Nat.mul_le_mul_right R (hc.trans h4)
        have h6 : F₁.card * R ≤ D * R := Nat.mul_le_mul_right R h3
        rw [Nat.add_mul] at h5
        omega
      obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card hF
      rw [mem_union, not_or] at hc
      have hc1 : ∀ j, conf a j → col j ≠ c := fun j hj e =>
        hc.1 (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩, e⟩)
      have hc2 : (s.filter fun i => col i = c).card < R := by
        by_contra h'; exact hc.2 (mem_filter.2 ⟨mem_univ _, not_lt.1 h'⟩)
      have hne : ∀ i ∈ s, i ≠ a := fun i hi e => ha (e ▸ hi)
      refine ⟨Function.update col a c, ?_, fun c' => ?_⟩
      · intro i hi j hj hij hcf
        rcases mem_insert.1 hi with e1 | h3 <;> rcases mem_insert.1 hj with e2 | h4
        · exact absurd (e1.trans e2.symm) hij
        · rw [e1] at hcf ⊢
          rw [Function.update_self, Function.update_of_ne (hne j h4)]; exact (hc1 j hcf).symm
        · rw [e2] at hcf ⊢
          rw [Function.update_self, Function.update_of_ne (hne i h3)]; exact hc1 i (hsymm _ _ hcf)
        · rw [Function.update_of_ne (hne i h3), Function.update_of_ne (hne j h4)]; exact h1 i h3 j h4 hij hcf
      · have e : (s.filter fun i => Function.update col a c i = c') = s.filter fun i => col i = c' :=
          filter_congr fun i hi => by rw [Function.update_of_ne (hne i hi)]
        rw [filter_insert, Function.update_self, e]
        split_ifs with h'
        · subst h'
          exact (card_insert_le _ _).trans hc2
        · exact h2 c'
  obtain ⟨col, h1, h2⟩ := key univ
  exact ⟨col, fun i j => h1 i (mem_univ _) j (mem_univ _), h2⟩

/-! ## The involution of a set of disjoint pairs -/

theorem exists_involution {ι : Type*} [DecidableEq ι] {h : ℕ} (e : ι → Fin h × Fin h) (hne : ∀ t, (e t).1 ≠ (e t).2)
    (s : Finset ι)
    (hdis : ∀ t ∈ s, ∀ t' ∈ s, t ≠ t' → (e t).1 ≠ (e t').1 ∧ (e t).1 ≠ (e t').2 ∧ (e t).2 ≠ (e t').1 ∧ (e t).2 ≠ (e t').2) :
    ∃ p : Equiv.Perm (Fin h), (∀ i, p (p i) = i) ∧ (∀ t ∈ s, p (e t).1 = (e t).2) ∧
      (∀ i, p i ≠ i → ∃ t ∈ s, (i = (e t).1 ∧ p i = (e t).2) ∨ (i = (e t).2 ∧ p i = (e t).1)) ∧
      (univ.filter fun i => p i ≠ i).card = 2 * s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨p, h1, h2, h3, h4⟩ := ih fun t ht t' ht' => hdis t (mem_insert_of_mem ht) t' (mem_insert_of_mem ht')
    set u := (e a).1 with hu
    set v := (e a).2 with hv
    have huv : u ≠ v := hne a
    have hnot : ∀ i, (i = u ∨ i = v) → p i = i := by
      intro i hi
      by_contra hp
      obtain ⟨t, ht, h5⟩ := h3 i hp
      have h6 := hdis a (mem_insert_self a s) t (mem_insert_of_mem ht) (fun e => ha (e ▸ ht))
      rcases hi with rfl | rfl <;> rcases h5 with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact h6.1 h5
      · exact h6.2.1 h5
      · exact h6.2.2.1 h5
      · exact h6.2.2.2 h5
    have hpu := hnot u (Or.inl rfl)
    have hpv := hnot v (Or.inr rfl)
    let p' : Equiv.Perm (Fin h) := p * Equiv.swap u v
    have q1 : p' u = v := by simp [p', hpv]
    have q2 : p' v = u := by simp [p', hpu]
    have q3 : ∀ i, i ≠ u → i ≠ v → p' i = p i := fun i hi hi' => by simp [p', Equiv.swap_apply_of_ne_of_ne hi hi']
    have hpne : ∀ i, i ≠ u → i ≠ v → p i ≠ u ∧ p i ≠ v := fun i hi hi' =>
      ⟨fun e => hi (p.injective (e.trans hpu.symm)), fun e => hi' (p.injective (e.trans hpv.symm))⟩
    refine ⟨p', fun i => ?_, fun t ht => ?_, fun i hi => ?_, ?_⟩
    · by_cases hi : i = u
      · rw [hi, q1, q2]
      · by_cases hi' : i = v
        · rw [hi', q2, q1]
        · rw [q3 i hi hi', q3 _ (hpne i hi hi').1 (hpne i hi hi').2, h1]
    · rcases mem_insert.1 ht with rfl | ht
      · exact q1
      · have h6 := hdis t (mem_insert_of_mem ht) a (mem_insert_self a s) (fun e => ha (e ▸ ht))
        rw [q3 _ h6.1 h6.2.1]; exact h2 t ht
    · by_cases hu' : i = u
      · exact ⟨a, mem_insert_self a s, Or.inl ⟨hu', by rw [hu', q1]⟩⟩
      · by_cases hv' : i = v
        · exact ⟨a, mem_insert_self a s, Or.inr ⟨hv', by rw [hv', q2]⟩⟩
        · rw [q3 i hu' hv'] at hi ⊢
          obtain ⟨t, ht, h5⟩ := h3 i hi
          exact ⟨t, mem_insert_of_mem ht, h5⟩
    · have e1 : (univ.filter fun i => p' i ≠ i) = insert u (insert v (univ.filter fun i => p i ≠ i)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hu' : i = u
        · subst hu'; simp [q1, huv.symm]
        · by_cases hv' : i = v
          · subst hv'; simp [q2, huv]
          · simp [hu', hv', q3 i hu' hv']
      have e2 : v ∉ univ.filter fun i => p i ≠ i := by simp [hpv]
      have e3 : u ∉ insert v (univ.filter fun i => p i ≠ i) := by simp [hpu, huv]
      rw [e1, card_insert_of_notMem e3, card_insert_of_notMem e2, h4, card_insert_of_notMem ha]
      ring

/-! ## Joining two inside involutions and a cross matching -/

theorem exists_mixed {h : ℕ} (p : Bool → Equiv.Perm (Fin h)) (hp : ∀ b i, p b (p b i) = i)
    (g : {i // p false i = i} ≃ {j // p true j = j}) : ∃ τ : Equiv.Perm (Vtx h), IsMatching τ ∧
      (∀ b i, p b i ≠ i → τ (i, b) = (p b i, b)) ∧ (∀ i, τ (i.1, false) = ((g i).1, true)) ∧
      ∀ j, τ (j.1, true) = ((g.symm j).1, false) := by
  let T : Vtx h → Vtx h := fun x =>
    match x with
    | (i, false) => if hi : p false i = i then ((g ⟨i, hi⟩).1, true) else (p false i, false)
    | (j, true) => if hj : p true j = j then ((g.symm ⟨j, hj⟩).1, false) else (p true j, true)
  have t1 : ∀ i (hi : p false i = i), T (i, false) = ((g ⟨i, hi⟩).1, true) := fun i hi => by simp only [T, dif_pos hi]
  have t2 : ∀ j (hj : p true j = j), T (j, true) = ((g.symm ⟨j, hj⟩).1, false) := fun j hj => by simp only [T, dif_pos hj]
  have t3 : ∀ b i, p b i ≠ i → T (i, b) = (p b i, b) := fun b i hi => by cases b <;> simp only [T, dif_neg hi]
  have hmove : ∀ b i, p b i ≠ i → p b (p b i) ≠ p b i := fun b i hi e => hi ((p b).injective e)
  have hT : Function.Involutive T := by
    rintro ⟨i, b⟩
    by_cases hi : p b i = i
    · cases b
      · rw [t1 i hi, t2 _ (g ⟨i, hi⟩).2]; simp
      · rw [t2 i hi, t1 _ (g.symm ⟨i, hi⟩).2]; simp
    · rw [t3 b i hi, t3 b _ (hmove b i hi), hp]
  refine ⟨hT.toPerm, fun x => ⟨?_, hT x⟩, t3, fun i => t1 i.1 i.2, fun j => t2 j.1 j.2⟩
  obtain ⟨i, b⟩ := x
  change T (i, b) ≠ (i, b)
  by_cases hi : p b i = i
  · cases b
    · rw [t1 i hi]; simp
    · rw [t2 i hi]; simp
  · rw [t3 b i hi]; simpa using hi

/-! ## The step of Hall -/

/-- `G` is the bipartite graph of the free cross edges, `A` and `B` the vertices to be matched. -/
theorem hall_step {h d Δ R κ : ℕ} (G : Fin h → Fin h → Prop) [∀ i j, Decidable (G i j)] (A B : Finset (Fin h))
    (hAB : A.card = B.card) (hA : (univ \ A).card ≤ 2 * R) (hB : (univ \ B).card ≤ 2 * R)
    (hup : ∀ i, (univ.filter fun j => G i j).card ≤ d) (hdeg : ∀ j, d ≤ (univ.filter fun i => G i j).card + Δ)
    (hcom : ∀ i i', i ≠ i' → κ ≤ (univ.filter fun j => G i j ∧ G i' j).card) (hd : Δ + 2 * R < d)
    (hκ : Δ + 4 * R < κ) : ∃ g : {i // i ∈ A} ≃ {j // j ∈ B}, ∀ i, G i.1 (g i).1 := by
  classical
  let N : {i // i ∈ A} → Finset (Fin h) := fun i => B.filter fun j => G i.1 j
  have hall : ∀ S : Finset {i // i ∈ A}, S.card ≤ (S.biUnion N).card := by
    intro S
    by_contra hlt
    push Not at hlt
    obtain ⟨i₀, hi₀⟩ : S.Nonempty := card_pos.1 (by omega)
    set S' : Finset (Fin h) := S.image Subtype.val with hS'
    have hS'c : S'.card = S.card := card_image_of_injective _ Subtype.val_injective
    have hS'A : S' ⊆ A := by
      intro i hi; obtain ⟨i', -, rfl⟩ := mem_image.1 hi; exact i'.2
    set NS := S.biUnion N with hNS
    have hNB : NS ⊆ B := by
      intro j hj; obtain ⟨i, -, hj⟩ := mem_biUnion.1 hj; exact (mem_filter.1 hj).1
    set P := A \ S' with hP
    set Q := B \ NS with hQ
    have hPc : P.card = A.card - S.card := by rw [hP, card_sdiff_of_subset hS'A, hS'c]
    have hQc : Q.card = B.card - NS.card := by rw [hQ, card_sdiff_of_subset hNB]
    have hNBc := card_le_card hNB
    have hSA := card_le_card hS'A
    have hPQ : P.card < Q.card := by omega
    -- no edge from `S` to `Q`
    have hno : ∀ i ∈ S', ∀ j ∈ Q, ¬ G i j := by
      intro i hi j hj hG
      obtain ⟨i', hi', rfl⟩ := mem_image.1 hi
      have hj := mem_sdiff.1 hj
      exact hj.2 (mem_biUnion.2 ⟨i', hi', mem_filter.2 ⟨hj.1, hG⟩⟩)
    -- vertices of `Q` have many neighbours in `P`
    have hQdeg : ∀ j ∈ Q, d ≤ (P.filter fun i => G i j).card + (Δ + 2 * R) := by
      intro j hj
      have h1 : (univ.filter fun i => G i j) ⊆ (P.filter fun i => G i j) ∪ (univ \ A) := by
        intro i hi
        have hi := (mem_filter.1 hi).2
        by_cases hiA : i ∈ A
        · refine mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hiA, fun hiS => hno i hiS j hj hi⟩, hi⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, hiA⟩)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 := hdeg j
      omega
    -- vertices of `P` have few neighbours in `Q`
    have hPdeg : ∀ i ∈ P, (Q.filter fun j => G i j).card + κ ≤ d + 2 * R := by
      intro i hi
      have hii : i₀.1 ≠ i := fun e => (mem_sdiff.1 hi).2 (e ▸ mem_image_of_mem _ hi₀)
      have h1 := hcom i₀.1 i hii
      have h2 : (univ.filter fun j => G i₀.1 j ∧ G i j) ⊆ (NS.filter fun j => G i j) ∪ (univ \ B) := by
        intro j hj
        have hj := (mem_filter.1 hj).2
        by_cases hjB : j ∈ B
        · exact mem_union_left _ (mem_filter.2 ⟨mem_biUnion.2 ⟨i₀, hi₀, mem_filter.2 ⟨hjB, hj.1⟩⟩, hj.2⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, hjB⟩)
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      have h4 : (NS.filter fun j => G i j).card + (Q.filter fun j => G i j).card ≤ (univ.filter fun j => G i j).card := by
        rw [← card_union_of_disjoint (disjoint_filter_filter (disjoint_sdiff))]
        exact card_le_card fun j hj => by
          rcases mem_union.1 hj with hj | hj <;> exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩
      have h5 := hup i
      omega
    have hdouble : ∑ j ∈ Q, (P.filter fun i => G i j).card = ∑ i ∈ P, (Q.filter fun j => G i j).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := Q) G).symm
    -- `P` is not empty
    have hPpos : 0 < P.card := by
      obtain ⟨j, hj⟩ : Q.Nonempty := card_pos.1 (by omega)
      have h1 := hQdeg j hj
      have h2 := card_filter_le P fun i => G i j
      omega
    have h1 : Q.card * (d - (Δ + 2 * R)) ≤ ∑ j ∈ Q, (P.filter fun i => G i j).card := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun j hj => by have := hQdeg j hj; omega
    have h2 : ∑ i ∈ P, (Q.filter fun j => G i j).card ≤ P.card * (d + 2 * R - κ) := by
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun i hi => by have := hPdeg i hi; omega
    have h3 : P.card * (d + 2 * R - κ) ≤ P.card * (d - (Δ + 2 * R)) := Nat.mul_le_mul_left _ (by omega)
    have h4 : P.card * (d - (Δ + 2 * R)) < Q.card * (d - (Δ + 2 * R)) := Nat.mul_lt_mul_of_pos_right hPQ (by omega)
    omega
  obtain ⟨g, hg, hgN⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 hall
  let g' : {i // i ∈ A} → {j // j ∈ B} := fun i => ⟨g i, (mem_filter.1 (hgN i)).1⟩
  have hg' : Function.Bijective g' := by
    refine (Fintype.bijective_iff_injective_and_card g').2 ⟨fun i j e => hg (congrArg Subtype.val e), ?_⟩
    simpa using hAB
  exact ⟨Equiv.ofBijective g' hg', fun i => (mem_filter.1 (hgN i)).2⟩

end Marginals.Factor
