module

public import DenseHost.Inclusion.Section8

@[expose] public section

/-!
# Degree-constrained subgraphs of a dense pseudo-random bipartite graph, from Hall's theorem
-/

namespace DenseHost.Existence

open Finset
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- The number of edges of `H` from `S` to `T`. -/
def eb (H : SimpleGraph (Fin N)) (S T : Finset (Fin N)) : ℕ := ((S ×ˢ T).filter fun p => H.Adj p.1 p.2).card

lemma eb_eq_sum_left (H : SimpleGraph (Fin N)) (S T : Finset (Fin N)) :
    eb H S T = ∑ u ∈ S, (T.filter fun v => H.Adj u v).card := by
  unfold eb
  rw [card_filter, sum_product]
  exact sum_congr rfl fun u _ => by rw [card_filter]

lemma eb_eq_sum_right (H : SimpleGraph (Fin N)) (S T : Finset (Fin N)) :
    eb H S T = ∑ v ∈ T, (S.filter fun u => H.Adj v u).card := by
  unfold eb
  rw [card_filter, sum_product_right]
  refine sum_congr rfl fun v _ => ?_
  rw [card_filter]
  exact sum_congr rfl fun u _ => if_congr (H.adj_comm _ _) rfl rfl

/-- **The bipartite `f`-factor theorem** (sufficiency). -/
theorem exists_factor (H : SimpleGraph (Fin N)) (L : Finset (Fin N)) (f : Fin N → ℕ)
    (hbal : ∑ v ∈ L, f v = ∑ v ∈ Lᶜ, f v)
    (hdegL : ∀ u ∈ L, f u ≤ (Lᶜ.filter fun v => H.Adj u v).card)
    (hdegR : ∀ v ∈ Lᶜ, f v ≤ (L.filter fun u => H.Adj v u).card)
    (hcond : ∀ S ⊆ L, ∀ T ⊆ Lᶜ, ∑ v ∈ S, f v ≤ eb H S T + ∑ v ∈ Lᶜ \ T, f v) :
    ∃ F ≤ H, ∀ v, (univ.filter (F.Adj v)).card = f v := by
  set R := Lᶜ with hR
  set E := (L ×ˢ R).filter (fun p => H.Adj p.1 p.2) with hE
  set dR : Fin N → ℕ := fun v => (L.filter fun u => H.Adj v u).card with hdR
  have hEL : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R ∧ H.Adj p.1 p.2 := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact ⟨(mem_product.1 h1).1, (mem_product.1 h1).2, h2⟩
  -- the gadget
  set X := (Σ u : L, Fin (f u.1)) ⊕ (Σ v : R, Fin (dR v.1 - f v.1)) with hX
  set tx : X → Finset (Fin N × Fin N) := fun x =>
    Sum.elim (fun a => E.filter fun p => p.1 = a.1.1) (fun b => E.filter fun p => p.2 = b.1.1) x with htx
  have hcard : ∀ T' ⊆ R, (E.filter fun p => p.2 ∈ T').card = ∑ v ∈ T', dR v := by
    intro T' hT'
    have : E.filter (fun p => p.2 ∈ T') = (L ×ˢ T').filter fun p => H.Adj p.1 p.2 := by
      ext p
      simp only [hE, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨⟨h1, hT' h3⟩, h2⟩, h3⟩
    rw [this]
    exact eb_eq_sum_right H L T'
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion tx).card := by
    intro s
    set S : Finset (Fin N) := s.toLeft.image fun a => a.1.1 with hS
    set T' : Finset (Fin N) := s.toRight.image fun b => b.1.1 with hT'
    have hSL : S ⊆ L := fun u hu => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hu; exact a.1.2
    have hTR : T' ⊆ R := fun u hu => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hu; exact a.1.2
    have h1 : s.card ≤ ∑ u ∈ S, f u + ∑ v ∈ T', (dR v - f v) := by
      rw [← card_toLeft_add_card_toRight (u := s)]
      refine add_le_add ?_ ?_
      · have hsub : s.toLeft ⊆ (univ.filter fun u : L => u.1 ∈ S).sigma fun _ => univ := fun a ha =>
          mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨a, ha, rfl⟩⟩, mem_univ _⟩
        refine (card_le_card hsub).trans (le_of_eq ?_)
        rw [card_sigma]
        simp only [card_univ, Fintype.card_fin]
        refine sum_bij (fun u _ => u.1) (fun u hu => (mem_filter.1 hu).2) (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, hSL hu⟩, mem_filter.2 ⟨mem_univ _, hu⟩, rfl⟩) fun _ _ => rfl
      · have hsub : s.toRight ⊆ (univ.filter fun v : R => v.1 ∈ T').sigma fun _ => univ := fun a ha =>
          mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨a, ha, rfl⟩⟩, mem_univ _⟩
        refine (card_le_card hsub).trans (le_of_eq ?_)
        rw [card_sigma]
        simp only [card_univ, Fintype.card_fin]
        refine sum_bij (fun u _ => u.1) (fun u hu => (mem_filter.1 hu).2) (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, hTR hu⟩, mem_filter.2 ⟨mem_univ _, hu⟩, rfl⟩) fun _ _ => rfl
    have h2 : E.filter (fun p => p.1 ∈ S ∨ p.2 ∈ T') ⊆ s.biUnion tx := by
      intro p hp
      obtain ⟨hpE, h | h⟩ := mem_filter.1 hp
      · obtain ⟨a, ha, e⟩ := mem_image.1 h
        exact mem_biUnion.2 ⟨Sum.inl a, mem_toLeft.1 ha, mem_filter.2 ⟨hpE, e.symm⟩⟩
      · obtain ⟨a, ha, e⟩ := mem_image.1 h
        exact mem_biUnion.2 ⟨Sum.inr a, mem_toRight.1 ha, mem_filter.2 ⟨hpE, e.symm⟩⟩
    have h3 : (E.filter fun p => p.1 ∈ S ∨ p.2 ∈ T').card = eb H S (R \ T') + ∑ v ∈ T', dR v := by
      rw [← hcard T' hTR]
      have e1 : E.filter (fun p => p.1 ∈ S ∨ p.2 ∈ T') =
          (E.filter fun p => p.1 ∈ S ∧ p.2 ∉ T') ∪ (E.filter fun p => p.2 ∈ T') := by
        rw [← filter_or]
        exact filter_congr fun p _ => by tauto
      have e2 : E.filter (fun p => p.1 ∈ S ∧ p.2 ∉ T') = (S ×ˢ (R \ T')).filter fun p => H.Adj p.1 p.2 := by
        ext p
        simp only [hE, mem_filter, mem_product, mem_sdiff]
        constructor
        · rintro ⟨⟨⟨-, h2⟩, h3⟩, h4, h5⟩; exact ⟨⟨h4, h2, h5⟩, h3⟩
        · rintro ⟨⟨h4, h2, h5⟩, h3⟩; exact ⟨⟨⟨hSL h4, h2⟩, h3⟩, h4, h5⟩
      rw [e1, card_union_of_disjoint, e2]
      · rfl
      · exact disjoint_filter.2 fun p _ h1 h2 => h1.2 h2
    have h4 := hcond S hSL (R \ T') sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hTR] at h4
    have h5 : ∑ v ∈ T', f v + ∑ v ∈ T', (dR v - f v) = ∑ v ∈ T', dR v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => Nat.add_sub_cancel' (hdegR v (hTR hv))
    have h6 := card_le_card h2
    omega
  obtain ⟨m, hm, hmt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective tx).1 hall
  have hmE : ∀ x, m x ∈ E := by
    intro x
    have h := hmt x
    rcases x with a | b
    · exact (mem_filter.1 h).1
    · exact (mem_filter.1 h).1
  have hXcard : Fintype.card X = E.card := by
    have h1 : E.card = ∑ v ∈ R, dR v := by
      rw [← hcard R Subset.rfl, filter_true_of_mem fun p hp => (hEL p hp).2.1]
    have h2 : Fintype.card X = ∑ u ∈ L, f u + ∑ v ∈ R, (dR v - f v) := by
      change Fintype.card ((Σ u : L, Fin (f u.1)) ⊕ (Σ v : R, Fin (dR v.1 - f v.1))) = _
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [sum_coe_sort L f, sum_coe_sort R fun v => dR v - f v]
    rw [h1, h2, hbal, ← sum_add_distrib]
    exact sum_congr rfl fun v hv => Nat.add_sub_cancel' (hdegR v hv)
  have hsurj : ∀ p ∈ E, ∃ x, m x = p := by
    intro p hp
    have himg : univ.image m = E := by
      refine eq_of_subset_of_card_le (fun q hq => ?_) ?_
      · obtain ⟨x, -, rfl⟩ := mem_image.1 hq; exact hmE x
      · rw [card_image_of_injective _ hm, card_univ, hXcard]
    rw [← himg] at hp
    obtain ⟨x, -, hx⟩ := mem_image.1 hp
    exact ⟨x, hx⟩
  set P : Finset (Fin N × Fin N) := univ.image fun a : Σ u : L, Fin (f u.1) => m (Sum.inl a) with hP
  have hPE : P ⊆ E := fun p hp => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 hp; exact hmE _
  have hm1 : ∀ a : Σ u : L, Fin (f u.1), (m (Sum.inl a)).1 = a.1.1 := fun a => (mem_filter.1 (hmt (Sum.inl a))).2
  have hm2 : ∀ b : Σ v : R, Fin (dR v.1 - f v.1), (m (Sum.inr b)).2 = b.1.1 := fun b =>
    (mem_filter.1 (hmt (Sum.inr b))).2
  have hPl : ∀ u ∈ L, (P.filter fun p => p.1 = u).card = f u := by
    intro u hu
    have e : P.filter (fun p => p.1 = u) = univ.image fun i : Fin (f u) => m (Sum.inl ⟨⟨u, hu⟩, i⟩) := by
      ext p
      simp only [hP, mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨⟨w, hw⟩, i⟩, rfl⟩, h⟩
        rw [hm1] at h
        dsimp only at h
        subst h
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨_, rfl⟩, hm1 _⟩
    rw [e, card_image_of_injective, card_univ, Fintype.card_fin]
    intro i i' h
    have := Sum.inl_injective (hm h)
    simpa using this
  have hPr : ∀ v ∈ R, (P.filter fun p => p.2 = v).card = f v := by
    intro v hv
    set Q : Finset (Fin N × Fin N) := univ.image fun i : Fin (dR v - f v) => m (Sum.inr ⟨⟨v, hv⟩, i⟩) with hQ
    have hQc : Q.card = dR v - f v := by
      rw [hQ, card_image_of_injective, card_univ, Fintype.card_fin]
      intro i i' h
      have := Sum.inr_injective (hm h)
      simpa using this
    have e : E.filter (fun p => p.2 = v) = (P.filter fun p => p.2 = v) ∪ Q := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpE, hpv⟩ := mem_filter.1 hp
        obtain ⟨x, hx⟩ := hsurj p hpE
        rcases x with a | ⟨⟨w, hw⟩, i⟩
        · exact mem_union_left _ (mem_filter.2 ⟨mem_image.2 ⟨a, mem_univ _, hx⟩, hpv⟩)
        · have h := hm2 ⟨⟨w, hw⟩, i⟩
          rw [hx, hpv] at h
          dsimp only at h
          subst h
          exact mem_union_right _ (mem_image.2 ⟨i, mem_univ _, hx⟩)
      · intro hp
        rcases mem_union.1 hp with h | h
        · obtain ⟨h1, h2⟩ := mem_filter.1 h
          exact mem_filter.2 ⟨hPE h1, h2⟩
        · obtain ⟨i, -, rfl⟩ := mem_image.1 h
          exact mem_filter.2 ⟨hmE _, hm2 _⟩
    have hd : Disjoint (P.filter fun p => p.2 = v) Q := by
      refine disjoint_left.2 fun p h1 h2 => ?_
      obtain ⟨a, -, ha⟩ := mem_image.1 (mem_filter.1 h1).1
      obtain ⟨i, -, hi⟩ := mem_image.1 h2
      exact absurd (hm (ha.trans hi.symm)) Sum.inl_ne_inr
    have h1 := congrArg Finset.card e
    rw [card_union_of_disjoint hd, hQc] at h1
    have h2 : (E.filter fun p => p.2 = v).card = dR v := by
      have := hcard {v} (singleton_subset_iff.2 hv)
      simpa using this
    have := hdegR v hv
    change f v ≤ dR v at this
    omega
  -- the factor
  set F : SimpleGraph (Fin N) := SimpleGraph.fromRel (fun u v => (u, v) ∈ P) with hF
  have hLR : ∀ v, v ∈ R ↔ v ∉ L := fun v => by rw [hR, mem_compl]
  have hFadj : ∀ u v, F.Adj u v ↔ (u, v) ∈ P ∨ (v, u) ∈ P := by
    intro u v
    rw [hF, SimpleGraph.fromRel_adj]
    refine and_iff_right_of_imp fun h => ?_
    rintro rfl
    rcases h with h | h <;> exact (hLR _).1 (hEL _ (hPE h)).2.1 (hEL _ (hPE h)).1
  refine ⟨F, fun u v h => ?_, fun v => ?_⟩
  · rcases (hFadj u v).1 h with h | h
    · exact (hEL _ (hPE h)).2.2
    · exact (hEL _ (hPE h)).2.2.symm
  suffices key : (univ.filter (F.Adj v)).card = f v by convert key
  by_cases hv : v ∈ L
  · have e : univ.filter (F.Adj v) = (P.filter fun p => p.1 = v).image Prod.snd := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_image, hFadj]
      constructor
      · rintro (h | h)
        · exact ⟨(v, w), ⟨h, rfl⟩, rfl⟩
        · exact absurd hv ((hLR v).1 (hEL _ (hPE h)).2.1)
      · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩
        exact Or.inl h
    rw [e, card_image_of_injOn, hPl v hv]
    intro p hp q hq h
    exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
  · have hvR := (hLR v).2 hv
    have e : univ.filter (F.Adj v) = (P.filter fun p => p.2 = v).image Prod.fst := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_image, hFadj]
      constructor
      · rintro (h | h)
        · exact absurd (hEL _ (hPE h)).1 hv
        · exact ⟨(w, v), ⟨h, rfl⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩
        exact Or.inr h
    rw [e, card_image_of_injOn, hPr v hvR]
    intro p hp q hq h
    exact Prod.ext h ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)

/-- The Hall condition in a dense pseudo-random bipartite graph, for almost constant degrees. -/
lemma hall_cond (H : SimpleGraph (Fin N)) (L : Finset (Fin N)) (f : Fin N → ℕ) {f0 d Δ : ℕ} {b E : ℝ}
    (hL : L.card = Lᶜ.card) (hbal : ∑ v ∈ L, f v = ∑ v ∈ Lᶜ, f v)
    (hf : ∀ v, f0 ≤ f v + d ∧ f v ≤ f0 + d) (hd : 10 * d ≤ f0) (hΔ : 8 * f0 ≤ Δ)
    (hdegL : ∀ u ∈ L, Δ ≤ (Lᶜ.filter fun v => H.Adj u v).card)
    (hdegR : ∀ v ∈ Lᶜ, Δ ≤ (L.filter fun u => H.Adj v u).card)
    (hb : 0 ≤ b) (hmix : ∀ S ⊆ L, ∀ T ⊆ Lᶜ, b * S.card * T.card - E ≤ eb H S T)
    (hf0 : (f0 : ℝ) * 10 ≤ b * Δ) (hE : E * 32 ≤ b * (Δ : ℝ) ^ 2) :
    ∀ S ⊆ L, ∀ T ⊆ Lᶜ, ∑ v ∈ S, f v ≤ eb H S T + ∑ v ∈ Lᶜ \ T, f v := by
  intro S hS T hT
  have hup : ∀ A : Finset (Fin N), ∑ v ∈ A, f v ≤ (f0 + d) * A.card := fun A => by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun v _ => (hf v).2
  have hlo : ∀ A : Finset (Fin N), (f0 - d) * A.card ≤ ∑ v ∈ A, f v := fun A => by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v _ => by have := (hf v).1; omega
  -- one small side
  have small : ∀ (S' W : Finset (Fin N)) (e : ℕ), 4 * S'.card ≤ Δ → S'.card * (Δ - W.card) ≤ e →
      ∑ v ∈ S', f v ≤ e + ∑ v ∈ W, f v := by
    intro S' W e h1 h2
    by_cases h : (f0 + d) * S'.card ≤ (f0 - d) * W.card
    · exact ((hup S').trans h).trans ((hlo W).trans (Nat.le_add_left _ _))
    · have hW : W.card ≤ 2 * S'.card := by
        by_contra hc
        refine h ?_
        have h3 : (f0 - d) * (2 * S'.card) ≤ (f0 - d) * W.card := Nat.mul_le_mul_left _ (by omega)
        have h4 : (f0 + d) * S'.card ≤ (f0 - d) * (2 * S'.card) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        exact h4.trans h3
      have h5 : (f0 + d) * S'.card ≤ S'.card * (Δ - W.card) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      exact (hup S').trans (h5.trans (h2.trans (Nat.le_add_right _ _)))
  by_cases hs : 4 * S.card ≤ Δ
  · refine small S (Lᶜ \ T) _ hs ?_
    rw [eb_eq_sum_left, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu => ?_
    have h1 := hdegL u (hS hu)
    have h2 : (Lᶜ.filter fun v => H.Adj u v).card ≤ (T.filter fun v => H.Adj u v).card + (Lᶜ \ T).card := by
      refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
      obtain ⟨h3, h4⟩ := mem_filter.1 hv
      by_cases h : v ∈ T
      · exact mem_union_left _ (mem_filter.2 ⟨h, h4⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨h3, h⟩)
    omega
  by_cases ht : 4 * T.card ≤ Δ
  · have key : ∑ v ∈ T, f v ≤ eb H S T + ∑ v ∈ L \ S, f v := by
      refine small T (L \ S) _ ht ?_
      rw [eb_eq_sum_right, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun u hu => ?_
      have h1 := hdegR u (hT hu)
      have h2 : (L.filter fun v => H.Adj u v).card ≤ (S.filter fun v => H.Adj u v).card + (L \ S).card := by
        refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
        obtain ⟨h3, h4⟩ := mem_filter.1 hv
        by_cases h : v ∈ S
        · exact mem_union_left _ (mem_filter.2 ⟨h, h4⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨h3, h⟩)
      omega
    have h1 := sum_sdiff (f := f) hS
    have h2 := sum_sdiff (f := f) hT
    omega
  · -- both sides are large
    have h1 := hmix S hS T hT
    have hs' : (Δ : ℝ) ≤ 4 * S.card := by exact_mod_cast (show Δ ≤ 4 * S.card by omega)
    have ht' : (Δ : ℝ) ≤ 4 * T.card := by exact_mod_cast (show Δ ≤ 4 * T.card by omega)
    have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    have hfd : ((f0 : ℝ) + d) * S.card ≤ eb H S T := by
      refine le_trans ?_ h1
      have hd' : (10 : ℝ) * d ≤ f0 := by exact_mod_cast hd
      have hs0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      have a1 : ((f0 : ℝ) + d) * S.card ≤ b * Δ * S.card / 8 := by
        have : (f0 : ℝ) + d ≤ b * Δ / 8 := by
          have : (0 : ℝ) ≤ f0 := Nat.cast_nonneg _
          nlinarith
        exact (mul_le_mul_of_nonneg_right this hs0).trans_eq (by ring)
      have a2 : b * Δ * S.card / 4 ≤ b * S.card * T.card := by
        have := mul_le_mul_of_nonneg_left ht' (mul_nonneg hb hs0)
        linarith
      have a3 : E ≤ b * Δ * S.card / 8 := by
        have := mul_le_mul_of_nonneg_left hs' (mul_nonneg hb hΔ0)
        nlinarith
      linarith
    have h2 : (f0 + d) * S.card ≤ eb H S T := by exact_mod_cast hfd
    exact ((hup S).trans h2).trans (Nat.le_add_right _ _)

/-- A degree-constrained bipartite subgraph of a dense pseudo-random graph exists. -/
theorem dense_factor (H : SimpleGraph (Fin N)) (L : Finset (Fin N)) (f : Fin N → ℕ) {f0 d Δ : ℕ} {b E : ℝ}
    (hL : L.card = Lᶜ.card) (hbal : ∑ v ∈ L, f v = ∑ v ∈ Lᶜ, f v)
    (hf : ∀ v, f0 ≤ f v + d ∧ f v ≤ f0 + d) (hd : 10 * d ≤ f0) (hΔ : 8 * f0 ≤ Δ)
    (hdegL : ∀ u ∈ L, Δ ≤ (Lᶜ.filter fun v => H.Adj u v).card)
    (hdegR : ∀ v ∈ Lᶜ, Δ ≤ (L.filter fun u => H.Adj v u).card)
    (hb : 0 ≤ b) (hmix : ∀ S ⊆ L, ∀ T ⊆ Lᶜ, b * S.card * T.card - E ≤ eb H S T)
    (hf0 : (f0 : ℝ) * 10 ≤ b * Δ) (hE : E * 32 ≤ b * (Δ : ℝ) ^ 2) :
    ∃ F ≤ H, ∀ v, (univ.filter (F.Adj v)).card = f v := by
  refine exists_factor H L f hbal (fun u hu => ?_) (fun v hv => ?_)
    (hall_cond H L f hL hbal hf hd hΔ hdegL hdegR hb hmix hf0 hE)
  · have h1 := (hf u).2; have h2 := hdegL u hu; omega
  · have h1 := (hf v).2; have h2 := hdegR v hv; omega

end

end DenseHost.Existence
