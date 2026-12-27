module

public import CircularSchedules.Kernel.Count

/-! # Exact number of partners without prescription, and number of matchings with prescribed edges -/

@[expose] public section

namespace CircularSchedules.Kernel
open Finset Equiv Sequential HamiltonDecompositions HamiltonDecompositions.Forest
open scoped Classical

noncomputable section

variable {N : ℕ} {σ τ : Perm (Fin N)} {T : Finset (Fin N × Fin N)}

lemma valid_empty : Valid (∅ : Finset (Fin N × Fin N)) := ⟨by simp, by simp⟩

lemma vt_empty : vt (∅ : Finset (Fin N × Fin N)) = ∅ := rfl

lemma acyclic_empty (hσ : IsMatching σ) : (G0 σ ∅).IsAcyclic := by
  intro v p hp
  obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.1 (hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support)
  have h1 : (G0 σ ∅).Adj v a := by
    have : a ∈ p.toSubgraph.neighborSet v := by rw [he]; simp
    exact SimpleGraph.Subgraph.Adj.adj_sub this
  have h2 : (G0 σ ∅).Adj v b := by
    have : b ∈ p.toSubgraph.neighborSet v := by rw [he]; simp
    exact SimpleGraph.Subgraph.Adj.adj_sub this
  rw [G0_adj hσ valid_empty] at h1 h2
  simp only [notMem_empty, or_false] at h1 h2
  exact hab (h1.symm.trans h2)

/-- **Rows of the kernel without prescription.** -/
theorem rc_empty {n : ℕ} (hn : 2 ≤ n) (hN : N = 2 * n) (hσ : IsMatching σ) :
    rc σ ∅ = 2 ^ (n - 1) * (n - 1).factorial := by
  have hN3 : 3 ≤ N := by omega
  refine le_antisymm (by simpa using rc_le hn hN hσ valid_empty (by simp; omega)) ?_
  have := cH_G0 hn hN hσ valid_empty (by simp) (by simp; omega) (acyclic_empty hσ)
  rw [card_empty, Nat.sub_zero] at this
  rw [← this]
  have le : ∀ {C : SimpleGraph (Fin N)}, G0 σ ∅ ≤ C → ∀ v, C.Adj v (σ v) := fun h v =>
    h ((G0_adj hσ valid_empty).2 (.inl rfl))
  -- the other neighbour
  have other : ∀ C ∈ hams N, G0 σ ∅ ≤ C → ∃ τ, IsMatching τ ∧ twoRounds σ τ = C := by
    intro C hC hle
    have ex : ∀ v, ∃ w, w ≠ σ v ∧ univ.filter (C.Adj v) = {σ v, w} := by
      intro v
      have h2 : (univ.filter (C.Adj v)).card = 2 := dg_ham hC v
      obtain ⟨a, b, hab, he⟩ := card_eq_two.1 h2
      have : σ v ∈ ({a, b} : Finset (Fin N)) := by rw [← he]; exact mem_filter.2 ⟨mem_univ _, le hle v⟩
      rcases mem_insert.1 this with q | q
      · exact ⟨b, by rw [q]; exact hab.symm, by rw [q]; exact he⟩
      · rw [mem_singleton] at q; exact ⟨a, by rw [q]; exact hab, by rw [q, he, pair_comm]⟩
    choose f hf hs using ex
    have adj : ∀ v w, C.Adj v w ↔ w = σ v ∨ w = f v := fun v w => by
      have : w ∈ univ.filter (C.Adj v) ↔ w ∈ ({σ v, f v} : Finset (Fin N)) := by rw [hs]
      simpa using this
    have inv : ∀ v, f (f v) = v := by
      intro v
      have h1 : C.Adj (f v) v := ((adj v (f v)).2 (.inr rfl)).symm
      rcases (adj _ _).1 h1 with q | q
      · exact absurd (by have h := congrArg σ q; rw [hσ.2] at h; exact h.symm) (hf v)
      · exact q.symm
    let τ : Perm (Fin N) := Function.Involutive.toPerm f inv
    have hτ : IsMatching τ := ⟨fun v => ((adj v (f v)).2 (.inr rfl)).ne', inv⟩
    refine ⟨τ, hτ, ?_⟩
    ext u v
    rw [adj_iff hσ hτ, adj]
    exact or_congr eq_comm eq_comm
  choose! g hg hg' using other
  refine card_le_card_of_injOn g (fun C h => ?_) fun C h C' h' e => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 h
    refine mem_filter.2 ⟨mem_Om.2 ⟨hg C h1 h2, by simp⟩, ?_⟩
    unfold con; rw [hg' C h1 h2]; exact (mem_filter.1 h1).2
  · obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨h1', h2'⟩ := mem_filter.1 h'
    rw [← hg' C h1 h2, ← hg' C' h1' h2', e]

/-! ## Conjugation -/

/-- Conjugation. -/
def cj (g σ : Perm (Fin N)) : Perm (Fin N) := g * σ * g⁻¹

lemma cj_apply (g σ : Perm (Fin N)) (v : Fin N) : cj g σ (g v) = g (σ v) := by simp [cj]

lemma cj_matching {g : Perm (Fin N)} (hσ : IsMatching σ) : IsMatching (cj g σ) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨u, rfl⟩ := g.surjective v
    rw [cj_apply]; exact fun q => hσ.1 u (g.injective q)
  · obtain ⟨u, rfl⟩ := g.surjective v
    rw [cj_apply, cj_apply, hσ.2]

lemma cj_inv (g σ : Perm (Fin N)) : cj g⁻¹ (cj g σ) = σ := by unfold cj; group

lemma cj_inv' (g σ : Perm (Fin N)) : cj g (cj g⁻¹ σ) = σ := by unfold cj; group

/-- Conjugation as an isomorphism. -/
lemma con_cj (g : Perm (Fin N)) : con (cj g σ) (cj g τ) ↔ con σ τ := by
  have hom : ∀ (g σ τ : Perm (Fin N)), con σ τ → con (cj g σ) (cj g τ) := by
    intro g σ τ h
    let φ : twoRounds σ τ →g twoRounds (cj g σ) (cj g τ) := ⟨g, by
      intro a b hab
      rw [twoRounds, SimpleGraph.fromRel_adj] at hab ⊢
      refine ⟨fun q => hab.1 (g.injective q), ?_⟩
      simp only [cj_apply, g.injective.eq_iff]
      exact hab.2⟩
    have hne : Nonempty (Fin N) := h.nonempty
    refine (SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, hne⟩
    have := (h.preconnected (g⁻¹ u) (g⁻¹ v)).map φ
    simpa [φ] using this
  exact ⟨fun h => by have := hom g⁻¹ _ _ h; rwa [cj_inv, cj_inv] at this, hom g σ τ⟩

/-! ## Matchings with prescribed edges -/

lemma partner_notMem {x : Fin N} (hσ : σ ∈ Om T) (hx : x ∉ vt T) : σ x ∉ vt T := by
  obtain ⟨h1, h2⟩ := mem_Om.1 hσ
  intro h
  obtain ⟨e, he, q | q⟩ := mem_vt.1 h
  · have := h2 e he
    rw [q, h1.2] at this
    exact hx (mem_vt.2 ⟨e, he, .inr this.symm⟩)
  · have := h2 e he
    rw [q] at this
    exact hx (mem_vt.2 ⟨e, he, .inl (σ.injective this)⟩)

lemma mem_Om_insert {x y : Fin N} : σ ∈ Om (insert (x, y) T) ↔ σ ∈ Om T ∧ σ x = y := by
  simp only [mem_Om, mem_insert, forall_eq_or_imp]; tauto

lemma valid_insert {x y : Fin N} (hT : Valid T) (hx : x ∉ vt T) (hy : y ∉ vt T) (hxy : x ≠ y) : Valid (insert (x, y) T) := by
  have key : ∀ e ∈ T, x ≠ e.1 ∧ x ≠ e.2 ∧ y ≠ e.1 ∧ y ≠ e.2 := fun e he =>
    ⟨fun q => hx (mem_vt.2 ⟨e, he, .inl q.symm⟩), fun q => hx (mem_vt.2 ⟨e, he, .inr q.symm⟩),
      fun q => hy (mem_vt.2 ⟨e, he, .inl q.symm⟩), fun q => hy (mem_vt.2 ⟨e, he, .inr q.symm⟩)⟩
  constructor
  · intro e he
    rcases mem_insert.1 he with rfl | he
    exacts [hxy, hT.1 e he]
  · intro e he e' he' hne
    rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 he' with rfl | he'
    · exact absurd rfl hne
    · exact key e' he'
    · obtain ⟨a, b, c, d⟩ := key e he
      exact ⟨a.symm, c.symm, b.symm, d.symm⟩
    · exact hT.2 e he e' he' hne

lemma card_insert_new {x y : Fin N} (hx : x ∉ vt T) : (insert (x, y) T).card = T.card + 1 :=
  card_insert_of_notMem fun h => hx (mem_vt.2 ⟨_, h, .inl rfl⟩)

/-- One more prescribed edge divides the number of matchings by `N - 2a - 1`. -/
theorem card_Om_insert {x y : Fin N} (hT : Valid T) (hx : x ∉ vt T) (hy : y ∉ vt T) (hxy : x ≠ y) :
    (Om (insert (x, y) T)).card * (N - 2 * T.card - 1) = (Om T).card := by
  have fib : (Om T).card = ∑ z ∈ (univ \ vt T).erase x, (Om (insert (x, z) T)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin N) => σ x) (t := (univ \ vt T).erase x)]
    · refine sum_congr rfl fun z _ => congrArg card ?_
      ext σ; rw [mem_filter, mem_Om_insert]
    · intro σ hσ
      exact mem_erase.2 ⟨(mem_Om.1 hσ).1.1 x, mem_sdiff.2 ⟨mem_univ _, partner_notMem hσ hx⟩⟩
  have same : ∀ z ∈ (univ \ vt T).erase x, (Om (insert (x, z) T)).card = (Om (insert (x, y) T)).card := by
    have half : ∀ z z' : Fin N, z ∉ vt T → z' ∉ vt T → x ≠ z → x ≠ z' →
        (Om (insert (x, z) T)).card ≤ (Om (insert (x, z') T)).card := by
      intro z z' hz hz' h1 h2
      refine card_le_card_of_injOn (cj (swap z z')) (fun σ hσ => ?_) fun σ _ σ' _ e => ?_
      · obtain ⟨h3, h4⟩ := mem_Om_insert.1 hσ
        obtain ⟨h5, h6⟩ := mem_Om.1 h3
        have fx : ∀ v, v ≠ z → v ≠ z' → swap z z' v = v := fun v a b => swap_apply_of_ne_of_ne a b
        refine mem_Om_insert.2 ⟨mem_Om.2 ⟨cj_matching h5, fun e he => ?_⟩, ?_⟩
        · have q := cj_apply (swap z z') σ e.1
          have m1 : e.1 ∈ vt T := mem_vt.2 ⟨e, he, .inl rfl⟩
          have m2 : e.2 ∈ vt T := mem_vt.2 ⟨e, he, .inr rfl⟩
          rw [h6 e he, fx e.1 (fun q => hz (q ▸ m1)) (fun q => hz' (q ▸ m1)),
            fx e.2 (fun q => hz (q ▸ m2)) (fun q => hz' (q ▸ m2))] at q
          exact q
        · have q := cj_apply (swap z z') σ x
          rwa [h4, fx x h1 h2, swap_apply_left] at q
      · have := congrArg (cj (swap z z')⁻¹) e
        rwa [cj_inv, cj_inv] at this
    intro z hz
    obtain ⟨h1, h2⟩ := mem_erase.1 hz
    have h3 := (mem_sdiff.1 h2).2
    exact le_antisymm (half z y h3 hy h1.symm hxy) (half y z hy h3 hxy h1.symm)
  rw [fib, sum_congr rfl same, sum_const, smul_eq_mul, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hx⟩),
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_vt hT, mul_comm]

/-- The number of matchings with `a` prescribed edges. -/
theorem card_Om : ∀ (a : ℕ) (T : Finset (Fin N × Fin N)), Valid T → T.card = a →
    (Om T).card * ∏ i ∈ range a, (N - 2 * i - 1) = (Om (∅ : Finset (Fin N × Fin N))).card := by
  intro a
  induction a with
  | zero => intro T _ h; rw [card_eq_zero.1 h]; simp
  | succ a ih =>
    intro T hT h
    obtain ⟨e, he⟩ : T.Nonempty := card_pos.1 (by omega)
    have hT' : Valid (T.erase e) := ⟨fun e he => hT.1 e (mem_of_mem_erase he), fun e he e' he' h =>
      hT.2 e (mem_of_mem_erase he) e' (mem_of_mem_erase he') h⟩
    have ca : (T.erase e).card = a := by rw [card_erase_of_mem he, h]; rfl
    have n1 : e.1 ∉ vt (T.erase e) := fun hc => by
      obtain ⟨e', he', q⟩ := mem_vt.1 hc
      obtain ⟨h1, h2⟩ := mem_erase.1 he'
      have := hT.2 e he e' h2 (Ne.symm h1)
      rcases q with q | q
      exacts [this.1 q.symm, this.2.1 q.symm]
    have n2 : e.2 ∉ vt (T.erase e) := fun hc => by
      obtain ⟨e', he', q⟩ := mem_vt.1 hc
      obtain ⟨h1, h2⟩ := mem_erase.1 he'
      have := hT.2 e he e' h2 (Ne.symm h1)
      rcases q with q | q
      exacts [this.2.2.1 q.symm, this.2.2.2 q.symm]
    have := card_Om_insert hT' n1 n2 (hT.1 e he)
    rw [Prod.mk.eta, insert_erase he, ca] at this
    rw [prod_range_succ, mul_comm (∏ i ∈ range a, _), ← mul_assoc, this, ih _ hT' ca]

end
end CircularSchedules.Kernel
