module

public import MatchingPositivity.SecondMoment

/-! # Averages over an orbit of a set together with marked points -/

@[expose] public section


open Finset

namespace MatchingPositivity

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- extension of a partial bijection -/
lemma exists_equiv_extend {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] {κ₀ : Type*}
    (h : Fintype.card A = Fintype.card B) {f : κ₀ → A} {g : κ₀ → B}
    (hf : Function.Injective f) (hg : Function.Injective g) : ∃ e : A ≃ B, ∀ k, e (f k) = g k := by
  classical
  let e₀ : A ≃ B := Fintype.equivOfCardEq h
  have hf' : Function.Injective (e₀ ∘ f) := e₀.injective.comp hf
  let r : {x // x ∈ Set.range (e₀ ∘ f)} ≃ {x // x ∈ Set.range g} :=
    (Equiv.ofInjective _ hf').symm.trans (Equiv.ofInjective _ hg)
  refine ⟨e₀.trans (Equiv.extendSubtype r), fun k => ?_⟩
  have hk : e₀ (f k) ∈ Set.range (e₀ ∘ f) := ⟨k, rfl⟩
  rw [Equiv.trans_apply, Equiv.extendSubtype_apply_of_mem r _ hk]
  have : (Equiv.ofInjective _ hf').symm ⟨e₀ (f k), hk⟩ = k := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [r, Equiv.trans_apply, this]; rfl

/-- pairs of an `i`-subset and an injective family of points of which those in `F` are inside -/
def orb (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (i : ℕ) (F : Finset κ) :
    Finset (Finset Ω × (κ → Ω)) :=
  {x | #x.1 = i ∧ Function.Injective x.2 ∧ ∀ k, x.2 k ∈ x.1 ↔ k ∈ F}

/-- the action of permutations -/
def act (π : Equiv.Perm Ω) (x : Finset Ω × (κ → Ω)) : Finset Ω × (κ → Ω) :=
  (x.1.map π.toEmbedding, π ∘ x.2)

omit [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ] in
lemma act_mul (π ρ : Equiv.Perm Ω) (x : Finset Ω × (κ → Ω)) : act (π * ρ) x = act π (act ρ x) := by
  unfold act; rw [map_map]; rfl

omit [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ] in
lemma act_one (x : Finset Ω × (κ → Ω)) : act 1 x = x := by
  refine Prod.ext ?_ rfl
  ext y; simp only [act, mem_map_equiv]; rfl

lemma act_mem {i : ℕ} {F : Finset κ} (π : Equiv.Perm Ω) {x : Finset Ω × (κ → Ω)}
    (hx : x ∈ orb Ω i F) : act π x ∈ orb Ω i F := by
  simp only [orb, mem_filter, mem_univ, true_and, act, card_map] at hx ⊢
  refine ⟨hx.1, π.injective.comp hx.2.1, fun k => ?_⟩
  rw [← hx.2.2 k]; simp

lemma orb_trans {i : ℕ} {F : Finset κ} {x y : Finset Ω × (κ → Ω)} (hx : x ∈ orb Ω i F)
    (hy : y ∈ orb Ω i F) : ∃ ρ : Equiv.Perm Ω, act ρ x = y := by
  obtain ⟨S, f⟩ := x
  obtain ⟨S', f'⟩ := y
  simp only [orb, mem_filter, mem_univ, true_and] at hx hy
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨g1, g2, g3⟩ := hy
  have c1 : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ S'} := by
    rw [Fintype.card_coe, Fintype.card_coe, h1, g1]
  have c2 : Fintype.card {x // x ∉ S} = Fintype.card {x // x ∉ S'} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, c1]
  obtain ⟨e, he⟩ := exists_equiv_extend c1 (κ₀ := {k // k ∈ F})
    (f := fun k => ⟨f k, (h3 k).2 k.2⟩) (g := fun k => ⟨f' k, (g3 k).2 k.2⟩)
    (fun a b hab => Subtype.ext (h2 (by simpa using hab)))
    (fun a b hab => Subtype.ext (g2 (by simpa using hab)))
  obtain ⟨e', he'⟩ := exists_equiv_extend c2 (κ₀ := {k // k ∉ F})
    (f := fun k => ⟨f k, fun h => k.2 ((h3 k).1 h)⟩)
    (g := fun k => ⟨f' k, fun h => k.2 ((g3 k).1 h)⟩)
    (fun a b hab => Subtype.ext (h2 (by simpa using hab)))
    (fun a b hab => Subtype.ext (g2 (by simpa using hab)))
  let ρ : Equiv.Perm Ω := Equiv.subtypeCongr e e'
  have r1 : ∀ x (hx : x ∈ S), ρ x = e ⟨x, hx⟩ := fun x hx => by
    simp [ρ, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hx]
  have r2 : ∀ x (hx : x ∉ S), ρ x = e' ⟨x, hx⟩ := fun x hx => by
    simp [ρ, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hx]
  refine ⟨ρ, ?_⟩
  unfold act
  refine Prod.ext ?_ ?_
  · refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map]; dsimp only; rw [h1, g1])
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    have := r1 x hx
    simp only [Equiv.toEmbedding_apply]; rw [this]; exact (e ⟨x, hx⟩).2
  · funext k
    simp only [Function.comp]
    by_cases hk : k ∈ F
    · rw [r1 _ ((h3 k).2 hk)]; exact congrArg Subtype.val (he ⟨k, hk⟩)
    · rw [r2 _ (fun h => hk ((h3 k).1 h))]; exact congrArg Subtype.val (he' ⟨k, hk⟩)

/-- the average over an orbit -/
lemma sum_orb (i : ℕ) (F : Finset κ) (φ ψ : Finset Ω × (κ → Ω) → ℝ) :
    ∑ π : Equiv.Perm Ω, ∑ x ∈ orb Ω i F, φ x * ψ (act π x) =
      (Fintype.card Ω).factorial * ((∑ x ∈ orb Ω i F, φ x) * (∑ x ∈ orb Ω i F, ψ x) /
        #(orb (κ := κ) Ω i F)) := by
  rcases (orb (κ := κ) Ω i F).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · simp [h]
  set c := ∑ π : Equiv.Perm Ω, ψ (act π x₀) with hc
  have h1 : ∀ x ∈ orb (κ := κ) Ω i F, ∑ π : Equiv.Perm Ω, ψ (act π x) = c := by
    intro x hx
    obtain ⟨ρ, rfl⟩ := orb_trans hx₀ hx
    rw [hc]
    refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun π => ?_
    simp [act_mul]
  have h2 : ∀ π : Equiv.Perm Ω, ∑ x ∈ orb (κ := κ) Ω i F, ψ (act π x) =
      ∑ x ∈ orb (κ := κ) Ω i F, ψ x := by
    intro π
    refine sum_bij' (fun x _ => act π x) (fun x _ => act π⁻¹ x) (fun x hx => act_mem _ hx)
      (fun x hx => act_mem _ hx) ?_ ?_ fun _ _ => rfl
    · intro x _; rw [← act_mul, inv_mul_cancel, act_one]
    · intro x _; rw [← act_mul, mul_inv_cancel, act_one]
  have h3 : (#(orb (κ := κ) Ω i F) : ℝ) * c =
      (Fintype.card Ω).factorial * ∑ x ∈ orb (κ := κ) Ω i F, ψ x := by
    calc _ = ∑ x ∈ orb (κ := κ) Ω i F, ∑ π : Equiv.Perm Ω, ψ (act π x) := by
          rw [sum_congr rfl h1]; simp
      _ = _ := by rw [sum_comm, sum_congr rfl fun π _ => h2 π]; simp [Fintype.card_perm]
  have h4 : (#(orb (κ := κ) Ω i F) : ℝ) ≠ 0 := by
    have := card_pos.2 ⟨x₀, hx₀⟩; positivity
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_congr rfl fun x hx => by rw [h1 x hx], ← sum_mul]
  field_simp
  linear_combination (∑ x ∈ orb (κ := κ) Ω i F, φ x) * h3

/-- the sets with a prescribed trace on an injective family -/
lemma card_trace {i : ℕ} {F : Finset κ} {f : κ → Ω} (hf : Function.Injective f) (hF : #F ≤ i) :
    #{S : Finset Ω | #S = i ∧ ∀ k, f k ∈ S ↔ k ∈ F} =
      (Fintype.card Ω - Fintype.card κ).choose (i - #F) := by
  have h1 : #(univ \ univ.image f) = Fintype.card Ω - Fintype.card κ := by
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hf, card_univ, card_univ]
  rw [← h1, ← card_powersetCard]
  have hd : ∀ S ⊆ univ \ univ.image f, Disjoint S (F.image f) := by
    intro S hS
    rw [disjoint_left]; intro x hx hx'
    obtain ⟨k, -, rfl⟩ := mem_image.1 hx'
    exact (mem_sdiff.1 (hS hx)).2 (mem_image_of_mem _ (mem_univ _))
  refine card_bij' (fun S _ => S \ univ.image f) (fun S _ => S ∪ F.image f) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    rw [mem_powersetCard]
    refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    have : S ∩ univ.image f = F.image f := by
      ext x; simp only [mem_inter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨h, k, rfl⟩; exact ⟨k, (hS.2 k).1 h, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨(hS.2 k).2 hk, k, rfl⟩
    rw [card_sdiff, inter_comm, this, hS.1, card_image_of_injective _ hf]
  · intro S hS
    obtain ⟨h2, h3⟩ := mem_powersetCard.1 hS
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_, fun k => ?_⟩
    · rw [card_union_of_disjoint (hd S h2), h3, card_image_of_injective _ hf]; omega
    · rw [mem_union]
      constructor
      · rintro (h | h)
        · exact absurd (mem_image_of_mem _ (mem_univ _)) (mem_sdiff.1 (h2 h)).2
        · obtain ⟨k', hk', e⟩ := mem_image.1 h; rwa [← hf e]
      · intro h; exact Or.inr (mem_image_of_mem _ h)
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    ext x; simp only [mem_union, mem_sdiff, mem_image, mem_univ, true_and]
    constructor
    · rintro (h | ⟨k, hk, rfl⟩)
      · exact h.1
      · exact (hS.2 k).2 hk
    · intro h
      by_cases hx : ∃ k, f k = x
      · obtain ⟨k, rfl⟩ := hx; exact Or.inr ⟨k, (hS.2 k).1 h, rfl⟩
      · exact Or.inl ⟨h, hx⟩
  · intro S hS
    have h2 := (mem_powersetCard.1 hS).1
    ext x; simp only [mem_union, mem_sdiff, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h | ⟨k, hk, rfl⟩, h'⟩
      · exact h
      · exact absurd ⟨k, rfl⟩ h'
    · intro h
      refine ⟨Or.inl h, ?_⟩
      have := (mem_sdiff.1 (h2 h)).2
      simpa using this

lemma card_orb {i : ℕ} {F : Finset κ} (hF : #F ≤ i) : #(orb (κ := κ) Ω i F) =
    (Fintype.card Ω).descFactorial (Fintype.card κ) *
      (Fintype.card Ω - Fintype.card κ).choose (i - #F) := by
  have h1 : #({f : κ → Ω | Function.Injective f} : Finset (κ → Ω)) =
      (Fintype.card Ω).descFactorial (Fintype.card κ) := by
    rw [← Fintype.card_embedding_eq, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding κ Ω)
  rw [← h1, card_eq_sum_card_fiberwise (f := Prod.snd)
    (t := ({f : κ → Ω | Function.Injective f} : Finset (κ → Ω)))]
  · rw [sum_const_nat]
    intro f hf
    have hf : Function.Injective f := (mem_filter.1 hf).2
    rw [← card_trace hf hF]
    refine card_bij' (fun x _ => x.1) (fun S _ => (S, f)) ?_ ?_ ?_ ?_
    · rintro ⟨S, g⟩ h
      simp only [orb, mem_filter, mem_univ, true_and] at h ⊢
      obtain ⟨⟨a, b, c⟩, rfl⟩ := h
      exact ⟨a, c⟩
    · intro S h
      simp only [orb, mem_filter, mem_univ, true_and] at h ⊢
      exact ⟨⟨h.1, hf, h.2⟩, trivial⟩
    · rintro ⟨S, g⟩ h
      simp only [mem_filter] at h; rw [← h.2]
    · intro S _; rfl
  · intro x hx
    simp only [orb, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact hx.2.1

end MatchingPositivity
