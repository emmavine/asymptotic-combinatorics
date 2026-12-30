module

public import ArcMarginals.Realization.OneClass.Finish

@[expose] public section

/-!
# Contracted arcs: the pieces, and the circuit on the vertices
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClassMain

open Finset Realization.OneClass

variable {V : Type} [Fintype V] [DecidableEq V] {s : ℕ} (x y : Fin s → V)

/-- All the ends of the contracted arcs are distinct. -/
abbrev Ends : Prop := Function.Injective (Sum.elim x y)

abbrev Piece : Type := {v : V // v ∉ univ.image y}

variable {x y} (he : Ends x y)
include he

lemma x_inj : Function.Injective x := fun i j h => Sum.inl.inj (he (a₁ := Sum.inl i) (a₂ := Sum.inl j) h)

lemma y_inj : Function.Injective y := fun i j h => Sum.inr.inj (he (a₁ := Sum.inr i) (a₂ := Sum.inr j) h)

lemma x_ne_y (i j : Fin s) : x i ≠ y j := fun h =>
  Sum.inl_ne_inr (he (a₁ := Sum.inl i) (a₂ := Sum.inr j) h)

/-- The piece of the `i`-th contracted arc. -/
def cpc : Fin s ↪ Piece y :=
  ⟨fun i => ⟨x i, fun h => by
      obtain ⟨j, -, hj⟩ := mem_image.1 h
      exact x_ne_y he i j hj.symm⟩,
    fun _ _ h => x_inj he (congrArg Subtype.val h)⟩

noncomputable def vEquiv : Piece y ⊕ Fin s ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val y) ⟨by
    rintro (p | i) (q | j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      exact absurd (mem_image.2 ⟨j, mem_univ _, h.symm⟩) p.2
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      exact absurd (mem_image.2 ⟨i, mem_univ _, h⟩) q.2
    · exact congrArg Sum.inr (y_inj he h), fun v => by
    by_cases h : v ∈ univ.image y
    · obtain ⟨i, -, hi⟩ := mem_image.1 h
      exact ⟨Sum.inr i, hi⟩
    · exact ⟨Sum.inl ⟨v, h⟩, rfl⟩⟩

lemma vEquiv_inl (p : Piece y) : vEquiv he (Sum.inl p) = p.1 := rfl

lemma vEquiv_inr (i : Fin s) : vEquiv he (Sum.inr i) = y i := rfl

/-- The exit vertex of a piece. -/
noncomputable def ov (p : Piece y) : V :=
  if h : ∃ i, cpc he i = p then y h.choose else p.1

lemma ov_cpc (i : Fin s) : ov he (cpc he i) = y i := by
  have h : ∃ j, cpc he j = cpc he i := ⟨i, rfl⟩
  unfold ov
  rw [dif_pos h, (cpc he).injective h.choose_spec]

lemma ov_free {p : Piece y} (h : ¬ ∃ i, cpc he i = p) : ov he p = p.1 := dif_neg h

/-- The piece of a vertex. -/
noncomputable def pc (v : V) : Piece y := Sum.elim id (cpc he) ((vEquiv he).symm v)

lemma pc_val (p : Piece y) : pc he p.1 = p := by
  unfold pc
  rw [← vEquiv_inl he p, Equiv.symm_apply_apply]; rfl

lemma pc_y (i : Fin s) : pc he (y i) = cpc he i := by
  unfold pc
  rw [← vEquiv_inr he i, Equiv.symm_apply_apply]; rfl

lemma pc_ov (p : Piece y) : pc he (ov he p) = p := by
  by_cases h : ∃ i, cpc he i = p
  · obtain ⟨i, rfl⟩ := h
    rw [ov_cpc, pc_y]
  · rw [ov_free he h, pc_val]

lemma ov_inj : Function.Injective (ov he) := Function.LeftInverse.injective (g := pc he) (pc_ov he)

lemma pc_fiber (p : Piece y) : (univ.filter fun v => pc he v = p).card ≤ 2 := by
  have sub : (univ.filter fun v => pc he v = p) ⊆ {p.1, ov he p} := by
    intro v hv
    have h := (mem_filter.1 hv).2
    rw [mem_insert, mem_singleton]
    obtain ⟨z, rfl⟩ := (vEquiv he).surjective v
    rcases z with q | i
    · rw [vEquiv_inl, pc_val] at h
      exact Or.inl (by rw [vEquiv_inl, h])
    · rw [vEquiv_inr, pc_y] at h
      exact Or.inr (by rw [vEquiv_inr, ← h, ov_cpc])
  exact (card_le_card sub).trans card_le_two

lemma ov_notin (p : Piece y) : ov he p ∉ univ.image x := by
  intro h
  obtain ⟨i, -, hi⟩ := mem_image.1 h
  by_cases c : ∃ j, cpc he j = p
  · obtain ⟨j, rfl⟩ := c
    rw [ov_cpc] at hi
    exact x_ne_y he i j hi
  · rw [ov_free he c] at hi
    exact c ⟨i, Subtype.ext hi⟩

lemma ov_cover (v : V) (hv : v ∉ univ.image x) : ∃ p, ov he p = v := by
  obtain ⟨z, rfl⟩ := (vEquiv he).surjective v
  rcases z with p | i
  · refine ⟨p, ov_free he fun c => hv ?_⟩
    obtain ⟨i, rfl⟩ := c
    exact mem_image.2 ⟨i, mem_univ _, rfl⟩
  · exact ⟨cpc he i, ov_cpc he i⟩

lemma card_piece : Fintype.card (Piece y) + s = Fintype.card V := by
  have := Fintype.card_congr (vEquiv he)
  rwa [Fintype.card_sum, Fintype.card_fin] at this

/-- The circuit of the pieces, expanded to the vertices. -/
noncomputable def lift (τ : Equiv.Perm (Piece y)) : Equiv.Perm V := (vEquiv he).permCongr (expand (cpc he) τ)

lemma lift_apply (τ : Equiv.Perm (Piece y)) (z : Piece y ⊕ Fin s) :
    lift he τ (vEquiv he z) = vEquiv he (expandFun (cpc he) τ z) := by
  unfold lift
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

lemma lift_ov (τ : Equiv.Perm (Piece y)) (p : Piece y) : lift he τ (ov he p) = (τ p).1 := by
  by_cases h : ∃ i, cpc he i = p
  · obtain ⟨i, rfl⟩ := h
    rw [ov_cpc, ← vEquiv_inr he i, lift_apply]; rfl
  · rw [ov_free he h, ← vEquiv_inl he p, lift_apply, expandFun_free _ _ h]; rfl

lemma lift_x (τ : Equiv.Perm (Piece y)) (i : Fin s) : lift he τ (x i) = y i := by
  have e : x i = vEquiv he (Sum.inl (cpc he i)) := rfl
  rw [e, lift_apply, expandFun_tail]; rfl

lemma lift_circuit {τ : Equiv.Perm (Piece y)} (h : IsCircuit τ) : IsCircuit (lift he τ) := by
  intro a b
  have c := expand_circuit (cpc he) h ((vEquiv he).symm a) ((vEquiv he).symm b)
  have e : lift he τ = (vEquiv he).permCongrHom (expand (cpc he) τ) := rfl
  obtain ⟨m, hm⟩ := c
  refine ⟨m, ?_⟩
  rw [e, ← map_zpow]
  change vEquiv he ((expand (cpc he) τ ^ m) ((vEquiv he).symm a)) = b
  rw [hm, Equiv.apply_symm_apply]

lemma lift_inj : Function.Injective (lift he) := by
  intro τ τ' h
  refine Equiv.ext fun p => Subtype.ext ?_
  rw [← lift_ov he τ, ← lift_ov he τ', h]

/-- Every vertex is the exit of a piece or the tail of a contracted arc. -/
lemma sum_vertices (f : V → ℝ) : ∑ v, f v = ∑ p, f (ov he p) + ∑ i, f (x i) := by
  rw [← sum_add_sum_compl (univ.image x)]
  have h1 : (univ.image x)ᶜ = univ.image (ov he) := by
    ext v
    rw [mem_compl]
    constructor
    · intro h
      obtain ⟨p, hp⟩ := ov_cover he v h
      exact mem_image.2 ⟨p, mem_univ _, hp⟩
    · intro h
      obtain ⟨p, -, rfl⟩ := mem_image.1 h
      exact ov_notin he p
  rw [h1, sum_image fun _ _ _ _ h => x_inj he h, sum_image fun _ _ _ _ h => ov_inj he h, add_comm]

lemma prod_vertices (f : V → ℝ) : ∏ v, f v = (∏ p, f (ov he p)) * ∏ i, f (x i) := by
  rw [← prod_mul_prod_compl (univ.image x)]
  have h1 : (univ.image x)ᶜ = univ.image (ov he) := by
    ext v
    rw [mem_compl]
    constructor
    · intro h
      obtain ⟨p, hp⟩ := ov_cover he v h
      exact mem_image.2 ⟨p, mem_univ _, hp⟩
    · intro h
      obtain ⟨p, -, rfl⟩ := mem_image.1 h
      exact ov_notin he p
  rw [h1, prod_image fun _ _ _ _ h => x_inj he h, prod_image fun _ _ _ _ h => ov_inj he h, mul_comm]

end Realization.OneClassMain
