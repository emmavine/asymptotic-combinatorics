module

public import Mathlib
public import Decomp.Cycles
public import Decomp.Host

@[expose] public section

/-!
# The hypotheses of the criterion are invariant under isomorphism
-/

namespace Decomp.Graphs

open Finset Realization Commutator

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}

lemma walk_iso (e : G ≃g H) (d : ℕ) (x y : V) : walkMatrix H d (e x) (e y) = walkMatrix G d x y := by
  classical
  rw [walkMatrix, walkMatrix]
  simp only [e.map_adj_iff]

lemma scale_iso (e : V ≃ W) : scale V = scale W := by rw [scale, scale, Fintype.card_congr e]

/-- The image of a set of vertices. -/
def img (e : G ≃g H) (I : Finset V) : Finset W := I.map e.toEquiv.toEmbedding

lemma mem_img (e : G ≃g H) {I : Finset V} (x : V) : e x ∈ img e I ↔ x ∈ I := by
  rw [img, mem_map]
  exact ⟨fun ⟨y, hy, h⟩ => e.injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

lemma sum_img (e : G ≃g H) (I : Finset V) (f : W → ℝ) : ∑ y ∈ img e I, f y = ∑ x ∈ I, f (e x) := by
  rw [img, sum_map]
  rfl

lemma card_img (e : G ≃g H) (I : Finset V) : (img e I).card = I.card := card_map _

lemma exists_img (e : G ≃g H) {I : Finset V} {S : Finset W} (hS : S ⊆ img e I) : ∃ T ⊆ I, S = img e T := by
  refine ⟨I.filter fun x => e x ∈ S, filter_subset _ _, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [mem_img, mem_filter]
  exact ⟨fun h => ⟨(mem_img e x).1 (hS h), h⟩, fun h => h.2⟩

theorem isHost_iso (e : G ≃g H) {a B A : ℝ} {nn : ℕ → ℕ} {w d : ℕ} {I J : Finset V} (h : IsHost a B A nn w G d I J) :
    IsHost a B A nn w H d (img e I) (img e J) := by
  refine ⟨isRegular_iso e h.regular, ?_, fun f g => ?_, fun E hE S hS T hT hSc hTc f g => ?_, h.degree⟩
  · rcases h.shape with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
    · left
      constructor <;> ext y <;> obtain ⟨x, rfl⟩ := e.surjective y <;> simp [mem_img]
    · right
      refine ⟨?_, fun x y hxy => ?_⟩
      · ext y
        obtain ⟨x, rfl⟩ := e.surjective y
        rw [mem_img, mem_compl, mem_compl, mem_img]
      · obtain ⟨x, rfl⟩ := e.surjective x
        obtain ⟨y, rfl⟩ := e.surjective y
        rw [mem_img, mem_img]
        exact h2 x y (e.map_adj_iff.1 hxy)
  · obtain ⟨m, hm⟩ := h.gap (fun x => f (e x)) fun y => g (e y)
    refine ⟨m, ?_⟩
    simp only [sum_img, walk_iso]
    exact hm
  · obtain ⟨S, hS', rfl⟩ := exists_img e hS
    obtain ⟨T, hT', rfl⟩ := exists_img e hT
    rw [card_img] at hSc hTc
    simp only [sum_img, walk_iso]
    exact h.dispersion E hE S hS' T hT' hSc hTc (fun x => f (e x)) fun y => g (e y)

lemma transportRows_iso (e : G ≃g H) {M : V → V → ℝ} {M' : W → W → ℝ} (hM : ∀ x y, M' (e x) (e y) = M x y)
    {I J : Finset V} {s : ℝ} {β : V → ℝ} {β' : W → ℝ} (hβ : ∀ x, β' (e x) = β x) (h : TransportRows M I J s β) :
    TransportRows M' (img e I) (img e J) s β' := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨fun x y => F (e.symm x) (e.symm y), fun x hx y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [mem_img] at hx hy
    rw [hM]
    simpa using h1 x hx y hy
  · obtain ⟨x, rfl⟩ := e.surjective x
    rw [mem_img] at hx
    rw [sum_img, hβ]
    simpa using h2 x hx
  · obtain ⟨y, rfl⟩ := e.surjective y
    rw [mem_img] at hy
    rw [sum_img]
    simpa using h3 y hy

/-- The law of the image of the copies. -/
def lawImg (e : G ≃g H) (ν : (Vertex → V) → ℝ) (ψ : Vertex → W) : ℝ := ν fun p => e.symm (ψ p)

lemma sum_lawImg (e : G ≃g H) (F : (Vertex → W) → ℝ) : ∑ ψ, F ψ = ∑ φ : Vertex → V, F fun p => e (φ p) :=
  (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl Vertex) e.toEquiv) F).symm

lemma prob_lawImg (e : G ≃g H) (ν : (Vertex → V) → ℝ) (E : (Vertex → W) → Prop) :
    prob (lawImg e ν) E = prob ν fun φ => E fun p => e (φ p) := by
  classical
  unfold prob
  rw [sum_lawImg e]
  refine sum_congr rfl fun φ _ => ?_
  have : lawImg e ν (fun p => e (φ p)) = ν φ := by simp [lawImg]
  rw [this]

theorem patternLaw_iso (e : G ≃g H) {a A ρ : ℝ} {w d : ℕ} {I J : Finset V} {ν : (Vertex → V) → ℝ}
    (h : PatternLaw a A ρ w G d I J ν) : PatternLaw a A ρ w H d (img e I) (img e J) (lawImg e ν) := by
  have hone : ∀ p x, prob (lawImg e ν) (fun ψ => ψ p = e x) = prob ν fun φ => φ p = x := fun p x => by
    rw [prob_lawImg]
    simp only [e.injective.eq_iff]
  have htwo : ∀ p q x y, prob (lawImg e ν) (fun ψ => ψ p = e x ∧ ψ q = e y) = prob ν fun φ => φ p = x ∧ φ q = y :=
    fun p q x y => by
      rw [prob_lawImg]
      simp only [e.injective.eq_iff]
  refine ⟨fun ψ => h.nonneg _, ?_, fun ψ hψ p q hpq => ?_, fun ψ hψ p q hpq => ?_, fun ψ hψ p hp => ?_,
    fun ψ hψ p hp => ?_, fun p q hpq x y => ?_, fun p q hpq x y => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [sum_lawImg e, ← h.sum_one]
    exact sum_congr rfl fun φ _ => by simp [lawImg]
  · exact h.injective _ hψ (congrArg e.symm hpq)
  · have := h.edge _ hψ p q hpq
    rwa [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply] at this
  · have := h.even _ hψ p hp
    rwa [← mem_img e, e.apply_symm_apply] at this
  · have := h.odd _ hψ p hp
    rwa [← mem_img e, e.apply_symm_apply] at this
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [htwo, card_img]
    exact h.arcs p q hpq x y
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [htwo, hone]
    exact h.partner p q hpq x y
  · exact transportRows_iso e (walk_iso e d) (fun x => by rw [hone, card_img]) (h.uniform_even p hp)
  · exact transportRows_iso e (M := fun y x => walkMatrix G d x y) (M' := fun y x => walkMatrix H d x y)
      (fun x y => walk_iso e d y x) (fun x => by rw [hone, card_img]) (h.uniform_odd p hp)

end Decomp.Graphs
