module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Basic.Real.Basic

/-! # Finite classes with distinguished minimum representatives -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset

variable {I : Type} [DecidableEq I] [Zero I] {S : Finset I} {R : I → I → Prop}

/-- Only the points in S need to satisfy the equivalence laws. -/
structure OnLevel (S : Finset I) (R : I → I → Prop) : Prop where
  refl : ∀ x ∈ S, R x x
  symm : ∀ {x y}, x ∈ S → y ∈ S → R x y → R y x
  trans : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → R x y → R y z → R x z

namespace OnLevel

def block (S : Finset I) (R : I → I → Prop) (x : I) : Finset I := by
  classical
  exact S.filter fun y => R y x

@[simp] theorem mem_block {x y : I} : y ∈ block S R x ↔ y ∈ S ∧ R y x := by
  classical
  simp [block]

theorem block_eq (h : OnLevel S R) {x y : I} (hx : x ∈ S) (hy : y ∈ S) (hxy : R x y) :
    block S R x = block S R y := by
  ext z
  rw [mem_block, mem_block]
  exact ⟨fun hz => ⟨hz.1, h.trans hz.1 hx hy hz.2 hxy⟩,
    fun hz => ⟨hz.1, h.trans hz.1 hy hx hz.2 (h.symm hx hy hxy)⟩⟩

/-- A deterministic choice from a whole block, giving priority to zero. -/
def best (f : I → ℝ) (T : Finset I) : I := by
  classical
  exact if 0 ∈ T then 0 else
    if h : T.Nonempty then Classical.choose (exists_min_image T f h) else 0

theorem best_spec (f : I → ℝ) (hf : ∀ x, f 0 ≤ f x) {T : Finset I} (ht : T.Nonempty) :
    best f T ∈ T ∧ ∀ x ∈ T, f (best f T) ≤ f x := by
  classical
  by_cases h : 0 ∈ T
  · rw [best, if_pos h]
    exact ⟨h, fun x _ => hf x⟩
  · rw [best, if_neg h, dif_pos ht]
    exact Classical.choose_spec (exists_min_image T f ht)

/-- Project each point to the chosen minimum of its block. -/
def project (S : Finset I) (R : I → I → Prop) (f : I → ℝ) (x : I) : I :=
  best f (block S R x)

def representatives (S : Finset I) (R : I → I → Prop) (f : I → ℝ) : Finset I :=
  S.image (project S R f)

variable (h : OnLevel S R) (f : I → ℝ) (hf : ∀ x, f 0 ≤ f x)
include h hf

theorem project_spec {x : I} (hx : x ∈ S) :
    project S R f x ∈ S ∧ R (project S R f x) x ∧
      ∀ y ∈ block S R x, f (project S R f x) ≤ f y := by
  have hm : x ∈ block S R x := mem_block.mpr ⟨hx, h.refl x hx⟩
  obtain ⟨ha, hb⟩ := best_spec f hf (show (block S R x).Nonempty from ⟨x, hm⟩)
  exact ⟨(mem_block.mp ha).1, (mem_block.mp ha).2, hb⟩

theorem representative {u : I} (hu : u ∈ representatives S R f) :
    u ∈ S ∧ project S R f u = u := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨h₁, h₂, _⟩ := h.project_spec f hf hx
  refine ⟨h₁, ?_⟩
  exact congrArg (best f) (h.block_eq h₁ hx h₂)

theorem zero_mem (h0 : 0 ∈ S) : 0 ∈ representatives S R f := by
  refine mem_image.mpr ⟨0, h0, ?_⟩
  rw [project, best, if_pos (mem_block.mpr ⟨h0, h.refl 0 h0⟩)]

theorem least {u : I} (hu : u ∈ representatives S R f) {x : I}
    (hx : x ∈ block S R u) : f u ≤ f x := by
  obtain ⟨hs, he⟩ := h.representative f hf hu
  exact he ▸ (h.project_spec f hf hs).2.2 x hx

theorem separated {u v : I} (hu : u ∈ representatives S R f)
    (hv : v ∈ representatives S R f) (huv : R u v) : u = v := by
  obtain ⟨hs, he⟩ := h.representative f hf hu
  obtain ⟨hs', he'⟩ := h.representative f hf hv
  exact he.symm.trans ((congrArg (best f) (h.block_eq hs hs' huv)).trans he')

theorem cover : (representatives S R f).biUnion (block S R) = S := by
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨u, _, hx⟩
    exact (mem_block.mp hx).1
  · intro hx
    obtain ⟨hs, hr, _⟩ := h.project_spec f hf hx
    exact ⟨_, mem_image_of_mem _ hx, mem_block.mpr ⟨hx, h.symm hs hx hr⟩⟩

theorem disjoint :
    (representatives S R f : Set I).PairwiseDisjoint (block S R) := by
  intro u hu v hv huv
  refine disjoint_left.mpr fun x hxu hxv => huv (h.separated f hf hu hv ?_)
  obtain ⟨hx, h₁⟩ := mem_block.mp hxu
  have h₂ := (mem_block.mp hxv).2
  have hs := (h.representative f hf hu).1
  have hs' := (h.representative f hf hv).1
  exact h.trans hs hx hs' (h.symm hx hs h₁) h₂

end OnLevel
end ProperPlex.Fourier
end
