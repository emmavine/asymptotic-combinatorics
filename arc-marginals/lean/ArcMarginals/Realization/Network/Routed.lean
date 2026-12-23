module

public import ArcMarginals.Realization.Network.Access
public import ArcMarginals.Realization.Network.Condition
public import ArcMarginals.Realization.Network.Assembly
public import ArcMarginals.Realization.System.RemovalStep

@[expose] public section

/-!
# The data of one side of the marks, and the access estimates they give
-/

set_option linter.unusedSectionVars false

namespace Realization.Network

open Finset Filter Topology Toolbox Realization.System

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The separation length. -/
noncomputable def sepLen (a d : ℝ) : ℕ := ⌈(d + 1) / a⌉₊ + 1

/-- What the marks `A` must satisfy, for the walk `P` and the touched set `D`. -/
structure Side (P : ι → ι → ℝ) (D A : Finset ι) (n t J : ℕ) (d c C : ℝ) : Prop where
  /-- density at time `t`, from every point -/
  dense : ∀ v, c * (n : ℝ) ^ (-d) ≤ iterP P t (ind A) v
  sup : ∀ j, t ≤ 2 * j → j ≤ t → ∀ v, iterP P j (ind A) v ≤ C * (n : ℝ) ^ (-d)
  /-- from one point, at most one mark is reached in `J` steps -/
  sep : ∀ u, ∀ a ∈ A, ∀ a' ∈ A, iterP P J (ind {a}) u ≠ 0 → iterP P J (ind {a'}) u ≠ 0 → a = a'
  /-- no touched point reaches a mark in `i ∈ [1, J)` steps -/
  clear : ∀ w ∈ D, ∀ a ∈ A, ∀ i, 1 ≤ i → i < J → iterP P i (ind {a}) w = 0

/-- The marks of the two kinds, the second one for the reversed walk. -/
structure Marked (R : Finset (ι × ι)) (P : ι → ι → ℝ) (A Z : Finset ι) (n t J : ℕ) (d c C : ℝ) : Prop where
  subA : A ⊆ exits R
  offA : ∀ a ∈ A, a ∉ entries R
  subZ : Z ⊆ entries R
  offZ : ∀ z ∈ Z, z ∉ exits R
  sideA : Side P (touchedBy R) A n t J d c C
  sideZ : Side (fun x y => P y x) (touchedBy R) Z n t J d c C

/-- The bound on the walk near the marks, from dispersion and separation. -/
lemma side_small {P : ι → ι → ℝ} {m J n : ℕ} {b : ℝ} {D A : Finset ι} {t : ℕ} {d c C : ℝ}
    (H : Side P D A n t J d c C) (hm : 1 ≤ m) (hcol : ∀ y, (univ.filter fun x => P x y ≠ 0).card ≤ m)
    (hb : 0 ≤ b) (norm : ∀ S T : Finset ι, S.card ≤ m ^ J → T.card ≤ m ^ J → LocalNormLE P S T b)
    (u : ι) : iterP P J (ind A) u ≤ b ^ J := by
  rw [iter_ind]
  by_cases h : ∃ a ∈ A, iterP P J (ind {a}) u ≠ 0
  · obtain ⟨a, ha, h⟩ := h
    rw [sum_eq_single_of_mem a ha fun a' ha' ne => by
      by_contra c
      exact ne (H.sep u a' ha' a ha c h)]
    exact entry_pow hm hcol hb norm a u
  · rw [sum_eq_zero fun a ha => by
      by_contra c
      exact h ⟨a, ha, c⟩]
    exact pow_nonneg hb J

/-- Access on one side, at one rank. -/
lemma side_access {P : ι → ι → ℝ} (hP : Stoch P) {R : Finset (ι × ι)} {A : Finset ι} {n t J : ℕ}
    {d c C b δ e : ℝ} {m : ℕ} (H : Side P (touchedBy R) A n t J d c C) (hA : ∀ a ∈ A, a ∉ entries R)
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hcol : ∀ y, (univ.filter fun x => P x y ≠ 0).card ≤ m) (hb : 0 ≤ b)
    (norm : ∀ S T : Finset ι, S.card ≤ m ^ J → T.card ≤ m ^ J → LocalNormLE P S T b)
    (hC : 0 ≤ C * (n : ℝ) ^ (-d)) (hδ : 0 ≤ δ) (hD : ∀ u, ∑ y, P u y * ind (touchedBy R) y ≤ δ)
    (he : b ^ J ≤ e) (v : ι) (hv : v ∉ exits R)
    (small : (t : ℝ) * (C * (n : ℝ) ^ (-d) * δ + e) ≤ c / 2 * (n : ℝ) ^ (-d)) :
    c / 2 * (n : ℝ) ^ (-d) ≤ iterP (freeW R P) t (ind A) v := by
  have h := access_side hP hA ht (J := J) (c0 := c * (n : ℝ) ^ (-d)) hC hδ ((pow_nonneg hb J).trans he)
    H.sup hD (fun u => (side_small H hm hcol hb norm u).trans he)
    (fun w hw i h1 h2 => by
      rw [iter_ind]
      exact sum_eq_zero fun a ha => H.clear w hw a ha i h1 h2)
    v hv (H.dense v)
  linarith

lemma free_le {P : ι → ι → ℝ} (hP : ∀ x y, 0 ≤ P x y) (R : Finset (ι × ι)) (A : Finset ι) (j : ℕ) (v : ι) :
    iterP (freeW R P) j (ind A) v ≤ iterP P j (ind A) v := by
  have h := iterP_scale' (Q := P) (Q' := freeW R P) zero_le_one (freeW_nonneg hP)
    (fun x y => by rw [one_mul]; exact freeW_le hP x y) (ind_nonneg A) j v
  simpa using h.2

lemma exits_swap (R : Finset (ι × ι)) : exits (R.image Prod.swap) = entries R := by
  unfold exits entries; rw [image_image]; rfl

lemma entries_swap (R : Finset (ι × ι)) : entries (R.image Prod.swap) = exits R := by
  unfold exits entries; rw [image_image]; rfl

lemma freeW_swap (R : Finset (ι × ι)) (P : ι → ι → ℝ) :
    freeW (R.image Prod.swap) (fun x y => P y x) = fun x y => freeW R P y x := by
  funext x y
  unfold freeW
  rw [exits_swap, entries_swap]
  simp only [and_comm]

end Realization.Network

namespace Realization.Routing

open Finset Toolbox Realization.Network

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ι → ℝ}

/-- A matrix with column sums one preserves the total mass. -/
lemma sum_iter (col : ∀ y, ∑ x, P x y = 1) (f : ι → ℝ) : ∀ j, ∑ v, iterP P j f v = ∑ v, f v
  | 0 => rfl
  | j + 1 => by
    change ∑ v, ∑ y, P v y * iterP P j f y = ∑ v, f v
    rw [sum_comm, ← sum_iter col f j]
    exact sum_congr rfl fun y _ => by rw [← sum_mul, col, one_mul]

end Realization.Routing
