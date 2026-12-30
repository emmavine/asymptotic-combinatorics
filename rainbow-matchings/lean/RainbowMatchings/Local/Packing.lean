module

public import RainbowMatchings.Local.Tensor

@[expose] public section

/-! Removing a marked tile from a packing. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

abbrev VSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Tile n)

def vertices (F : Family n) : VSet n := F.biUnion ends
def colours (F : Family n) : VSet n := F.image fun e => e.2.2

def allowed (s : Fin n) (e : Tile n) (F : Family n) : Prop :=
  e.1 < e.2.1 ∧ e.2.2 ≠ s ∧ e.1 ∉ vertices F ∧ e.2.1 ∉ vertices F ∧ e.2.2 ∉ colours F

variable {F : Family n} {e : Tile n} {j : ℕ}

lemma packing_iff :
    F ∈ packings s j ↔ F.card = j ∧
      (∀ e ∈ F, e.1 < e.2.1 ∧ e.2.2 ≠ s) ∧ (F : Set (Tile n)).Pairwise compatible := by
  simp only [packings, mem_filter, mem_powersetCard, subset_univ, true_and]

lemma allowed_iff :
    allowed s e F ↔ (e.1 < e.2.1 ∧ e.2.2 ≠ s) ∧ ∀ f ∈ F, compatible e f := by
  simp only [allowed, compatible, vertices, colours, mem_biUnion, mem_image, disjoint_left]
  constructor
  · rintro ⟨hl, hs, h₁, h₂, hc⟩
    refine ⟨⟨hl, hs⟩, fun f hf => ⟨?_, fun he => hc ⟨f, hf, he.symm⟩⟩⟩
    intro x hx hxf
    rcases (show x = e.1 ∨ x = e.2.1 by simpa [ends] using hx) with rfl | rfl
    · exact h₁ ⟨f, hf, hxf⟩
    · exact h₂ ⟨f, hf, hxf⟩
  · rintro ⟨⟨hl,hs⟩,h⟩
    refine ⟨hl,hs,?_,?_,?_⟩
    · rintro ⟨f,hf,hx⟩
      exact (h f hf).1 (by simp [ends] : e.1 ∈ ends e) hx
    · rintro ⟨f,hf,hx⟩
      exact (h f hf).1 (by simp [ends] : e.2.1 ∈ ends e) hx
    · rintro ⟨f,hf,he⟩
      exact (h f hf).2 he.symm

lemma allowed_new (ha : allowed s e F) : e ∉ F := by
  intro he
  exact ((allowed_iff.mp ha).2 _ he).2 rfl

lemma remove (h : F ∈ packings s (j+1)) (he : e ∈ F) :
    F.erase e ∈ packings s j ∧ allowed s e (F.erase e) := by
  obtain ⟨hc, hv, hp⟩ := packing_iff.mp h
  refine ⟨packing_iff.mpr ⟨?_, fun f hf => hv f (mem_of_mem_erase hf), ?_⟩,
    allowed_iff.mpr ⟨hv _ he, ?_⟩⟩
  · rw [card_erase_of_mem he, hc, Nat.add_sub_cancel]
  · intro f hf g hg hfg
    exact hp (mem_of_mem_erase hf) (mem_of_mem_erase hg) hfg
  · intro f hf
    exact hp he (mem_of_mem_erase hf) (mem_erase.mp hf).1.symm

lemma add_tile (h : F ∈ packings s j) (ha : allowed s e F) :
    insert e F ∈ packings s (j+1) := by
  obtain ⟨hc, hv, hp⟩ := packing_iff.mp h
  have he := allowed_new ha
  obtain ⟨hv', hc'⟩ := allowed_iff.mp ha
  refine packing_iff.mpr ⟨by rw [card_insert_of_notMem he, hc], ?_, ?_⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact hv'
    · exact hv _ hf
  · intro f hf g hg hfg
    rcases mem_insert.mp hf with rfl | hf' <;> rcases mem_insert.mp hg with rfl | hg'
    · exact False.elim (hfg rfl)
    · exact hc' _ hg'
    · exact ⟨(hc' _ hf').1.symm, (hc' _ hf').2.symm⟩
    · exact hp hf' hg' hfg

lemma sum_remove (s : Fin n) (e : Tile n) (j : ℕ) (f : Family n → ℝ) :
    (∑ F ∈ packings s (j+1) with e ∈ F, f F) =
      ∑ F ∈ packings s j with allowed s e F, f (insert e F) := by
  refine sum_bij' (fun F _ => F.erase e) (fun F _ => insert e F) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨h, he⟩ := mem_filter.mp hF
    exact mem_filter.mpr (remove h he)
  · intro F hF
    obtain ⟨h, he⟩ := mem_filter.mp hF
    exact mem_filter.mpr ⟨add_tile h he, mem_insert_self _ _⟩
  · exact fun F hF => insert_erase (mem_filter.mp hF).2
  · exact fun F hF => erase_insert (allowed_new (mem_filter.mp hF).2)
  · intro F hF
    rw [insert_erase (mem_filter.mp hF).2]

/-- Test that all vertices in the argument lie in the prescribed set. -/
def observe (T : VSet n) (w : ℝ) (S : VSet n) : ℝ := if S ⊆ T then w else 0

def A (x : Fin n) (f : VSet n → ℝ) (S : VSet n) : ℝ :=
  f (S.erase x) - f (insert x S)

def L (x : Fin n) (f : VSet n → ℝ) (S : VSet n) : ℝ := A x f S - f S

lemma L_out {x : Fin n} {S : VSet n} (hx : x ∉ S) (f : VSet n → ℝ) :
    L x f S = -f (insert x S) := by
  rw [L, A, erase_eq_of_notMem hx]
  ring

lemma L_in {x : Fin n} {S : VSet n} (hx : x ∈ S) (f : VSet n → ℝ) :
    L x f S = f (S.erase x) - 2 * f S := by
  rw [L, A, insert_eq_of_mem hx]
  ring

lemma erase_subset_insert (x : Fin n) (S T : VSet n) :
    S.erase x ⊆ T ↔ S ⊆ insert x T := by
  constructor
  · intro h y hy
    by_cases hxy : y = x
    · exact mem_insert.mpr (.inl hxy)
    · exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨hxy,hy⟩)))
  · intro h y hy
    exact (mem_insert.mp (h (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1

lemma A_observe (x : Fin n) (T : VSet n) (w : ℝ) :
    A x (observe T w) = observe (insert x T) (if x ∈ T then 0 else w) := by
  funext S
  unfold A observe
  simp only [erase_subset_insert, insert_subset_iff]
  by_cases hx : x ∈ T
  · simp [hx, insert_eq_of_mem hx]
  · simp [hx]

def W (s : Fin n) (χ : Coloring n) (F : Family n) : ℝ := ∏ e ∈ F, wt s χ e

def X (s : Fin n) (χ : Coloring n) (j : ℕ) (S : VSet n) : ℝ :=
  ∑ F ∈ packings s j, observe (vertices F) (W s χ F) S

def Y (s : Fin n) (χ : Coloring n) (j : ℕ) (c : Fin n) (S : VSet n) : ℝ :=
  ∑ F ∈ packings s j, if c ∈ colours F then observe (vertices F) (W s χ F) S else 0

def Z (s : Fin n) (χ : Coloring n) (j : ℕ) (c : Fin n) (S : VSet n) : ℝ :=
  X s χ j S - Y s χ j c S

lemma Z_sum (s : Fin n) (χ : Coloring n) (j : ℕ) (c : Fin n) (S : VSet n) :
    Z s χ j c S = ∑ F ∈ packings s j,
      observe (vertices F) (if c ∈ colours F then 0 else W s χ F) S := by
  rw [Z, X, Y, ← sum_sub_distrib]
  refine sum_congr rfl fun F _ => ?_
  by_cases hc : c ∈ colours F <;> simp [hc, observe]

lemma AA_sum (s : Fin n) (χ : Coloring n) (j : ℕ) (c u v : Fin n) (S : VSet n) :
    A u (A v (Z s χ j c)) S =
      ∑ F ∈ packings s j, A u (A v
        (observe (vertices F) (if c ∈ colours F then 0 else W s χ F))) S := by
  simp only [A, Z_sum, sum_sub_distrib]

lemma vertices_insert (e : Tile n) (F : Family n) :
    vertices (insert e F) = insert e.1 (insert e.2.1 (vertices F)) := by
  simp [vertices, biUnion_insert, ends]

lemma AA_symm (s : Fin n) (χ : Coloring n) (j : ℕ) (c u v : Fin n) (S : VSet n) :
    A u (A v (Z s χ j c)) S = A v (A u (Z s χ j c)) S := by
  by_cases huv : u = v
  · rw [huv]
  rw [AA_sum, AA_sum]
  refine sum_congr rfl fun F _ => ?_
  simp only [A_observe, mem_insert, huv, Ne.symm huv, false_or, insert_comm u v]
  split_ifs <;> rfl

lemma sum_fixed (s : Fin n) (χ : Coloring n) (j : ℕ) (S : VSet n) (u v c : Fin n) :
    (∑ F ∈ packings s (j+1) with (u,v,c) ∈ F, observe (vertices F) (W s χ F) S) =
      if u < v then t s χ u v c * A u (A v (Z s χ j c)) S else 0 := by
  rw [sum_remove, sum_filter, AA_sum]
  by_cases huv : u < v
  · rw [if_pos huv, mul_sum]
    refine sum_congr rfl fun F _ => ?_
    by_cases ha : allowed s (u,v,c) F
    · have hp := allowed_new ha
      obtain ⟨_, hs, hu, hv, hc⟩ := ha
      change c ≠ s at hs
      change u ∉ vertices F at hu
      change v ∉ vertices F at hv
      change c ∉ colours F at hc
      rw [if_pos (show allowed s (u,v,c) F from ⟨huv,hs,hu,hv,hc⟩), vertices_insert,
        W, prod_insert hp]
      simp only [A_observe, mem_insert, huv.ne, hu, hv, hc, or_self, if_false, W, wt]
      simp only [observe, mul_ite, mul_zero]
    · rw [if_neg ha]
      simp only [allowed, huv, true_and] at ha
      simp only [A_observe, mem_insert, huv.ne, false_or]
      by_cases hs : c = s
      · simp [hs]
      by_cases hu : u ∈ vertices F
      · simp [hu, observe]
      by_cases hv : v ∈ vertices F
      · simp [hv, observe]
      by_cases hc : c ∈ colours F
      · simp [hc, observe]
      exact False.elim (ha ⟨hs,hu,hv,hc⟩)
  · simp [allowed, huv]

end

end RainbowMatchings.Local
