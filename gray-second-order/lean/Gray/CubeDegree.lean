module

public import Gray.Reflection
public import Gray.DegreeCounts

/-!
# Subgraphs of the cube coded by local states
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V adj_flip adj_iff_flip flip_inj_left flip_ne)
open RuskeySavage.Win (val neighbors mem_neighbors)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

open Reflection

variable {d : ℕ} {i j : Fin d} {u v : V d} {G H : SimpleGraph (V d)}

def dirs (G : SimpleGraph (V d)) (v : V d) :=
  univ.filter (fun i => G.Adj v (RuskeySavage.flip i v))

lemma mem_dirs : i ∈ dirs G v ↔ G.Adj v (RuskeySavage.flip i v) := by
  simp [dirs]

lemma mem_dirs_flip : i ∈ dirs G (RuskeySavage.flip i v) ↔ i ∈ dirs G v := by
  rw [mem_dirs,mem_dirs,RuskeySavage.flip_flip,adj_comm]

lemma dirs_adj (hg : G ≤ Q d) :
    G.Adj u v ↔ ∃ i ∈ dirs G u, v = RuskeySavage.flip i u := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := adj_iff_flip.mp (hg h)
    exact ⟨i,mem_dirs.mpr h,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact mem_dirs.mp hi

lemma dirs_card (hg : G ≤ Q d) (v : V d) : (dirs G v).card = val G v := by
  apply card_bij (fun i _ => RuskeySavage.flip i v)
  · exact fun _ h => mem_neighbors.mpr (mem_dirs.mp h)
  · exact fun _ _ _ _ h => flip_inj_left h
  · intro u hu
    obtain ⟨i,hi,he⟩ := (dirs_adj hg).mp (mem_neighbors.mp hu)
    exact ⟨_,hi,he.symm⟩

lemma dirs_determine (hg : G ≤ Q d) (hh : H ≤ Q d) (he : dirs G = dirs H) : G = H := by
  ext u v
  rw [dirs_adj hg,dirs_adj hh,he]

def bit (i : Fin d) (s : Finset (Fin d)) := decide (i ∈ s)

abbrev Compatible (σ : V d → Finset (Fin d)) :=
  Valid (A := fun _ => Bool) bit σ

lemma compat_iff {σ : V d → Finset (Fin d)} : Compatible σ ↔
    ∀ x i, i ∈ σ x ↔ i ∈ σ (RuskeySavage.flip i x) := by
  simp [Compatible,Valid,bit]

lemma dirs_valid (G : SimpleGraph (V d)) : Compatible (dirs G) :=
  compat_iff.mpr fun _ _ => mem_dirs_flip.symm

def realize (σ : V d → Finset (Fin d)) (h : Compatible σ) : SimpleGraph (V d) where
  Adj u v := ∃ i ∈ σ u, v = RuskeySavage.flip i u
  symm := by
    constructor
    rintro u v ⟨i,hi,rfl⟩
    exact ⟨_,(compat_iff.mp h _ _).mp hi,(RuskeySavage.flip_flip _ _).symm⟩
  loopless := by
    constructor
    rintro u ⟨i,_,he⟩
    exact flip_ne _ _ he.symm

lemma realize_dirs {σ : V d → Finset (Fin d)} (h : Compatible σ) : dirs (realize σ h) = σ := by
  funext v
  ext i
  rw [mem_dirs]
  constructor
  · rintro ⟨j,hj,he⟩
    rwa [flip_inj_left he]
  · exact fun hi => ⟨_,hi,rfl⟩

lemma realize_le {σ : V d → Finset (Fin d)} (h : Compatible σ) (hs : ∀ v, σ v ⊆ dirs G v) :
    realize σ h ≤ G := by
  rintro u v ⟨i,hi,rfl⟩
  exact mem_dirs.mp (hs _ hi)

def rule (D : Finset (Fin d)) (w : ℕ → ℝ) (s : Finset (Fin d)) :=
  if s ⊆ D then w s.card else 0

def localRule (G : SimpleGraph (V d)) (w : V d → ℕ → ℝ) :=
  fun v => rule (dirs G v) (w v)

lemma local_nonneg {w : V d → ℕ → ℝ} (hw : ∀ v n, 0 ≤ w v n) :
    ∀ v s, 0 ≤ localRule G w v s := by
  intro v s
  unfold localRule rule
  split
  · exact hw _ _
  · exact le_rfl

theorem mass_local (hg : G ≤ Q d) (w : V d → ℕ → ℝ) :
    mass G w = Z (A := fun _ => Bool) bit (localRule G w) := by
  let S := (univ : Finset (V d → Finset (Fin d))).filter
    (fun σ => Compatible σ ∧ ∀ v, σ v ⊆ dirs G v)
  have he : Z (A := fun _ => Bool) bit (localRule G w) =
      ∑ σ ∈ S, ∏ v, w v (σ v).card := by
    unfold Z S
    rw [sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    simp only [weight,localRule,rule,prod_ite_zero,mem_univ,forall_const,Compatible,ite_and]
  rw [he]
  refine sum_bij (fun J _ => dirs J.val) ?_ ?_ ?_ ?_
  · intro J _
    refine mem_filter.mpr ⟨mem_univ _,dirs_valid _,fun v i hi => ?_⟩
    exact mem_dirs.mpr (J.property (mem_dirs.mp hi))
  · intro J _ K _ h
    exact Subtype.ext (dirs_determine (J.property.trans hg) (K.property.trans hg) h)
  · intro σ h
    obtain ⟨_,hv,hs⟩ := mem_filter.mp h
    exact ⟨⟨realize σ hv,realize_le hv hs⟩,mem_univ _,realize_dirs hv⟩
  · intro J _
    exact prod_congr rfl fun v _ => congrArg (w v) (dirs_card (J.property.trans hg) v).symm

def cubeOn (D : Finset (Fin d)) : SimpleGraph (V d) :=
  realize (fun _ => D) (compat_iff.mpr fun _ _ => Iff.rfl)

lemma cubeOn_sub (D : Finset (Fin d)) : cubeOn D ≤ Q d := by
  rintro u v ⟨i,_,rfl⟩
  exact adj_flip _ _

lemma dirs_cubeOn (D : Finset (Fin d)) (x : V d) : dirs (cubeOn D) x = D :=
  congrFun (realize_dirs _) x

lemma uniform (D : Finset (Fin d)) (w : ℕ → ℝ) :
    mass (cubeOn D) (fun _ => w) = Z (A := fun _ => Bool) bit (fun _ => rule D w) := by
  rw [mass_local (cubeOn_sub D)]
  have he : localRule (cubeOn D) (fun _ => w) = fun _ => rule D w :=
    funext fun v => congrArg (fun S => rule S w) (dirs_cubeOn D v)
  rw [he]

theorem power_cube (hg : G ≤ Q d) {w : V d → ℕ → ℝ} (hw : ∀ v n, 0 ≤ w v n) :
    mass G w ^ (2^d : ℕ) ≤ ∏ v, mass (cubeOn (dirs G v)) (fun _ => w v) := by
  rw [mass_local hg]
  refine (power_bound _ _ (local_nonneg (G := G) hw)).trans_eq ?_
  exact prod_congr rfl fun v _ => (uniform _ _).symm

end Gray3.DegreeModel
