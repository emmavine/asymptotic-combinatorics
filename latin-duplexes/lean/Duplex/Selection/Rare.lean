module

public import Duplex.Selection.Frame

@[expose] public section

/-!
# The first set of centres in the free case

An option of a letter `v` is a cell of its star with two other principal letters. Two options have the same charge if every exact phase
has the same sum at their other letters. An option is rare if few options have its charge. If some letter has many rare options, its
star is removed, and the centres are the cells whose letters of the two other types are in rare options.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n}

/-- The cells of `v` with two other principal letters. -/
def options (K : Core L) (v : Letter n) : Finset (Cell n) := {e | v ∈ latin L e ∧ ∀ w ∈ latin L e, w ≠ v → w ∈ K.act}

/-- Two cells of `v` have the same charge: all the exact phases have the same sum at their letters other than `v`. -/
def SameCharge (K : Core L) (v : Letter n) (e e' : Cell n) : Prop :=
  ∀ θ : Phase n, (∀ c ∈ K.H, cellSum (latin L) θ c = 0) → ∑ w ∈ (latin L e).erase v, θ w = ∑ w ∈ (latin L e').erase v, θ w

open Classical in
/-- The options whose charge is the one of at most `n ^ 0.40` options. -/
def rare (K : Core L) (v : Letter n) : Finset (Cell n) :=
  {e ∈ options K v | (#{e' ∈ options K v | SameCharge K v e e'} : ℝ) ≤ n ^ᵣ 0.40}

open Classical in
/-- The cells of the core without `v` whose two letters of the other types are in rare options of `v`. -/
def pairs (K : Core L) (v : Letter n) : Finset (Cell n) :=
  {f ∈ K.H | v ∉ latin L f ∧ ∀ x ∈ latin L f, x.1 ≠ v.1 → ∃ e ∈ rare K v, x ∈ latin L e}

variable {K : Core L}

theorem rare_sub (v : Letter n) : rare K v ⊆ options K v := by
  classical
  exact filter_subset _ _

theorem mem_pairs {v : Letter n} {f : Cell n} : f ∈ pairs K v ↔
    f ∈ K.H ∧ v ∉ latin L f ∧ ∀ x ∈ latin L f, x.1 ≠ v.1 → ∃ e ∈ rare K v, x ∈ latin L e := by
  classical
  exact mem_filter

/-- The pairs of letters in rare options. -/
theorem pairs_count (hL : Duplex.IsLatin L) (hK : K.hot = K.act) (v : Letter n) : #(rare K v) * #(rare K v) ≤
    #(pairs K v) + (#{e | ¬ Disjoint (latin L e) K.hot ∧ e ∉ K.H} + n) := by
  classical
  obtain ⟨j, k, hj, hk, hjk, hall⟩ : ∃ j k : Fin 3, j ≠ v.1 ∧ k ≠ v.1 ∧ j ≠ k ∧ ∀ t, t ≠ v.1 → t = j ∨ t = k := by
    generalize v.1 = i
    revert i
    decide
  have hR : ∀ e ∈ rare K v, v ∈ latin L e ∧ ∀ w ∈ latin L e, w ≠ v → w ∈ K.act := fun e he => (mem_filter.mp (rare_sub v he)).2
  have hinj (t : Fin 3) (ht : t ≠ v.1) : Set.InjOn (label L t) (rare K v) := fun e he e' he' h => by
    refine linear hL (v := v) (w := (t, label L t e)) (fun h1 => ht (by rw [h1])) (hR e he).1 (label_mem t e) (hR e' he').1 ?_
    rw [h]
    exact label_mem t e'
  let A (t : Fin 3) : Finset (Fin n) := (rare K v).image (label L t)
  have hA (t : Fin 3) (ht : t ≠ v.1) : #(A t) = #(rare K v) := card_image_of_injOn (hinj t ht)
  let W : Finset (Cell n) := {f | label L j f ∈ A j ∧ label L k f ∈ A k}
  have h1 : #(A j) * #(A k) = #W := by
    rw [← card_product]
    have hb := (proper hL).labels j k hjk
    refine (card_bij (fun f _ => (label L j f, label L k f)) (fun f hf => ?_) (fun f _ f' _ h => hb.1 h) fun y hy => ?_).symm
    · obtain ⟨-, h2, h3⟩ := mem_filter.mp hf
      exact mem_product.mpr ⟨h2, h3⟩
    · obtain ⟨f, hf⟩ := hb.2 y
      have hf' : (label L j f, label L k f) = y := hf
      obtain ⟨h2, h3⟩ := mem_product.mp hy
      refine ⟨f, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hf'⟩
      · rw [← hf'] at h2
        exact h2
      · rw [← hf'] at h3
        exact h3
  have h2 : W ⊆ pairs K v ∪ (({e | ¬ Disjoint (latin L e) K.hot ∧ e ∉ K.H} : Finset (Cell n)) ∪ ({e | v ∈ latin L e} : Finset (Cell n))) := by
    intro f hf
    obtain ⟨-, h3, h4⟩ := mem_filter.mp hf
    obtain ⟨e, h5, h6⟩ := mem_image.mp h3
    obtain ⟨e', h7, h8⟩ := mem_image.mp h4
    have h9 : ((j, label L j f) : Letter n) ∈ latin L e := by rw [← h6]; exact label_mem j e
    have h10 : ((k, label L k f) : Letter n) ∈ latin L e' := by rw [← h8]; exact label_mem k e'
    by_cases h11 : v ∈ latin L f
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h11⟩))
    by_cases h12 : f ∈ K.H
    · refine mem_union_left _ (mem_pairs.mpr ⟨h12, h11, fun x hx ht => ?_⟩)
      have h13 : x = (x.1, label L x.1 f) := Prod.ext rfl (mem_label.mp hx).symm
      rcases hall x.1 ht with h14 | h14
      · exact ⟨e, h5, by rw [h13, h14]; exact h9⟩
      · exact ⟨e', h7, by rw [h13, h14]; exact h10⟩
    · refine mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_, h12⟩))
      refine not_disjoint_iff.mpr ⟨_, label_mem j f, hK ▸ (hR e h5).2 _ h9 fun h => hj (congrArg Prod.fst h)⟩
  calc _ = #W := by rw [← h1, hA j hj, hA k hk]
    _ ≤ _ := (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_star hL v).le _)) _))

/-- **Many centres** if a letter has many rare options. -/
theorem pairs_large {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} (H : Setting K E η Q J h) (hK : K.hot = K.act) {v : Letter n}
    (hv : n ^ᵣ (1 - E.p / 20) ≤ #(rare K v)) : n ^ᵣ (2 - E.p) ≤ #(pairs K v) := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have h1 : (#(rare K v) : ℝ) * #(rare K v) ≤ #(pairs K v) + (#{e | ¬ Disjoint (latin L e) K.hot ∧ e ∉ K.H} + n) := by
    exact_mod_cast pairs_count H.square hK v
  have h2 : n ^ᵣ (2 - E.p / 10) ≤ (#(rare K v) : ℝ) * #(rare K v) := hL.ge_mul hv hv (by linarith)
  have h3 : (#{e | ¬ Disjoint (latin L e) K.hot ∧ e ∉ K.H} : ℝ) ≤ n ^ᵣ (2 - E.σ + η) := by
    refine H.valid.isHot.lost.trans ?_
    have h4 := hL.npow 2
    push_cast at h4
    rw [h4, mul_assoc, hL.mul]
    exact hL.absorb (by linarith [H.Q_large]) (by linarith)
  have h4 := hL.le_add (c := 2 - E.p / 2) h3 hL.self.le (by expo E) (by expo E)
  have h5 := hL.ge_sub (c := 2 - E.p) h2 h4 (by linarith) (by linarith)
  linarith

end

end Duplex.Selection
