module

public import RuskeySavage.Merging.Squares.LandmarkSet
public import RuskeySavage.Merging.Squares.PieceWalk

@[expose] public section

/-!
# Visits close to a target and other local bounds

The squares are `allSq qA qZ qM`. A walk of `s < J₁` steps from a touched piece never ends in the set `A` of the
retained indices of the first list, for reasons of level: near such a square the touched pieces are those of the
square and the first steps of the only demand that leaves it. The same holds for `Z` and the reversed walk.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι Δ : Type} [Fintype ι] [DecidableEq ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ} {l : ℕ}

lemma cast_ne {k m : ℕ} (h1 : 1 ≤ m) (h2 : m < k) : (m : ZMod k) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h1 h) (by omega)

lemma lev_src {q : SkelSquare ι} (h : IsCand Lk inn out lev q) (b : Bool) :
    lev (src q b) = lev q.s₁ := by
  cases b
  · rfl
  · exact h.lev_s

lemma lev_tgt {q : SkelSquare ι} (h : IsCand Lk inn out lev q) (b : Bool) :
    lev (tgt q b) = lev q.s₁ + 1 := by
  cases b
  · exact h.lev_t₁
  · exact h.lev_t₂

variable {na nz N : ℕ} {qA : Fin na → SkelSquare ι} {qZ : Fin nz → SkelSquare ι}
  {qM : Fin N → SkelSquare ι} {stL glL : Δ → (Fin na ⊕ Fin nz ⊕ Fin N) × Bool} {path : Δ → List ι}

/-- What is used of the system in the estimates of access. -/
structure Local (inn out : ι → Place n) (H J₁ J₂ k : ℕ) (qA : Fin na → SkelSquare ι)
    (qZ : Fin nz → SkelSquare ι) (qM : Fin N → SkelSquare ι)
    (stL glL : Δ → (Fin na ⊕ Fin nz ⊕ Fin N) × Bool) (path : Δ → List ι) (D A Z : Finset ι) : Prop where
  far : ∀ j j', j ≠ j' → ∀ x ∈ (allSq qA qZ qM j).pieces, ∀ y ∈ (allSq qA qZ qM j').pieces,
    ¬ Near inn out H x y
  J_le : 2 * J₁ ≤ H
  k_gt : J₁ + J₂ + 2 < k
  mem_A : ∀ z ∈ A, ∃ j, z = (qA j).s₁
  mem_Z : ∀ z ∈ Z, ∃ j, z = (qZ j).t₁
  mem_D : ∀ x ∈ D, (∃ j, x ∈ (allSq qA qZ qM j).pieces) ∨ ∃ i, x ∈ path i
  prox : ∀ (i : Δ) (m : ℕ) (x : ι), (path i)[m]? = some x → ∀ j,
    (∃ z ∈ (allSq qA qZ qM j).pieces, Near inn out J₁ x z) → x ∉ (allSq qA qZ qM j).pieces →
      (stP (allSq qA qZ qM) stL i ∈ (allSq qA qZ qM j).pieces ∧ m < J₂) ∨
        (glP (allSq qA qZ qM) glL i ∈ (allSq qA qZ qM j).pieces ∧ (path i).length ≤ m + J₂)
  noA : ∀ i j, (glL i).1 ≠ Sum.inl j
  noZ : ∀ i j, (stL i).1 ≠ Sum.inr (Sum.inl j)

variable {H J₁ J₂ : ℕ} {D A Z : Finset ι}

section

variable (hD : LevelData a B C k M o P Lk inn out lev W l)
  (hS : SysOK Lk inn out lev W (allSq qA qZ qM) stL glL path)
  (hL : Local inn out H J₁ J₂ k qA qZ qM stL glL path D A Z)
include hD hS hL

/-- A touched piece near a square `j`: on the square, or among the first steps of a demand from this square. -/
lemma near_cases {j : Fin na ⊕ Fin nz ⊕ Fin N} {v z : ι} (hv : v ∈ D)
    (hz : z ∈ (allSq qA qZ qM j).pieces) (hn : Near inn out J₁ v z) :
    v ∈ (allSq qA qZ qM j).pieces ∨
      ∃ i m, (path i)[m]? = some v ∧ (((stL i).1 = j ∧ m < J₂) ∨
        ((glL i).1 = j ∧ (path i).length ≤ m + J₂)) := by
  by_cases h0 : v ∈ (allSq qA qZ qM j).pieces
  · exact Or.inl h0
  right
  rcases hL.mem_D v hv with ⟨j', h1⟩ | ⟨i, h1⟩
  · exfalso
    have hj : j' ≠ j := by rintro rfl; exact h0 h1
    exact hL.far j' j hj v h1 z hz (near_mono (by have := hL.J_le; omega) hn)
  · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 h1
    refine ⟨i, m, hm, ?_⟩
    rcases hL.prox i m v hm j ⟨z, hz, hn⟩ h0 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨hS.same_sq (tgt_mem _ _) h2, h3⟩
    · exact Or.inr ⟨hS.same_sq (src_mem _ _) h2, h3⟩

theorem close_A (s : ℕ) (h1 : 1 ≤ s) (h2 : s < J₁) (v : ι) (hv : v ∈ D) :
    iterP (passM inn out W) s (indS A) v = 0 := by
  by_contra h0
  obtain ⟨z, hz, hn, hlev⟩ := walk_fwd hD h0
  obtain ⟨j, rfl⟩ := hL.mem_A z hz
  have hc := hS.cand (Sum.inl j)
  have hk := hL.k_gt
  have hzm : (qA j).s₁ ∈ (allSq qA qZ qM (Sum.inl j)).pieces := src_mem (qA j) false
  rcases near_cases hD hS hL hv hzm (near_mono h2.le hn) with h3 | ⟨i, m, hm, ⟨h3, h4⟩ | ⟨h3, -⟩⟩
  · rcases mem_pieces h3 with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [lev_src hc b] at hlev
      exact cast_ne h1 (by omega : s < k) (by
        have : lev (qA j).s₁ = lev (qA j).s₁ + s := hlev
        simpa using this.symm)
    · rw [lev_tgt hc b] at hlev
      refine cast_ne (m := s + 1) (by omega) (by omega : s + 1 < k) ?_
      have : lev (qA j).s₁ = lev (qA j).s₁ + 1 + s := hlev
      push_cast
      linear_combination -this
  · have h5 := hS.lev_path (fun x y h => pass_ne hD h) i m v hm
    have h6 : lev (stP (allSq qA qZ qM) stL i) = lev (qA j).s₁ + 1 := by
      unfold stP; rw [h3]; exact lev_tgt hc _
    rw [h5, h6] at hlev
    refine cast_ne (m := s + m + 1) (by omega) (by omega : s + m + 1 < k) ?_
    push_cast
    linear_combination -hlev
  · exact hL.noA i j h3

theorem close_Z (s : ℕ) (h1 : 1 ≤ s) (h2 : s < J₁) (v : ι) (hv : v ∈ D) :
    iterP (fun x y => passM inn out W y x) s (indS Z) v = 0 := by
  by_contra h0
  obtain ⟨z, hz, hn, hlev⟩ := walk_bwd hD h0
  obtain ⟨j, rfl⟩ := hL.mem_Z z hz
  have hc := hS.cand (Sum.inr (Sum.inl j))
  have hk := hL.k_gt
  have hzm : (qZ j).t₁ ∈ (allSq qA qZ qM (Sum.inr (Sum.inl j))).pieces := tgt_mem (qZ j) false
  have hz1 : lev (qZ j).t₁ = lev (qZ j).s₁ + 1 := hc.lev_t₁
  rcases near_cases hD hS hL hv hzm (near_mono h2.le hn) with h3 | ⟨i, m, hm, ⟨h3, -⟩ | ⟨h3, h4⟩⟩
  · rcases mem_pieces h3 with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [lev_src hc b, hz1] at hlev
      refine cast_ne (m := s + 1) (by omega) (by omega : s + 1 < k) ?_
      have : lev (qZ j).s₁ = lev (qZ j).s₁ + 1 + s := hlev
      push_cast
      linear_combination -this
    · rw [lev_tgt hc b, hz1] at hlev
      refine cast_ne h1 (by omega : s < k) ?_
      have : lev (qZ j).s₁ + 1 = lev (qZ j).s₁ + 1 + s := hlev
      linear_combination -this
  · exact hL.noZ i j h3
  · have h5 := hS.lev_path (fun x y h => pass_ne hD h) i m v hm
    have h6 : lev (glP (allSq qA qZ qM) glL i) = lev (qZ j).s₁ := by
      unfold glP; rw [h3]; exact lev_src hc _
    have h7 := hS.lev_path (fun x y h => pass_ne hD h) i _ _ (hS.gl_idx i)
    obtain ⟨h8, -⟩ := List.getElem?_eq_some_iff.1 hm
    obtain ⟨r, hr⟩ : ∃ r, (path i).length - 1 = m + r := ⟨(path i).length - 1 - m, by omega⟩
    rw [hr] at h7
    refine cast_ne (m := s + r + 1) (by omega) (by omega : s + r + 1 < k) ?_
    rw [h6] at h7
    rw [hz1, h5] at hlev
    push_cast at h7 ⊢
    linear_combination -hlev - h7

/-- `A` meets each square in at most one piece near a given piece. -/
lemma uniq_A {x z z' : ι} (hz : z ∈ A) (hz' : z' ∈ A) (h1 : Near inn out J₁ x z)
    (h2 : Near inn out J₁ x z') : z = z' := by
  obtain ⟨j, rfl⟩ := hL.mem_A z hz
  obtain ⟨j', rfl⟩ := hL.mem_A z' hz'
  by_cases h : j = j'
  · rw [h]
  · exact absurd (near_mono (by have := hL.J_le; omega) (near_trans (near_symm h1) h2))
      (hL.far (Sum.inl j) (Sum.inl j') (by simpa using h) _ (src_mem (qA j) false) _
        (src_mem (qA j') false))

lemma uniq_Z {x z z' : ι} (hz : z ∈ Z) (hz' : z' ∈ Z) (h1 : Near inn out J₁ x z)
    (h2 : Near inn out J₁ x z') : z = z' := by
  obtain ⟨j, rfl⟩ := hL.mem_Z z hz
  obtain ⟨j', rfl⟩ := hL.mem_Z z' hz'
  by_cases h : j = j'
  · rw [h]
  · exact absurd (near_mono (by have := hL.J_le; omega) (near_trans (near_symm h1) h2))
      (hL.far (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) (by simpa using h) _ (tgt_mem (qZ j) false) _
        (tgt_mem (qZ j') false))

end

/-- If at most one element of `A` is reachable, the mass of `A` is at most one entry. -/
lemma one_target {U : ι → ι → ℝ} (hU : ∀ x y, 0 ≤ U x y) {A : Finset ι} {j : ℕ} {x : ι} {e : ℝ}
    (he : 0 ≤ e) (h1 : ∀ y, iterP U j (indS {y}) x ≤ e)
    (h2 : ∀ z ∈ A, ∀ z' ∈ A, iterP U j (indS {z}) x ≠ 0 → iterP U j (indS {z'}) x ≠ 0 → z = z') :
    iterP U j (indS A) x ≤ e := by
  have h3 : iterP U j (indS A) x = ∑ z ∈ A, iterP U j (indS {z}) x := by
    have h4 : ∀ (S : Finset ι) (j : ℕ) (x : ι),
        iterP U j (indS S) x = ∑ z ∈ S, iterP U j (indS {z}) x := by
      intro S j
      induction j with
      | zero =>
        intro x
        show indS S x = ∑ z ∈ S, indS {z} x
        unfold indS
        simp only [mem_singleton]
        rw [sum_ite_eq]
      | succ j ih =>
        intro x
        show ∑ u, U x u * iterP U j (indS S) u = ∑ z ∈ S, ∑ u, U x u * iterP U j (indS {z}) u
        rw [sum_comm]
        exact sum_congr rfl fun u _ => by rw [ih u, mul_sum]
    exact h4 A j x
  rw [h3]
  by_cases h : ∃ z ∈ A, iterP U j (indS {z}) x ≠ 0
  · obtain ⟨z, hz, hz0⟩ := h
    rw [sum_eq_single_of_mem z hz fun z' hz' hne => by
      by_contra h0; exact hne (h2 z' hz' z hz h0 hz0)]
    exact h1 z
  · push Not at h
    rw [sum_eq_zero h]; exact he

/-- One step into `D`. -/
lemma one_step {U : ι → ι → ℝ} {D : Finset ι} {x : ι} {m : ℝ} {c : ℕ} (hm : 0 ≤ m)
    (h1 : ∀ y, U x y ≤ m) (h2 : ∀ T ⊆ D, (∀ y ∈ T, U x y ≠ 0) → T.card ≤ c) :
    iterP U 1 (indS D) x ≤ c * m := by
  classical
  show ∑ y, U x y * indS D y ≤ _
  have h3 : ∑ y, U x y * indS D y = ∑ y ∈ D.filter fun y => U x y ≠ 0, U x y := by
    unfold indS
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_filter_ne_zero]
  rw [h3]
  refine (sum_le_card_nsmul _ _ _ fun y _ => h1 y).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hm
  exact_mod_cast h2 _ (filter_subset _ _) fun y hy => (mem_filter.1 hy).2

end Combined.Skel
