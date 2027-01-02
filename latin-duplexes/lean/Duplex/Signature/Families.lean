module

public import Duplex.Signature.Three

@[expose] public section

/-!
# The signatures of the cells of an earlier domain are in few boxes

The three maps of an earlier layer are almost constant on three families of signatures: those of the cells without removed letter, those
of the cells with one given removed letter, and the differences of the signatures of two cells with a common letter. Hence each
family meets at most `n ^ (1 - 3 s + 300 b)` boxes.
-/

namespace Duplex.Signature
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Patch Scales

noncomputable section

variable {n : ℕ} {E : Exps} {η Q c v : ℝ} {J : ℕ} {s s' : ℝ} {W' : Layer n E η Q c v J s'} {W : Layer n E η Q c v J s} {b : Basis W}

namespace Three

variable (T : Three W' b)

/-- The value at the origin of a box. -/
theorem map_origin {k : ℕ} (hs : s' ≤ E.s k) (l : Fin 3) (g : b.G) :
    ‖T.map l (origin (b.steps k) (boxOf (b.steps k) g)) - T.map l g‖ ≤ n ^ᵣ (E.γ - s' + 4 * η) := by
  have hL := W.stage.large
  have hη := W.stage.margin
  obtain ⟨h1, h2⟩ := sub_origin (b.steps k) g
  rw [norm_sub_rev, ← map_sub, map, Basis.chr_apply, h1, AddMonoidHom.zero_apply, zero_add]
  have h3 (j : Fin b.d) : ‖T.h l j • (g - origin (b.steps k) (boxOf (b.steps k) g)).2 j‖ ≤ 3 * n ^ᵣ (1 + E.γ) * err E n k := by
    have h4 := Basis.err_pos W k
    calc _ ≤ |(T.h l j : ℝ)| * (b.t j * err E n k) := by
          refine (norm_zsmul_le _ _).trans ?_
          rw [Int.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((h2 j).trans (b.one_div_steps k j)) (abs_nonneg _)
      _ = |(T.h l j : ℝ)| * b.t j * err E n k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (T.freq l j) h4.le
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => h3 j).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 : (b.d : ℝ) ≤ 2 := by exact_mod_cast b.d_le
  have h6 : n ^ᵣ (1 + E.γ) * err E n k = n ^ᵣ (E.γ - E.s k - 100 * E.b) := by
    rw [err, hL.mul]
    congr 1
    ring
  have h7 := hL.absorb (C := 6) (a := E.γ - E.s k - 100 * E.b) (b := E.γ - s' + 4 * η) (by linarith [W.stage.Q_large])
    (by have := hL.eta; expo E)
  have h8 := hL.pos (E.γ - E.s k - 100 * E.b)
  rw [mul_assoc, h6]
  nlinarith

/-- **The count**, for every set of boxes which contain points with almost constant values. -/
theorem count {k : ℕ} (hs₀ : E.s₀ ≤ s') (hs : s' ≤ E.s k) (hk : E.s k ≤ s) (hX : (#(W.F.act ∪ W.F.sup)ᶜ : ℝ) ≤ n / 10 ^ 5)
    (A : Finset (b.Box k)) (u : Fin 3 → UnitAddCircle)
    (hA : ∀ β ∈ A, ∃ g : b.G, boxOf (b.steps k) g = β ∧ ∀ l, ‖T.map l g - u l‖ ≤ (2 + 6 * boundP W.g) * small n E η s') :
    (#A : ℝ) ≤ n ^ᵣ (1 - 3 * s' + 300 * E.b) := by
  have hL := W.stage.large
  have hη := W.stage.margin
  have hη0 := hL.eta
  have hP := W.stage.valid.dense.boundP_pos
  have hQ := W.stage.Q_large
  have := Fintype.ofFinite (b.Box k)
  let r : ℝ := n ^ᵣ (E.γ - s' + 5 * η)
  have h1 : (3 : ℕ) * (reps n E s' * r) ≤ 1 / 6 := by
    have h2 : reps n E s' * r ≤ n ^ᵣ (-E.γ + 5 * η) :=
      hL.le_mul (Nat.floor_le (hL.pos _).le) le_rfl (hL.pos _).le (by linarith)
    have h3 : n ^ᵣ (-E.γ + 5 * η) ≤ (18 : ℝ)⁻¹ := hL.le_inv_const (by linarith) (by norm_num) (by expo E)
    push_cast
    linarith
  have h2 := card_near (fun l => (T.map l).comp (origin (b.steps k))) (fun m hm h0 => T.separate hs hX m hm h0) u h1
    (hL.pos _).le A fun β hβ l => by
      obtain ⟨g, rfl, hg⟩ := hA β hβ
      have h3 : (2 + 6 * boundP W.g) * small n E η s' ≤ n ^ᵣ (E.γ - s' + 4 * η) := by
        refine hL.absorb ?_ (by linarith)
        have := W.stage.const₃
        rcases le_total (boundP W.g) 1 with h1 | h1 <;> linarith
      have h4 := hL.le_add (T.map_origin hs l g) ((hg l).trans h3) (c := E.γ - s' + 5 * η) (by linarith) (by linarith)
      refine le_trans ?_ h4
      rw [AddMonoidHom.comp_apply]
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1
      abel
  have h3 := b.card_box hk
  rw [Nat.card_eq_fintype_card] at h3
  have h4 : n ^ᵣ (3 * s' - 6 * E.γ - 3 * η) ≤ (reps n E s' : ℝ) ^ 3 :=
    hL.ge_pow 3 (hL.ge_floor (c := s' - 2 * E.γ - η) le_rfl (by expo E) (by linarith)) (by push_cast; linarith)
  have h5 : (4 : ℝ) * Fintype.card (b.Box k) ≤ n ^ᵣ (1 + 200 * E.b + 4 * E.γ + 5 * η) :=
    hL.le_const_mul (by linarith) h3 (Nat.cast_nonneg _) (by linarith)
  have h6 : (#A : ℝ) * n ^ᵣ (3 * s' - 6 * E.γ - 3 * η) ≤ n ^ᵣ (1 + 200 * E.b + 4 * E.γ + 5 * η) :=
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans (h2.trans h5)
  rw [← le_div_iff₀ (hL.pos _), hL.div] at h6
  exact h6.trans (hL.mono (by expo E))

/-! ## The three families -/

/-- The sum of the signatures of two letters of a cell, if the third one is fixed. -/
theorem read_cell {e : Cell n} (he : e ∈ W'.F.C) {x : Letter n} (hx : x ∈ latin W'.F.L e)
    (ho : ∀ w ∈ latin W'.F.L e, w ≠ x → w ∈ W.F.act ∪ W.F.sup) (l : Fin 3) :
    ‖T.map l (∑ w ∈ (latin W'.F.L e).erase x, b.sig w) - (T.γ l x.1 - T.ψ l x)‖ ≤ (1 + 2 * boundP W.g) * small n E η s' := by
  have h1 : T.map l (∑ w ∈ (latin W'.F.L e).erase x, b.sig w) - (T.γ l x.1 - T.ψ l x) =
      (T.y l e : UnitAddCircle) - ∑ w ∈ (latin W'.F.L e).erase x, (T.ψ l w - T.map l (b.sig w) - T.γ l w.1) := by
    have h2 := cell_split (T.ψ l) hx
    have h3 := cell_split (fun w => T.γ l w.1) hx
    rw [cell_gauge (T.gauge l)] at h3
    rw [T.lift l e he, h2, map_sum]
    simp only [sum_sub_distrib]
    have h4 : ∑ w ∈ (latin W'.F.L e).erase x, T.γ l w.1 = -T.γ l x.1 := (neg_eq_of_add_eq_zero_right h3.symm).symm
    rw [h4]
    abel
  have h2 : ∑ w ∈ (latin W'.F.L e).erase x, ‖T.ψ l w - T.map l (b.sig w) - T.γ l w.1‖ ≤
      2 * (boundP W.g * small n E η s') := by
    refine (sum_le_sum fun w hw => T.read l w (ho w (mem_of_mem_erase hw) (ne_of_mem_erase hw))).trans_eq ?_
    rw [sum_const, card_erase_of_mem hx, three, nsmul_eq_mul]
    norm_num
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  have h3 := (norm_coe_le (T.y l e)).trans (T.le l e)
  linarith [(norm_sum_le ((latin W'.F.L e).erase x) fun w => T.ψ l w - T.map l (b.sig w) - T.γ l w.1).trans h2]

/-- Cells without removed letter. -/
theorem read_all {e : Cell n} (he : e ∈ W'.F.C) (ho : latin W'.F.L e ⊆ W.F.act ∪ W.F.sup) (l : Fin 3) :
    ‖T.map l (∑ w ∈ latin W'.F.L e, b.sig w) - 0‖ ≤ (2 + 6 * boundP W.g) * small n E η s' := by
  have hM := small_pos W s'
  have hP := mul_pos W.stage.valid.dense.boundP_pos hM
  have hx : ((0 : Fin 3), label W'.F.L 0 e) ∈ latin W'.F.L e := label_mem 0 e
  have h1 := T.read_cell he hx (fun w hw _ => ho hw) l
  have h2 := T.read l _ (ho hx)
  have h3 := norm_sub_le (T.map l (∑ w ∈ (latin W'.F.L e).erase ((0 : Fin 3), label W'.F.L 0 e), b.sig w) -
    (T.γ l 0 - T.ψ l (0, label W'.F.L 0 e))) (T.ψ l (0, label W'.F.L 0 e) - T.map l (b.sig (0, label W'.F.L 0 e)) - T.γ l 0)
  rw [← add_sum_erase _ _ hx, map_add, sub_zero]
  refine le_trans (le_of_eq ?_) (h3.trans ((add_le_add h1 h2).trans (by linarith)))
  congr 1
  abel

/-- Cells with one removed letter. -/
theorem read_one {e : Cell n} (he : e ∈ W'.F.C) {x : Letter n} (hx : x ∈ latin W'.F.L e) (hx' : x ∉ W.F.act ∪ W.F.sup)
    (ho : ∀ w ∈ latin W'.F.L e, w ≠ x → w ∈ W.F.act ∪ W.F.sup) (l : Fin 3) :
    ‖T.map l (∑ w ∈ latin W'.F.L e, b.sig w) - (T.γ l x.1 - T.ψ l x)‖ ≤ (2 + 6 * boundP W.g) * small n E η s' := by
  have hM := small_pos W s'
  have hP := mul_pos W.stage.valid.dense.boundP_pos hM
  rw [← add_sum_erase _ _ hx, b.sig_off hx', zero_add]
  exact (T.read_cell he hx ho l).trans (by linarith)

/-- Differences at a common letter. -/
theorem read_diff {e e' : Cell n} (he : e ∈ W'.F.C) (he' : e' ∈ W'.F.C) {x : Letter n} (hx : x ∈ latin W'.F.L e)
    (hx' : x ∈ latin W'.F.L e') (ho : ∀ w ∈ latin W'.F.L e, w ≠ x → w ∈ W.F.act ∪ W.F.sup)
    (ho' : ∀ w ∈ latin W'.F.L e', w ≠ x → w ∈ W.F.act ∪ W.F.sup) (l : Fin 3) :
    ‖T.map l (∑ w ∈ latin W'.F.L e, b.sig w - ∑ w ∈ latin W'.F.L e', b.sig w) - 0‖ ≤
      (2 + 6 * boundP W.g) * small n E η s' := by
  have hM := small_pos W s'
  have hP := mul_pos W.stage.valid.dense.boundP_pos hM
  have h1 := T.read_cell he hx ho l
  have h2 := T.read_cell he' hx' ho' l
  rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ hx', add_sub_add_left_eq_sub, map_sub, sub_zero]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans ((add_le_add h1 h2).trans (by linarith)))
  rw [sub_sub_sub_cancel_right]

end Three

end

end Duplex.Signature
