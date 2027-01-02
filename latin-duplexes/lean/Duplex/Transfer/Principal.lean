module

public import Duplex.Transfer.Extra

@[expose] public section

/-!
# The weights on the remaining domain

On the principal domain the density is multiplied by one half of the remaining degree at each of the three letters. The remaining
defects are small, they have the same total on the three types, and the inverse of the degrees corrects them.
-/

namespace Duplex.Transfer
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n}

/-- The product form of the weights on the principal domain. -/
def shape (L : Square n) (T : Finset (Cell n)) (ρ : Cell n → ℝ) (e : Cell n) : ℝ :=
  2 * ρ e / n * ∏ v ∈ latin L e, ((cap L T v : ℝ) / 2)

/-- **Weights with the remaining degrees.** They are close to `shape` on the principal domain, and close to `w` on the other cells
which do not touch the patch. -/
structure Tuned (K : Core L) (P : Pop n) (E : Exps) (T : Finset (Cell n)) (ρ w p : Cell n → ℝ) : Prop where
  off : ∀ e ∉ trim L (dom K P) (full L P.X T), p e = 0
  sum : ∀ v, ∑ e with v ∈ latin L e, p e = cap L T v
  ge : ∀ e ∈ trim L (dom K P) (full L P.X T), n ^ᵣ (-1 - 8 * E.l) ≤ p e
  le : ∀ e, p e ≤ n ^ᵣ (-1 + 21 * E.l)
  form : ∀ e ∈ trim L (main K P) (full L P.X T), |p e - shape L T ρ e| ≤ n ^ᵣ (-1 - E.b / 2)
  near : ∀ e ∈ trim L (side K P) (full L P.X T), Disjoint (latin L e) (touched L P.X T) → |p e - w e| ≤ n ^ᵣ (-1 - E.b / 2)

variable {K : Core L} {P : Pop n} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {T : Finset (Cell n)} {ρ w : Cell n → ℝ}

theorem trim_main (A : Finset (Letter n)) : trim L (main K P) A = mask L K.H P.R (P.X ∪ A) := by
  ext e
  rw [mem_trim, mem_main, mem_mask, disjoint_union_right]
  tauto

theorem main_side {e : Cell n} (he : e ∈ main K P) : e ∉ side K P := fun h => (mem_side.mp h).1 (mem_main.mp he).1

theorem prod_half_le (hT : ∀ v, deg L T v ≤ 2) (s : Finset (Letter n)) : 0 ≤ ∏ v ∈ s, ((cap L T v : ℝ) / 2) ∧
    ∏ v ∈ s, ((cap L T v : ℝ) / 2) ≤ 1 := by
  refine ⟨prod_nonneg fun v _ => by positivity, prod_le_one₀ (fun v _ => by positivity) fun v _ => ?_⟩
  have : (cap L T v : ℝ) ≤ 2 := by exact_mod_cast cap_le v
  linarith

/-- On the remaining cells the product is at least one eighth. -/
theorem prod_half_ge {X : Finset (Letter n)} (hT : ∀ v, deg L T v ≤ 2) {e : Cell n} (h1 : Disjoint (latin L e) X)
    (h2 : Disjoint (latin L e) (full L X T)) : 1 / 8 ≤ ∏ v ∈ latin L e, ((cap L T v : ℝ) / 2) := by
  calc (1 / 8 : ℝ) = ∏ _v ∈ latin L e, (1 / 2 : ℝ) := by rw [prod_const, three]; norm_num
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun v hv => by
      have : (1 : ℝ) ≤ cap L T v := by exact_mod_cast cap_pos hT (disjoint_left.mp h1 hv) (disjoint_left.mp h2 hv)
      linarith

/-- Without letter of the patch, the product is one. -/
theorem prod_half_one {X : Finset (Letter n)} {s : Finset (Letter n)} (h1 : ∀ v ∈ s, v ∉ X ∧ v ∉ touched L X T) :
    ∏ v ∈ s, ((cap L T v : ℝ) / 2) = 1 :=
  prod_eq_one fun v hv => by rw [cap_untouched (h1 v hv).1 (h1 v hv).2]; norm_num

section Defect
variable (hP : Sizes K E P) (H : Setting K E η Q J h) (hT : Hole L P.X T) (hρ : Density L K.act K.H ρ)
include hP H hT hρ

/-- **The sums of the product form** are almost the remaining degrees. -/
theorem shape_sum {x : Letter n} (hx : x ∈ K.act) (hX : x ∉ P.X) (hA : x ∉ full L P.X T) :
    |(cap L T x : ℝ) - ∑ e ∈ trim L (main K P) (full L P.X T) with x ∈ latin L e, shape L T ρ e| ≤ n ^ᵣ (-E.b + 2 * η) := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hn := hL.n_pos
  set D' := trim L (main K P) (full L P.X T) with hD'
  have hc : (cap L T x : ℝ) ≤ 2 := by exact_mod_cast cap_le x
  have hc0 : (0 : ℝ) ≤ cap L T x := Nat.cast_nonneg _
  let d (e : Cell n) : ℝ := 2 * ρ e / n * ((cap L T x : ℝ) / 2) - if e ∈ D' then shape L T ρ e else 0
  let W : Finset (Cell n) := {e | x ∈ latin L e ∧ (e ∈ P.R ∨ ∃ w ∈ latin L e, w ≠ x ∧ w ∈ P.X ∪ touched L P.X T)}
  have h1 : (cap L T x : ℝ) - ∑ e ∈ D' with x ∈ latin L e, shape L T ρ e = ∑ e with x ∈ latin L e, d e := by
    have h2 : ∑ e with x ∈ latin L e, 2 * ρ e / n * ((cap L T x : ℝ) / 2) = cap L T x := by
      have h3 := hρ.sum x hx
      calc _ = (∑ e with x ∈ latin L e, ρ e) * ((cap L T x : ℝ) / n) := by
            rw [sum_mul]
            exact sum_congr rfl fun e _ => by ring
        _ = _ := by rw [h3]; field_simp
    simp only [d, sum_sub_distrib]
    rw [h2, sum_ite, sum_const_zero, add_zero]
    congr 2
    ext e
    simp [and_comm]
  have h2 : ∀ e, x ∈ latin L e → e ∉ W → d e = 0 := fun e he hW => by
    simp only [W, mem_filter, mem_univ, true_and, not_and, not_or, not_exists] at hW
    obtain ⟨h3, h4⟩ := hW he
    have h5 : ∀ v ∈ latin L e, v ≠ x → v ∉ P.X ∧ v ∉ touched L P.X T := fun v hv hne => by
      have := h4 v hv hne
      rwa [mem_union, not_or] at this
    simp only [d]
    by_cases h6 : e ∈ K.H
    · have h7 : e ∈ D' := by
        refine mem_trim.mpr ⟨mem_main.mpr ⟨h6, h3, disjoint_left.mpr fun v hv => ?_⟩, disjoint_left.mpr fun v hv => ?_⟩
        · by_cases hne : v = x
          · rwa [hne]
          · exact (h5 v hv hne).1
        · by_cases hne : v = x
          · rwa [hne]
          · exact fun h => (h5 v hv hne).2 (full_sub h)
      rw [if_pos h7, shape, ← mul_prod_erase _ _ he,
        prod_half_one (X := P.X) fun v hv => h5 v (mem_of_mem_erase hv) (ne_of_mem_erase hv), mul_one, sub_self]
    · rw [if_neg fun h7 => h6 (mem_main.mp (mem_trim.mp h7).1).1, hρ.off e h6]
      ring
  have h3 : ∀ e, |d e| ≤ 13 / n := fun e => by
    have h4 := hρ.nonneg e
    have h5 := hρ.le e
    have h6 : 0 ≤ 2 * ρ e / n := by positivity
    have h7 : 2 * ρ e / n ≤ 13 / n := div_le_div_of_nonneg_right (by linarith) hn.le
    have h8 : 0 ≤ 2 * ρ e / n * ((cap L T x : ℝ) / 2) := by positivity
    have h9 : 2 * ρ e / n * ((cap L T x : ℝ) / 2) ≤ 2 * ρ e / n := mul_le_of_le_one_right h6 (by linarith)
    have h10 := prod_half_le hT.deg_le (latin L e)
    have h11 : 0 ≤ shape L T ρ e := mul_nonneg h6 h10.1
    have h12 : shape L T ρ e ≤ 2 * ρ e / n := mul_le_of_le_one_right h6 h10.2
    simp only [d]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have h4 : (#W : ℝ) ≤ n ^ᵣ (1 - E.b + η) := by
    have h5 : W ⊆ {e ∈ P.R | x ∈ latin L e} ∪ {e ∈ W | ∃ w ∈ latin L e, w ≠ x ∧ w ∈ P.X ∪ touched L P.X T} := fun e he => by
      obtain ⟨-, h5, h6 | h6⟩ := mem_filter.mp he
      · exact mem_union_left _ (mem_filter.mpr ⟨h6, h5⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he, h6⟩)
    have h6 : #W ≤ deg L P.R x + (#P.X + 3 * #T) :=
      ((card_le_card h5).trans (card_union_le _ _)).trans (Nat.add_le_add le_rfl
        ((card_meet H.square x (fun e he => (mem_filter.mp (mem_filter.mp he).1).2.1) fun e he => (mem_filter.mp he).2).trans
          ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_touched))))
    have h7 : (#W : ℝ) ≤ deg L P.R x + (#P.X + 3 * #T) := by exact_mod_cast h6
    refine h7.trans (hL.le_add (hP.deg_R x hX) (hL.le_add (c := 0.47) hP.card_X (hL.le_const_mul (by linarith [H.Q_large]) hT.card
      (Nat.cast_nonneg _) le_rfl) ?_ ?_) le_rfl ?_) <;> expo E
  rw [h1]
  have h5 : ∑ e with x ∈ latin L e, |d e| = ∑ e ∈ W, |d e| := by
    refine (sum_subset (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩) fun e he he' => ?_).symm
    rw [h2 e (mem_filter.mp he).2 he', abs_zero]
  refine (abs_sum_le_sum_abs _ _).trans (h5.le.trans ?_)
  refine hL.le_sum (a := -1 + η) h4 (fun e _ => (h3 e).trans ?_) (by linarith)
  have h6 := hL.absorb (C := 13) (a := -1) (b := -1 + η) (by linarith [H.Q_large]) le_rfl
  rwa [← div_order] at h6

end Defect

/-- **Weights with the remaining degrees exist.** -/
theorem exists_tuned (hP : Sizes K E P) (H : Setting K E η Q J h) (hT : Hole L P.X T) (hw : Side K P E w)
    (hρ : Density L K.act K.H ρ) (hlow : ∀ e ∈ K.H, n ^ᵣ (-E.l) ≤ ρ e) : ∃ p, Tuned K P E T ρ w p := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hn := hL.n_pos
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_extra hP H hT hw
  set A := full L P.X T with hA
  set D' := trim L (main K P) A with hD'
  set S' := trim L (side K P) A with hS'
  have hC' : trim L (dom K P) A = D' ∪ S' := by
    ext e
    simp only [hD', hS', dom, mem_trim, mem_union]
    tauto
  have hdis : ∀ e ∈ D', e ∉ S' := fun e he h1 => main_side (mem_trim.mp he).1 (mem_trim.mp h1).1
  have hdense : Duplex.Dense L (K.act \ (P.X ∪ A)) D' K.ref refGap := by
    rw [hD', trim_main]
    refine H.dense_mask hP.card_R ?_ fun v hv => hP.deg_R v fun h => hv (mem_union_left _ h)
    have h1 : (#(P.X ∪ A) : ℝ) ≤ #P.X + #A := by exact_mod_cast card_union_le _ _
    exact h1.trans (hL.le_add hP.card_X hT.few (by expo E) (by expo E))
  let base (e : Cell n) : ℝ := if e ∈ D' then shape L T ρ e else if e ∈ S' then q e else 0
  have hbD {e} (he : e ∈ D') : base e = shape L T ρ e := if_pos he
  have hbS {e} (he : e ∈ S') : base e = q e := by simp only [base]; rw [if_neg fun h => hdis e h he, if_pos he]
  have hb0 {e} (he : e ∉ D' ∪ S') : base e = 0 := by
    rw [mem_union, not_or] at he
    simp only [base]
    rw [if_neg he.1, if_neg he.2]
  have hsum (v : Letter n) : ∑ e with v ∈ latin L e, base e =
      ∑ e ∈ D' with v ∈ latin L e, shape L T ρ e + ∑ e ∈ S' with v ∈ latin L e, q e := by
    have h1 : ∑ e with v ∈ latin L e, base e = ∑ e ∈ D' ∪ S' with v ∈ latin L e, base e :=
      (sum_subset (filter_subset_filter _ (subset_univ _)) fun e he he' =>
        hb0 fun h => he' (mem_filter.mpr ⟨h, (mem_filter.mp he).2⟩)).symm
    rw [h1, filter_union, sum_union (disjoint_left.mpr fun e he he' => hdis e (mem_filter.mp he).1 (mem_filter.mp he').1)]
    congr 1
    · exact sum_congr rfl fun e he => hbD (mem_filter.mp he).1
    · exact sum_congr rfl fun e he => hbS (mem_filter.mp he).1
  let y (v : Letter n) : ℝ := cap L T v - ∑ e with v ∈ latin L e, base e
  have hy0 : ∀ v ∉ K.act \ (P.X ∪ A), y v = 0 := fun v hv => by
    have hoff : v ∈ P.X ∪ A → y v = 0 := fun h1 => by
      have h2 : ∀ e, v ∈ latin L e → base e = 0 := fun e he => hb0 fun h3 => by
        rw [← hC', mem_trim] at h3
        rcases mem_union.mp h1 with h4 | h4
        · exact dom_letter h3.1 he h4
        · exact disjoint_left.mp h3.2 he h4
      simp only [y]
      rw [sum_eq_zero fun e he => h2 e (mem_filter.mp he).2, sub_zero]
      rcases mem_union.mp h1 with h4 | h4
      · rw [cap, hT.deg_X v h4]; norm_num
      · rw [cap_full h4, Nat.cast_zero]
    by_cases h1 : v ∈ P.X ∪ A
    · exact hoff h1
    have h2 : v ∉ K.act := fun h3 => hv (mem_sdiff.mpr ⟨h3, h1⟩)
    rw [mem_union, not_or] at h1
    have h3 : ∑ e ∈ D' with v ∈ latin L e, shape L T ρ e = 0 := by
      rw [filter_false_of_mem fun e he h3 => h2 (mem_sdiff.mp (hdense.inside e he h3)).1, sum_empty]
    simp only [y]
    rw [hsum, h3, zero_add, hq2 v (mem_sdiff.mpr ⟨mem_compl.mpr h2, h1.1⟩) h1.2, sub_self]
  have hbal : y ∈ balanced (K.act \ (P.X ∪ A)) := by
    refine ⟨hy0, fun i j => ?_⟩
    have h1 (i : Fin 3) : ∑ x, y (i, x) = 2 * n - #T - ∑ e, base e := by
      simp only [y, sum_sub_distrib]
      rw [sum_cap hT.deg_le, ← sums_total (L := L) univ base i]
      rfl
    rw [h1, h1]
  have hy1 : ∀ v, |y v| ≤ n ^ᵣ (-E.b + 3 * η) := fun v => by
    by_cases hv : v ∈ K.act \ (P.X ∪ A)
    swap
    · rw [hy0 v hv, abs_zero]
      exact (hL.pos _).le
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    rw [mem_union, not_or] at h2
    have h3 := shape_sum hP H hT hρ h1 h2.1 h2.2
    have h4 : |∑ e ∈ S' with v ∈ latin L e, q e| ≤ n ^ᵣ (-E.b + 2 * η) := by
      refine (abs_sum_le_sum_abs _ _).trans (hL.le_sum (a := -1 + 21 * E.l) (b := 1 - E.σ) ?_ (fun e he => ?_) (by expo E))
      · refine le_trans (Nat.cast_le.mpr (card_le_card fun e he => ?_)) (hP.side_degree H h1)
        obtain ⟨h5, h6⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(mem_trim.mp h5).1, h6⟩
      · obtain ⟨h5, h6⟩ := hq1 e (mem_filter.mp he).1
        rwa [abs_of_pos ((hL.pos _).trans_le h5)]
    simp only [y]
    rw [hsum, ← sub_sub]
    exact (abs_sub _ _).trans (hL.le_add h3 h4 (by linarith) (by linarith))
  obtain ⟨I, hI⟩ := hdense.exists_inverse (w := fun _ => 1) hdense.low_one fun _ _ => by norm_num
  obtain ⟨-, hb1, hb2, -⟩ := hI y hbal
  set b := I y
  have hb3 : ∀ e, |cellSum (latin L) b e| ≤ n ^ᵣ (-1 - E.b + 4 * η) := fun e => by
    refine (abs_cell_le (hb2 _ hy1) e).trans ?_
    have h1 : 3 * (bound refGap / n * n ^ᵣ (-E.b + 3 * η)) = 3 * bound refGap * n ^ᵣ (-1 - E.b + 3 * η) := by
      rw [show -1 - E.b + 3 * η = -1 + (-E.b + 3 * η) by ring, ← hL.mul (-1), div_order]
      ring
    rw [h1]
    have h2 := H.const₃
    have h3 : boundP refGap = 1 + 3 * bound refGap := rfl
    have h4 := hdense.bound_pos
    exact hL.absorb (by linarith) (by linarith)
  let p (e : Cell n) : ℝ := base e + if e ∈ D' then cellSum (latin L) b e else 0
  have hpD {e} (he : e ∈ D') : p e = shape L T ρ e + cellSum (latin L) b e := by simp only [p]; rw [hbD he, if_pos he]
  have hpS {e} (he : e ∈ S') : p e = q e := by simp only [p]; rw [hbS he, if_neg fun h => hdis e h he, add_zero]
  have hp0 {e} (he : e ∉ D' ∪ S') : p e = 0 := by
    simp only [p]
    rw [hb0 he, if_neg fun h => he (mem_union_left _ h), add_zero]
  have hup : ∀ e ∈ D' ∪ S', p e ≤ n ^ᵣ (-1 + 21 * E.l) := fun e he => by
    rcases mem_union.mp he with h1 | h1
    · have h2 := (abs_le.mp (hb3 e)).2
      have h3 : shape L T ρ e ≤ n ^ᵣ (-1 + η) := by
        have h4 := hρ.nonneg e
        have h5 := hρ.le e
        have h6 := prod_half_le hT.deg_le (latin L e)
        have h7 := hL.absorb (C := 13) (a := -1) (b := -1 + η) (by linarith [H.Q_large]) le_rfl
        rw [← div_order] at h7
        refine le_trans ?_ h7
        refine (mul_le_of_le_one_right (by positivity) h6.2).trans (div_le_div_of_nonneg_right (by linarith) hn.le)
      rw [hpD h1]
      exact hL.le_add h3 h2 (by expo E) (by expo E)
    · rw [hpS h1]
      exact (hq1 e h1).2.trans (hL.mono (by expo E))
  refine ⟨p, ⟨fun e he => hp0 (hC' ▸ he), fun v => ?_, fun e he => ?_, fun e => ?_, fun e he => ?_, fun e he hd => ?_⟩⟩
  · simp only [p, sum_add_distrib]
    have h1 := hb1 v
    simp only [one_mul] at h1
    have h2 : (∑ e with v ∈ latin L e, if e ∈ D' then cellSum (latin L) b e else 0) =
        ∑ e ∈ D' with v ∈ latin L e, cellSum (latin L) b e := by
      rw [← sum_filter, filter_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext e
      simp [and_comm]
    rw [h2, h1]
    simp only [y]
    ring
  · rw [hC'] at he
    rcases mem_union.mp he with h1 | h1
    · obtain ⟨h2, h3⟩ := mem_trim.mp h1
      obtain ⟨h4, -, h5⟩ := mem_main.mp h2
      have h6 := prod_half_ge hT.deg_le h5 h3
      have h7 := hlow e h4
      have h8 := (abs_le.mp (hb3 e)).1
      have h9 : 1 / 4 * n ^ᵣ (-1 - E.l) ≤ shape L T ρ e := by
        have h10 : n ^ᵣ (-1 - E.l) = n ^ᵣ (-E.l) / n := by
          rw [show -1 - E.l = -E.l + -1 by ring, ← hL.mul _ (-1), div_order]
        have h11 : 2 * n ^ᵣ (-E.l) / n ≤ 2 * ρ e / n := div_le_div_of_nonneg_right (by linarith) hn.le
        have h12 : 0 ≤ 2 * n ^ᵣ (-E.l) / n := by have := hL.pos (-E.l); positivity
        calc _ = 2 * n ^ᵣ (-E.l) / n * (1 / 8) := by rw [h10]; ring
          _ ≤ _ := mul_le_mul h11 h6 (by norm_num) (h12.trans h11)
      have h10 : n ^ᵣ (-1 - 2 * E.l) ≤ 1 / 4 * n ^ᵣ (-1 - E.l) :=
        hL.ge_const_mul (by norm_num; linarith [H.Q_large]) (by norm_num) le_rfl (by expo E)
      have h11 := hL.ge_sub (c := -1 - 8 * E.l) (h10.trans h9) (le_refl (n ^ᵣ (-1 - E.b + 4 * η))) (by expo E) (by expo E)
      rw [hpD h1]
      linarith
    · rw [hpS h1]
      exact (hq1 e h1).1
  · by_cases he : e ∈ D' ∪ S'
    · exact hup e he
    · rw [hp0 he]
      exact (hL.pos _).le
  · rw [hpD he, add_sub_cancel_left]
    exact (hb3 e).trans (hL.mono (by expo E))
  · rw [hpS he]
    exact (hq3 e he hd).trans (hL.mono (by expo E))

end

end Duplex.Transfer
