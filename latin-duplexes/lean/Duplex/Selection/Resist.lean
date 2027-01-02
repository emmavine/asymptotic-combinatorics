module

public import Duplex.Selection.State

@[expose] public section

/-!
# The norms do not drop when few more stars are removed

If a real combination of the list is close to an additive function on the domain without the stars of few letters, the potentials of
this additive function are small in norm one. Extended by zero to the removed letters, they are also good on the whole domain.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {P : Pop n} {A : Finset (Letter n)}

/-- The cells of a supplementary letter are many, even without the stars of few letters. -/
theorem own_many (hP : Sizes K E P) (H : Setting K E η Q J h) (hA : (#A : ℝ) ≤ n ^ᵣ 0.40) {v : Letter n} (hv : v ∈ extra K P)
    (hvA : v ∉ A) : n ^ᵣ (1 - atom E η - η) ≤ #{e ∈ Plan.single L (side K P) (extra K P) v | Disjoint (latin L e) A} := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have h1 := hP.mass_one H hv
  have h2 : Plan.mass L P.F (side K P) (extra K P) v ≤ #(Plan.single L (side K P) (extra K P) v) * (n ^ᵣ (atom E η) / n) := by
    rw [Plan.mass, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e _ => hP.prob_le H e
  have h3 : n ^ᵣ (1 - atom E η) ≤ #(Plan.single L (side K P) (extra K P) v) := by
    have h4 := h1.trans h2
    nth_rw 2 [hL.self] at h4
    rw [hL.div, ← div_le_iff₀ (hL.pos _), one_div, hL.inv, neg_sub] at h4
    exact h4
  have h4 : #(Plan.single L (side K P) (extra K P) v) ≤ #{e ∈ Plan.single L (side K P) (extra K P) v | Disjoint (latin L e) A} + #A := by
    have h5 := card_filter_add_card_filter_not (s := Plan.single L (side K P) (extra K P) v) fun e => Disjoint (latin L e) A
    have h6 : #{e ∈ Plan.single L (side K P) (extra K P) v | ¬ Disjoint (latin L e) A} ≤ #A := by
      refine card_meet H.square v (fun e he => Plan.single_letter (mem_filter.mp he).1) fun e he => ?_
      obtain ⟨w, h7, h8⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
      exact ⟨w, h7, fun h => hvA (h ▸ h8), h8⟩
    exact h5.symm.le.trans (Nat.add_le_add_left h6 _)
  have h5 : (#(Plan.single L (side K P) (extra K P) v) : ℝ) ≤
      #{e ∈ Plan.single L (side K P) (extra K P) v | Disjoint (latin L e) A} + #A := by exact_mod_cast h4
  have h6 := hL.ge_sub (c := 1 - atom E η - η) h3 hA (by unfold atom; expo E) (by linarith)
  linarith

/-- **Resistance**, for a function which has a small maximum on the domain. -/
theorem resist_of_sup (hP : Sizes K E P) (H : Setting K E η Q J h) {a : ℝ} (ha : a ≤ 0.35) (hA : (#A : ℝ) ≤ n ^ᵣ a)
    {z : Cell n → ℝ} (h1 : norm₁ (dom K P) z ≤ n ^ᵣ (atom E η + η) * qnorm L (dom K P) z)
    (h2 : ∀ e ∈ dom K P, |z e| ≤ n ^ᵣ (-1 - a - 3 * η) * qnorm L (dom K P) z) :
    qnorm L (dom K P) z ≤ 2 * qnorm L {e ∈ dom K P | Disjoint (latin L e) A} z := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hQ := H.Q_large
  have hn := hL.n_pos
  have hA' : (#A : ℝ) ≤ n ^ᵣ 0.40 := hA.trans (hL.mono (by linarith))
  set D := qnorm L (dom K P) z with hDdef
  have hD : 0 ≤ D := apply_nonneg _ _
  set C := {e ∈ dom K P | Disjoint (latin L e) A} with hCdef
  have hCs : C ⊆ dom K P := filter_subset _ _
  let c₀ := opt L C z
  have hq : qnorm L C z = norm₁ C (z - add L c₀) := qnorm_eq z
  have hqD : qnorm L C z ≤ D := qnorm_mono hCs z
  -- the additive function in norm one
  have h3 : norm₁ C (add L c₀) ≤ n ^ᵣ (atom E η + 2 * η) * D := by
    have h4 := norm₁_add C z (-(z - add L c₀))
    have h5 : z + -(z - add L c₀) = add L c₀ := by abel
    have h6 : norm₁ C (-(z - add L c₀)) = norm₁ C (z - add L c₀) := by simp only [norm₁, Pi.neg_apply, abs_neg]
    rw [h5, h6, ← hq] at h4
    have h7 := (norm₁_mono hCs z).trans h1
    have h8 : 2 * n ^ᵣ (atom E η + η) ≤ n ^ᵣ (atom E η + 2 * η) := hL.absorb (by linarith) (by linarith)
    have h9 : 1 ≤ n ^ᵣ (atom E η + η) := hL.one_le_pow (by unfold atom; expo E)
    nlinarith
  -- the principal letters
  let act' := K.act \ (P.X ∪ A)
  let D' := mask L K.H P.R (P.X ∪ A)
  have hd : Duplex.Dense L act' D' K.ref refGap := by
    refine H.dense_mask hP.card_R ?_ fun v hv => hP.deg_R v fun h => hv (mem_union_left _ h)
    have h4 : (#(P.X ∪ A) : ℝ) ≤ #P.X + #A := by exact_mod_cast card_union_le _ _
    exact h4.trans (hL.le_add hP.card_X hA (by expo E) (by expo E))
  have hD'C : D' ⊆ C := fun e he => by
    obtain ⟨h4, h5, h6⟩ := mem_mask.mp he
    rw [disjoint_union_right] at h6
    exact mem_filter.mpr ⟨main_sub_dom (mem_main.mpr ⟨h4, h5, h6.1⟩), h6.2⟩
  let b := pot L act' D' (add L c₀)
  have h4 : ∀ e ∈ D', cellSum (latin L) (c₀ - b) e = 0 := fun e he => by
    have h5 := congrFun (hd.proj_cell c₀) e
    rw [proj_of_mem he] at h5
    rw [cell_sub]
    exact h5
  obtain ⟨γ, h5, h6⟩ := hd.kernel h4
  let c (v : Letter n) : ℝ := c₀ v - γ v.1
  have hc : ∀ e, cellSum (latin L) c e = add L c₀ e := fun e => cell_sub_gauge h5 c₀ e
  have hcb : ∀ v ∈ act', c v = b v := fun v hv => by
    have := h6 v hv
    rw [Pi.sub_apply] at this
    simp only [c]
    linarith
  have h7 : ∑ v ∈ act', |c v| ≤ n ^ᵣ (-1 + atom E η + 3 * η) * D := by
    have h8 : ∑ v, |b v| ≤ 3 * bound refGap / n * ∑ e ∈ D', |add L c₀ e| := hd.pot_one (add L c₀)
    have h9 : ∑ v ∈ act', |c v| ≤ ∑ v, |b v| := by
      rw [sum_congr rfl fun v hv => by rw [hcb v hv]]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
    have h10 : ∑ e ∈ D', |add L c₀ e| ≤ n ^ᵣ (atom E η + 2 * η) * D := (norm₁_mono hD'C _).trans h3
    have h11 := hd.bound_pos
    have h12 : 3 * bound refGap / n * n ^ᵣ (atom E η + 2 * η) ≤ n ^ᵣ (-1 + atom E η + 3 * η) := by
      have h13 : 3 * bound refGap ≤ Q := by
        have := H.const₃
        rw [boundP] at this
        linarith
      have h14 := hL.absorb (a := atom E η + 2 * η) (b := atom E η + 3 * η) h13 (by linarith)
      rw [div_mul_eq_mul_div, div_le_iff₀ hn]
      refine h14.trans_eq ?_
      nth_rw 3 [hL.self]
      rw [hL.mul]
      congr 1
      ring
    calc _ ≤ 3 * bound refGap / n * (n ^ᵣ (atom E η + 2 * η) * D) := (h9.trans h8).trans (mul_le_mul_of_nonneg_left h10 (by positivity))
      _ = 3 * bound refGap / n * n ^ᵣ (atom E η + 2 * η) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h12 hD
  -- the supplementary letters
  let Z := extra K P \ A
  let own (v : Letter n) : Finset (Cell n) := {e ∈ Plan.single L (side K P) (extra K P) v | Disjoint (latin L e) A}
  have hownC (v : Letter n) : own v ⊆ C := fun e he => by
    obtain ⟨h8, h9⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨side_sub_dom (Plan.mem_single.mp h8).1, h9⟩
  have hother {v : Letter n} {e : Cell n} (he : e ∈ own v) : ∀ w ∈ latin L e, w ≠ v → w ∈ act' := fun w hw hne => by
    obtain ⟨h8, h9⟩ := mem_filter.mp he
    obtain ⟨h10, h11⟩ := Plan.mem_single.mp h8
    have h12 := disjoint_left.mp (mem_side.mp h10).2.1.2 hw
    refine mem_sdiff.mpr ⟨?_, fun h => (mem_union.mp h).elim h12 (disjoint_left.mp h9 hw)⟩
    by_contra h13
    exact hne (mem_singleton.mp (h11 ▸ mem_inter.mpr ⟨hw, mem_sdiff.mpr ⟨mem_compl.mpr h13, h12⟩⟩))
  let f (e : Cell n) : ℝ := |add L c₀ e| + ∑ w ∈ latin L e, if w ∈ act' then |c w| else 0
  have hf0 (e : Cell n) : 0 ≤ f e := add_nonneg (abs_nonneg _) (sum_nonneg fun w _ => by split_ifs; exacts [abs_nonneg _, le_rfl])
  have h8 : ∑ e ∈ C, f e ≤ n ^ᵣ (atom E η + 4 * η) * D := by
    have h9 : ∑ e ∈ C, ∑ w ∈ latin L e, (if w ∈ act' then |c w| else 0) ≤ n * ∑ v ∈ act', |c v| := by
      rw [swap, mul_sum, ← sum_subset (subset_univ act') fun v _ hv => by simp [hv]]
      refine sum_le_sum fun v hv => ?_
      rw [sum_const, nsmul_eq_mul, if_pos hv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast deg_le H.square C v) (abs_nonneg _)
    have h10 : n * ∑ v ∈ act', |c v| ≤ n ^ᵣ (atom E η + 3 * η) * D := by
      refine (mul_le_mul_of_nonneg_left h7 hn.le).trans_eq ?_
      nth_rw 1 [hL.self]
      rw [← mul_assoc, hL.mul]
      congr 2
      ring
    have h11 : n ^ᵣ (atom E η + 2 * η) * D ≤ n ^ᵣ (atom E η + 3 * η) * D := mul_le_mul_of_nonneg_right (hL.mono (by linarith)) hD
    have h12 : 2 * n ^ᵣ (atom E η + 3 * η) * D ≤ n ^ᵣ (atom E η + 4 * η) * D :=
      mul_le_mul_of_nonneg_right (hL.absorb (by linarith) (by linarith)) hD
    simp only [f]
    rw [sum_add_distrib]
    have h13 : ∑ e ∈ C, |add L c₀ e| ≤ n ^ᵣ (atom E η + 2 * η) * D := h3
    linarith
  have h9 : ∑ v ∈ Z, |c v| ≤ n ^ᵣ (-1 + 2 * atom E η + 5 * η) * D := by
    have h10 : n ^ᵣ (1 - atom E η - η) * ∑ v ∈ Z, |c v| ≤ ∑ e ∈ C, f e := by
      calc _ ≤ ∑ v ∈ Z, ∑ e ∈ own v, f e := by
            rw [mul_sum]
            refine sum_le_sum fun v hv => ?_
            obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
            refine (mul_le_mul_of_nonneg_right (own_many hP H hA' hv1 hv2) (abs_nonneg _)).trans ?_
            rw [← nsmul_eq_mul, ← sum_const]
            refine sum_le_sum fun e he => ?_
            have h11 := Plan.single_letter (mem_filter.mp he).1
            have h12 := cell_split c h11
            rw [hc] at h12
            have h13 : |∑ w ∈ (latin L e).erase v, c w| ≤ ∑ w ∈ latin L e, if w ∈ act' then |c w| else 0 := by
              refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset v _) fun w _ _ => by split_ifs; exacts [abs_nonneg _, le_rfl]))
              exact sum_congr rfl fun w hw => by rw [if_pos (hother he w (mem_of_mem_erase hw) (ne_of_mem_erase hw))]
            have h14 : c v = add L c₀ e - ∑ w ∈ (latin L e).erase v, c w := by linarith
            rw [h14]
            exact (abs_sub _ _).trans (by simp only [f]; linarith)
        _ = ∑ e ∈ Z.biUnion own, f e := by
            rw [sum_biUnion]
            exact fun v _ v' _ hne => disjoint_left.mpr fun e he he' =>
              hne (Plan.single_unique (mem_filter.mp he).1 (mem_filter.mp he').1)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun v _ => hownC v) fun e _ _ => hf0 e
    have h11 := h10.trans h8
    rw [← le_div_iff₀' (hL.pos _)] at h11
    refine h11.trans_eq ?_
    rw [mul_div_right_comm, hL.div]
    congr 2
    ring
  -- all the remaining letters, and zero elsewhere
  let c' (v : Letter n) : ℝ := if v ∈ act' ∪ Z then c v else 0
  have h10 : ∑ v, |c' v| ≤ n ^ᵣ (-1 + 2 * atom E η + 6 * η) * D := by
    have h11 : ∑ v, |c' v| ≤ ∑ v ∈ act', |c v| + ∑ v ∈ Z, |c v| := by
      have h12 : ∑ v, |c' v| = ∑ v ∈ act' ∪ Z, |c v| := by
        rw [← sum_subset (subset_univ (act' ∪ Z)) fun v _ hv => by simp only [c']; rw [if_neg hv, abs_zero]]
        exact sum_congr rfl fun v hv => by simp only [c']; rw [if_pos hv]
      rw [h12, ← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
    have h12 : n ^ᵣ (-1 + atom E η + 3 * η) * D ≤ n ^ᵣ (-1 + 2 * atom E η + 5 * η) * D :=
      mul_le_mul_of_nonneg_right (hL.mono (by unfold atom; expo E)) hD
    have h13 : 2 * n ^ᵣ (-1 + 2 * atom E η + 5 * η) * D ≤ n ^ᵣ (-1 + 2 * atom E η + 6 * η) * D :=
      mul_le_mul_of_nonneg_right (hL.absorb (by linarith) (by linarith)) hD
    linarith
  have h11 : ∀ e ∈ C, add L c' e = add L c₀ e := fun e he => by
    obtain ⟨h12, h13⟩ := mem_filter.mp he
    rw [← hc, add_apply]
    refine sum_congr rfl fun v hv => if_pos ?_
    have h14 := dom_letter h12 hv
    have h15 := disjoint_left.mp h13 hv
    by_cases h16 : v ∈ K.act
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h16, fun h => (mem_union.mp h).elim h14 h15⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_compl.mpr h16, h14⟩, h15⟩)
  -- the other cells
  have h12 : ∑ e ∈ dom K P with ¬ Disjoint (latin L e) A, |z e| ≤ n ^ᵣ (-η) * D := by
    refine (sum_le_sum fun e he => h2 e (mem_filter.mp he).1).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hD
    have h13 : (#{e ∈ dom K P | ¬ Disjoint (latin L e) A} : ℝ) ≤ #A * n := by
      exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ _))).trans (card_touch H.square A)
    exact hL.le_mul (a := a + 1) (h13.trans (hL.le_mul hA hL.self.le hn.le le_rfl)) le_rfl (hL.pos _).le (by linarith)
  have h13 : ∑ e ∈ dom K P with ¬ Disjoint (latin L e) A, |add L c' e| ≤ n ^ᵣ (-η) * D := by
    have h14 : ∑ e ∈ dom K P with ¬ Disjoint (latin L e) A, |add L c' e| ≤ ∑ v, #A * |c' v| := by
      refine (sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _ : |cellSum (latin L) c' e| ≤ ∑ v ∈ latin L e, |c' v|)).trans ?_
      rw [swap]
      refine sum_le_sum fun v _ => ?_
      rw [sum_const, nsmul_eq_mul]
      by_cases hvA : v ∈ A
      · have h15 : c' v = 0 := if_neg fun h => (mem_union.mp h).elim
          (fun h => (mem_sdiff.mp h).2 (mem_union_right _ hvA)) fun h => (mem_sdiff.mp h).2 hvA
        simp [h15]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine Nat.cast_le.mpr (card_meet H.square v (fun e he => (mem_filter.mp he).2) fun e he => ?_)
      obtain ⟨w, h15, h16⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_filter.mp he).1).2
      exact ⟨w, h15, fun h => hvA (h ▸ h16), h16⟩
    refine h14.trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hL.le_mul hA le_rfl (hL.pos _).le (by unfold atom; expo E)) hD
  -- conclusion
  have h14 : D ≤ norm₁ (dom K P) (z - add L c') := qnorm_le z c'
  have h15 : norm₁ (dom K P) (z - add L c') = norm₁ C (z - add L c') +
      ∑ e ∈ dom K P with ¬ Disjoint (latin L e) A, |(z - add L c') e| :=
    (sum_filter_add_sum_filter_not (dom K P) (fun e => Disjoint (latin L e) A) fun e => |(z - add L c') e|).symm
  have h16 : norm₁ C (z - add L c') = qnorm L C z := by
    rw [hq]
    exact norm₁_congr fun e he => by rw [Pi.sub_apply, Pi.sub_apply, h11 e he]
  have h17 : ∑ e ∈ dom K P with ¬ Disjoint (latin L e) A, |(z - add L c') e| ≤ 2 * (n ^ᵣ (-η) * D) := by
    have h18 : ∑ e ∈ dom K P with ¬ Disjoint (latin L e) A, |(z - add L c') e| ≤
        ∑ e ∈ dom K P with ¬ Disjoint (latin L e) A, (|z e| + |add L c' e|) := sum_le_sum fun e _ => abs_sub _ _
    rw [sum_add_distrib] at h18
    linarith
  have h18 : n ^ᵣ (-η) ≤ 1 / 4 := by
    rw [one_div]
    exact (hL.mono (by linarith)).trans (hL.le_inv_const (a := -η) (by linarith) (by norm_num) (by linarith))
  nlinarith

/-- **Resistance.** -/
theorem Valid.resist {i : ℕ} {s : State L} (hv : Valid K E η i s) (H : Setting K E η Q J h) (hT : s.T.Holds (Selection.dom K s.P))
    (hA : (#A : ℝ) ≤ n ^ᵣ (E.s i - E.b / 10)) (x : Fin s.p → ℝ) :
    qnorm L (Selection.dom K s.P) (comb s.δ s.p x) ≤ 2 * qnorm L {e ∈ Selection.dom K s.P | Disjoint (latin L e) A} (comb s.δ s.p x) := by
  have hη := H.margin
  have hη0 := H.eta
  have st := hv.stage H
  let F := frame K s.P
  have h1 : qnorm L (Selection.dom K s.P) (F.sect (comb s.δ s.p x)) = qnorm L (Selection.dom K s.P) (comb s.δ s.p x) := Frame.qnorm_sect (F := F) _
  have h2 : qnorm L {e ∈ Selection.dom K s.P | Disjoint (latin L e) A} (F.sect (comb s.δ s.p x)) =
      qnorm L {e ∈ Selection.dom K s.P | Disjoint (latin L e) A} (comb s.δ s.p x) :=
    (qnorm_congr (L := L) fun e he => Frame.eq_sect_add (F := F) (mem_filter.mp he).1 _).symm
  rw [← h1, ← h2]
  refine resist_of_sup hv.budget.sizes H (a := E.s i - E.b / 10) (by have := E.s_le i; expo E) hA ?_ fun e _ => ?_
  · rw [h1]
    exact st.sect_one _
  · rw [h1]
    refine (st.sup hv.chain s.T hv.kept hT x e).trans (mul_le_mul_of_nonneg_right (H.large.mono ?_) (apply_nonneg _ _))
    expo E

end

end Duplex.Selection
