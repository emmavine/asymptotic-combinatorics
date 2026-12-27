module

public import HamiltonDecompositions.CrossCell

/-!
# Two matchings with accidental common edges, and prescribed edges

* `psi_extra`: if `M₁` and `M₂` have `2n₂ + X` common points among `2(h + n₂)`, then `ψ = p_h (1 + O((1+X)/h))`, and
  `ψ = O(√h) p_h` in all cases;
* `edge_list`: among the matchings which close `M₁` and `M₂` and contain given edges, a proportion `O(1/κ)` contains
  another given edge, whatever `M₁` and `M₂`.
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff swap_mul_mem swap_mul_mem' card_mOn)
open scoped Classical

noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M M₁ M₂ G : Perm α} {j : ℕ}

/-- Twice the number of the parts equal to one is the number of the common points. -/
theorem ones_eq (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) :
    2 * ones (typ S M₁ M₂) = (S.filter fun x => M₁ x = M₂ x).card := by
  refine le_antisymm (ones_typ h₁ h₂) ?_
  set P := (comps S M₁ M₂).filter fun T => T.card / 2 = 1 with hP
  have h1 : ones (typ S M₁ M₂) = P.card := by
    unfold ones typ
    rw [Multiset.count_map, hP, card_def, filter_val]
    congr 1
    exact Multiset.filter_congr fun T _ => eq_comm
  have hsub : (S.filter fun x => M₁ x = M₂ x) ⊆ P.biUnion id := by
    intro x hx
    obtain ⟨hxS, hx⟩ := mem_filter.1 hx
    obtain ⟨a, u, w, c⟩ := exists_coord h₁ h₂ hxS
    have ha := (coord_one c).2 hx
    subst ha
    refine mem_biUnion.2 ⟨orb 1 u w, mem_filter.2 ⟨c.mem_comps h₁ h₂ hxS, ?_⟩, c.v_mem⟩
    rw [c.card_orb]
  rw [h1]
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  rw [sum_const_nat (m := 2), mul_comm]
  intro T hT
  obtain ⟨hT, hT1⟩ := mem_filter.1 hT
  obtain ⟨c, _, hc⟩ := comp_card h₁ h₂ hT
  rw [id]; omega

theorem pH_le_one (j : ℕ) : pH j ≤ 1 := by
  induction j with
  | zero => rw [pH_zero]
  | succ j ih => exact (pH_step j).1.trans ih

/-- `p_m ≤ exp (d / (m+1)) p_{m+d}`. -/
theorem pH_far (m : ℕ) : ∀ d : ℕ, pH (m + d) ≤ pH m ∧ pH m ≤ Real.exp (d / (m + 1 : ℕ)) * pH (m + d) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨i1, i2⟩ := ih
    obtain ⟨s1, s2⟩ := pH_step (m + d)
    refine ⟨s1.trans i1, i2.trans ?_⟩
    have h1 : (1 : ℝ) + 1 / ((m + d + 1 : ℕ) : ℝ) ≤ Real.exp (1 / (m + 1 : ℕ)) := by
      have h2 : (1 : ℝ) / ((m + d + 1 : ℕ) : ℝ) ≤ 1 / (m + 1 : ℕ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ m + d + 1))
      have := Real.add_one_le_exp (1 / ((m + 1 : ℕ) : ℝ))
      linarith
    have h3 : pH (m + d) ≤ Real.exp (1 / (m + 1 : ℕ)) * pH (m + d + 1) :=
      s2.trans (mul_le_mul_of_nonneg_right h1 (pH_pos _).le)
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos ((d : ℝ) / (m + 1 : ℕ))).le
    refine h4.trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.exp_add, ← add_div]
    push_cast; rfl

/-- **`ψ` with accidental common edges.** -/
theorem psi_extra : ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M₁ M₂ : Perm α} {h n₂ X : ℕ},
    M₁ ∈ mOn S → M₂ ∈ mOn S → S.card = 2 * (h + n₂) → 1 ≤ h → (S.filter fun x => M₁ x = M₂ x).card = 2 * n₂ + X →
      |psiT (typ S M₁ M₂) - pH h| ≤ (C * (1 + X) / h + if h < X then C * √h else 0) * pH h := by
  obtain ⟨_, C, _, hC, hb⟩ := psiT_bound
  refine ⟨6 * C + 4, by positivity, ?_⟩
  intro α _ _ S M₁ M₂ h n₂ X h₁ h₂ hS hh hX
  have hv : Val (typ S M₁ M₂) := typ_pos h₁ h₂
  have hsum := typ_sum h₁ h₂
  have hones := ones_eq h₁ h₂
  rw [hX] at hones
  have h0 : typ S M₁ M₂ ≠ 0 := ne_zero_of_sum (by omega)
  have hle := ones_le_sum hv
  obtain ⟨-, b2⟩ := hb _ hv h0
  obtain ⟨m, hm⟩ : ∃ m, m = bs (typ S M₁ M₂) := ⟨_, rfl⟩
  have hmX : 2 * m + X = 2 * h := by rw [hm]; unfold bs; omega
  rw [← hm] at b2
  set ψ := psiT (typ S M₁ M₂) with hψ
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hph := pH_pos h
  have hpm := pH_pos m
  have hXR : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hψ0 : 0 ≤ ψ := mul_nonneg (pH_pos _).le (rT_nonneg _)
  by_cases hc : h < X
  · rw [if_pos hc]
    have h1 : ψ ≤ 1 + C := by
      have h2 : C / (m : ℝ) * pH m ≤ C := by
        have h3 : C / (m : ℝ) ≤ C := by
          rcases Nat.eq_zero_or_pos m with h4 | h4
          · rw [h4]; simpa using hC
          · exact div_le_self hC (by exact_mod_cast h4)
        exact (mul_le_of_le_one_right (by positivity) (pH_le_one m)).trans h3
      have := (abs_le.1 b2).2
      linarith [pH_le_one m]
    have h2 : 1 ≤ 2 * √(h : ℝ) * pH h := by
      have := inv_pH_le h hh
      rwa [div_le_iff₀ hph] at this
    have h3 : |ψ - pH h| ≤ 1 + C := by
      rw [abs_le]; constructor <;> linarith [pH_le_one h]
    have h4 : (1 + C) * 1 ≤ (1 + C) * (2 * √(h : ℝ) * pH h) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : 0 ≤ (6 * C + 4) * (1 + X) / (h : ℝ) * pH h := by positivity
    have h6 : 0 ≤ √(h : ℝ) * pH h := by positivity
    nlinarith
  · rw [if_neg hc, add_zero]
    push Not at hc
    have hm1 : 1 ≤ m := by omega
    have hm2 : (h : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : h ≤ 2 * m)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hh0 : (0 : ℝ) < h := by linarith
    -- `p_m` against `p_h`
    obtain ⟨d, hd⟩ : ∃ d, h = m + d := ⟨h - m, by omega⟩
    obtain ⟨g1, g2⟩ := pH_far m d
    rw [← hd] at g1 g2
    have hx : (d : ℝ) / (m + 1 : ℕ) ≤ X / h := by
      rw [div_le_div_iff₀ (by positivity) hh0]
      have : d * h ≤ X * (m + 1) := by
        have : 2 * d = X := by omega
        nlinarith
      exact_mod_cast this
    have hx1 : (X : ℝ) / h ≤ 1 := by rw [div_le_one hh0]; exact_mod_cast hc
    have hx0 : (0 : ℝ) ≤ X / h := by positivity
    have hexp : Real.exp ((d : ℝ) / (m + 1 : ℕ)) ≤ 1 + 2 * (X / h) := by
      refine (Real.exp_le_exp.2 hx).trans ?_
      have := Real.abs_exp_sub_one_le (x := (X : ℝ) / h) (by rw [abs_of_nonneg hx0]; exact hx1)
      rw [abs_of_nonneg hx0] at this
      linarith [(abs_le.1 this).2]
    have g3 : pH m ≤ (1 + 2 * (X / h)) * pH h := g2.trans (mul_le_mul_of_nonneg_right hexp hph.le)
    have g4 : pH m ≤ 3 * pH h := g3.trans (mul_le_mul_of_nonneg_right (by linarith) hph.le)
    have g5 : C / (m : ℝ) * pH m ≤ 6 * C / h * pH h := by
      have h1 : C / (m : ℝ) ≤ 2 * C / h := by rw [div_le_div_iff₀ hm0 hh0]; nlinarith
      calc C / (m : ℝ) * pH m ≤ 2 * C / h * (3 * pH h) := mul_le_mul h1 g4 hpm.le (by positivity)
        _ = _ := by ring
    have e : ψ - pH h = (ψ - pH m) + (pH m - pH h) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (b2.trans g5) (le_of_eq (abs_of_nonneg (by linarith)))).trans ?_)
    have h7 : (6 * C + 4) * (1 + X) / (h : ℝ) * pH h = 6 * C / h * pH h + 6 * C * (X / h) * pH h + 4 / h * pH h +
        4 * (X / h) * pH h := by field_simp; ring
    rw [h7]
    have a1 : 0 ≤ 6 * C * (X / h) * pH h := by positivity
    have a2 : 0 ≤ 4 / h * pH h := by positivity
    have a3 : 0 ≤ (X / h) * pH h := by positivity
    linarith

/-! ## Prescribed edges -/

/-- The number of the matchings which close `M₁` and `M₂` and contain the edges of `l`. -/
def cnt (S : Finset α) (M₁ M₂ : Perm α) (l : List (α × α)) : ℕ :=
  ((HH S M₁ M₂).filter fun σ => ∀ e ∈ l, σ e.1 = e.2).card

/-- The two edges have no common point. -/
def Dj (e f : α × α) : Prop := e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

theorem Dj.symm {e f : α × α} (h : Dj e f) : Dj f e := ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem cnt_nil : cnt S M₁ M₂ [] = Q S M₁ M₂ := by
  unfold cnt
  rw [filter_true_of_mem fun σ _ e he => absurd he List.not_mem_nil]; rfl

theorem cnt_congr {l l' : List (α × α)} (h : ∀ e, e ∈ l ↔ e ∈ l') : cnt S M₁ M₂ l = cnt S M₁ M₂ l' := by
  unfold cnt
  refine congrArg card (filter_congr fun σ _ => ?_)
  exact ⟨fun h1 e he => h1 e ((h e).2 he), fun h1 e he => h1 e ((h e).1 he)⟩

theorem cnt_cons (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hS : 2 < S.card) {e : α × α} {l : List (α × α)} (he1 : e.1 ∈ S)
    (he2 : e.2 ∈ S) (hne : e.1 ≠ e.2) (hl : ∀ f ∈ l, Dj e f) :
    cnt S M₁ M₂ (e :: l) = if M₁ e.1 ≠ e.2 ∧ M₂ e.1 ≠ e.2 then
      cnt (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) l else 0 := by
  unfold cnt
  split_ifs with hM
  · refine card_bij' (fun σ _ => swap e.1 e.2 * σ) (fun τ _ => swap e.1 e.2 * τ) (fun σ hσ => ?_) (fun τ hτ => ?_)
      (fun σ _ => swap_mul_self_mul _ _ σ) (fun τ _ => swap_mul_self_mul _ _ τ)
    · obtain ⟨h, hσl⟩ := mem_filter.1 hσ
      obtain ⟨hσ, o1, o2⟩ := mem_HH.1 h
      have hσv := hσl e List.mem_cons_self
      refine mem_filter.2 ⟨mem_HH.2 ⟨swap_mul_mem hσ hne he1 hσv, (one_del h₁ hσ he1 hσv hM.1).1 o1,
        (one_del h₂ hσ he1 hσv hM.2).1 o2⟩, fun f hf => ?_⟩
      have hd := hl f hf
      rw [rest_apply hσ hσv, if_neg (not_or.2 ⟨hd.1.symm, hd.2.2.1.symm⟩)]
      exact hσl f (List.mem_cons_of_mem _ hf)
    · obtain ⟨h, hτl⟩ := mem_filter.1 hτ
      obtain ⟨hτ, o1, o2⟩ := mem_HH.1 h
      obtain ⟨hσ, hσv⟩ := swap_mul_mem' hne he1 he2 hτ
      have e' : swap e.1 e.2 * (swap e.1 e.2 * τ) = τ := swap_mul_self_mul _ _ τ
      refine mem_filter.2 ⟨mem_HH.2 ⟨hσ, (one_del h₁ hσ he1 hσv hM.1).2 ?_, (one_del h₂ hσ he1 hσv hM.2).2 ?_⟩, fun f hf => ?_⟩
      · rw [e']; exact o1
      · rw [e']; exact o2
      · rcases List.mem_cons.1 hf with rfl | hf
        · exact hσv
        · have hd := hl f hf
          rw [Perm.mul_apply, hτl f hf]
          exact swap_apply_of_ne_of_ne hd.2.1.symm hd.2.2.2.symm
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro G hG h
    have hGv := h e List.mem_cons_self
    obtain ⟨hG, o1, o2⟩ := mem_HH.1 hG
    rw [not_and_or, not_not, not_not] at hM
    rcases hM with hM | hM
    · exact not_one hS h₁ hG he1 (hM.trans hGv.symm) o1
    · exact not_one hS h₂ hG he1 (hM.trans hGv.symm) o2

/-- **One more edge.** -/
theorem edge_list : ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] (l : List (α × α)) {S : Finset α}
    {M₁ M₂ : Perm α} {j : ℕ} {y z : α}, M₁ ∈ mOn S → M₂ ∈ mOn S → S.card = 2 * (j + 2) + 2 * l.length → l.Pairwise Dj →
      (∀ e ∈ l, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) → y ∈ S → z ∈ S → y ≠ z → (∀ e ∈ l, Dj (y, z) e) →
      (2 * (j + 1) : ℝ) * cnt S M₁ M₂ ((y, z) :: l) ≤ C * cnt S M₁ M₂ l := by
  obtain ⟨C, hC, h⟩ := edge_ratio
  refine ⟨1 + C, by linarith, ?_⟩
  intro α _ _ l
  induction l with
  | nil =>
    intro S M₁ M₂ j y z h₁ h₂ hS _ _ hy hz hyz _
    rw [List.length_nil, Nat.mul_zero, Nat.add_zero] at hS
    rw [cnt_cons h₁ h₂ (by omega) hy hz hyz fun f hf => absurd hf List.not_mem_nil, cnt_nil]
    dsimp only
    have hQ : (0 : ℝ) ≤ Q S M₁ M₂ := Nat.cast_nonneg _
    split_ifs with hM
    · rw [cnt_nil]
      obtain ⟨g1, g2⟩ := h h₁ h₂ hS hy hz hyz hM.1 hM.2
      by_cases c1 : M₁ y = M₂ y ∨ M₁ z = M₂ z
      · rw [g1 c1]; nlinarith
      · rw [not_or] at c1
        have g3 := g2 c1.1 c1.2
        have hU : (1 : ℝ) ≤ (S.filter fun x => M₁ x ≠ M₂ x).card := by
          exact_mod_cast card_pos.2 ⟨y, mem_filter.2 ⟨hy, c1.1⟩⟩
        have g4 := (le_mul_of_one_le_right (abs_nonneg _) hU).trans g3
        have := (abs_le.1 g4).2
        linarith
    · rw [Nat.cast_zero, mul_zero]; positivity
  | cons e l ih =>
    intro S M₁ M₂ j y z h₁ h₂ hS hp hin hy hz hyz hd
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    obtain ⟨he1, he2, hne⟩ := hin e List.mem_cons_self
    have hde := hd e List.mem_cons_self
    rw [List.length_cons] at hS
    have e1 : cnt S M₁ M₂ ((y, z) :: e :: l) = cnt S M₁ M₂ (e :: (y, z) :: l) :=
      cnt_congr fun f => by simp only [List.mem_cons]; tauto
    rw [e1, cnt_cons h₁ h₂ (by omega) he1 he2 hne fun f hf => by
        rcases List.mem_cons.1 hf with rfl | hf
        exacts [hde.symm, hp1 f hf], cnt_cons h₁ h₂ (by omega) he1 he2 hne hp1]
    split_ifs with hM
    · have hmem : ∀ x ∈ S, x ≠ e.1 → x ≠ e.2 → x ∈ S \ {e.1, e.2} := fun x hx a b => by
        rw [mem_sdiff, mem_insert, mem_singleton]; exact ⟨hx, not_or.2 ⟨a, b⟩⟩
      have hc := card_child (j := j + 1 + l.length + 1) (S := S) (by omega) he1 he2 hne
      refine ih (del_mem h₁ he1 he2 hne hM.1) (del_mem h₂ he1 he2 hne hM.2) (by omega) hp2 (fun f hf => ?_)
        (hmem y hy hde.1 hde.2.1) (hmem z hz hde.2.2.1 hde.2.2.2) hyz fun f hf => hd f (List.mem_cons_of_mem _ hf)
      obtain ⟨a1, a2, a3⟩ := hin f (List.mem_cons_of_mem _ hf)
      have hdf := hp1 f hf
      exact ⟨hmem _ a1 hdf.1.symm hdf.2.2.1.symm, hmem _ a2 hdf.2.1.symm hdf.2.2.2.symm, a3⟩
    · simp

/-- The number of the `G` which close `M₁` and `M₂`, in terms of `ψ`. -/
theorem Q_psi (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hS : S.card = 2 * (j + 1)) :
    (Q S M₁ M₂ : ℝ) = (mOn S).card * pH (j + 1) * psiT (typ S M₁ M₂) := by
  rw [Q_eq h₁ h₂ hS, card_mOn, hS, if_pos (even_two_mul _), show 2 * (j + 1) - 1 = 2 * j + 1 by omega]

end

end HamiltonDecompositions.LH
