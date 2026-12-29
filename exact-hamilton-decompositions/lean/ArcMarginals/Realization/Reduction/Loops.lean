module

public import ArcMarginals.Realization.Reduction.Energy
public import ArcMarginals.Toolbox.Flow.MaxFlow

@[expose] public section

/-!
# Removing the loop arcs
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Reduction

open Finset Toolbox Toolbox.Flow Realization.Slicing

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma massIn_symW (Z : α → β → ℝ) (I : Finset (α ⊕ β)) :
    massIn (symW Z) I = ∑ x, ∑ y, if Sum.inl x ∈ I ∧ Sum.inr y ∈ I then Z x y else 0 := by
  classical
  set F : α × β → Sym2 (α ⊕ β) := fun p => s(Sum.inl p.1, Sum.inr p.2) with hF
  have Finj : Function.Injective F := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [hF, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self, or_false] at h
    rw [h.1, h.2]
  have h1 : ∑ x, ∑ y, (if Sum.inl x ∈ I ∧ Sum.inr y ∈ I then Z x y else 0)
      = ∑ e ∈ univ.image F, if ∀ v ∈ e, v ∈ I then symW Z e else 0 := by
    rw [sum_image fun p _ q _ h => Finj h, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [hF, Sym2.mem_iff, forall_eq_or_imp, forall_eq, symW_lr]
  rw [h1]
  unfold massIn
  rw [sum_filter]
  refine (sum_subset (subset_univ _) fun e _ he => ?_).symm
  have : symW Z e = 0 := by
    induction e using Sym2.ind with
    | h u v =>
      rcases u with x | y <;> rcases v with x' | y'
      · rfl
      · have h : s(Sum.inl x, Sum.inr y') ∈ univ.image F := mem_image.2 ⟨(x, y'), mem_univ _, rfl⟩
        exact absurd h he
      · have h : s(Sum.inr y, Sum.inl x') ∈ univ.image F := mem_image.2 ⟨(x', y), mem_univ _, Sym2.eq_swap⟩
        exact absurd h he
      · rfl
  simp [this]

/-- Loops removed and degrees restored. -/
theorem remove_loops {W0 : α → β → ℝ} (hW : Bistochastic₂ W0) (e : α ≃ β) {θ : ℝ} (θ0 : 0 ≤ θ)
    (θ1 : θ ≤ 1 / 3) (hEF : ∀ f g, ∑ x, W0 x (e x) * (f x - g (e x)) ^ 2 ≤ θ * QW W0 f g) :
    ∃ W' : α → β → ℝ, Bistochastic₂ W' ∧ (∀ x, W' x (e x) = 0) ∧
      ∃ η : ℝ, 0 ≤ η ∧ η ≤ 2 * θ ∧ η ≤ 1 / 2 ∧
      ∀ x y, y ≠ e x → (1 - η) * W0 x y ≤ W' x y ∧ W' x y ≤ (1 + η) * W0 x y := by
  classical
  set η : ℝ := θ / (1 - θ) with hη
  have h1θ : 0 < 1 - θ := by linarith
  have η0 : 0 ≤ η := div_nonneg θ0 h1θ.le
  have η2 : η ≤ 2 * θ := by
    rw [hη, div_le_iff₀ h1θ]
    nlinarith
  have η1 : η ≤ 1 / 2 := by
    rw [hη, div_le_iff₀ h1θ]; linarith
  set Wf : α → β → ℝ := fun x y => if y = e x then 0 else W0 x y with hWf
  have Wf0 : ∀ x y, 0 ≤ Wf x y := fun x y => by
    simp only [hWf]; split_ifs; exacts [le_rfl, hW.nonneg x y]
  set δ : α → ℝ := fun x => W0 x (e x) with hδ
  have δ0 : ∀ x, 0 ≤ δ x := fun x => hW.nonneg _ _
  have δ1 : ∀ x, δ x ≤ 1 := fun x =>
    (single_le_sum (f := fun y => W0 x y) (fun y _ => hW.nonneg x y) (mem_univ (e x))).trans_eq (hW.row x)
  have rowf : ∀ x, ∑ y, Wf x y = 1 - δ x := by
    intro x
    have : ∀ y, Wf x y = W0 x y - if y = e x then W0 x (e x) else 0 := by
      intro y; simp only [hWf]; split_ifs with h <;> simp [h]
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, hW.row, hδ]
  have colf : ∀ y, ∑ x, Wf x y = 1 - δ (e.symm y) := by
    intro y
    have : ∀ x, Wf x y = W0 x y - if x = e.symm y then W0 (e.symm y) y else 0 := by
      intro x
      by_cases h : x = e.symm y
      · subst h
        simp [hWf]
      · have h' : y ≠ e x := fun c => h (by rw [c, e.symm_apply_apply])
        simp [hWf, h, h']
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, hW.col, hδ, Equiv.apply_symm_apply]
  set cap : α → β → ℝ := fun x y => 2 * η * Wf x y with hcap
  have cap0 : ∀ x y, 0 ≤ cap x y := fun x y => mul_nonneg (by linarith) (Wf0 x y)
  set d : α ⊕ β → ℝ := Sum.elim (fun x => η + (1 - η) * δ x) (fun y => η + (1 - η) * δ (e.symm y)) with hd
  have d0 : ∀ v, 0 ≤ d v := by
    rintro (x | y) <;> simp only [hd, Sum.elim_inl, Sum.elim_inr] <;>
      exact add_nonneg η0 (mul_nonneg (by linarith) (δ0 _))
  have symW0 : ∀ (Z : α → β → ℝ), (∀ x y, 0 ≤ Z x y) → ∀ s, 0 ≤ symW Z s := by
    intro Z hZ s
    induction s using Sym2.ind with
    | h u v => cases u <;> cases v <;> simp [hZ]
  set E := univ.filter fun s : Sym2 (α ⊕ β) => symW cap s ≠ 0 with hE
  have hcapW : IsWeight E (symW cap) :=
    ⟨symW0 cap cap0, fun s hs => by
      by_contra h
      exact hs (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  have hbip : ∀ u v, s(u, v) ∈ E → ((u.isLeft = true) ↔ ¬ (v.isLeft = true)) := by
    intro u v h
    have h' := (mem_filter.1 h).2
    rcases u with x | y <;> rcases v with x' | y'
    · exact absurd rfl h'
    · simp
    · simp
    · exact absurd rfl h'
  have splitd : ∀ I : Finset (α ⊕ β), ∑ v ∈ I, d v =
      (∑ x, if Sum.inl x ∈ I then η + (1 - η) * δ x else 0) +
      ∑ y, if Sum.inr y ∈ I then η + (1 - η) * δ (e.symm y) else 0 := by
    intro I
    have h : ∑ v ∈ I, d v = ∑ v, if v ∈ I then d v else 0 := by rw [sum_ite_mem, univ_inter]
    rw [h, Fintype.sum_sum_type]
    rfl
  have hLR : ∑ y, (η + (1 - η) * δ (e.symm y)) = ∑ x, (η + (1 - η) * δ x) :=
    Equiv.sum_comp e.symm (fun x => η + (1 - η) * δ x)
  have hflow := (toolFlow (α ⊕ β) inferInstance inferInstance E (fun v => v.isLeft = true) (symW cap) d hbip
    hcapW d0 (by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [hd, Sum.isLeft_inl, Sum.isLeft_inr, Sum.elim_inl, Sum.elim_inr, if_true,
        Bool.false_eq_true, if_false, sum_const_zero, add_zero, zero_add]
      exact hLR.symm)).2 (by
    intro I
    set A : α → ℝ := fun x => if Sum.inl x ∈ I then 1 else 0 with hA
    set C : β → ℝ := fun y => if Sum.inr y ∈ I then 1 else 0 with hC
    have A01 : ∀ x, A x = 0 ∨ A x = 1 := fun x => by simp only [hA]; split_ifs <;> simp
    have C01 : ∀ y, C y = 0 ∨ C y = 1 := fun y => by simp only [hC]; split_ifs <;> simp
    have tot : ∑ v, d v = 2 * ∑ x, (η + (1 - η) * δ x) := by
      rw [Fintype.sum_sum_type]
      simp only [hd, Sum.elim_inl, Sum.elim_inr]
      rw [hLR]; ring
    have dI : ∑ v ∈ I, d v = (∑ x, A x * (η + (1 - η) * δ x)) +
        ∑ x, C (e x) * (η + (1 - η) * δ x) := by
      rw [splitd]
      congr 1
      · exact sum_congr rfl fun x _ => by simp only [hA]; split_ifs <;> simp
      · rw [← Equiv.sum_comp e]
        refine sum_congr rfl fun x _ => ?_
        simp only [hC, e.symm_apply_apply]; split_ifs <;> simp
    have mass : massIn (symW cap) I = 2 * η * ∑ x, ∑ y, Wf x y * (A x * C y) := by
      rw [massIn_symW, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [hA, hC, hcap]
      by_cases h1 : Sum.inl x ∈ I <;> by_cases h2 : Sum.inr y ∈ I <;> simp [h1, h2]
    -- sizes of the two sides
    set X := ∑ x, ∑ y, Wf x y * (A x * C y) with hX
    set Y := ∑ x, ∑ y, Wf x y * ((1 - A x) * (1 - C y)) with hY
    have XY : X - Y = (∑ x, C (e x) * (1 - δ x)) - ∑ x, (1 - A x) * (1 - δ x) := by
      have h1 : ∑ x, ∑ y, Wf x y * C y = ∑ x, C (e x) * (1 - δ x) := by
        rw [sum_comm, ← Equiv.sum_comp e]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, colf, e.symm_apply_apply, mul_comm]
      have h2 : ∑ x, ∑ y, Wf x y * (1 - A x) = ∑ x, (1 - A x) * (1 - δ x) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, rowf, mul_comm]
      rw [← h1, ← h2, hX, hY]
      simp only [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    set Δ := ∑ x, δ x * (C (e x) - (1 - A x)) with hΔ
    have key : (∑ v ∈ I, d v) - (∑ v, d v) / 2 = η * (X - Y) + Δ := by
      rw [dI, tot, XY, hΔ]
      rw [show (2 * ∑ x, (η + (1 - η) * δ x)) / 2 = ∑ x, (η + (1 - η) * δ x) by ring]
      simp only [mul_sub, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    -- the energy of the cut
    set f : α → ℝ := fun x => 1 - A x with hf
    have hQ : QW W0 f C = QW Wf f C + ∑ x, δ x * (f x - C (e x)) ^ 2 := by
      have : ∀ x, ∑ y, W0 x y * (f x - C y) ^ 2 =
          (∑ y, Wf x y * (f x - C y) ^ 2) + δ x * (f x - C (e x)) ^ 2 := by
        intro x
        have h : ∀ y, W0 x y * (f x - C y) ^ 2 = Wf x y * (f x - C y) ^ 2 +
            if y = e x then δ x * (f x - C (e x)) ^ 2 else 0 := by
          intro y; simp only [hWf, hδ]; split_ifs with h <;> simp [h]
        simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      unfold QW
      simp only [this, sum_add_distrib]
    have hQf : QW Wf f C = X + Y := by
      unfold QW
      rw [hX, hY, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rcases A01 x with h1 | h1 <;> rcases C01 y with h2 | h2 <;> simp [hf, h1, h2]
    have ΔE : Δ ≤ ∑ x, δ x * (f x - C (e x)) ^ 2 := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (δ0 x)
      rcases A01 x with h1 | h1 <;> rcases C01 (e x) with h2 | h2 <;> simp [hf, h1, h2]
    have hE' := hEF f C
    rw [hQ, hQf] at hE'
    have Eη : ∑ x, δ x * (f x - C (e x)) ^ 2 ≤ η * (X + Y) := by
      rw [hη, div_mul_eq_mul_div, le_div_iff₀ h1θ]
      change ∑ x, δ x * (f x - C (e x)) ^ 2 ≤ θ * _ at hE'
      linarith
    rw [key, mass]
    have := ΔE.trans Eη
    nlinarith)
  obtain ⟨M, hM, hMcap, hMd⟩ := hflow
  have Mll : ∀ x x', M s(Sum.inl x, Sum.inl x') = 0 := fun x x' =>
    le_antisymm (hMcap _) (hM.nonneg _)
  have Mrr : ∀ y y', M s(Sum.inr y, Sum.inr y') = 0 := fun y y' =>
    le_antisymm (hMcap _) (hM.nonneg _)
  have Mrow : ∀ x, ∑ y, M s(Sum.inl x, Sum.inr y) = η + (1 - η) * δ x := by
    intro x
    have h := hMd (Sum.inl x)
    unfold wdeg at h
    rw [Fintype.sum_sum_type] at h
    simpa only [Mll, sum_const_zero, zero_add, hd, Sum.elim_inl] using h
  have Mcol : ∀ y, ∑ x, M s(Sum.inl x, Sum.inr y) = η + (1 - η) * δ (e.symm y) := by
    intro y
    have h := hMd (Sum.inr y)
    unfold wdeg at h
    rw [Fintype.sum_sum_type] at h
    simp only [Mrr, sum_const_zero, add_zero, hd, Sum.elim_inr] at h
    rw [← h]
    exact sum_congr rfl fun x _ => by rw [Sym2.eq_swap]
  set W' : α → β → ℝ := fun x y => (1 - η) * Wf x y + M s(Sum.inl x, Sum.inr y) with hW'
  have Mle : ∀ x y, M s(Sum.inl x, Sum.inr y) ≤ 2 * η * Wf x y := fun x y => hMcap _
  have loop0 : ∀ x, W' x (e x) = 0 := by
    intro x
    have h0 : Wf x (e x) = 0 := by simp [hWf]
    have h1 := Mle x (e x)
    rw [h0, mul_zero] at h1
    simp only [hW', h0, mul_zero, zero_add]
    exact le_antisymm h1 (hM.nonneg _)
  refine ⟨W', ⟨fun x y => add_nonneg (mul_nonneg (by linarith) (Wf0 x y)) (hM.nonneg _), fun x => ?_,
    fun y => ?_⟩, loop0, η, η0, η2, η1, fun x y hy => ?_⟩
  · simp only [hW', sum_add_distrib, ← mul_sum, rowf, Mrow]; ring
  · simp only [hW', sum_add_distrib, ← mul_sum, colf, Mcol]; ring
  · have h0 : Wf x y = W0 x y := by simp [hWf, hy]
    have h1 := Mle x y
    have h2 : 0 ≤ M s(Sum.inl x, Sum.inr y) := hM.nonneg _
    simp only [hW', h0] at h1 ⊢
    constructor <;> nlinarith

/-- The reduced matrix is admissible with one class. -/
theorem reduced_admissible {W0 W' : α → β → ℝ} (e : α ≃ β) {a B D θ η : ℝ} {nn : ℕ → ℕ} {n : ℕ}
    (hW : Bistochastic₂ W0) (hW' : Bistochastic₂ W') (loop : ∀ x, W' x (e x) = 0)
    (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 3)
    (close : ∀ x y, y ≠ e x → (1 - η) * W0 x y ≤ W' x y ∧ W' x y ≤ (1 + η) * W0 x y)
    (hEF : ∀ f g, ∑ x, W0 x (e x) * (f x - g (e x)) ^ 2 ≤ θ * QW W0 f g)
    (hn : 3 ≤ n) (hna : 2 ≤ (n : ℝ) ^ (a / 2)) (hD : 0 ≤ D)
    (hsize : Real.log (Fintype.card α) ≤ (n : ℝ) ^ D)
    (hgap : HasBlockGap W0 univ univ ((n : ℝ) ^ (-B)))
    (hfloor : ∀ x y, W0 x y ≠ 0 → (n : ℝ) ^ (-D) ≤ W0 x y)
    (hloc : ∀ C : ℕ, nn C ≤ n → ∀ (S : Finset α) (T : Finset β),
      (S.card : ℝ) ≤ (n : ℝ) ^ C → (T.card : ℝ) ≤ (n : ℝ) ^ C → LocalNormLE W0 S T ((n : ℝ) ^ (-a))) :
    Admissible (a / 2) (B + 1) (D + 1) nn n (fun x z : α => W' x (e z)) 1 (fun _ => 0) := by
  classical
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have cls : ∀ i : ZMod 1, classOf (fun _ : α => (0 : ZMod 1)) i = univ := fun i =>
    filter_true_of_mem fun x _ => Subsingleton.elim _ _
  have up : ∀ x y, W' x y ≤ (1 + η) * W0 x y := by
    intro x y
    rcases eq_or_ne y (e x) with h | h
    · rw [h, loop]; exact mul_nonneg (by linarith) (hW.nonneg _ _)
    · exact (close x y h).2
  have bist : Bistochastic (fun x z : α => W' x (e z)) :=
    { nonneg := fun x z => hW'.nonneg _ _
      row := fun x => (Equiv.sum_comp e (fun y => W' x y)).trans (hW'.row x)
      col := fun z => hW'.col (e z) }
  refine
    { bisto := bist
      diag := loop
      size := hsize.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      r_pos := le_rfl
      r_le := by
        rw [Nat.cast_one]
        exact Real.one_le_rpow hn1 (by linarith)
      card_eq := fun i j => by rw [cls, cls]
      step := fun _ _ _ => Subsingleton.elim _ _
      gap := fun i => ?_
      floor := fun x z h => ?_
      localNorm := fun C hC S T hS hT => ?_ }
  · rw [cls, cls]
    intro f g
    set g' : β → ℝ := fun y => g (e.symm y) with hg'
    obtain ⟨m, hm⟩ := hgap f g'
    refine ⟨m, ?_⟩
    have eg : ∑ y, (g' y - m) ^ 2 = ∑ z, (g z - m) ^ 2 := by
      rw [← Equiv.sum_comp e]; simp [hg']
    have eQ : ∑ x, ∑ z, W' x (e z) * (f x - g z) ^ 2 = QW W' f g' := by
      refine sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp e (fun y => W' x y * (f x - g' y) ^ 2)]
      simp [hg']
    rw [eg] at hm
    change _ * (_ + _) ≤ QW W0 f g' at hm
    rw [eQ]
    have key : QW W0 f g' ≤ 3 * QW W' f g' := by
      have h1 : (1 - η) * (QW W0 f g' - ∑ x, W0 x (e x) * (f x - g' (e x)) ^ 2) ≤ QW W' f g' := by
        have : ∀ x, (1 - η) * (∑ y, W0 x y * (f x - g' y) ^ 2 - W0 x (e x) * (f x - g' (e x)) ^ 2)
            ≤ ∑ y, W' x y * (f x - g' y) ^ 2 := by
          intro x
          rw [← sum_erase_add univ _ (mem_univ (e x)), add_sub_cancel_right, mul_sum,
            ← sum_erase_add univ (fun y => W' x y * (f x - g' y) ^ 2) (mem_univ (e x)), loop, zero_mul,
            add_zero]
          refine sum_le_sum fun y hy => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (close x y (ne_of_mem_erase hy)).1 (sq_nonneg _)
        unfold QW
        rw [← sum_sub_distrib, mul_sum]
        exact sum_le_sum fun x _ => this x
      have h2 := hEF f g'
      have Q0 : 0 ≤ QW W0 f g' := sum_nonneg fun x _ => sum_nonneg fun y _ =>
        mul_nonneg (hW.nonneg _ _) (sq_nonneg _)
      have h3 : 2 / 3 * QW W0 f g' ≤ QW W0 f g' - ∑ x, W0 x (e x) * (f x - g' (e x)) ^ 2 := by
        have := mul_le_mul_of_nonneg_right θ1 Q0
        linarith
      have h4 := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - η by linarith) h3 (by positivity) (by linarith)
      linarith
    have e1 : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ := by
      rw [neg_add, Real.rpow_add hn0, Real.rpow_neg_one]
    have S0 : 0 ≤ (n : ℝ) ^ (-B) * (∑ x, (f x - m) ^ 2 + ∑ z, (g z - m) ^ 2) :=
      mul_nonneg (by positivity) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _))
    have inv3 : (n : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hnR
    rw [e1, mul_right_comm]
    have := mul_le_mul_of_nonneg_left inv3 S0
    linarith
  · have h1 : W0 x (e z) ≠ 0 := by
      intro h0
      apply h
      have h2 := up x (e z)
      rw [h0, mul_zero] at h2
      exact le_antisymm h2 (hW'.nonneg _ _)
    have h2 : e z ≠ e x := fun c => h (by change W' x (e z) = 0; rw [c]; exact loop x)
    have h3 := (close x (e z) h2).1
    have h4 := hfloor x (e z) h1
    refine le_trans ?_ h3
    have e1 : (n : ℝ) ^ (-(D + 1)) = (n : ℝ) ^ (-D) * (n : ℝ)⁻¹ := by
      rw [neg_add, Real.rpow_add hn0, Real.rpow_neg_one]
    have inv3 : (n : ℝ)⁻¹ ≤ 1 - η := (inv_anti₀ (by norm_num) hnR).trans (by norm_num; linarith)
    rw [e1, mul_comm (1 - η)]
    exact mul_le_mul h4 inv3 (by positivity) (hW.nonneg _ _)
  · intro f g
    set g' : β → ℝ := fun y => g (e.symm y) with hg'
    set T' := T.image e with hT'
    have hT'c : (T'.card : ℝ) ≤ (n : ℝ) ^ C := by rwa [hT', card_image_of_injective _ e.injective]
    have h1 := hloc C hC S T' hS hT'c (fun x => |f x|) (fun y => |g' y|)
    simp only [sq_abs] at h1
    have sumT : ∀ F : β → ℝ, ∑ y ∈ T', F y = ∑ z ∈ T, F (e z) := fun F => by
      rw [hT', sum_image fun _ _ _ _ h => e.injective h]
    simp only [sumT, hg', e.symm_apply_apply] at h1
    set Z := ∑ x ∈ S, ∑ z ∈ T, W0 x (e z) * |f x| * |g z| with hZ
    have Z0 : 0 ≤ Z := sum_nonneg fun x _ => sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hW.nonneg _ _) (abs_nonneg _)) (abs_nonneg _)
    have h2 : |∑ x ∈ S, ∑ z ∈ T, W' x (e z) * f x * g z| ≤ (1 + η) * Z := by
      rw [hZ, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hW'.nonneg _ _), ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (up _ _) (abs_nonneg _)) (abs_nonneg _)
    have hb : (1 + η) * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2)) := by
      have e1 : (n : ℝ) ^ (-(a / 2)) = (n : ℝ) ^ (-a) * (n : ℝ) ^ (a / 2) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      rw [e1, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    set F := ∑ x ∈ S, f x ^ 2 with hF
    set G := ∑ z ∈ T, g z ^ 2 with hG
    have FG : 0 ≤ F * G := mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : (∑ x ∈ S, ∑ z ∈ T, W' x (e z) * f x * g z) ^ 2 ≤ ((1 + η) * Z) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : Z ^ 2 ≤ ((n : ℝ) ^ (-a)) ^ 2 * (F * G) := by rw [← mul_assoc]; exact h1
    have h5 : ((1 + η) * (n : ℝ) ^ (-a)) ^ 2 ≤ ((n : ℝ) ^ (-(a / 2))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hb 2
    refine h3.trans ?_
    rw [mul_assoc, mul_pow]
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans ?_
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right h5 FG

end Realization.Reduction
