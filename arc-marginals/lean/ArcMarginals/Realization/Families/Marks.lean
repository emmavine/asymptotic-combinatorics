module

public import ArcMarginals.Realization.Families.Rank
public import ArcMarginals.Realization.Routing.WalkMarks

@[expose] public section

/-!
# Marks of `K` kinds, pairwise separated
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Families

open Finset Toolbox Toolbox.Skel Toolbox.Paths Realization.Network Realization.RoutingMain
  Realization.System Realization.Routing

open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {a B D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ}
  {lev : ι → ZMod k} {P : ι → ι → ℝ} {Γ : SimpleGraph ι} {h : ℕ}

/-- The matrix used for the kind `c`. -/
def kindM (P : ι → ι → ℝ) {K : ℕ} (c : Fin K) : ι → ι → ℝ := if c.val = 1 then fun x y => P y x else P

/-- What holds on a supported outcome. -/
structure Marked3 (lev : ι → ZMod k) (P : ι → ι → ℝ) (Γ : SimpleGraph ι) (Hs t h : ℕ) (χ : ℝ) {K : ℕ}
    (S : Fin K → Finset ι) : Prop where
  sep : ∀ c c' x y, x ∈ S c → y ∈ S c' → Near Γ Hs x y → x = y ∧ c = c'
  test : ∀ c j, t ≤ 2 * j → j ≤ t → ∀ v, χ / 4 ≤ iterP (kindM P c) j (Network.ind (S c)) v ∧
    iterP (kindM P c) j (Network.ind (S c)) v ≤ 3 * χ
  mass : Mass (fam lev P) h (univ.biUnion S) (2 ^ h * (3 * χ * K))

theorem marks_exist (H : Rank a B D cd nn n h k lev P Γ) {K Hs t : ℕ} {χ : ℝ} (K1 : 1 ≤ K) (χ0 : 0 ≤ χ)
    (χ1 : χ ≤ 1) (bb1 : bb cd a n ≤ 1) (bpos : 0 < bb cd a n) (ht : 2 * h = t)
    (hb : ((((mD D n + 1) ^ Hs * K : ℕ)) : ℝ) * χ ≤ 1 / 4)
    (small : ((((t + 1) * K + 1) * Fintype.card ι : ℕ) : ℝ) *
      (((((mD D n + 1) ^ Hs * K) * ((mD D n + 1) ^ Hs * K) + 2 : ℕ) : ℝ) *
        Real.exp (-(χ / (8 * ((((mD D n + 1) ^ Hs * K) * ((mD D n + 1) ^ Hs * K) + 1 : ℕ) : ℝ) *
          (2 ^ h * bb cd a n ^ h))))) ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℝ) (S : Ω → Fin K → Finset ι),
      (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧ (∀ c x, Realization.prob q (fun ω => x ∈ S ω c) ≤ 2 * χ) ∧
      ∀ ω, q ω ≠ 0 → Marked3 lev P Γ Hs t h χ (S ω) := by
  have W := H.walk
  set bnd := (mD D n + 1) ^ Hs * K with hbnd
  set N : ι × Fin K → Finset (ι × Fin K) := fun p => ball Γ Hs p.1 ×ˢ univ with hN
  have memN : ∀ p p' : ι × Fin K, p' ∈ N p ↔ Near Γ Hs p.1 p'.1 := fun p p' => by
    simp [hN, mem_ball]
  have self : ∀ p, p ∈ N p := fun p => (memN p p).2 (Near.refl _ _ _)
  have sym : ∀ p p', p' ∈ N p → p ∈ N p' := fun p p' m => (memN p' p).2 ((memN p p').1 m).symm
  have card : ∀ p, (N p).card ≤ bnd := fun p => by
    rw [hN]
    dsimp only
    rw [card_product, card_univ, Fintype.card_fin, hbnd]
    exact Nat.mul_le_mul_right _ (card_ball H.deg _ _)
  -- the symmetrized matrix
  set M : ι → ι → ℝ := fun x y => P x y + P y x with hM
  have M0 : ∀ x y, 0 ≤ M x y := fun x y => add_nonneg (W.nonneg _ _) (W.nonneg _ _)
  have Msum : ∀ j u, iterP M j (fun _ => (1 : ℝ)) u = 2 ^ j := by
    intro j
    induction j with
    | zero => intro u; rfl
    | succ j ih =>
      intro u
      change ∑ y, M u y * iterP M j (fun _ => (1 : ℝ)) y = 2 ^ (j + 1)
      rw [sum_congr rfl fun y _ => by rw [ih y], ← sum_mul]
      simp only [hM, sum_add_distrib, W.row, W.col]
      rw [pow_succ]; ring
  have Msym : ∀ x y, M x y = M y x := fun x y => add_comm _ _
  have flip : ∀ (j : ℕ) (x y : ι), iterP M j (Network.ind {x}) y = iterP M j (Network.ind {y}) x := by
    intro j x y
    have e : (fun x y => M y x) = M := funext fun x => funext fun y => Msym y x
    have h := iter_transpose M j x y
    rw [e] at h; exact h.symm
  have Mcol : ∀ y, (univ.filter fun x => M x y ≠ 0).card ≤ 2 * mD D n := by
    intro y
    refine (card_le_card (t := (univ.filter fun x => P x y ≠ 0) ∪ univ.filter fun x => P y x ≠ 0)
      fun x hx => ?_).trans ((card_union_le _ _).trans ?_)
    · have h := (mem_filter.1 hx).2
      rw [mem_union, mem_filter, mem_filter]
      by_cases c : P x y = 0
      · exact Or.inr ⟨mem_univ _, by simpa [hM, c] using h⟩
      · exact Or.inl ⟨mem_univ _, c⟩
    · have c := H.col y
      have r := H.row y
      omega
  have Mnorm : ∀ S T : Finset ι, S.card ≤ (2 * mD D n) ^ h → T.card ≤ (2 * mD D n) ^ h →
      LocalNormLE M S T (2 * bb cd a n) := by
    intro S T hS hT f g
    have h0 := H.norm 0 S T hS hT f g
    have h1 := H.norm 1 S T hS hT f g
    change (∑ x ∈ S, ∑ y ∈ T, P x y * f x * g y) ^ 2 ≤ _ at h0
    change (∑ x ∈ S, ∑ y ∈ T, P y x * f x * g y) ^ 2 ≤ _ at h1
    have e : ∑ x ∈ S, ∑ y ∈ T, M x y * f x * g y =
        ∑ x ∈ S, ∑ y ∈ T, P x y * f x * g y + ∑ x ∈ S, ∑ y ∈ T, P y x * f x * g y := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => by simp only [hM]; ring
    rw [e]
    nlinarith [sq_nonneg (∑ x ∈ S, ∑ y ∈ T, P x y * f x * g y - ∑ x ∈ S, ∑ y ∈ T, P y x * f x * g y)]
  have Ment : ∀ x y, iterP M h (Network.ind {x}) y ≤ 2 ^ h * bb cd a n ^ h := by
    intro x y
    have e := entry_pow (P := M) (m := 2 * mD D n) (J := h) (b := 2 * bb cd a n) (by have := H.m1; omega)
      Mcol (by have := bpos; positivity) Mnorm x y
    rwa [mul_pow] at e
  -- the entries of the walk of `h` steps and more
  have word : ∀ (i : Fin 3) (x y : ι), iterP (fam lev P i) h (indS {x}) y ≤ bb cd a n ^ h := by
    intro i x y
    have h1 := H.word (List.replicate h i) (by simp) x y
    rw [List.length_replicate] at h1
    rwa [iter_op]
  have same : ∀ S : Finset ι, Network.ind S = indS S := fun S => funext fun z => by
    unfold Network.ind indS; split_ifs <;> rfl
  have Ms : ∀ c : Fin K, Stoch (kindM P c) := fun c => by
    unfold kindM; split_ifs; exacts [W.stochT, W.stoch]
  have ent : ∀ (c : Fin K) j, t ≤ 2 * j → j ≤ t → ∀ x y, iterP (kindM P c) j (Network.ind {x}) y ≤ bb cd a n ^ h := by
    intro c j j1 j2 x y
    have hj : h ≤ j := by omega
    have base : ∀ z, iterP (kindM P c) h (Network.ind {x}) z ≤ bb cd a n ^ h := by
      intro z
      rw [same]
      unfold kindM
      split_ifs
      · exact word 1 x z
      · exact word 0 x z
    have e : j = (j - h) + h := by omega
    rw [e, iter_add]
    exact iter_le (Ms c) base _ _
  have etapos : 0 < bb cd a n ^ h := pow_pos bpos h
  set η := 2 ^ h * bb cd a n ^ h with hη
  have η0 : 0 < η := mul_pos (by positivity) etapos
  have ηle : bb cd a n ^ h ≤ η := le_mul_of_one_le_left etapos.le (one_le_pow₀ one_le_two)
  -- the tests
  set ρ1 := {r : Fin (t + 1) × ι × Fin K // t ≤ 2 * r.1.val}
  set w : ρ1 ⊕ ι → ι × Fin K → ℝ := fun r p => Sum.elim
    (fun r => if p.2 = r.1.2.2 then iterP (kindM P r.1.2.2) r.1.1.val (Network.ind {p.1}) r.1.2.1 else 0)
    (fun v => iterP M h (Network.ind {p.1}) v) r with hw
  have wsum1 : ∀ (r : ρ1) (f : ι × Fin K → ℝ), ∑ p, w (.inl r) p * f p =
      ∑ x, iterP (kindM P r.1.2.2) r.1.1.val (Network.ind {x}) r.1.2.1 * f (x, r.1.2.2) := by
    intro r f
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [hw, Sum.elim_inl, ite_mul, zero_mul]
    rw [sum_ite_eq' univ r.1.2.2, if_pos (mem_univ _)]
  have one1 : ∀ r : ρ1, ∑ p, w (.inl r) p = 1 := fun r => by
    have h := wsum1 r fun _ => 1
    simp only [mul_one] at h
    rw [h, sum_ind_one (Ms _)]
  have wsum2 : ∀ (v : ι) (f : ι → ℝ), ∑ p, w (.inr v) p * f p.1 = ∑ x, iterP M h (Network.ind {x}) v * (K * f x) := by
    intro v f
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [hw, Sum.elim_inr]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have Mind : ∀ (S : Finset ι) v, ∑ x ∈ S, iterP M h (Network.ind {x}) v = iterP M h (Network.ind S) v := fun S v =>
    (iter_ind S h v).symm
  have Mone : ∀ v, ∑ x, iterP M h (Network.ind {x}) v = 2 ^ h := fun v => by
    rw [Mind]
    have e : Network.ind (univ : Finset ι) = fun _ => (1 : ℝ) := funext fun x => if_pos (mem_univ x)
    rw [e, Msum]
  have one2 : ∀ v : ι, ∑ p, w (.inr v) p = K * 2 ^ h := fun v => by
    have h := wsum2 v fun _ => 1
    simp only [mul_one] at h
    rw [h, ← sum_mul, Mone]; ring
  have wge : ∀ r, 1 ≤ ∑ p, w r p := by
    rintro (r | v)
    · exact (one1 r).ge
    · rw [one2]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast K1) (one_le_pow₀ one_le_two)
  have w0 : ∀ r p, 0 ≤ w r p := by
    rintro (r | v) p
    · simp only [hw, Sum.elim_inl]
      split_ifs
      exacts [iter_nonneg (Ms _).nonneg (Network.ind_nonneg _) _ _, le_rfl]
    · exact iter_nonneg M0 (Network.ind_nonneg _) _ _
  have wη : ∀ r p, w r p ≤ η := by
    rintro (r | v) p
    · simp only [hw, Sum.elim_inl]
      split_ifs
      swap
      · exact η0.le
      exact (ent _ _ r.2 (Nat.lt_succ_iff.1 r.1.1.isLt) _ _).trans ηle
    · exact Ment _ _
  have small' : ∑ r, ((bnd * bnd + 2 : ℕ) : ℝ) *
      Real.exp (-(χ * (∑ p, w r p) / (8 * ((bnd * bnd + 1 : ℕ) : ℝ) * η))) ≤ 1 / 2 := by
    refine le_trans ?_ small
    have each : ∀ r ∈ (univ : Finset (ρ1 ⊕ ι)), ((bnd * bnd + 2 : ℕ) : ℝ) *
        Real.exp (-(χ * (∑ p, w r p) / (8 * ((bnd * bnd + 1 : ℕ) : ℝ) * η))) ≤
        ((bnd * bnd + 2 : ℕ) : ℝ) * Real.exp (-(χ / (8 * ((bnd * bnd + 1 : ℕ) : ℝ) * η))) := by
      intro r _
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right χ0 (wge r)) (by positivity)
    refine (sum_le_card_nsmul _ _ _ each).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
    rw [card_univ, Fintype.card_sum]
    have h := Fintype.card_subtype_le fun r : Fin (t + 1) × ι × Fin K => t ≤ 2 * r.1.val
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    refine (Nat.add_le_add_right h _).trans (le_of_eq ?_)
    ring
  obtain ⟨q, q0, q1, qp, Q⟩ := marks_law (N := N) χ0 χ1 self sym card hb w (fun _ => η) (fun _ => η0)
    w0 wη small'
  set S : (ι × Fin K → Bool) → Fin K → Finset ι := fun ω c => univ.filter fun x => Routing.Kept N ω (x, c) with hS
  have qx : ∀ (c : Fin K) x, Realization.prob q (fun ω => x ∈ S ω c) ≤ 2 * χ := by
    intro c x
    refine le_trans ?_ (qp (x, c))
    unfold Realization.prob
    refine sum_le_sum fun ω _ => ?_
    by_cases h : x ∈ S ω c
    · rw [if_pos h, if_pos ((mem_filter.1 h).2.1)]
    · rw [if_neg h]; split_ifs; exacts [q0 ω, le_rfl]
  refine ⟨_, inferInstance, q, S, q0, q1, qx, fun ω hω => ?_⟩
  have alone : ∀ p p' : ι × Fin K, Routing.Kept N ω p → Routing.Kept N ω p' → p' ∈ N p → p' = p := by
    intro p p' h h' mem
    by_contra ne
    have := h.2 p' mem ne
    rw [h'.1] at this
    exact Bool.noConfusion this
  refine ⟨fun c c' x y hx hy near => ?_, fun c j j1 j2 v => ?_, ?_⟩
  · have e := alone (x, c) (y, c') (mem_filter.1 hx).2 (mem_filter.1 hy).2 ((memN _ _).2 near)
    exact ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
  · set r : ρ1 := ⟨(⟨j, by omega⟩, v, c), j1⟩ with hr
    have h := Q ω hω (.inl r)
    rw [one1, mul_one, mul_one, wsum1 r, wsum1 r] at h
    have val : iterP (kindM P c) j (Network.ind (S ω c)) v =
        ∑ x, iterP (kindM P c) j (Network.ind {x}) v * Routing.one (Routing.Kept N ω (x, c)) := by
      rw [iter_ind, hS]
      dsimp only
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by unfold Routing.one; split_ifs <;> simp
    rw [val]
    refine ⟨h.1, le_trans (sum_le_sum fun x _ => ?_) h.2⟩
    refine mul_le_mul_of_nonneg_left ?_ (iter_nonneg (Ms c).nonneg (Network.ind_nonneg _) _ _)
    unfold Routing.one
    by_cases k : Routing.Kept N ω (x, c)
    · rw [if_pos k, if_pos k.1]
    · rw [if_neg k]; split_ifs <;> norm_num
  · have c0 : (0 : ℝ) ≤ 2 ^ h * (3 * χ * K) := mul_nonneg (by positivity) (mul_nonneg
      (mul_nonneg (by norm_num) χ0) (Nat.cast_nonneg _))
    refine mass_of_eq (mats W) c0 fun l hl x => ?_
    have le : ∀ i x y, fam lev P i x y ≤ M x y := by
      intro i x y
      have h1 := W.nonneg x y
      have h2 := W.nonneg y x
      fin_cases i
      · change P x y ≤ P x y + P y x; linarith
      · change P y x ≤ P x y + P y x; linarith
      · exact Q0_le W x y
    have dom : ∀ (l : List (Fin 3)) (f : ι → ℝ), (∀ z, 0 ≤ f z) → ∀ x,
        op (fam lev P) l f x ≤ iterP M l.length f x := by
      intro l f f0
      induction l with
      | nil => exact fun x => le_rfl
      | cons i l ih =>
        intro x
        change ∑ y, fam lev P i x y * op (fam lev P) l f y ≤ ∑ y, M x y * iterP M l.length f y
        exact sum_le_sum fun y _ => mul_le_mul (le i x y) (ih y) (op_nonneg (mats W) f0 _ _) (M0 _ _)
    refine (dom l _ (indS_nn _) x).trans ?_
    rw [hl, ← same]
    set U := univ.biUnion (S ω) with hU
    have val : iterP M h (Network.ind U) x = ∑ z, iterP M h (Network.ind {z}) x * Network.ind U z := by
      rw [iter_ind, ← sum_filter_of_ne (s := univ) (p := fun z => z ∈ U)]
      · rw [filter_mem_eq_inter, univ_inter]
        exact sum_congr rfl fun z hz => by rw [show Network.ind U z = 1 from if_pos hz, mul_one]
      · intro z _ nz
        by_contra c
        exact nz (by rw [show Network.ind U z = 0 from if_neg c, mul_zero])
    have upper := (Q ω hω (.inr x)).2
    rw [one2] at upper
    have lhs : ∑ p, w (.inr x) p * Routing.one (ω p = true) =
        ∑ z, iterP M h (Network.ind {z}) x * ∑ c : Fin K, Routing.one (ω (z, c) = true) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun c _ => by simp only [hw, Sum.elim_inr]
    rw [lhs] at upper
    have pt : ∀ z, Network.ind U z ≤ ∑ c : Fin K, Routing.one (ω (z, c) = true) := by
      intro z
      have nn : ∀ c : Fin K, 0 ≤ Routing.one (ω (z, c) = true) := fun c => by unfold Routing.one; split_ifs <;> norm_num
      unfold Network.ind
      split_ifs with m
      swap
      · exact sum_nonneg fun c _ => nn c
      obtain ⟨c, -, hc⟩ := mem_biUnion.1 m
      refine le_trans ?_ (single_le_sum (fun c _ => nn c) (mem_univ c))
      exact (if_pos (mem_filter.1 hc).2.1).ge
    rw [val]
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (pt z)
      (iter_nonneg M0 (Network.ind_nonneg _) _ _)).trans (upper.trans_eq ?_)
    ring

end Realization.Families
