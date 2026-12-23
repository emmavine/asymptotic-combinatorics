module

public import ArcMarginals.Realization.SlicingEstimates.Tools

@[expose] public section

/-!
# The walk on the places: powers, balls and slow functions
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Matrix

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {W : α → β → ℝ}

/-- The walk as a matrix. -/
noncomputable def Mw (W : α → β → ℝ) : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.of (placeWalk W)

@[simp] lemma Mw_apply (u v : α ⊕ β) : Mw W u v = placeWalk W u v := rfl

lemma pw_symm (u v : α ⊕ β) : placeWalk W u v = placeWalk W v u := by
  unfold placeWalk; rw [Sym2.eq_swap]

lemma pw_nonneg (hW : Bistochastic₂ W) (u v : α ⊕ β) : 0 ≤ placeWalk W u v := by
  cases u <;> cases v <;> simp [placeWalk, hW.nonneg]

lemma pw_sum (hW : Bistochastic₂ W) (u : α ⊕ β) : ∑ v, placeWalk W u v = 1 := by
  rcases u with x | y
  · simp only [placeWalk, Fintype.sum_sum_type, symW_ll, symW_lr, sum_const_zero, zero_add]
    exact hW.row x
  · simp only [placeWalk, Fintype.sum_sum_type, symW_rr, symW_rl, sum_const_zero, add_zero]
    exact hW.col y

lemma pw_sum' (hW : Bistochastic₂ W) (v : α ⊕ β) : ∑ u, placeWalk W u v = 1 := by
  simp only [fun u => pw_symm (W := W) u v]; exact pw_sum hW v

lemma Mpow_symm (j : ℕ) (u v : α ⊕ β) : (Mw W ^ j) u v = (Mw W ^ j) v u := by
  have h : (Mw W).IsSymm := Matrix.IsSymm.ext fun i k => pw_symm k i
  exact (h.pow j).apply v u

lemma Mpow_nonneg (hW : Bistochastic₂ W) (j : ℕ) (u v : α ⊕ β) : 0 ≤ (Mw W ^ j) u v := by
  induction j generalizing u v with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun w _ => mul_nonneg (ih _ _) (pw_nonneg hW _ _)

lemma Mpow_row (hW : Bistochastic₂ W) (j : ℕ) (u : α ⊕ β) : ∑ v, (Mw W ^ j) u v = 1 := by
  induction j with
  | zero => simp [Matrix.one_apply]
  | succ j ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, Mw_apply, pw_sum hW, mul_one, ih]

lemma Mpow_col (hW : Bistochastic₂ W) (j : ℕ) (v : α ⊕ β) : ∑ u, (Mw W ^ j) u v = 1 := by
  simp only [fun u => Mpow_symm (W := W) j u v]; exact Mpow_row hW j v

/-! ## Balls -/

/-- Neighbours of a place, and itself. -/
noncomputable def near (W : α → β → ℝ) (v : α ⊕ β) : Finset (α ⊕ β) :=
  univ.filter fun z => (1 + Mw W) v z ≠ 0

/-- The ball of radius `j`. -/
noncomputable def ball (W : α → β → ℝ) (j : ℕ) (v : α ⊕ β) : Finset (α ⊕ β) :=
  univ.filter fun z => ((1 + Mw W) ^ j) v z ≠ 0

lemma A_nonneg (hW : Bistochastic₂ W) (u v : α ⊕ β) : 0 ≤ (1 + Mw W) u v := by
  rw [Matrix.add_apply, Matrix.one_apply, Mw_apply]
  have := pw_nonneg hW u v
  split_ifs <;> linarith

lemma Apow_nonneg (hW : Bistochastic₂ W) (j : ℕ) (u v : α ⊕ β) : 0 ≤ ((1 + Mw W) ^ j) u v := by
  induction j generalizing u v with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun w _ => mul_nonneg (ih _ _) (A_nonneg hW _ _)

lemma Apow_symm (j : ℕ) (u v : α ⊕ β) : ((1 + Mw W) ^ j) u v = ((1 + Mw W) ^ j) v u := by
  have h : (1 + Mw W).IsSymm := isSymm_one.add (Matrix.IsSymm.ext fun i k => pw_symm k i)
  exact (h.pow j).apply v u

lemma ball_symm (j : ℕ) (u v : α ⊕ β) : u ∈ ball W j v ↔ v ∈ ball W j u := by
  simp only [ball, mem_filter, mem_univ, true_and, Apow_symm j v u]

lemma ball_comp (hW : Bistochastic₂ W) (i j : ℕ) {u v z : α ⊕ β} (h1 : u ∈ ball W i v)
    (h2 : z ∈ ball W j u) : z ∈ ball W (i + j) v := by
  simp only [ball, mem_filter, mem_univ, true_and] at *
  rw [pow_add, Matrix.mul_apply]
  refine (lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (Apow_nonneg hW _ _ _) h1.symm)
    (lt_of_le_of_ne (Apow_nonneg hW _ _ _) h2.symm)) ?_).ne'
  exact single_le_sum (f := fun w => ((1 + Mw W) ^ i) v w * ((1 + Mw W) ^ j) w z)
    (fun w _ => mul_nonneg (Apow_nonneg hW _ _ _) (Apow_nonneg hW _ _ _)) (mem_univ u)

lemma self_mem_ball (hW : Bistochastic₂ W) (j : ℕ) (v : α ⊕ β) : v ∈ ball W j v := by
  induction j with
  | zero => simp [ball]
  | succ j ih =>
    refine ball_comp hW j 1 ih ?_
    have := pw_nonneg hW v v
    simp only [ball, pow_one, mem_filter, mem_univ, true_and, Matrix.add_apply, Matrix.one_apply_eq,
      Mw_apply]
    exact (by linarith : (0 : ℝ) < 1 + placeWalk W v v).ne'

lemma adj_mem_ball {u v : α ⊕ β} (hW : Bistochastic₂ W) (h : placeWalk W u v ≠ 0) : v ∈ ball W 1 u := by
  have := pw_nonneg hW u v
  have h0 : 0 < placeWalk W u v := lt_of_le_of_ne this h.symm
  simp only [ball, pow_one, mem_filter, mem_univ, true_and, Matrix.add_apply, Matrix.one_apply,
    Mw_apply]
  refine (lt_of_lt_of_le h0 (le_add_of_nonneg_left ?_)).ne'
  split_ifs <;> norm_num

lemma ball_mono (hW : Bistochastic₂ W) {i j : ℕ} (h : i ≤ j) (v : α ⊕ β) : ball W i v ⊆ ball W j v := by
  intro z hz
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ball_comp hW i d hz (self_mem_ball hW d z)

lemma ball_card (j : ℕ) {d : ℕ} (hd : ∀ u, (near W u).card ≤ d) (v : α ⊕ β) :
    (ball W j v).card ≤ d ^ j := by
  induction j with
  | zero =>
    rw [pow_zero]
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [ball, pow_zero, mem_filter, mem_univ, true_and, Matrix.one_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not] at ha hb
    rw [← ha, ← hb]
  | succ j ih =>
    have sub : ball W (j + 1) v ⊆ (ball W j v).biUnion (near W) := by
      intro z hz
      simp only [ball, mem_filter, mem_univ, true_and, pow_succ, Matrix.mul_apply] at hz
      obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero hz
      exact mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hw⟩,
        mem_filter.2 ⟨mem_univ _, right_ne_zero_of_mul hw⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ d fun w _ => hd w).trans ?_
    rw [smul_eq_mul, pow_succ]
    exact Nat.mul_le_mul_right _ ih

lemma Mpow_ball (hW : Bistochastic₂ W) (j : ℕ) {u v : α ⊕ β} (h : (Mw W ^ j) u v ≠ 0) :
    v ∈ ball W j u := by
  have le : ∀ j (u v : α ⊕ β), (Mw W ^ j) u v ≤ ((1 + Mw W) ^ j) u v := by
    intro j
    induction j with
    | zero => intro u v; simp
    | succ j ih =>
      intro u v
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine sum_le_sum fun w _ => mul_le_mul (ih u w) ?_ (pw_nonneg hW _ _) (Apow_nonneg hW _ _ _)
      rw [Matrix.add_apply, Matrix.one_apply]
      split_ifs <;> linarith
  refine mem_filter.2 ⟨mem_univ _, (lt_of_lt_of_le ?_ (le j u v)).ne'⟩
  exact lt_of_le_of_ne (Mpow_nonneg hW _ _ _) h.symm

/-! ## Entries of powers -/

lemma half_norm {γ δ : Type} [Fintype γ] [Fintype δ] (V : γ → δ → ℝ) (h : δ → ℝ) (S : Finset γ)
    (T : Finset δ) {b : ℝ} (hL : LocalNormLE V S T b)
    (hS : ∀ x, ∑ y, V x y * h y ≠ 0 → x ∈ S) (hT : ∀ y, h y ≠ 0 → y ∈ T) :
    ∑ x, (∑ y, V x y * h y) ^ 2 ≤ b ^ 2 * ∑ y, h y ^ 2 := by
  set f : γ → ℝ := fun x => ∑ y, V x y * h y with hf
  have e1 : ∑ x ∈ S, ∑ y ∈ T, V x y * f x * h y = ∑ x, f x ^ 2 := by
    have : ∀ x, ∑ y ∈ T, V x y * f x * h y = f x ^ 2 := by
      intro x
      rw [sq]
      conv_rhs => arg 2; rw [hf]
      simp only
      rw [mul_sum, sum_subset (subset_univ T) fun y _ hy => by
        rw [show h y = 0 from Classical.byContradiction fun c => hy (hT y c), mul_zero]]
      exact sum_congr rfl fun y _ => by ring
    rw [sum_congr rfl fun x _ => this x]
    refine sum_subset (subset_univ S) fun x _ hx => ?_
    rw [show f x = 0 from Classical.byContradiction fun c => hx (hS x c)]; ring
  have e2 : ∑ x ∈ S, f x ^ 2 = ∑ x, f x ^ 2 :=
    sum_subset (subset_univ S) fun x _ hx => by
      rw [show f x = 0 from Classical.byContradiction fun c => hx (hS x c)]; ring
  have h1 := hL f h
  rw [e1, e2] at h1
  have h2 : ∑ y ∈ T, h y ^ 2 ≤ ∑ y, h y ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have X0 : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : (∑ x, f x ^ 2) * (∑ x, f x ^ 2) ≤ (b ^ 2 * ∑ y, h y ^ 2) * ∑ x, f x ^ 2 := by
    refine le_trans (le_of_eq (sq _).symm) (h1.trans ?_)
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg b) X0)
    linarith
  rcases eq_or_lt_of_le X0 with c | c
  · rw [← c]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  · exact le_of_mul_le_mul_right h3 c

/-- Columns of `P^j` have norm at most `b^j`, if supports of size `d^J` have local norm `≤ b`. -/
lemma Mpow_col_sq (hW : Bistochastic₂ W) {d J : ℕ} (hd : ∀ u, (near W u).card ≤ d) (d1 : 1 ≤ d)
    {b : ℝ} (hloc : ∀ (S : Finset α) (T : Finset β), S.card ≤ d ^ J → T.card ≤ d ^ J → LocalNormLE W S T b)
    (v : α ⊕ β) : ∀ j ≤ J, ∑ u, (Mw W ^ j) u v ^ 2 ≤ (b ^ 2) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp [Matrix.one_apply]
  | succ j ih =>
    intro hj
    set h : α ⊕ β → ℝ := fun u => (Mw W ^ j) u v with hh
    set f : α ⊕ β → ℝ := fun u => (Mw W ^ (j + 1)) u v with hfd
    have fh : ∀ u, f u = ∑ w, placeWalk W u w * h w := by
      intro u
      simp only [hfd, hh, pow_succ', Matrix.mul_apply, Mw_apply]
    have supp : ∀ i ≤ J, ∀ u, (Mw W ^ i) u v ≠ 0 → u ∈ ball W i v := by
      intro i _ u hu
      rw [Mpow_symm] at hu
      exact Mpow_ball hW i hu
    have small : ∀ i ≤ J, ∀ (γ : Type) [Fintype γ] (e : γ → α ⊕ β), Function.Injective e →
        ∀ (g : α ⊕ β → ℝ), (∀ u, g u ≠ 0 → u ∈ ball W i v) →
        (univ.filter fun x => g (e x) ≠ 0).card ≤ d ^ J := by
      intro i hi γ _ e he g hg
      refine le_trans (card_le_card_of_injOn (t := ball W i v) e
        (fun x hx => hg _ (mem_filter.1 hx).2) he.injOn) ?_
      exact (ball_card i hd v).trans (Nat.pow_le_pow_right d1 hi)
    have hfS := supp (j + 1) hj
    have hhS := supp j (by omega)
    have fl : ∀ x, f (Sum.inl x) = ∑ y, W x y * h (Sum.inr y) := by
      intro x
      rw [fh, Fintype.sum_sum_type]
      simp [placeWalk]
    have fr : ∀ y, f (Sum.inr y) = ∑ x, W x y * h (Sum.inl x) := by
      intro y
      rw [fh, Fintype.sum_sum_type]
      simp [placeWalk]
    have h1 : ∑ x, f (Sum.inl x) ^ 2 ≤ b ^ 2 * ∑ y, h (Sum.inr y) ^ 2 := by
      simp only [fl]
      refine half_norm W (fun y => h (Sum.inr y)) (univ.filter fun x => f (Sum.inl x) ≠ 0)
        (univ.filter fun y => h (Sum.inr y) ≠ 0) (hloc _ _ ?_ ?_) (fun x hx => ?_) (fun y hy => ?_)
      · exact small _ hj α Sum.inl Sum.inl_injective f hfS
      · exact small j (by omega) β Sum.inr Sum.inr_injective h hhS
      · exact mem_filter.2 ⟨mem_univ _, by rwa [fl]⟩
      · exact mem_filter.2 ⟨mem_univ _, hy⟩
    have h2 : ∑ y, f (Sum.inr y) ^ 2 ≤ b ^ 2 * ∑ x, h (Sum.inl x) ^ 2 := by
      simp only [fr]
      refine half_norm (fun y x => W x y) (fun x => h (Sum.inl x))
        (univ.filter fun y => f (Sum.inr y) ≠ 0) (univ.filter fun x => h (Sum.inl x) ≠ 0) ?_
        (fun y hy => ?_) (fun x hx => ?_)
      · intro f' g'
        have := hloc (univ.filter fun x => h (Sum.inl x) ≠ 0) (univ.filter fun y => f (Sum.inr y) ≠ 0)
          (small j (by omega) α Sum.inl Sum.inl_injective h hhS)
          (small _ hj β Sum.inr Sum.inr_injective f hfS) g' f'
        rw [sum_comm]
        have e : ∀ y ∈ univ.filter (fun y => f (Sum.inr y) ≠ 0), ∀ x, W x y * f' y * g' x
            = W x y * g' x * f' y := fun y _ x => by ring
        rw [sum_congr rfl fun x _ => sum_congr rfl fun y hy => e y hy x]
        linarith
      · exact mem_filter.2 ⟨mem_univ _, by rwa [fr]⟩
      · exact mem_filter.2 ⟨mem_univ _, hx⟩
    change ∑ u, f u ^ 2 ≤ _
    have ih' : ∑ u, h u ^ 2 ≤ (b ^ 2) ^ j := ih (by omega)
    rw [Fintype.sum_sum_type] at ih' ⊢
    rw [pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih' (sq_nonneg b))
    linarith

/-- entries of `P^J`. -/
lemma Mpow_entry (hW : Bistochastic₂ W) {d J : ℕ} (hd : ∀ u, (near W u).card ≤ d) (d1 : 1 ≤ d)
    {b : ℝ} (b0 : 0 ≤ b)
    (hloc : ∀ (S : Finset α) (T : Finset β), S.card ≤ d ^ J → T.card ≤ d ^ J → LocalNormLE W S T b)
    (u v : α ⊕ β) : (Mw W ^ J) u v ≤ b ^ J := by
  have h := Mpow_col_sq hW hd d1 hloc v J le_rfl
  have h1 : (Mw W ^ J) u v ^ 2 ≤ (b ^ J) ^ 2 := by
    refine le_trans (single_le_sum (f := fun u => (Mw W ^ J) u v ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ u)) (h.trans_eq ?_)
    rw [← pow_mul, ← pow_mul, mul_comm]
  have := (sq_le_sq₀ (Mpow_nonneg hW J u v) (pow_nonneg b0 J)).1 h1
  exact this

/-! ## Mass of a slow function -/

/-- Weighted mass of `P^j v`. -/
lemma mass_le (hW : Bistochastic₂ W) (j : ℕ) (h v : α ⊕ β → ℝ) (h0 : ∀ x, 0 ≤ h x) {mx : ℝ}
    (hmx : ∀ y, ((Mw W ^ j) *ᵥ h) y ≤ mx) :
    ∑ x, h x * ((Mw W ^ j) *ᵥ v) x ^ 2 ≤ mx * ∑ y, v y ^ 2 := by
  have jensen : ∀ x, ((Mw W ^ j) *ᵥ v) x ^ 2 ≤ ∑ y, (Mw W ^ j) x y * v y ^ 2 := by
    intro x
    have := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (r := fun y => (Mw W ^ j) x y * v y)
      (f := fun y => (Mw W ^ j) x y) (g := fun y => (Mw W ^ j) x y * v y ^ 2)
      (fun y _ => Mpow_nonneg hW _ _ _)
      (fun y _ => mul_nonneg (Mpow_nonneg hW _ _ _) (sq_nonneg _)) (fun y _ => by ring)
    rw [Mpow_row hW, one_mul] at this
    exact this
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (jensen x) (h0 x)).trans ?_
  have e : ∑ x, h x * ∑ y, (Mw W ^ j) x y * v y ^ 2 = ∑ y, ((Mw W ^ j) *ᵥ h) y * v y ^ 2 := by
    simp only [mul_sum, Matrix.mulVec, dotProduct, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [Mpow_symm j y x]; ring
  rw [e, mul_sum]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hmx y) (sq_nonneg _)

end Realization.Slicing
