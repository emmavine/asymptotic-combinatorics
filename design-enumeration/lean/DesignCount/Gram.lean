module

public import DesignCount.Statement
public import DesignCount.Kernel

@[expose] public section

/-!
# The determinant of the incidence matrix

In the standard basis the matrix `Aᵀ A` is triangular. Its determinant is a product of
binomial coefficients, which is the value used in the Gaussian factor.
-/

namespace DesignCount

open Finset Matrix

variable {n t q : ℕ}

/-- The number of blocks above a set. -/
theorem card_above (W : Finset (Fin n)) (hq : q ≤ n) :
    ((univ.powersetCard q).filter (W ⊆ ·)).card = (n - W.card).choose (n - q) := by
  have hW : W.card ≤ n := by simpa using card_le_univ W
  rcases le_or_gt W.card q with h | h
  · rw [card_between (subset_univ W) h, card_univ, Fintype.card_fin]
    rw [← Nat.choose_symm (by omega)]
    congr 1
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega), card_eq_zero, filter_eq_empty_iff]
    intro B hB hWB
    have := card_le_card hWB
    rw [(mem_powersetCard.mp hB).2] at this
    omega

/-- Expansion of the number of blocks above `a ∪ S` by the subsets of `S` inside `a`. -/
theorem above_expand {a S : Finset (Fin n)} (ha : a.card = t) (hS : S.card ≤ t)
    (htq : t < q) (hn : 2 * q ≤ n) :
    ((univ.powersetCard q).filter (a ∪ S ⊆ ·)).card =
      ∑ R ∈ S.powerset, if R ⊆ a then (n - t - S.card).choose (n - q - R.card) else 0 := by
  rw [card_above _ (by omega), ← sum_filter]
  have h₁ : S.powerset.filter (· ⊆ a) = (a ∩ S).powerset := by
    ext R; simp [subset_inter_iff, and_comm]
  have hc := card_union_add_card_inter a S
  have hl : (a ∩ S).card ≤ S.card := card_le_card inter_subset_right
  have h₂ : n - (a ∪ S).card = (a ∩ S).card + (n - t - S.card) := by omega
  rw [h₁, sum_powerset_apply_card (fun r => (n - t - S.card).choose (n - q - r)), h₂,
    Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (a ∩ S).card.choose i * (n - t - S.card).choose j)]
  symm
  refine sum_subset (fun x hx => ?_) fun x hx hx' => ?_
  · rw [mem_range] at hx ⊢; omega
  · rw [mem_range] at hx hx'
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]

noncomputable section

/-- Coefficient of `[R]` in the image of `[S]`. -/
def entry (t q n i r : ℕ) : ℝ :=
  ((q - i).choose (t - i) : ℝ) * ((n - t - i).choose (n - q - r) : ℝ)

/-- The indicator of the sets above `S`, as a matrix with `t`-sets as rows. -/
def above (t n : ℕ) : Matrix (Blocks t n) (Finset (Fin n)) ℝ :=
  Matrix.of fun a S => if S ⊆ a.1 then 1 else 0

theorem sum_blocks (f : Finset (Fin n) → ℝ) :
    ∑ B : Blocks q n, f B.1 = ∑ B ∈ univ.powersetCard q, f B := by
  exact (sum_subtype _ (fun B => by simp [mem_powersetCard]) f).symm

theorem incidence_above (S : Finset (Fin n)) (hS : S.card ≤ t) (B : Blocks q n) :
    (incidence t q n * above t n) B S =
      if S ⊆ B.1 then ((q - S.card).choose (t - S.card) : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [incidence, above, Matrix.of_apply, ← ite_and, ite_mul, one_mul, zero_mul]
  rw [sum_blocks (q := t) fun a => if a ⊆ B.1 ∧ S ⊆ a then (1 : ℝ) else 0, sum_boole]
  have h : (univ.powersetCard t).filter (fun a => a ⊆ B.1 ∧ S ⊆ a) =
      (B.1.powersetCard t).filter (S ⊆ ·) := by
    ext a; simp [mem_powersetCard]; tauto
  rw [h]
  split_ifs with hSB
  · rw [card_between hSB hS, B.2]
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun a ha hSa => hSB (hSa.trans (mem_powersetCard.mp ha).1)

/-- The image of `[S]` under `Aᵀ A`. -/
theorem gram_above (htq : t < q) (hn : 2 * q ≤ n) (S : Finset (Fin n)) (hS : S.card ≤ t)
    (a : Blocks t n) :
    ((incidence t q n).transpose * incidence t q n * above t n) a S =
      ∑ R ∈ S.powerset, entry t q n S.card R.card * above t n a R := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [incidence_above S hS, Matrix.transpose_apply]
  simp only [incidence, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← ite_and]
  rw [sum_blocks (q := q) fun B => if a.1 ⊆ B ∧ S ⊆ B then
    ((q - S.card).choose (t - S.card) : ℝ) else 0, ← sum_filter, sum_const]
  have h := above_expand a.2 hS htq hn
  simp only [union_subset_iff] at h
  rw [h, nsmul_eq_mul, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun R _ => ?_
  simp only [entry, above, Matrix.of_apply]
  split_ifs <;> push_cast <;> ring

/-- The matrix of `Aᵀ A` in the standard basis. -/
def triangle (t q n : ℕ) : Matrix (standards (univ : Finset (Fin n)) t)
    (standards (univ : Finset (Fin n)) t) ℝ :=
  Matrix.of fun R S => if R.1 ⊆ S.1 then entry t q n S.1.card R.1.card else 0

/-- The change of basis. -/
def change (t n : ℕ) : Matrix (Blocks t n) (standards (univ : Finset (Fin n)) t) ℝ :=
  Matrix.of fun a S => above t n a S.1

theorem gram_change (htq : t < q) (hn : 2 * q ≤ n) :
    (incidence t q n).transpose * incidence t q n * change t n =
      change t n * triangle t q n := by
  ext a S
  have hS := (mem_standards.mp S.2)
  have h := gram_above htq hn S.1 hS.2.1 a
  rw [Matrix.mul_apply] at h ⊢
  rw [show (∑ j, ((incidence t q n).transpose * incidence t q n) a j * change t n j S) =
    ∑ j, ((incidence t q n).transpose * incidence t q n) a j * above t n j S.1 from rfl, h,
    Matrix.mul_apply]
  simp only [triangle, change, Matrix.of_apply, mul_ite, mul_zero]
  rw [sum_coe_sort (standards univ t) fun R : Finset (Fin n) =>
    if R ⊆ S.1 then above t n a R * entry t q n S.1.card R.card else 0, ← sum_filter]
  refine sum_congr ?_ fun R _ => mul_comm _ _
  ext R
  simp only [mem_powerset, mem_filter]
  exact ⟨fun hR => ⟨standards_down S.2 hR, hR⟩, fun hR => hR.2⟩

theorem change_injective (hn : 2 * t ≤ n) (x : standards (univ : Finset (Fin n)) t → ℝ)
    (hx : change t n *ᵥ x = 0) : x = 0 := by
  have hc : (univ : Finset (Fin n)).card = n := by simp
  have hi := (basis (G := ℝ) (univ : Finset (Fin n)) t (by omega)).2
  let g : Finset (Fin n) → ℝ := fun S => if h : S ∈ standards univ t then x ⟨S, h⟩ else 0
  have hg : ∀ S, S ∉ standards univ t → g S = 0 := fun S hS => dif_neg hS
  have h := hi g (fun S hS => by
      rw [hc, show min t (n - t) = t by omega] at hS; exact hg S hS)
    fun R hR => by
      have h₁ := congrFun hx ⟨R, (mem_powersetCard.mp hR).2⟩
      rw [Matrix.mulVec, dotProduct] at h₁
      have h₂ : ∀ S : standards (univ : Finset (Fin n)) t,
          change t n ⟨R, (mem_powersetCard.mp hR).2⟩ S * x S =
            if S.1 ⊆ R then g S.1 else 0 := fun S => by
        simp only [change, above, Matrix.of_apply, ite_mul, one_mul, zero_mul, g, dif_pos S.2]
      rw [sum_congr rfl fun S _ => h₂ S,
        sum_coe_sort (standards univ t) fun S => if S ⊆ R then g S else 0, ← sum_filter] at h₁
      rw [spread, ← Pi.zero_apply (M := fun _ => ℝ) (⟨R, (mem_powersetCard.mp hR).2⟩ : Blocks t n),
        ← h₁]
      symm
      refine sum_subset (fun S hS => mem_powerset.mpr (mem_filter.mp hS).2) fun S hS hS' => ?_
      exact hg S fun h => hS' (mem_filter.mpr ⟨h, mem_powerset.mp hS⟩)
  funext S
  have h' := congrFun h S.1
  simpa only [g, dif_pos S.2, Pi.zero_apply] using h'

theorem card_blocks (q n : ℕ) : Fintype.card (Blocks q n) = n.choose q := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem det_triangle : (triangle t q n).det =
    ∏ S ∈ standards (univ : Finset (Fin n)) t, entry t q n S.card S.card := by
  classical
  have h : (triangle t q n).BlockTriangular fun S => toColex S.1 := by
    intro R S hRS
    refine if_neg fun h => absurd hRS (not_lt.mpr ?_)
    exact Finset.Colex.toColex_le_toColex_of_subset h
  rw [h.det, prod_image fun R _ S _ hRS => Subtype.ext (toColex_inj.mp hRS)]
  rw [← prod_coe_sort (standards (univ : Finset (Fin n)) t) fun S => entry t q n S.card S.card]
  refine prod_congr rfl fun S _ => ?_
  have : Unique {R : standards (univ : Finset (Fin n)) t // toColex R.1 = toColex S.1} :=
    ⟨⟨⟨S, rfl⟩⟩, fun R => Subtype.ext (Subtype.ext (toColex_inj.mp R.2))⟩
  rw [det_unique]
  have hd : (default : {R : standards (univ : Finset (Fin n)) t //
      toColex R.1 = toColex S.1}).1 = S :=
    Subtype.ext (toColex_inj.mp (default : {R : standards (univ : Finset (Fin n)) t //
      toColex R.1 = toColex S.1}).2)
  change triangle t q n (default : {R : standards (univ : Finset (Fin n)) t //
      toColex R.1 = toColex S.1}).1 (default : {R : standards (univ : Finset (Fin n)) t //
      toColex R.1 = toColex S.1}).1 = _
  rw [hd]
  exact if_pos (Finset.Subset.refl _)

/-- The number of standard sets of each size. -/
theorem card_standards_size (hn : 2 * t ≤ n) {i : ℕ} (hi : i ≤ t) :
    ((standards (univ : Finset (Fin n)) t).filter (·.card = i)).card = mult n i := by
  have hc : (univ : Finset (Fin n)).card = n := by simp
  have h₁ := card_standards (univ : Finset (Fin n)) (k := i) (by omega)
  rw [hc] at h₁
  rcases i with _ | i
  · have : (standards (univ : Finset (Fin n)) t).filter (·.card = 0) = {∅} := by
      ext S
      simp only [mem_filter, mem_standards, mem_singleton, card_eq_zero]
      exact ⟨fun h => h.2, fun h => by subst h; simp [Standard]⟩
    rw [this]
    simp [mult]
  · have h₂ := card_standards (univ : Finset (Fin n)) (k := i) (by omega)
    rw [hc] at h₂
    have hsub : standards (univ : Finset (Fin n)) i ⊆ standards univ (i + 1) := fun S hS => by
      rw [mem_standards] at hS ⊢
      exact ⟨hS.1, by omega, hS.2.2⟩
    have : (standards (univ : Finset (Fin n)) t).filter (·.card = i + 1) =
        standards univ (i + 1) \ standards univ i := by
      ext S
      simp only [mem_filter, mem_sdiff, mem_standards]
      constructor
      · rintro ⟨⟨h, -, h'⟩, h''⟩
        exact ⟨⟨h, h''.le, h'⟩, fun h => by omega⟩
      · rintro ⟨⟨h, h'', h'⟩, hne⟩
        have : ¬ S.card ≤ i := fun hl => hne ⟨h, hl, h'⟩
        exact ⟨⟨h, by omega, h'⟩, by omega⟩
    rw [this, card_sdiff_of_subset hsub, h₁, h₂]
    simp [mult]

/-- **The determinant of `Aᵀ A`.** -/
theorem det_gram (htq : t < q) (hn : 2 * q ≤ n) :
    ((incidence t q n).transpose * incidence t q n).det =
      ∏ i ∈ range (t + 1), (((q - i).choose (t - i) : ℝ) *
        ((n - t - i).choose (q - t) : ℝ)) ^ mult n i := by
  classical
  have hc : (univ : Finset (Fin n)).card = n := by simp
  have hcard : Fintype.card (Blocks t n) =
      Fintype.card (standards (univ : Finset (Fin n)) t) := by
    rw [card_blocks, Fintype.card_coe, card_standards _ (by omega), hc]
  let e := Fintype.equivOfCardEq hcard
  let P := (change t n).submatrix id e
  have hP : P.det ≠ 0 := by
    intro h
    obtain ⟨x, hx, hPx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hx
    have h₁ : change t n *ᵥ (x ∘ e.symm) = 0 := by
      rw [← hPx]
      funext a
      simp only [P, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact (Fintype.sum_equiv e _ _ fun i => by simp).symm
    have h₂ := change_injective (by omega) _ h₁
    funext a
    simpa using congrFun h₂ (e a)
  have h : (incidence t q n).transpose * incidence t q n * P =
      P * (triangle t q n).submatrix e e := by
    have := congrArg (fun M => M.submatrix id e) (gram_change htq hn)
    rw [← Matrix.submatrix_mul_equiv _ _ id e e] at this
    rw [← this]
    ext a S
    simp [P, Matrix.mul_apply]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm P.det] at hd
  rw [mul_right_cancel₀ hP hd, Matrix.det_submatrix_equiv_self, det_triangle]
  rw [← prod_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card) (t := range (t + 1))
    fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_standards.mp hS).2.1)]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [prod_congr rfl fun S hS => by rw [(mem_filter.mp hS).2], prod_const,
    card_standards_size (by omega) hi', entry]
  congr 3
  rw [← Nat.choose_symm (by omega)]
  congr 1
  omega

end

end DesignCount
