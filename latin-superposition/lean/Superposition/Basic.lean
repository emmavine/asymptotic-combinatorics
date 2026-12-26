module

public import Superposition.Statement

/-!
# Pairs of symbols and their targets; the mean

`par J c x` is the column of the symbol `c` in the row `x`. The family `par J` is a Latin square again. The pair of
symbols `(c, i)` appears in the superposition if and only if `V (par J c x) = par K i (U x)` for some row `x`. For a
fixed `U` this says that `V` meets the permutation `tg a b U (c, i) = b i * U * (a c)⁻¹`, where `a = par J`, `b = par K`.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-! ## Averages over permutations -/

/-- The average over the permutations of `Fin n`. -/
noncomputable def av (f : Perm (Fin n) → ℝ) : ℝ := (∑ σ, f σ) / n.factorial

theorem fact_pos (n : ℕ) : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos

theorem av_const (c : ℝ) : av (fun _ : Perm (Fin n) => c) = c := by
  unfold av
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (fact_pos n).ne']

theorem av_add (f g : Perm (Fin n) → ℝ) : av (fun σ => f σ + g σ) = av f + av g := by
  unfold av; rw [sum_add_distrib, add_div]

theorem av_sub (f g : Perm (Fin n) → ℝ) : av (fun σ => f σ - g σ) = av f - av g := by
  unfold av; rw [sum_sub_distrib, sub_div]

theorem av_mul (c : ℝ) (f : Perm (Fin n) → ℝ) : av (fun σ => c * f σ) = c * av f := by
  unfold av; rw [← mul_sum, mul_div_assoc]

theorem av_sum {ι : Type*} (s : Finset ι) (f : ι → Perm (Fin n) → ℝ) :
    av (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, av (f i) := by
  unfold av; rw [sum_comm, sum_div]

theorem av_mono {f g : Perm (Fin n) → ℝ} (h : ∀ σ, f σ ≤ g σ) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) (fact_pos n).le

theorem av_nonneg {f : Perm (Fin n) → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun σ _ => h σ) (fact_pos n).le

theorem abs_av_le (f : Perm (Fin n) → ℝ) : |av f| ≤ av fun σ => |f σ| := by
  unfold av
  rw [abs_div, abs_of_pos (fact_pos n)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (fact_pos n).le

/-- Invariance under composition with fixed permutations on both sides. -/
theorem av_comp (α β : Perm (Fin n)) (f : Perm (Fin n) → ℝ) : av (fun σ => f (α * σ * β)) = av f := by
  unfold av
  congr 1
  exact Fintype.sum_bijective (fun σ => α * σ * β)
    ((Group.mulRight_bijective β).comp (Group.mulLeft_bijective α)) _ _ fun _ => rfl

theorem average_eq (f : Perm (Fin n) → Perm (Fin n) → ℝ) : average f = av fun U => av fun V => f U V := by
  unfold average av
  rw [← sum_div, div_div, sq]

/-! ## The columns of a symbol -/

theorem col_bijective {J : Fin n → Perm (Fin n)} (hJ : LatinSeq.IsLatinSquare J) (c : Fin n) :
    Function.Bijective fun x => (J x).symm c := by
  refine Finite.injective_iff_bijective.1 fun x x' h => ?_
  obtain ⟨i, _, u⟩ := hJ ((J x).symm c) c
  have h1 : J x ((J x).symm c) = c := apply_symm_apply _ _
  have h2 : J x' ((J x).symm c) = c := by
    change (J x).symm c = (J x').symm c at h
    rw [h]; exact apply_symm_apply _ _
  rw [u x h1, u x' h2]

open scoped Classical in
/-- `par J c x`: the column of the symbol `c` in the row `x` of the Latin square `J`. -/
noncomputable def par (J : Fin n → Perm (Fin n)) (c : Fin n) : Perm (Fin n) :=
  if hJ : LatinSeq.IsLatinSquare J then Equiv.ofBijective _ (col_bijective hJ c) else 1

theorem par_apply {J : Fin n → Perm (Fin n)} (hJ : LatinSeq.IsLatinSquare J) (c x : Fin n) :
    par J c x = (J x).symm c := by
  unfold par; rw [dif_pos hJ]; rfl

theorem par_eq_iff {J : Fin n → Perm (Fin n)} (hJ : LatinSeq.IsLatinSquare J) (c x y : Fin n) :
    par J c x = y ↔ J x y = c := by
  rw [par_apply hJ, symm_apply_eq, eq_comm]

theorem par_latin {J : Fin n → Perm (Fin n)} (hJ : LatinSeq.IsLatinSquare J) : LatinSeq.IsLatinSquare (par J) := by
  intro x y
  exact ⟨J x y, (par_eq_iff hJ _ _ _).2 rfl, fun c hc => ((par_eq_iff hJ _ _ _).1 hc).symm⟩

/-- Two different symbols are in different columns of a row. -/
theorem latin_ne {a : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) {c d : Fin n} (h : c ≠ d) (x : Fin n) :
    a c x ≠ a d x := by
  intro e
  obtain ⟨i, _, u⟩ := ha x (a c x)
  exact h ((u c rfl).trans (u d e.symm).symm)

/-! ## Targets -/

/-- The target of the pair `p`: `V` shows the pair `p` in the column `y` if and only if `V y = tg a b U p y`. -/
def tg (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) (p : Fin n × Fin n) : Perm (Fin n) := b p.2 * U * (a p.1)⁻¹

/-- The number of pairs which do not appear. -/
def missing (a b : Fin n → Perm (Fin n)) (U V : Perm (Fin n)) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => ∀ y, V y ≠ tg a b U p y).card

theorem numPairs_add_missing {J K : Fin n → Perm (Fin n)} (hJ : LatinSeq.IsLatinSquare J)
    (hK : LatinSeq.IsLatinSquare K) (U V : Perm (Fin n)) :
    numPairs J K U V + missing (par J) (par K) U V = n ^ 2 := by
  have key : univ.filter (fun p : Fin n × Fin n => ∀ y, V y ≠ tg (par J) (par K) U p y) =
      (univ.image fun p : Fin n × Fin n => (J p.1 p.2, K (U p.1) (V p.2)))ᶜ := by
    ext ⟨c, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_compl, mem_image, Prod.exists, Prod.mk.injEq, not_exists, not_and]
    constructor
    · intro h x y hc hi
      refine h y ?_
      have hx : (par J c)⁻¹ y = x := by
        rw [Perm.inv_eq_iff_eq]; exact ((par_eq_iff hJ _ _ _).2 hc).symm
      unfold tg
      rw [Perm.mul_apply, Perm.mul_apply, hx]
      exact ((par_eq_iff hK _ _ _).2 hi).symm
    · intro h y e
      refine h ((par J c)⁻¹ y) y ((par_eq_iff hJ _ _ _).1 (apply_symm_apply (par J c) y)) ?_
      exact (par_eq_iff hK _ _ _).1 e.symm
  unfold numPairs missing
  rw [key, card_add_card_compl, Fintype.card_prod, Fintype.card_fin, sq]

/-- The probability that a uniform permutation has no fixed point. -/
noncomputable def dr (n : ℕ) : ℝ := (numDerangements n : ℝ) / n.factorial

theorem av_avoid (P : Perm (Fin n)) : av (fun V => if ∀ y, V y ≠ P y then (1 : ℝ) else 0) = dr n := by
  have h := av_comp P⁻¹ 1 fun V : Perm (Fin n) => if ∀ y, V y ≠ y then (1 : ℝ) else 0
  have e : (fun V : Perm (Fin n) => if ∀ y, V y ≠ P y then (1 : ℝ) else 0) =
      fun V => if ∀ y, (P⁻¹ * V * 1) y ≠ y then (1 : ℝ) else 0 := by
    funext V
    refine if_congr (forall_congr' fun y => not_congr ?_) rfl rfl
    rw [mul_one, Perm.mul_apply, Perm.inv_eq_iff_eq]
  rw [e, h]
  unfold av dr
  rw [sum_boole, ← card_derangements_fin_eq_numDerangements, Fintype.card_subtype]
  congr 3
  ext V
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.rfl

/-- For a fixed `U` the mean of the number of missing pairs does not depend on `U`. -/
theorem av_missing (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) :
    av (fun V => (missing a b U V : ℝ)) = (n : ℝ) ^ 2 * dr n := by
  have e : (fun V : Perm (Fin n) => (missing a b U V : ℝ)) =
      fun V => ∑ p : Fin n × Fin n, if ∀ y, V y ≠ tg a b U p y then (1 : ℝ) else 0 := by
    funext V; unfold missing; rw [sum_boole]
  rw [e, av_sum, sum_congr rfl fun p _ => av_avoid (tg a b U p), sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, sq]
  push_cast; ring

/-- **The mean.** -/
theorem theoremMean : TheoremMean := by
  intro n J K hJ hK
  have e : ∀ U V, (numPairs J K U V : ℝ) = (n : ℝ) ^ 2 - missing (par J) (par K) U V := by
    intro U V
    have := numPairs_add_missing hJ hK U V
    rw [eq_sub_iff_add_eq]; exact_mod_cast this
  unfold meanR
  rw [average_eq]
  simp only [e, av_sub, av_const, av_missing]
  unfold dr
  ring

end Superposition
