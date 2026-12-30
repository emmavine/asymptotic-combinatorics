module

public import Mathlib
public import ArcMarginals.Realization.CubeAdmissible
public import Decomp.Graphs.Gap

@[expose] public section

/-!
# Local norm of the generalized Johnson graphs, by comparison with the cube

The sum of a nonnegative function over the sphere of radius `n` of the cube is at most `n` successive sums over neighbours. On
polynomial sets each of these steps has a small norm (`Realization.Cube.cube_localNorm`, from the edge isoperimetry).
Two adjacent vertices of `J(v,k,s)` are at distance `2 s` in the cube, and at distance `v - 2 s` after complementing one of them.
-/

namespace Decomp.Graphs

open Finset Realization ArcMarginals Toolbox

variable {v k s : ℕ}

/-- The sum over a sphere of the cube. -/
def sph (n : ℕ) (h : V v → ℝ) (x : V v) : ℝ := ∑ y, if hammingDist x y = n then h y else 0

lemma sph_nonneg {n : ℕ} {h : V v → ℝ} (hh : ∀ y, 0 ≤ h y) (x : V v) : 0 ≤ sph n h x :=
  sum_nonneg fun y _ => by split_ifs; exacts [hh y, le_rfl]

lemma sph_zero (h : V v → ℝ) (x : V v) : sph 0 h x = h x := by
  simp [sph, hammingDist_eq_zero]

lemma dist_flip {x y : V v} {j : Fin v} (hj : x j ≠ y j) : hammingDist (fl j x) y + 1 = hammingDist x y := by
  unfold hammingDist
  have e : (univ.filter fun i => x i ≠ y i) = insert j (univ.filter fun i => fl j x i ≠ y i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases h : i = j
    · subst h; simp [hj]
    · have h2 : fl j x i = x i := ArcMarginals.flip_apply_ne h x
      rw [h2]; simp [h]
  have h1 : j ∉ univ.filter fun i => fl j x i ≠ y i := by
    simp only [mem_filter, mem_univ, true_and, not_not, ArcMarginals.flip_apply_self]
    revert hj
    cases x j <;> cases y j <;> simp
  rw [e, card_insert_of_notMem h1]

/-- A sphere is covered by the spheres of the neighbours. -/
lemma sph_succ {n : ℕ} {h : V v → ℝ} (hh : ∀ y, 0 ≤ h y) (x : V v) :
    sph (n + 1) h x ≤ ∑ j : Fin v, sph n h (fl j x) := by
  unfold sph
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have h0 : ∀ j : Fin v, 0 ≤ if hammingDist (fl j x) y = n then h y else 0 := fun j => by
    split_ifs; exacts [hh y, le_rfl]
  split_ifs with hd
  · obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc
      push Not at hc
      rw [funext hc] at hd
      simp at hd
    have h1 := dist_flip hj
    refine le_trans ?_ (single_le_sum (fun j _ => h0 j) (mem_univ j))
    rw [if_pos (by omega)]
  · exact sum_nonneg fun j _ => h0 j

/-- The local norm, as a bound on the image of a function. -/
lemma cube_image {C : ℕ} (hv : 1 ≤ v) {S T : Finset (V v)} (hS : (S.card : ℝ) ≤ (v : ℝ) ^ C)
    (hT : (T.card : ℝ) ≤ (v : ℝ) ^ C) (h : V v → ℝ) :
    ∑ x ∈ S, (∑ u ∈ T, Cube.cubeW v x u * h u) ^ 2 ≤ 16 * ((1 + C * Real.logb 2 v) / v) * ∑ u ∈ T, h u ^ 2 := by
  have h1 := Cube.cube_localNorm hv C S T hS hT (fun x => ∑ u ∈ T, Cube.cubeW v x u * h u) h
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hlog : 0 ≤ Real.logb 2 v := Real.logb_nonneg one_lt_two hv1
  have e : (4 * Real.sqrt ((1 + C * Real.logb 2 v) / v)) ^ 2 = 16 * ((1 + C * Real.logb 2 v) / v) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [e] at h1
  have e2 : ∑ x ∈ S, ∑ y ∈ T, Cube.cubeW v x y * (∑ u ∈ T, Cube.cubeW v x u * h u) * h y =
      ∑ x ∈ S, (∑ u ∈ T, Cube.cubeW v x u * h u) ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [pow_two, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  rw [e2] at h1
  set A := ∑ x ∈ S, (∑ u ∈ T, Cube.cubeW v x u * h u) ^ 2 with hA
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ u ∈ T, h u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ 16 * ((1 + C * Real.logb 2 v) / v) := by positivity
  rcases hA0.eq_or_lt with h2 | h2
  · rw [← h2]
    exact mul_nonneg hc hB0
  · refine le_of_mul_le_mul_right ?_ h2
    linarith

/-- The neighbourhood of a set. -/
def nb (S : Finset (V v)) : Finset (V v) := S.biUnion fun x => univ.image fun j => fl j x

lemma card_nb (S : Finset (V v)) : (nb S).card ≤ S.card * v := by
  refine card_biUnion_le_card_mul _ _ _ fun x _ => card_image_le.trans ?_
  rw [card_univ, Fintype.card_fin]

/-- **Sums over spheres on polynomial sets.** -/
lemma sph_norm {C : ℕ} (hv : 1 ≤ v) {h : V v → ℝ} (hh : ∀ y, 0 ≤ h y) (n : ℕ) :
    ∀ S : Finset (V v), S.card * v ^ n ≤ v ^ C →
      ∑ x ∈ S, sph n h x ^ 2 ≤ (16 * v * (1 + C * Real.logb 2 v)) ^ n * ∑ y, h y ^ 2 := by
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hlog : 0 ≤ Real.logb 2 v := Real.logb_nonneg one_lt_two hv1
  induction n with
  | zero =>
    intro S _
    simp only [sph_zero, pow_zero, one_mul]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  | succ n ih =>
    intro S hS
    have h1 : (nb S).card * v ^ n ≤ v ^ C := by
      refine le_trans (Nat.mul_le_mul_right _ (card_nb S)) ?_
      rwa [mul_assoc, ← pow_succ']
    have hS' : (S.card : ℝ) ≤ (v : ℝ) ^ C := by
      exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.pow_pos hv)).trans hS
    have hT' : ((nb S).card : ℝ) ≤ (v : ℝ) ^ C := by
      exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.pow_pos hv)).trans h1
    have h2 := cube_image hv hS' hT' (sph n h)
    have h3 := ih _ h1
    have h4 : ∀ x ∈ S, sph (n + 1) h x ^ 2 ≤ (v : ℝ) ^ 2 * (∑ u ∈ nb S, Cube.cubeW v x u * sph n h u) ^ 2 := by
      intro x hx
      have e : ∑ u ∈ nb S, Cube.cubeW v x u * sph n h u = (v : ℝ)⁻¹ * ∑ j : Fin v, sph n h (fl j x) := by
        rw [← Cube.sum_cubeW_mul]
        refine sum_subset (subset_univ _) fun u _ hu => ?_
        have : ¬ (Q v).Adj x u := fun ha => by
          obtain ⟨j, rfl⟩ := adj_iff_flip.1 ha
          exact hu (mem_biUnion.2 ⟨x, hx, mem_image.2 ⟨j, mem_univ _, rfl⟩⟩)
        rw [Cube.cubeW, if_neg this, zero_mul]
      rw [← mul_pow, e, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ (sph_nonneg hh x) (sph_succ hh x) 2
    refine (sum_le_sum h4).trans ?_
    rw [← mul_sum]
    have h5 : (0 : ℝ) ≤ 16 * ((1 + C * Real.logb 2 v) / v) := by positivity
    calc (v : ℝ) ^ 2 * ∑ x ∈ S, (∑ u ∈ nb S, Cube.cubeW v x u * sph n h u) ^ 2
        ≤ (v : ℝ) ^ 2 * (16 * ((1 + C * Real.logb 2 v) / v) *
            ((16 * v * (1 + C * Real.logb 2 v)) ^ n * ∑ y, h y ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 h5)) (by positivity)
      _ = _ := by
          rw [pow_succ]
          field_simp
          ring

/-! ## Transfer to the subsets -/

/-- Local norm from two injections in the cube which send adjacent vertices to the distance `l`. -/
theorem localNorm_of_cube (hs : 1 ≤ s) (hv : 1 ≤ v) {l C : ℕ} (i j : Subsets v k → V v) (hi : Function.Injective i)
    (hj : Function.Injective j) (hij : ∀ X Y, dis X Y = s → hammingDist (i X) (j Y) = l) {S T : Finset (Subsets v k)}
    (hS : S.card * v ^ l ≤ v ^ C) {d : ℕ} (hd : 0 < d) {b : ℝ}
    (hb : (16 * v * (1 + C * Real.logb 2 v)) ^ l ≤ b ^ 2 * (d : ℝ) ^ 2) :
    LocalNormLE (walkMatrix (johnson v k s) d) S T b := by
  classical
  intro f g
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let h : V v → ℝ := Function.extend j (fun y => if y ∈ T then |g y| else 0) 0
  have hhj : ∀ y, h (j y) = if y ∈ T then |g y| else 0 := fun y => hj.extend_apply _ _ y
  have hh0 : ∀ u, u ∉ Set.range j → h u = 0 := fun u hu => Function.extend_apply' _ _ u hu
  have hh : ∀ u, 0 ≤ h u := by
    intro u
    by_cases hu : u ∈ Set.range j
    · obtain ⟨y, rfl⟩ := hu
      rw [hhj]
      split_ifs <;> positivity
    · rw [hh0 u hu]
  have h1 : ∑ u, h u ^ 2 = ∑ y ∈ T, g y ^ 2 := by
    rw [← Fintype.sum_of_injective j hj (fun y => if y ∈ T then g y ^ 2 else 0) (fun u => h u ^ 2)
      (fun u hu => by simp only [hh0 u hu]; norm_num) fun y => by
        simp only [hhj]
        split_ifs <;> simp]
    rw [sum_ite_mem, univ_inter]
  have h2 : ∀ x, |∑ y ∈ T, walkMatrix (johnson v k s) d x y * f x * g y| ≤ (d : ℝ)⁻¹ * (|f x| * sph l h (i x)) := by
    intro x
    have e : sph l h (i x) = ∑ y, if hammingDist (i x) (j y) = l then (if y ∈ T then |g y| else 0) else 0 := by
      rw [sph]
      refine (Fintype.sum_of_injective j hj _ _ (fun u hu => ?_) fun y => ?_).symm
      · rw [hh0 u hu, ite_self]
      · rw [hhj]
    rw [e, mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have eT : ∀ F : Subsets v k → ℝ, ∑ y ∈ T, F y = ∑ y, if y ∈ T then F y else 0 := fun F => by
      rw [sum_ite_mem, univ_inter]
    rw [eT]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : y ∈ T
    · rw [if_pos hy, if_pos hy, walk_johnson hs]
      by_cases hxy : dis x y = s
      · rw [if_pos hxy, if_pos (hij x y hxy), abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd'), mul_assoc]
      · rw [if_neg hxy, zero_mul, zero_mul, abs_zero]
        split_ifs <;> positivity
    · rw [if_neg hy, if_neg hy, ite_self, mul_zero, mul_zero]
  have h3 : ∑ x ∈ S, sph l h (i x) ^ 2 ≤ (16 * v * (1 + C * Real.logb 2 v)) ^ l * ∑ y ∈ T, g y ^ 2 := by
    have := sph_norm (C := C) hv hh l (S.image i) (by rwa [card_image_of_injective _ hi])
    rwa [sum_image fun _ _ _ _ h => hi h, h1] at this
  have h4 : |∑ x ∈ S, ∑ y ∈ T, walkMatrix (johnson v k s) d x y * f x * g y| ≤
      (d : ℝ)⁻¹ * ∑ x ∈ S, |f x| * sph l h (i x) := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => h2 x)
  have h5 : (∑ x ∈ S, |f x| * sph l h (i x)) ^ 2 ≤ (∑ x ∈ S, f x ^ 2) * ∑ x ∈ S, sph l h (i x) ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq S (fun x => |f x|) fun x => sph l h (i x)
    simpa only [sq_abs] using this
  have hA : 0 ≤ ∑ x ∈ S, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ y ∈ T, g y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ x ∈ S, ∑ y ∈ T, walkMatrix (johnson v k s) d x y * f x * g y) ^ 2
      ≤ ((d : ℝ)⁻¹ * ∑ x ∈ S, |f x| * sph l h (i x)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    _ ≤ ((d : ℝ)⁻¹) ^ 2 * ((∑ x ∈ S, f x ^ 2) * (b ^ 2 * (d : ℝ) ^ 2 * ∑ y ∈ T, g y ^ 2)) := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) hA)) (by positivity)
        exact mul_le_mul_of_nonneg_right hb hB
    _ = _ := by field_simp

/-! ## The two injections -/

/-- The indicator of a subset, as a vertex of the cube. -/
def ind (X : Subsets v k) : V v := fun i => decide (i ∈ X.1)

/-- The indicator of the complement. -/
def ind' (X : Subsets v k) : V v := fun i => decide (i ∉ X.1)

lemma ind_injective : Function.Injective (ind : Subsets v k → V v) := by
  intro X Y h
  ext i
  simpa [ind] using congrFun h i

lemma ind'_injective : Function.Injective (ind' : Subsets v k → V v) := by
  intro X Y h
  ext i
  simpa [ind', not_iff_not] using congrFun h i

lemma dist_ind (X Y : Subsets v k) : hammingDist (ind X) (ind Y) = 2 * dis X Y := by
  have e : (univ.filter fun i => ind X i ≠ ind Y i) = (X.1 \ Y.1) ∪ (Y.1 \ X.1) := by
    ext i
    simp only [ind, mem_filter, mem_univ, true_and, ne_eq, decide_eq_decide, mem_union, mem_sdiff]
    tauto
  rw [hammingDist, e, card_union_of_disjoint, two_mul]
  · exact congrArg _ (dis_comm Y X)
  · exact disjoint_left.2 fun a h1 h2 => (mem_sdiff.1 h2).2 (mem_sdiff.1 h1).1

lemma dist_ind' (X Y : Subsets v k) : hammingDist (ind X) (ind' Y) = v - 2 * dis X Y := by
  have h1 := dist_ind X Y
  rw [hammingDist] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin v))) fun i => ind X i ≠ ind Y i
  rw [h1, card_univ, Fintype.card_fin] at h2
  have e : (univ.filter fun i => ind X i ≠ ind' Y i) = univ.filter fun i => ¬ ind X i ≠ ind Y i := by
    ext i
    simp only [ind, ind', mem_filter, mem_univ, true_and, ne_eq, decide_eq_decide]
    tauto
  rw [hammingDist, e]
  omega

end Decomp.Graphs
