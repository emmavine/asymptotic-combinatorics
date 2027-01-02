module

public import Duplex.Selection.Frame

@[expose] public section

/-!
# Residual degrees of a patch, and the congruences of the phases

A patch `T` has degrees at most two. The letter `v` still needs the degree `cap L T v = 2 - deg L T v`. The integer weights `phi L f`
of a centre have sum two at every letter. They compare the sums of a phase over the patch and over the cells which the patch replaces.
-/

namespace Duplex.Transfer
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Selection

noncomputable section

variable {n : ℕ} {L : Square n} {C T : Finset (Cell n)} {X : Finset (Letter n)} {f e : Cell n} {v : Letter n}

/-- The degree which remains at a letter. -/
def cap (L : Square n) (T : Finset (Cell n)) (v : Letter n) : ℕ := 2 - deg L T v

/-- The letters off `X` where nothing remains. -/
def full (L : Square n) (X : Finset (Letter n)) (T : Finset (Cell n)) : Finset (Letter n) := {v | v ∉ X ∧ deg L T v = 2}

/-- The letters of the patch off `X`. -/
def touched (L : Square n) (X : Finset (Letter n)) (T : Finset (Cell n)) : Finset (Letter n) := {v | v ∉ X ∧ 0 < deg L T v}

/-- The cells of `C` without letter in `A`. -/
def trim (L : Square n) (C : Finset (Cell n)) (A : Finset (Letter n)) : Finset (Cell n) := {e ∈ C | Disjoint (latin L e) A}

theorem mem_full : v ∈ full L X T ↔ v ∉ X ∧ deg L T v = 2 := by simp [full]
theorem mem_touched : v ∈ touched L X T ↔ v ∉ X ∧ 0 < deg L T v := by simp [touched]
theorem mem_trim {A : Finset (Letter n)} : e ∈ trim L C A ↔ e ∈ C ∧ Disjoint (latin L e) A := mem_filter

theorem full_sub : full L X T ⊆ touched L X T := fun v hv => by
  rw [mem_full] at hv
  rw [mem_touched, hv.2]
  exact ⟨hv.1, by norm_num⟩

theorem card_touched : #(touched L X T) ≤ 3 * #T := by
  have h1 : #(touched L X T) ≤ ∑ v ∈ touched L X T, deg L T v := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun v hv => (mem_touched.mp hv).2
  exact h1.trans ((sum_le_sum_of_subset (subset_univ _)).trans (sum_deg T).le)

theorem cap_le (v : Letter n) : cap L T v ≤ 2 := Nat.sub_le _ _

theorem cap_full (hv : v ∈ full L X T) : cap L T v = 0 := by rw [cap, (mem_full.mp hv).2]

theorem cap_untouched (hX : v ∉ X) (hv : v ∉ touched L X T) : cap L T v = 2 := by
  rw [mem_touched, not_and] at hv
  rw [cap, Nat.eq_zero_of_not_pos (hv hX)]

/-- The letters of the remaining domain need at least one cell. -/
theorem cap_pos (hT : ∀ v, deg L T v ≤ 2) (hX : v ∉ X) (hv : v ∉ full L X T) : 1 ≤ cap L T v := by
  rw [mem_full, not_and] at hv
  have h1 := hT v
  have h2 := hv hX
  rw [cap]
  omega

theorem cap_cast (hT : ∀ v, deg L T v ≤ 2) (v : Letter n) : (cap L T v : ℝ) = 2 - deg L T v := by
  rw [cap, Nat.cast_sub (hT v), Nat.cast_two]

/-- The number of letters of one type in a set of cells. -/
theorem sum_deg_type (T : Finset (Cell n)) (i : Fin 3) : ∑ x, (deg L T (i, x) : ℝ) = #T := by
  have h := sums_total (L := L) T (fun _ => (1 : ℝ)) i
  simpa [sums_apply, deg] using h

/-- The remaining degrees have the same total on the three types. -/
theorem sum_cap (hT : ∀ v, deg L T v ≤ 2) (i : Fin 3) : ∑ x, (cap L T (i, x) : ℝ) = 2 * n - #T := by
  simp only [cap_cast hT, sum_sub_distrib, sum_deg_type]
  simp [mul_comm]

/-! ## The integer weights of a centre -/

/-- The number of common letters, minus `n` at the centre. -/
def phi (L : Square n) (f e : Cell n) : ℝ := Plan.common L f e - if f = e then (n : ℝ) else 0

theorem phi_cast (f e : Cell n) : phi L f e = (weight (latin L) n f e : ℝ) := by
  rw [phi, weight, Plan.common]
  push_cast
  split_ifs <;> simp

/-- The cells off the domain which touch the centre. -/
def lost (L : Square n) (C : Finset (Cell n)) (f : Cell n) : Finset (Cell n) := {e | e ∉ C ∧ ¬ Disjoint (latin L e) (latin L f)}

/-- Off the domain the weight is one on the cells which touch the centre, zero on the others. -/
theorem weight_off (hL : Duplex.IsLatin L) (hf : f ∈ C) (he : e ∉ C) : weight (latin L) n f e = if e ∈ lost L C f then 1 else 0 := by
  have hne : f ≠ e := fun h => he (h ▸ hf)
  rw [weight, if_neg hne, sub_zero]
  split_ifs with h
  · have h1 := (mem_filter.mp h).2.2
    have h2 : #(latin L f ∩ latin L e) = 1 := by
      refine le_antisymm (card_le_one.mpr fun v hv w hw => ?_) (card_pos.mpr ?_)
      · by_contra h3
        rw [mem_inter] at hv hw
        exact hne (linear hL h3 hv.1 hw.1 hv.2 hw.2)
      · rw [inter_comm]
        exact not_disjoint_iff_nonempty_inter.mp h1
    rw [h2, Nat.cast_one]
  · have h1 : Disjoint (latin L e) (latin L f) := by
      by_contra h2
      exact h (mem_filter.mpr ⟨mem_univ _, he, h2⟩)
    rw [inter_comm, disjoint_iff_inter_eq_empty.mp h1, card_empty, Nat.cast_zero]

/-- **Two lost cells at each removed letter.** -/
theorem deg_lost (hL : Duplex.IsLatin L) (hf : f ∈ C) (hv : ∀ e ∈ C, v ∉ latin L e) : deg L (lost L C f) v = 2 := by
  have h1 := (proper hL).weightLaw.sum f v
  rw [starSum, ProperPlex.star] at h1
  have h2 : ∑ e with v ∈ latin L e, weight (latin L) n f e = ∑ e with v ∈ latin L e, if e ∈ lost L C f then (1 : ℤ) else 0 :=
    sum_congr rfl fun e he => weight_off hL hf fun h => hv e h (mem_filter.mp he).2
  rw [h2, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter] at h1
  have h3 : deg L (lost L C f) v = #{e | v ∈ latin L e ∧ e ∈ lost L C f} := by
    rw [deg]
    congr 1
    ext e
    simp [and_comm]
  rw [h3]
  exact_mod_cast h1

/-- Sum over the letters of multiples by the degrees. -/
theorem sum_deg_smul {R : Type} [AddCommMonoid R] (T : Finset (Cell n)) (θ : Letter n → R) :
    ∑ v, deg L T v • θ v = ∑ e ∈ T, cellSum (latin L) θ e := by
  simp only [cellSum]
  rw [swap T fun _ v => θ v]
  exact sum_congr rfl fun v _ => by rw [sum_const, deg]

/-- The sum of a phase, with the weights of a centre. -/
theorem sum_weight_smul (hL : Duplex.IsLatin L) (f : Cell n) (θ : Phase n) :
    ∑ e, weight (latin L) n f e • cellSum (latin L) θ e = (2 : ℤ) • ∑ v, θ v := by
  have h1 : ∑ e, weight (latin L) n f e • cellSum (latin L) θ e = ∑ e, ∑ v ∈ latin L e, weight (latin L) n f e • θ v :=
    sum_congr rfl fun e _ => by rw [cellSum, smul_sum]
  rw [h1, swap univ fun e v => weight (latin L) n f e • θ v, smul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_smul]
  congr 1
  exact (proper hL).weightLaw.sum f v

theorem coe_sum {ι : Type} (s : Finset ι) (x : ι → ℝ) : ((∑ i ∈ s, x i : ℝ) : UnitAddCircle) = ∑ i ∈ s, (x i : UnitAddCircle) :=
  map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) x s

/-- **The congruence of the remaining degrees.** For a phase with a lift on the domain, and any weights on the domain. -/
theorem sum_cap_smul (hL : Duplex.IsLatin L) (hT : ∀ v, deg L T v ≤ 2) (hf : f ∈ C) {θ : Phase n} {z : Cell n → ℝ}
    (hz : IsLift L C θ z) (p : Cell n → ℝ) :
    ∑ v, cap L T v • θ v - ((∑ e ∈ C, p e * z e : ℝ) : UnitAddCircle) =
      ((∑ e ∈ C, (phi L f e - p e) * z e : ℝ) : UnitAddCircle) +
        (∑ e ∈ lost L C f, cellSum (latin L) θ e - ∑ e ∈ T, cellSum (latin L) θ e) := by
  have h1 : ∑ v, cap L T v • θ v = (2 : ℤ) • ∑ v, θ v - ∑ e ∈ T, cellSum (latin L) θ e := by
    rw [← sum_deg_smul, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [eq_sub_iff_add_eq, ← add_smul, cap, Nat.sub_add_cancel (hT v)]
    exact (ofNat_zsmul _ 2).symm
  have h2 : ∑ e ∈ C, weight (latin L) n f e • cellSum (latin L) θ e = ((∑ e ∈ C, phi L f e * z e : ℝ) : UnitAddCircle) := by
    rw [coe_sum]
    refine sum_congr rfl fun e he => ?_
    rw [← hz e he, ← AddCircle.coe_zsmul, phi_cast, zsmul_eq_mul]
  have h3 : ∑ e ∈ univ \ C, weight (latin L) n f e • cellSum (latin L) θ e = ∑ e ∈ lost L C f, cellSum (latin L) θ e := by
    have h4 : lost L C f ⊆ univ \ C := fun e he => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
    rw [← sum_subset h4 fun e he he' => by rw [weight_off hL hf (mem_sdiff.mp he).2, if_neg he', zero_smul]]
    exact sum_congr rfl fun e he => by rw [weight_off hL hf (mem_filter.mp he).2.1, if_pos he, one_smul]
  have h5 := sum_sdiff (subset_univ C) (f := fun e => weight (latin L) n f e • cellSum (latin L) θ e)
  rw [sum_weight_smul hL, h2, h3] at h5
  simp only [sub_mul, sum_sub_distrib, AddCircle.coe_sub]
  rw [h1, ← h5]
  abel

/-- **Two families with the same degrees on `X`** have the same gauge: the difference of the sums of a phase is read on the signatures. -/
theorem sum_read {G : Type} [AddCommGroup G] (Ψ : G →+ UnitAddCircle) {a : Letter n → G} {γ : Fin 3 → UnitAddCircle} {θ : Phase n}
    (hγ : ∑ i, γ i = 0) (h : ∀ v ∉ X, θ v = Ψ (a v) + γ v.1) (h0 : ∀ v ∈ X, θ v = 0 ∧ a v = 0) {W : Finset (Cell n)}
    (hW : ∀ v ∈ X, deg L T v = deg L W v) :
    ∑ e ∈ T, cellSum (latin L) θ e - ∑ e ∈ W, cellSum (latin L) θ e =
      Ψ (∑ e ∈ T, cellSum (latin L) a e - ∑ e ∈ W, cellSum (latin L) a e) := by
  have key (T : Finset (Cell n)) : ∑ e ∈ T, cellSum (latin L) θ e =
      Ψ (∑ e ∈ T, cellSum (latin L) a e) - ∑ v ∈ X, deg L T v • γ v.1 := by
    have h1 : ∑ e ∈ T, cellSum (latin L) (fun v => γ v.1) e = 0 := sum_eq_zero fun e _ => cell_gauge hγ e
    rw [← sum_deg_smul, ← sum_add_sum_compl X] at h1
    have h2 : ∑ v ∈ X, deg L T v • θ v = 0 := sum_eq_zero fun v hv => by rw [(h0 v hv).1, smul_zero]
    have h3 : ∑ v ∈ X, deg L T v • a v = 0 := sum_eq_zero fun v hv => by rw [(h0 v hv).2, smul_zero]
    have h4 : ∑ v ∈ Xᶜ, deg L T v • θ v = Ψ (∑ v ∈ Xᶜ, deg L T v • a v) + ∑ v ∈ Xᶜ, deg L T v • γ v.1 := by
      rw [map_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v hv => by rw [h v (mem_compl.mp hv), smul_add, map_nsmul]
    rw [← sum_deg_smul, ← sum_deg_smul, ← sum_add_sum_compl X, ← sum_add_sum_compl X fun v => deg L T v • a v, h2, h3, h4,
      zero_add, zero_add, eq_neg_of_add_eq_zero_right h1, sub_eq_add_neg]
  have h5 : ∑ v ∈ X, deg L T v • γ v.1 = ∑ v ∈ X, deg L W v • γ v.1 := sum_congr rfl fun v hv => by rw [hW v hv]
  rw [key, key, map_sub, h5]
  abel

end

end Duplex.Transfer
