module

public import Mathlib

@[expose] public section

/-!
# Farkas' lemma for finitely many vectors

`mem_cone_of_dual` (homogeneous form) and `farkas_affine` (solvability of a finite system of linear
inequalities). The finitely generated cone is closed by the conic Carathéodory theorem.
-/

open Finset

namespace Combined.Ranks

variable {J N : Type*} [Fintype J] [Fintype N] [DecidableEq J] [DecidableEq N]

/-- Nonnegative combinations of the vectors `g j`. -/
def cone (g : J → N → ℝ) : Set (N → ℝ) := {x | ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ x = ∑ j, w j • g j}

/-- The combinations of the vectors of `S` as a linear map. -/
noncomputable def comb (g : J → N → ℝ) (S : Finset J) : (S → ℝ) →ₗ[ℝ] (N → ℝ) :=
  Fintype.linearCombination ℝ (fun j : S => g j)

lemma comb_eq_sum (g : J → N → ℝ) (S : Finset J) (w : J → ℝ) :
    comb g S (fun j => w j) = ∑ j ∈ S, w j • g j := by
  rw [comb, Fintype.linearCombination_apply]
  exact sum_coe_sort S (fun j => w j • g j)

/-- Conic Carathéodory: independent generators suffice. -/
lemma exists_independent (g : J → N → ℝ) (S : Finset J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ T : Finset J, LinearMap.ker (comb g T) = ⊥ ∧
      ∃ w' : J → ℝ, (∀ j, 0 ≤ w' j) ∧ ∑ j ∈ T, w' j • g j = ∑ j ∈ S, w j • g j := by
  induction S using Finset.strongInduction generalizing w with
  | _ S ih =>
    by_cases hk : LinearMap.ker (comb g S) = ⊥
    · exact ⟨S, hk, w, hw, rfl⟩
    obtain ⟨l, hl, hl0⟩ := (Submodule.ne_bot_iff _).1 hk
    -- extend the relation to `J` and choose its sign
    have : ∃ m : J → ℝ, ∑ j ∈ S, m j • g j = 0 ∧ ∃ j ∈ S, 0 < m j := by
      let m : J → ℝ := fun j => if h : j ∈ S then l ⟨j, h⟩ else 0
      have hm : (fun j : S => m j) = l := by
        funext j; simp [m, j.2]
      have hsum : ∑ j ∈ S, m j • g j = 0 := by
        rw [← comb_eq_sum, hm]; exact hl
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hl0
      have hma : m a ≠ 0 := by
        have : m a = l a := congrFun hm a
        rw [this]; exact ha
      rcases lt_or_gt_of_ne hma with h | h
      · refine ⟨fun j => -m j, ?_, a, a.2, neg_pos.2 h⟩
        simp only [neg_smul, sum_neg_distrib, hsum, neg_zero]
      · exact ⟨m, hsum, a, a.2, h⟩
    obtain ⟨m, hm0, a, haS, ha⟩ := this
    have hne : (S.filter fun j => 0 < m j).Nonempty := ⟨a, mem_filter.2 ⟨haS, ha⟩⟩
    obtain ⟨b, hb, hmin⟩ := exists_min_image _ (fun j => w j / m j) hne
    obtain ⟨hbS, hbm⟩ := mem_filter.1 hb
    set t := w b / m b with ht
    have ht0 : 0 ≤ t := div_nonneg (hw b) hbm.le
    let w' : J → ℝ := fun j => if j ∈ S then w j - t * m j else 0
    have hw' : ∀ j, 0 ≤ w' j := by
      intro j
      simp only [w']
      split_ifs with hj
      · rcases le_or_gt (m j) 0 with h | h
        · have := mul_nonpos_of_nonneg_of_nonpos ht0 h
          linarith [hw j]
        · have := (le_div_iff₀ h).1 (hmin j (mem_filter.2 ⟨hj, h⟩))
          linarith
      · exact le_rfl
    have hwb : w' b = 0 := by
      simp only [w', if_pos hbS, ht]
      rw [div_mul_cancel₀ _ hbm.ne', sub_self]
    have hsum : ∑ j ∈ S.erase b, w' j • g j = ∑ j ∈ S, w j • g j := by
      rw [sum_erase S (by rw [hwb, zero_smul])]
      have : ∑ j ∈ S, w' j • g j = ∑ j ∈ S, (w j • g j - t • (m j • g j)) :=
        sum_congr rfl fun j hj => by simp only [w', if_pos hj, sub_smul, mul_smul]
      rw [this, sum_sub_distrib, ← smul_sum, hm0, smul_zero, sub_zero]
    obtain ⟨T, hT, w'', hw'', h⟩ := ih (S.erase b) (erase_ssubset hbS) w' hw'
    exact ⟨T, hT, w'', hw'', h.trans hsum⟩

lemma isClosed_cone (g : J → N → ℝ) : IsClosed (cone g) := by
  have h : cone g = ⋃ T ∈ {T : Finset J | LinearMap.ker (comb g T) = ⊥},
      comb g T '' {v | ∀ j, 0 ≤ v j} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨T, hT, w', hw', h⟩ := exists_independent g univ w hw
      exact ⟨T, hT, fun j => w' j, fun j => hw' _, (comb_eq_sum g T w').trans h⟩
    · rintro ⟨T, -, v, hv, rfl⟩
      refine ⟨fun j => if h : j ∈ T then v ⟨j, h⟩ else 0, fun j => ?_, ?_⟩
      · dsimp only; split_ifs
        exacts [hv _, le_rfl]
      · have e : v = fun j : T => (fun j => if h : j ∈ T then v ⟨j, h⟩ else 0) (j : J) := by
          funext j; simp [j.2]
        conv_lhs => rw [e]
        refine (comb_eq_sum g T (fun j => if h : j ∈ T then v ⟨j, h⟩ else 0)).trans ?_
        exact sum_subset (subset_univ T) fun j _ hj => by rw [dif_neg hj, zero_smul]
  rw [h]
  refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun T hT => ?_
  refine (LinearMap.isClosedEmbedding_of_injective hT).isClosedMap _ ?_
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)

/-- **Farkas**, homogeneous form. -/
theorem mem_cone_of_dual (g : J → N → ℝ) (c : N → ℝ)
    (H : ∀ h : N → ℝ, (∀ j, ∑ i, g j i * h i ≤ 0) → ∑ i, c i * h i ≤ 0) : c ∈ cone g := by
  by_contra hc
  have hconv : Convex ℝ (cone g) := by
    rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ a b ha hb _
    refine ⟨fun j => a * u j + b * v j,
      fun j => add_nonneg (mul_nonneg ha (hu j)) (mul_nonneg hb (hv j)), ?_⟩
    simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]
  obtain ⟨φ, u, hφc, hφ⟩ := geometric_hahn_banach_point_closed hconv (isClosed_cone g) hc
  have hu : u < 0 := by
    have := hφ 0 ⟨0, fun _ => le_rfl, by simp⟩
    simpa using this
  have hsmul : ∀ j (t : ℝ), 0 ≤ t → t • g j ∈ cone g := by
    intro j t ht
    refine ⟨Pi.single j t, fun i => ?_, ?_⟩
    · rw [Pi.single_apply]; split_ifs
      exacts [ht, le_rfl]
    · rw [sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro i _ hi; rw [Pi.single_eq_of_ne hi, zero_smul]
      · simp
  have hpos : ∀ j, 0 ≤ φ (g j) := by
    intro j
    by_contra hn
    rw [not_le] at hn
    have := hφ _ (hsmul j (u / φ (g j)) (div_nonneg_of_nonpos hu.le hn.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at this
    exact lt_irrefl _ this
  have hrep : ∀ x : N → ℝ, ∑ i, x i * -φ (Pi.single i 1) = -φ x := by
    intro x
    have : x = ∑ i, x i • (Pi.single i 1 : N → ℝ) := by
      conv_lhs => rw [← univ_sum_single x]
      refine sum_congr rfl fun i _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_rhs => rw [this]
    rw [map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_neg]
  have h1 := H (fun i => -φ (Pi.single i 1)) fun j => by
    rw [hrep]; linarith [hpos j]
  rw [hrep] at h1
  linarith

/-- **Farkas**, affine form: the system `∑ i, A j i * y i ≤ b j` has a solution unless a nonnegative
combination of its inequalities reads `0 ≤ negative`. -/
theorem farkas_affine (A : J → N → ℝ) (b : J → ℝ)
    (H : ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ i, ∑ j, w j * A j i = 0) → 0 ≤ ∑ j, w j * b j) :
    ∃ y : N → ℝ, ∀ j, ∑ i, A j i * y i ≤ b j := by
  by_contra hno
  have hc : (fun o : Option N => if o = none then (1 : ℝ) else 0) ∈
      cone (fun j (o : Option N) => o.elim (-b j) (A j)) := by
    refine mem_cone_of_dual _ _ fun h hh => ?_
    have e : ∑ o, (if o = none then (1 : ℝ) else 0) * h o = h none := by
      rw [Fintype.sum_option]; simp
    rw [e]
    by_contra ht
    rw [not_le] at ht
    refine hno ⟨fun i => h (some i) / h none, fun j => ?_⟩
    have := hh j
    rw [Fintype.sum_option] at this
    simp only [Option.elim_none, Option.elim_some] at this
    have e2 : ∑ i, A j i * (h (some i) / h none) = (∑ i, A j i * h (some i)) / h none := by
      rw [sum_div]
      exact sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
    rw [e2, div_le_iff₀ ht]
    linarith
  obtain ⟨w, hw, e⟩ := hc
  have h0 := H w hw fun i => by
    have := congrFun e (some i)
    simpa [Finset.sum_apply] using this.symm
  have h1 := congrFun e none
  simp [Finset.sum_apply] at h1
  linarith

end Combined.Ranks
