module

public import Splitting.RealTest
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-! # The balanced weight by separation of a box from an affine space -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Pairing with a fixed vector. -/
def pair (y : E → ℝ) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun W := ∑ e, W e * y e
  map_add' f g := by simp [add_mul, sum_add_distrib]
  map_smul' t f := by simp [mul_sum, mul_assoc]

/-- A box meets an affine subspace through M, given by finitely many linear equations,
unless some combination of the equations separates them. -/
theorem box_meets {ι : Type} [Fintype ι] (lo hi M : E → ℝ) (hle : lo ≤ hi)
    (L : ι → (E → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ c : ι → ℝ, ∃ W, lo ≤ W ∧ W ≤ hi ∧ ∑ i, c i * L i M ≤ ∑ i, c i * L i W) :
    ∃ W, lo ≤ W ∧ W ≤ hi ∧ ∀ i, L i W = L i M := by
  by_contra! hno
  let K₀ : Submodule ℝ (E → ℝ) := ⨅ i, LinearMap.ker (L i)
  let K : Set (E → ℝ) := {W | W - M ∈ K₀}
  have hconv : Convex ℝ K := by
    intro x hx y hy a b _ _ hab
    have he : a • x + b • y - M = a • (x - M) + b • (y - M) := by
      rw [smul_sub, smul_sub, show a • x - a • M + (b • y - b • M) =
        a • x + b • y - (a • M + b • M) by abel, ← add_smul, hab, one_smul]
    change _ - M ∈ K₀
    rw [he]
    exact K₀.add_mem (K₀.smul_mem _ hx) (K₀.smul_mem _ hy)
  have hclosed : IsClosed K :=
    (Submodule.isClosed_of_finiteDimensional K₀).preimage (continuous_id.sub continuous_const)
  have hdisj : Disjoint (Set.Icc lo hi) K := by
    rw [Set.disjoint_left]
    intro W hW hK
    obtain ⟨i, hi⟩ := hno W hW.1 hW.2
    apply hi
    have := (Submodule.mem_iInf _).mp hK i
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
    exact this
  obtain ⟨f, u, v, hf, huv, hv⟩ := geometric_hahn_banach_compact_closed (convex_Icc lo hi)
    isCompact_Icc hconv hclosed hdisj
  have hzero : K₀ ≤ LinearMap.ker (f : (E → ℝ) →ₗ[ℝ] ℝ) := by
    intro x hx
    rw [LinearMap.mem_ker]
    change f x = 0
    by_contra hne
    have hmem : M + ((v - f M) / f x) • x ∈ K := by
      change _ - M ∈ K₀
      rw [add_sub_cancel_left]
      exact K₀.smul_mem _ hx
    have := hv _ hmem
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hzero)
  have value (W : E → ℝ) : f W = ∑ i, c i * L i W := by
    have := congrArg (fun g : (E → ℝ) →ₗ[ℝ] ℝ => g W) hc
    simpa using this.symm
  obtain ⟨W, h₁, h₂, h₃⟩ := h c
  have hW := hf W ⟨h₁, h₂⟩
  have hM := hv M (by change M - M ∈ K₀; rw [sub_self]; exact K₀.zero_mem)
  rw [value] at hW hM
  linarith

/-- Integral vectors with bounded entries form a finite set. -/
theorem bounded_finite (r N : ℕ) : {a : Fin r → ℤ | ∀ i, |(a i : ℝ)| ≤ (N : ℝ)}.Finite := by
  refine (Set.finite_Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))).subset fun a ha => ?_
  constructor <;> intro i
  · have := (abs_le.mp (ha i)).1
    change -(N : ℤ) ≤ a i
    exact_mod_cast this
  · have := (abs_le.mp (ha i)).2
    change a i ≤ (N : ℤ)
    exact_mod_cast this

theorem duality : Duality := by
  classical
  refine ⟨0, ?_⟩
  intro V E _ _ _ _ A n r ρ q w ok Γ C s hs _ hc hg h0 hF core
  let G := retained A s.X s.B
  let D := active A s.X
  have hGD : G ⊆ D := retained_active hg.three _ _
  let M := meanWeight A q w ρ G
  let t := 1 / (r : ℝ) ^ 3
  have r0 : (0 : ℝ) < r := by exact_mod_cast hs.r_pos
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast hs.r_pos)
  have hG : 0 < G.card := lt_of_le_of_lt (Nat.zero_le _) (hF.toValid.many hs hg)
  have hfin : {a : Fin r → ℤ | (∀ i, |(a i : ℝ)| ≤ (n : ℝ) ^ 20) ∧
      Short A D (s.rows A) ((r : ℝ) ^ 10) a}.Finite := by
    refine (bounded_finite r (n ^ 20)).subset fun a ha i => ?_
    have := ha.1 i
    push_cast
    exact this
  let T := hfin.toFinset
  have hT (a) (ha : a ∈ T) : (∀ i, |(a i : ℝ)| ≤ (n : ℝ) ^ 20) ∧
      Short A D (s.rows A) ((r : ℝ) ^ 10) a := hfin.mem_toFinset.mp ha
  let L : V ⊕ T → (E → ℝ) →ₗ[ℝ] ℝ := Sum.elim
    (fun v => pair fun e => if v ∈ A e then 1 else 0)
    (fun a => pair (combination (s.rows A) a.val))
  let lo (e : E) : ℝ := if e ∈ G then 1 - t else 0
  let hi (e : E) : ℝ := if e ∈ D then 1 + t else 0
  have hle : lo ≤ hi := by
    intro e
    by_cases h₁ : e ∈ G
    · simp only [lo, hi, h₁, hGD h₁, if_true]
      linarith
    · simp only [lo, hi, h₁, if_false]
      split_ifs <;> linarith
  have starL (v : V) (W : E → ℝ) : L (Sum.inl v) W = starSum A W v := by
    change ∑ e, W e * (if v ∈ A e then 1 else 0) = _
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    rfl
  obtain ⟨W, hlo, hhi, hL⟩ := box_meets lo hi M hle L (by
    intro c
    let b : V → ℝ := fun v => -c (Sum.inl v)
    let d (a : Fin r → ℤ) : ℝ := if h : a ∈ T then c (Sum.inr ⟨a, h⟩) else 0
    let z (e : E) : ℝ := (∑ a ∈ T, d a * combination (s.rows A) a e) - cellSum A b e
    have test := real_test hs hc hg h0 hF core T hT d b z fun _ => rfl
    have value (W : E → ℝ) : ∑ i, c i * L i W = ∑ e, W e * z e := by
      rw [Fintype.sum_sum_type]
      have e₁ : ∑ v, c (Sum.inl v) * L (Sum.inl v) W = -∑ e, W e * cellSum A b e := by
        simp only [starL, starSum, cellSum, b, mul_sum, mul_neg, sum_neg_distrib, neg_neg]
        rw [swap_stars A (fun e v => c (Sum.inl v) * W e)]
        exact sum_congr rfl fun e _ => sum_congr rfl fun v _ => mul_comm _ _
      have e₂ : ∑ a : T, c (Sum.inr a) * L (Sum.inr a) W =
          ∑ e, W e * ∑ a ∈ T, d a * combination (s.rows A) a e := by
        have e₃ (a : T) : c (Sum.inr a) * L (Sum.inr a) W =
            ∑ e, W e * (d a.val * combination (s.rows A) a.val e) := by
          change _ * ∑ e, W e * combination (s.rows A) a.val e = _
          rw [show c (Sum.inr a) = d a.val by simp [d], mul_sum]
          exact sum_congr rfl fun e _ => mul_left_comm _ _ _
        rw [sum_congr rfl fun a _ => e₃ a,
          sum_coe_sort T (fun a => ∑ e, W e * (d a * combination (s.rows A) a e)), sum_comm]
        exact sum_congr rfl fun e _ => (mul_sum _ _ _).symm
      rw [e₁, e₂, neg_add_eq_sub, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => (mul_sub _ _ _).symm
    let W (e : E) : ℝ := if e ∈ G then (if 0 ≤ z e then 1 + t else 1 - t) else
      if e ∈ D then (if 0 ≤ z e then 1 + t else 0) else 0
    refine ⟨W, fun e => ?_, fun e => ?_, ?_⟩
    · by_cases h₁ : e ∈ G
      · simp only [lo, W, h₁, if_true]
        split_ifs <;> linarith
      · simp only [lo, W, h₁, if_false]
        split_ifs <;> linarith
    · by_cases h₁ : e ∈ G
      · simp only [hi, W, h₁, hGD h₁, if_true]
        split_ifs <;> linarith
      · simp only [hi, W, h₁, if_false]
        split_ifs <;> linarith
    · rw [value, value]
      refine test.trans (le_of_eq ?_)
      have e₄ : ∑ e, W e * z e = (∑ e ∈ G, W e * z e) + ∑ e ∈ D \ G, W e * z e := by
        rw [add_comm, sum_sdiff hGD]
        exact (sum_subset (subset_univ D) fun e _ he => by
          simp only [W, mt (@hGD e) he, he, if_false, zero_mul]).symm
      have e₅ : ∑ e ∈ G, W e * z e = (∑ e ∈ G, z e) + t * ∑ e ∈ G, |z e| := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun e he => ?_
        by_cases hz : 0 ≤ z e
        · simp only [W, he, hz, if_true, abs_of_nonneg hz]
          ring
        · simp only [W, he, hz, if_true, if_false, abs_of_neg (not_le.mp hz)]
          ring
      have e₆ : ∑ e ∈ D \ G, W e * z e = (1 + t) * ∑ e ∈ D \ G, max (z e) 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun e he => ?_
        obtain ⟨h₁, h₂⟩ := mem_sdiff.mp he
        by_cases hz : 0 ≤ z e
        · simp only [W, h₁, h₂, hz, if_true, if_false, max_eq_left hz]
        · simp only [W, h₁, h₂, hz, if_true, if_false, max_eq_right (not_le.mp hz).le, zero_mul,
            mul_zero]
      rw [e₄, e₅, e₆]
      change peak D G z + t * size D G z = _
      unfold peak size
      ring)
  have near (e : E) (he : e ∈ G) : |W e - 1| ≤ t := by
    have h₁ := hlo e
    have h₂ := hhi e
    simp only [lo, hi, he, hGD he, if_true] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith
  refine ⟨W, ⟨fun e he => ?_, fun e => ?_, fun e => ?_, near, fun v => ?_, ?_⟩⟩
  · have h₁ := hlo e
    have h₂ := hhi e
    have he' : e ∉ D := he
    simp only [lo, hi, he', mt (@hGD e) he', if_false] at h₁ h₂
    exact le_antisymm h₂ h₁
  · refine le_trans ?_ (hlo e)
    simp only [lo]
    split_ifs <;> linarith
  · refine (hhi e).trans ?_
    change (if e ∈ D then 1 + t else 0) ≤ 1 + t
    split_ifs <;> linarith
  · rw [← starL, hL, starL]
    exact meanWeight_star hg.law hG hg.weight_pos ρ v
  · intro a ha b hb
    exact hL (Sum.inr ⟨a, hfin.mem_toFinset.mpr ⟨ha, b, hb⟩⟩)

end Splitting

end
