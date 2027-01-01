module

public import ProperPlex.Choice.Dual
public import ProperPlex.Choice.Simultaneous
public import ProperPlex.Targets.Incidence

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

noncomputable section

variable {ι E V : Type} [Fintype ι] [Fintype E] [DecidableEq E] [DecidableEq V]
  (A : E → Finset V) (D : Finset E) (δ : ι → E → ℝ)

def spread : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun := cellSum A
  map_add' f g := by ext e; simp [cellSum,sum_add_distrib]
  map_smul' t f := by ext e; simp [cellSum,mul_sum]

def directions : (E → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun w i := ∑ e, w e * δ i e
  map_add' f g := by ext i; simp [add_mul,sum_add_distrib]
  map_smul' t f := by ext i; simp [mul_sum,mul_assoc]

def variations : Submodule ℝ (E → ℝ) where
  carrier := {w | (∀ e ∉ D, w e = 0) ∧ (∀ v, starSum A w v = 0)}
  zero_mem' := by simp [starSum]
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨fun e he => by simp [ha e he,hb e he],fun v => by
      change ∑ e ∈ star A v, (a e + b e) = 0
      rw [sum_add_distrib, show ∑ e ∈ star A v, a e = 0 from ha' v,
        show ∑ e ∈ star A v, b e = 0 from hb' v, add_zero]⟩
  smul_mem' := by
    rintro t w ⟨hw,hw'⟩
    exact ⟨fun e he => by simp [hw e he],fun v => by
      change ∑ e ∈ star A v, t * w e = 0
      rw [← mul_sum,show ∑ e ∈ star A v, w e = 0 from hw' v,mul_zero]⟩

def combination (a : ι → ℤ) (e : E) : ℝ := ∑ i, (a i : ℝ) * δ i e

theorem combination_dual (a : ι → ℤ) (w : E → ℝ) :
    dot a (directions δ w) = ∑ e, w e * combination δ a e := by
  simp only [dot, directions, LinearMap.coe_mk, AddHom.coe_mk, combination, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem annihilates_stars (w : E → ℝ)
    (h : ∀ b, ∑ e, w e * spread A b e = 0) : ∀ v, starSum A w v = 0 := by
  intro v
  have he (e) : spread A (Pi.single v 1) e = if v ∈ A e then 1 else 0 := by
    change ∑ u ∈ A e, (Pi.single v (1 : ℝ) : V → ℝ) u = _
    simp [Pi.single_apply, sum_ite_eq']
  specialize h (Pi.single v 1)
  simp_rw [he, mul_ite, mul_one, mul_zero] at h
  rwa [starSum,star,sum_filter]

/-- Short integer tests have integral pairing with the target. -/
def Compatible (K U : ℝ) (u : ι → ℝ) : Prop :=
  ∀ a : ι → ℤ, (∀ i, |(a i : ℝ)| ≤ U) →
    ∀ b, (∑ e ∈ D, |combination δ a e - cellSum A b e|) < K →
    ∃ z : ℤ, dot a u = z

theorem detects {K U : ℝ} {u : ι → ℝ} (hK : 0 < K) (h : Compatible A D δ K U u) :
    Detected (variations A D) (directions δ) (1/(2*K)) U u := by
  intro a ha hu
  have hb (b) : K ≤ ∑ e ∈ D, |combination δ a e - spread A b e| :=
    le_of_not_gt fun h' => hu (h a ha b h')
  obtain ⟨w, hw, hwD, hwB, he⟩ :=
    dual_weights D (spread A) (combination δ a) hK.le hb
  have hm : w ∈ variations A D := ⟨hwD,annihilates_stars A w hwB⟩
  let t := 1/(2*K)
  refine ⟨t • w, (variations A D).smul_mem _ hm,fun e => ?_,?_⟩
  · have ht : 0 < t := by unfold t; positivity
    rw [Pi.smul_apply, smul_eq_mul,abs_mul,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le (hw e)
  · rw [combination_dual]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, he]
    dsimp [t]
    field_simp

end

end ProperPlex.Transfer
