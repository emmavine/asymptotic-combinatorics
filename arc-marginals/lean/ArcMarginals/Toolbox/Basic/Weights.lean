module

public import ArcMarginals.Common.Concentration
public import ArcMarginals.Common.EdgeIsoperimetry
public import ArcMarginals.Common.FiniteProbability
public import ArcMarginals.Common.Hypercube
public import ArcMarginals.Common.LocalLemma
public import Mathlib
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# Weights on edges, degrees, energy, spectral gap

A weight is a function `Y : Sym2 α → ℝ`, hence symmetric by construction. The spectral gap is not defined as a
minimum: `HasGap Y c` says that the gap is at least `c`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox

open Finset SimpleGraph ArcMarginals

section Defs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `(g_u - g_v)²`, as a function of the unordered pair `{u, v}`. -/
def sqDiff (g : α → ℝ) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun u v => (g u - g v) ^ 2, fun u v => by ring⟩

@[simp] lemma sqDiff_mk (g : α → ℝ) (u v : α) : sqDiff g s(u, v) = (g u - g v) ^ 2 := rfl

/-- Weight on the graph of edges `R`: nonnegative, zero outside `R`. -/
structure IsWeight (R : Finset (Sym2 α)) (Y : Sym2 α → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ Y e
  off : ∀ e, e ∉ R → Y e = 0

/-- Weighted degree `deg_Y v = ∑_u Y_{vu}`. -/
def wdeg (Y : Sym2 α → ℝ) (v : α) : ℝ := ∑ u, Y s(v, u)

/-- Energy `E_Y(g) = ∑_{uv} Y_{uv} (g_u - g_v)²`, each edge counted once. -/
def energy (Y : Sym2 α → ℝ) (g : α → ℝ) : ℝ := ∑ e, Y e * sqDiff g e

/-- `Y[A]`: mass of the edges inside `A`, each counted once. -/
noncomputable def massIn (Y : Sym2 α → ℝ) (A : Finset α) : ℝ := by
  classical exact ∑ e ∈ univ.filter (fun e : Sym2 α => ∀ v ∈ e, v ∈ A), Y e

/-- Restriction to the edges inside `A`. -/
noncomputable def restrictTo (Y : Sym2 α → ℝ) (A : Finset α) : Sym2 α → ℝ := by
  classical exact fun e => if ∀ v ∈ e, v ∈ A then Y e else 0

/-- "The spectral gap `λ(Y)` is at least `c`". -/
def HasGap (Y : Sym2 α → ℝ) (c : ℝ) : Prop :=
  ∀ g : α → ℝ, ∃ a : ℝ, c * ∑ v, wdeg Y v * (g v - a) ^ 2 ≤ energy Y g

end Defs

section Control

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma restrictTo_mk (Y : Sym2 α → ℝ) (A : Finset α) (u v : α) :
    restrictTo Y A s(u, v) = if u ∈ A ∧ v ∈ A then Y s(u, v) else 0 := by
  classical
  unfold restrictTo
  by_cases h : u ∈ A ∧ v ∈ A
  · rw [if_pos h, if_pos]
    intro w hw
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    exacts [h.1, h.2]
  · rw [if_neg h, if_neg]
    exact fun h' => h ⟨h' u (Sym2.mem_mk_left _ _), h' v (Sym2.mem_mk_right _ _)⟩

lemma IsWeight.mem_of_ne {R : Finset (Sym2 α)} {Y : Sym2 α → ℝ} (h : IsWeight R Y) {e : Sym2 α}
    (he : Y e ≠ 0) : e ∈ R := by
  by_contra hn
  exact he (h.off e hn)

lemma IsWeight.wdeg_nonneg {R : Finset (Sym2 α)} {Y : Sym2 α → ℝ} (h : IsWeight R Y) (v : α) :
    0 ≤ wdeg Y v := sum_nonneg fun _ _ => h.nonneg _

lemma IsWeight.le_wdeg {R : Finset (Sym2 α)} {Y : Sym2 α → ℝ} (h : IsWeight R Y) (u v : α) :
    Y s(u, v) ≤ wdeg Y u :=
  single_le_sum (f := fun w => Y s(u, w)) (fun _ _ => h.nonneg _) (mem_univ v)

/-- Sum over the ordered pairs of a function of the pair that vanishes on the diagonal: each pair is counted
twice. -/
theorem sum_sum_mk {f : Sym2 α → ℝ} (hd : ∀ v, f s(v, v) = 0) :
    ∑ u, ∑ v, f s(u, v) = 2 * ∑ e, f e := by
  rw [← sum_product', univ_product_univ]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun p : α × α => s(p.1, p.2))
    (fun _ _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h a b =>
    by_cases hab : a = b
    · subst hab
      rw [hd, mul_zero]
      refine sum_eq_zero fun p hp => ?_
      rw [(mem_filter.1 hp).2, hd]
    · have hS : univ.filter (fun p : α × α => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp [Sym2.eq_iff]
      rw [hS, sum_pair (by simp [hab])]
      simp only
      rw [Sym2.eq_swap (a := b)]
      ring

/-- Check: the energy counts each edge once. -/
theorem two_mul_energy (Y : Sym2 α → ℝ) (g : α → ℝ) :
    ∑ u, ∑ v, Y s(u, v) * (g u - g v) ^ 2 = 2 * energy Y g :=
  sum_sum_mk (f := fun e => Y e * sqDiff g e) (by simp)

lemma HasGap.mono {Y : Sym2 α → ℝ} {c c' : ℝ} (h : HasGap Y c) (hc : c' ≤ c)
    (hY : ∀ v, 0 ≤ wdeg Y v) : HasGap Y c' := fun g => by
  obtain ⟨a, ha⟩ := h g
  exact ⟨a, (mul_le_mul_of_nonneg_right hc
    (sum_nonneg fun v _ => mul_nonneg (hY v) (sq_nonneg _))).trans ha⟩

end Control

end Toolbox
