module

public import SpanningTree.ConjectureOne
public import SpanningTree.Separation

/-!
# Main results

The statements are in `Statement.lean`, which uses Mathlib only.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal

namespace SpanningTree

universe u

/-- Test of the branching process: `A(G,d) = ζ(3)` for a `d`-regular graph. -/
theorem localConstant_regular {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) (hG : ∀ v, G.degree v = d) : localConstant G d = zeta3 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hmin : d ≤ G.minDegree := G.le_minDegree_of_forall_le_degree d fun v => (hG v).ge
  have key : ∀ x ∈ Ioi (0 : ℝ), meanRecip G d x = phi x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have h1 : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ o, genF G (x / d).toNNReal s o = fp x s := by
      intro s hs o
      refine le_antisymm (genF_le_fp hd hmin hx0 hs o) ?_
      obtain ⟨f0, f1, f2, _⟩ := fp_spec hx0 hs.1 hs.2
      refine comparison G hs.1.le hs.2 (y := x / d) (by positivity) (U := fun _ => fp x s)
        (fun _ => f1.le) (fun v => (genF_le_self _ hs.1.le hs.2.le v).trans_lt hs.2)
        (fun v => ?_) (fun v => ?_) o
      · conv_lhs => rw [f2]
        rw [sum_adj_const, hG v]
        refine le_of_eq ?_
        congr 3; field_simp
      · have := genF_eq G (x / d).toNNReal hs.1.le hs.2.le v
        rw [Real.coe_toNNReal _ (by positivity)] at this
        exact this.ge
    rw [meanRecip_eq]
    have h2 : ∀ o : V, ∫ s in Ioo (0 : ℝ) 1, genF G (x / d).toNNReal s o / s = phi x := fun o =>
      setIntegral_congr_fun measurableSet_Ioo fun s hs => by
        show genF G (x / d).toNNReal s o / s = fp x s / s
        rw [h1 s hs o]
    simp_rw [h2]
    have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  unfold localConstant
  rw [setIntegral_congr_fun measurableSet_Ioi key, integrableOn_phi.2]

/-- `zeta3` is the value at `3` of the Riemann zeta function of Mathlib. -/
theorem zeta3_eq : (zeta3 : ℂ) = riemannZeta 3 := by
  have h := zeta_eq_tsum_one_div_nat_add_one_cpow (s := 3) (by norm_num)
  rw [h, zeta3, Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  push_cast
  congr 1
  exact_mod_cast (Complex.cpow_natCast ((k : ℂ) + 1) 3).symm

/-- All the main results. -/
theorem main : Separation.{u} ∧ BlocksUnique.{u} ∧ HighConnectivity.{u} ∧ ConjectureOne.{u} ∧
    ConjectureTwo.{u} :=
  ⟨separation, blocksUnique, highConnectivity, conjectureOne, conjectureTwo⟩

end SpanningTree
