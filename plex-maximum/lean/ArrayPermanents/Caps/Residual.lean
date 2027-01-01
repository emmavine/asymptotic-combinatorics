module

public import ArrayPermanents.Caps.Truncation
public import ArrayPermanents.Packing.Cover

@[expose] public section

/-! Residual bound on a product cap and on the whole product of spheres. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi
open NearTransversals.OneBlock (repeatPoint unit_repeat)

namespace Caps

variable {d n : ℕ} {u v z : Bundle d n} {w : Weights d n} {A : Finset (Bundle d n)}
  {α ε δ : ℝ}

def cost (d n : ℕ) := ((d:ℝ)+2*n) * ((n:ℝ)+1)^d

theorem cost_pos (hd : 0 < d) (n : ℕ) : 0 < cost d n := by unfold cost; positivity

theorem sum_cost {x : ℂ} {f : Bundle d n → ℂ} {M : ℝ} (ha : A.card ≤ 2*n)
    (hm : 0 ≤ M) (hx : ‖x‖ ≤ d*((n:ℝ)+1)^d*M)
    (hf : ∀ u ∈ A, ‖f u‖ ≤ ((n:ℝ)+1)^d*M) :
    ‖x - ∑ u ∈ A, f u‖ ≤ cost d n * M := by
  refine (norm_sub_le _ _).trans ((add_le_add hx
    ((norm_sum_le _ _).trans (sum_le_sum hf))).trans ?_)
  rw [sum_const,nsmul_eq_mul,cost,add_mul,add_mul]
  exact add_le_add le_rfl (by rw [← mul_assoc]; gcongr; exact_mod_cast ha)

theorem basic (ha : Net w ε A) (hw : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) (g : Width α ε) (hz : unit z) (l : ℕ) :
    ‖Multi.residual l A (join z)‖ ≤ cost d n := by
  rw [← mul_one (cost d n)]
  unfold Multi.residual
  refine sum_cost (ha.size hw hn hd g.tiny) zero_le_one ?_ ?_
  · rw [test,norm_prod,mul_one]
    apply (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => single hz i)).trans
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ d by omega))
      (one_le_pow₀ (by simp))
  intro u hu
  rw [cut,norm_prod,mul_one]
  refine (prod_le_prod₀ (g := fun _ => (n:ℝ)+1) (fun _ _ => norm_nonneg _)
    (fun i _ => projection (ha.good u hu).good.1 hz l i)).trans_eq (by simp)

def Aligned (ε : ℝ) (u z : Bundle d n) := ∀ i, 1-corr u z i ^ 2 ≤ 1089*ε

theorem far (ha : Net w ε A) (hw : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) (g : Width α ε) (hz : unit z) (hu : u ∈ A)
    (hc : Aligned ε u z) (hv : v ∈ A) (hne : v ≠ u) (i : Fin d) :
    corr v z i ^ 2 ≤ α/8 := by
  have hp := (ha.good _ hu).peak (by omega) hn
  have hq := (ha.good _ hv).peak (by omega) hn
  have hb := linear_est hq hp hw hn hd g.tiny (ha.apart _ hv _ hu hne)
    g.pos.le hq.high hp.high i
  have h₁ := NearTransversals.other_axis (unit_repeat (hp.on i))
    (unit_repeat (hq.on i)) (unit_repeat (hz i)) 0
  change corr v z i ^ 2 ≤ 2*(corr v u i ^ 2 + (1 - corr u z i ^ 2)) at h₁
  have ht : 0 ≤ corr v u i := norm_nonneg _
  have hs : corr v u i ^ 2 ≤ corr v u i :=
    pow_le_of_le_one ht (hq.on.inner hp.on i) (by decide)
  linarith only [h₁,hs,hb,hc i,g.small,g.pos]

theorem near (ha : Net w ε A) (hw : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) (g : Width α ε) (hz : unit z) (hu : u ∈ A)
    (hc : Aligned ε u z) :
    ‖Multi.residual ⌊α*n⌋₊ A (join z)‖ ≤ cost d n * exp (-(α*n/2)) := by
  rw [Multi.residual,← add_sum_erase _ _ hu,← sub_sub]
  apply sum_cost (card_erase_le.trans (ha.size hw hn hd g.tiny)) (exp_pos _).le
  · have hh := product_error univ (fun i => Laws.test ∅ (z i))
      (fun i => Sectors.project ∅ ⌊α*n⌋₊ (u i) (z i))
      (by positivity : 0 ≤ (n:ℝ)+1) (exp_pos (-(α*n/2))).le
      (fun i => (single hz i).trans (by simp))
      (projection (ha.good _ hu).good.1 hz _)
      (fun i => omitted (ha.good _ hu).good.1 hz i (by linarith [hc i,g.small,g.pos]))
    rw [card_univ,Fintype.card_fin] at hh
    exact hh
  intro v hv
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  rw [cut,norm_prod]
  refine (prod_le_prod₀ (s:=univ) (g:=fun _ => ((n:ℝ)+1)*exp (-(α*n/2)))
    (fun _ _ => norm_nonneg _) (fun i _ =>
      opposite (ha.good _ hv).good.1 hz i g (far ha hw hn hd g hz hu hc hv hne i))).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow]
  have hp := g.positive
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (exp_pos _).le
    (exp_le_one_iff.mpr (by simp; positivity)) (by omega)) (by positivity)

end Caps

end

end ArrayPermanents
