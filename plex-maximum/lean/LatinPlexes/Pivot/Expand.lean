module

public import LatinPlexes.Pivot.Pulse

@[expose] public section

/-! Three independent pivots on a set of distinct slots. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)

namespace Pivot

variable {r : ℕ} {α : Type*} {S : Finset α} {f : α → Entry r}

structure Free (S : Finset α) (f : α → Entry r) : Prop where
  fst : Set.InjOn (fun i => (f i).1) ↑S
  snd : Set.InjOn (fun i => (f i).2.1) ↑S
  thd : Set.InjOn (fun i => (f i).2.2) ↑S

theorem Free.mono (h : Free S f) {U : Finset α} (hu : U ⊆ S) : Free U f :=
  ⟨h.fst.mono hu,h.snd.mono hu,h.thd.mono hu⟩

theorem triple (h : Free S f) :
    (∑ a : Entry r, ∏ i ∈ S, spike a (f i)) = (r:ℝ)^3 * (1-S.card)^3 := by
  let x (a : Fin r) := ∏ i ∈ S, pulse a (f i).1
  let y (a : Fin r) := ∏ i ∈ S, pulse a (f i).2.1
  let z (a : Fin r) := ∏ i ∈ S, pulse a (f i).2.2
  calc
    _ = (∑ a, x a) * (∑ b, y b) * (∑ c, z c) := by
      rw [sum_mul,sum_mul]
      simp only [x,y,z,spike,prod_mul_distrib,Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      conv_rhs => lhs; rw [mul_sum]
      rw [sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
    _ = _ := by
      rw [show ∑ a, x a = (r:ℝ)*(1-S.card) from sum_pulse S h.fst,
        show ∑ a, y a = (r:ℝ)*(1-S.card) from sum_pulse S h.snd,
        show ∑ a, z a = (r:ℝ)*(1-S.card) from sum_pulse S h.thd]
      ring

def term (t : ℝ) (U : Finset α) : ℝ := (1-(U.card:ℝ))^3 * t^U.card

def block (t : ℝ) (S : Finset α) : ℝ := ∑ U ∈ S.powerset, term t U

theorem expand (h : Free S f) (t : ℝ) :
    (∑ a : Entry r, ∏ i ∈ S, (1+t*spike a (f i))) = (r:ℝ)^3 * block t S := by
  simp only [prod_one_add,prod_mul_distrib,prod_const]
  rw [sum_comm]
  unfold block
  rw [mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [← mul_sum,triple (h.mono (mem_powerset.mp hU))]
  unfold term
  ring

theorem nonneg (h : Free S f) (hr : 1 ≤ r) {t : ℝ} (ht : |t| < radius r) :
    0 ≤ block t S := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (r:ℝ)^3)
  rw [← expand h t]
  exact sum_nonneg fun a _ => prod_nonneg fun i _ =>
    le_trans (by norm_num : (0:ℝ) ≤ 1/2) (positive ht a (f i))

end Pivot

end

end LatinPlexes
