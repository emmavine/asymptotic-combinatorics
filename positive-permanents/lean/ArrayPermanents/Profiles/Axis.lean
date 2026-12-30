module

public import ArrayPermanents.Profiles.Words

@[expose] public section

/-! Parallel exponents and the contribution of a fixed choice. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged
open NearTransversals (herm)
open NearTransversals.Reveal (width)

namespace Profiles

variable {d n k j p l : ℕ} {w : Weights d n} {u : Bundle d n}

def contribution (w : Weights d n) (u : Bundle d n) (k : ℕ) (c : Choice d j) :=
  build (masks (n-k) c) (entries w u (n-k) c) u

theorem axis_power (c : Choice d j) (u : Bundle d n) (z : Point d n) :
    (∏ r, axis u z (c r).val) =
      ∏ i, parallel u z i ^ (j-(chosen c i).card) := by
  have he (r : Fin j) :
      axis u z (c r).val = ∏ i, if i ∉ (c r).val then parallel u z i else 1 := by
    rw [Layers.axis,← prod_filter]
    apply prod_congr _ fun _ _ => rfl
    ext i
    simp
  simp only [he]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter,prod_const]
  have hc := card_filter_add_card_filter_not (s := univ) (fun r => i ∈ (c r).val)
  rw [card_univ,Fintype.card_fin] at hc
  unfold chosen
  congr 1
  omega

theorem parallel_power (hj : j ≤ k) (hk : k ≤ n) (c : Choice d j) (u : Bundle d n)
    (z : Point d n) :
    (∏ i, parallel u z i ^ (n-(positions (masks (n-k) c) i).card)) =
    (∏ r, axis u z (c r).val) * (∏ i, parallel u z i)^(k-j) := by
  rw [axis_power,← prod_pow,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_add,block_size]
  have := (card_le_univ (chosen c i)).trans_eq (Fintype.card_fin _)
  congr 1
  omega

theorem contribution_eval (h : Data w u) (hj : j ≤ k) (hk : k ≤ n)
    (c : Choice d j) (z : Point d n) :
    contribution w u k c z =
    (∏ r, part w u z (c r)) * (∏ i, parallel u z i)^(k-j) * free z ^ (n-k) := by
  rw [contribution,build_eq,parallel_power hj hk,Fintype.prod_sum_type]
  simp only [masks,entries,Sum.elim_inl,Sum.elim_inr,Fintype.prod_prod_type,h.linear,
    prod_const,card_univ,Fintype.card_fin,Layers.part,prod_mul_distrib,free,← prod_pow]
  ring

theorem contribution_poly (w : Weights d n) (u : Bundle d n) (k : ℕ) (c : Choice d j) :
    Poly (contribution w u k c) := build_poly _ _ _

theorem contribution_zero (hu : unit u) (c : Choice d j)
    (hc : ¬ ∀ i, (positions (masks (n-k) c) i).card ≤ l) :
    pair (contribution w u k c) (cut l u) = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hc
  rw [contribution,build_cut]
  refine sum_eq_zero fun v _ => ?_
  rw [whole_cut hu,prod_eq_zero (mem_univ i) (by rw [if_neg hi]),mul_zero]

end Profiles

end

end ArrayPermanents
