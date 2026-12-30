module

public import ArrayPermanents.Profiles.Axis

@[expose] public section

/-! The exact finite series for a noncentral sector. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged
open NearTransversals (herm)
open NearTransversals.Reveal (width)

namespace Profiles

variable {d n k j p l : ℕ} {w : Weights d n} {u : Bundle d n}

def profile (w : Weights d n) (u : Bundle d n) (k j : ℕ) (z : Point d n) :=
  ∑ c : Choice d j, contribution w u k c z

def prefactor (w : Weights d n) (u : Bundle d n) (k j : ℕ) :=
  ((k.choose j:ℕ):ℂ) * (level w (lift u):ℂ)^(k-j)

def item (w : Weights d n) (u : Bundle d n) (k l : ℕ) (c : Choice d j) :=
  prefactor w u k j * pair (contribution w u k c) (cut l u)

def orderTerm (w : Weights d n) (u : Bundle d n) (k l j : ℕ) :=
  prefactor w u k j * pair (profile w u k j) (cut l u)

theorem profile_poly (w : Weights d n) (u : Bundle d n) (k j : ℕ) :
    Poly (profile w u k j) := by
  unfold profile
  apply Poly.sum
  exact fun _ _ => contribution_poly _ _ _ _

theorem profile_eval (h : Data w u) (hj : j ≤ k) (hk : k ≤ n) (z : Point d n) :
    profile w u k j z = (∑ s, part w u z s)^j *
      (∏ i, parallel u z i)^(k-j) * free z ^ (n-k) := by
  rw [profile,Fintype.sum_pow,sum_mul,sum_mul]
  exact sum_congr rfl fun c _ => contribution_eval h hj hk c z

theorem power_expansion (h : Data w u) (hk : k ≤ n) :
    power w k = fun z =>
      ∑ j ∈ range (k+1), prefactor w u k j * profile w u k j z := by
  funext z
  rw [power,h.expansion,add_comm,add_pow,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [profile_eval h (Nat.le_of_lt_succ (mem_range.mp hj)) hk,prefactor,mul_pow]
  ring

theorem order_sum (w : Weights d n) (u : Bundle d n) (k l j : ℕ) :
    orderTerm w u k l j = ∑ c : Choice d j, item w u k l c := by
  have he := pair_sum univ (contribution w u k (j := j)) (fun _ => 1)
    (fun _ _ => contribution_poly _ _ _ _) (cut_poly l u)
  simp only [one_mul] at he
  unfold orderTerm profile
  rw [he,mul_sum]
  rfl

theorem sector_sum (h : Data w u) (hk : k ≤ n) (l : ℕ) :
    sector w k l u = ∑ j ∈ range (k+1), orderTerm w u k l j := by
  rw [sector,power_expansion h hk,pair_sum _ _ _
    (fun _ _ => profile_poly _ _ _ _) (cut_poly _ _)]
  rfl

theorem order_zero (h : Data w u) (hn : d*l < j+d*(n-k)) :
    orderTerm w u k l j = 0 := by
  rw [order_sum]
  refine sum_eq_zero fun c _ => ?_
  rw [item,contribution_zero h.peak.on c (fun hc => hn.not_ge (length_le c hc)),mul_zero]

end Profiles

end

end ArrayPermanents
