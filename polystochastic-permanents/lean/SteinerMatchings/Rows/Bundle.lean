module

public import SteinerMatchings.Rows.Build

@[expose] public section

/-! The degree of a profile and the two possible roles of the free positions. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices

namespace Rows

variable {d n r : ℕ} {v z : Vec (Fin n)}

variable {j p k h : ℕ} {w : Table (r+2) n}

abbrev Index (j p : ℕ) := Fin j ⊕ Fin p

abbrev Choice (r j : ℕ) := Fin j → Kind r

def bundle (w : Table (r+2) n) (v : Vec (Fin n)) (p : ℕ) (u : Choice r j) :
    Index j p → Row (r+2) n :=
  Sum.elim (fun i => row w v (u i)) (fun _ => free r n)

theorem index_size (j p : ℕ) : Fintype.card (Index j p) = j+p := by
  simp [Index]

theorem bundle_degree (w : Table (r+2) n) (v : Vec (Fin n)) (p : ℕ) (u : Choice r j) :
    degree (bundle w v p u) = (∑ i, (row w v (u i)).mask.card) + p := by
  rw [degree,Exposure.slots_card,Fintype.sum_sum_type]
  simp [masks,bundle]

theorem degree_le (w : Table (r+2) n) (v : Vec (Fin n)) (p : ℕ) (u : Choice r j) :
    degree (bundle w v p u) ≤ (r+2)*j+p := by
  rw [bundle_degree]
  exact Nat.add_le_add_right (by
    simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ =>
      card_le_univ (row w v (u i)).mask)) _

theorem degree_ge (w : Table (r+2) n) (v : Vec (Fin n)) (p : ℕ) (u : Choice r j) :
    2*j+p ≤ degree (bundle w v p u) := by
  rw [bundle_degree]
  exact Nat.add_le_add_right (by
    simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => row_lower w v (u i))) _

theorem width_sum (w : Table (r+2) n) (v : Vec (Fin n)) (p : ℕ) (u : Choice r j) :
    ∑ i, Reveal.width (masks (bundle w v p u) i).card = 2*j+p := by
  rw [Fintype.sum_sum_type]
  have he (i : Fin j) : (row w v (u i)).mask.card ≠ 1 := by
    have := row_lower w v (u i)
    omega
  simp [masks,bundle,Reveal.width,he,mul_comm]

def FreeMode (v : Vec (Fin n)) (h p : ℕ) : Prop :=
  (v = Laws.center n ∧ p = 0) ∨ (Laws.linear v = 0 ∧ p = h)

theorem FreeMode.le (f : FreeMode v h p) : p ≤ h := by
  rcases f with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega

theorem FreeMode.eval (f : FreeMode v h p) (hn : 0 < n) (r : ℕ) (z : Vec (Fin n)) :
    (free r n).term v z ^ p * herm v z ^ (h-p) = Laws.linear z ^ h := by
  rcases f with ⟨rfl,rfl⟩ | ⟨hz,rfl⟩
  · rw [pow_zero,one_mul,Nat.sub_zero,center_herm]
  · rw [free_eval r hn hz,Nat.sub_self,pow_zero,mul_one]

end Rows

end

end SteinerMatchings
