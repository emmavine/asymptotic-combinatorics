module

public import SteinerMatchings.Laws.Flat
public import NearTransversals.Gram

@[expose] public section

/-! Tensor powers and evaluation by a single rectangular slice. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox

namespace Laws

variable {d n r : ℕ}

def lift (z : Fin d → Vec (Fin n)) : Vec (Word d n) :=
  fun x => ∏ i, z i (x i)

def copies (d : ℕ) (u : Vec (Fin n)) : Vec (Word d n) :=
  lift (fun _ => u)

theorem lift_energy (z : Fin d → Vec (Fin n)) :
    energy (lift z) = ∏ i, energy (z i) := by
  simp only [energy,lift,norm_prod,← prod_pow,Fintype.prod_sum]

theorem lift_norm (z : Fin d → Vec (Fin n)) :
    ‖writeVec (lift z)‖ = ∏ i, ‖writeVec (z i)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_write_sq, lift_energy,← prod_pow]
  simp only [norm_write_sq]

theorem copies_energy (d : ℕ) (u : Vec (Fin n)) :
    energy (copies d u) = (energy u)^d := by
  simp [copies,lift_energy]

theorem copies_herm (d : ℕ) (u v : Vec (Fin n)) :
    herm (copies d u) (copies d v) = (herm u v)^d := by
  have he : (herm u v)^d = ∏ _i : Fin d, ∑ j, conj (u j)*v j := by simp [herm]
  rw [he,Fintype.prod_sum]
  simp only [herm,copies,lift,map_prod,← prod_mul_distrib]

theorem evaluate_split (w : Table (r+2) n) (z : Fin (r+2) → Vec (Fin n)) :
    evaluate w z =
      Slices.triple (pieces w) (writeVec (z 0)) (writeVec (z (Fin.succ 0)))
        (writeVec (lift fun i : Fin r => z i.succ.succ)) := by
  rw [Slices.triple_sum,evaluate,sum_cons]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_cons]
  refine sum_congr rfl ?_
  intro j _
  refine sum_congr rfl ?_
  intro y _
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [cons_zero,cons_succ,pieces,writeVec_apply,lift,mul_assoc]

def reindex (n : ℕ) (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Word d n) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

theorem Symmetric.permute {w : Table d n} (h : Symmetric w) (σ : Equiv.Perm (Fin d))
    (z : Fin d → Vec (Fin n)) :
    evaluate w (z ∘ σ) = evaluate w z := by
  unfold evaluate
  rw [← Equiv.sum_comp (reindex n σ)]
  refine sum_congr rfl ?_
  intro x _
  change coefficient w (x ∘ σ) * (∏ j, z (σ j) (x (σ j))) = _
  rw [coefficient,h σ,Equiv.prod_comp σ (fun j => z j (x j))]
  rfl

theorem Balanced.bound {w : Table (r+2) n} (h : Balanced w) (hn : 0 < n) (hr : 0 < r)
    (z : Fin (r+2) → Vec (Fin n)) :
    ‖evaluate w z‖ ≤ ∏ i, ‖writeVec (z i)‖ := by
  rw [evaluate_split,Fin.prod_univ_succ,Fin.prod_univ_succ]
  refine ((h.flat hn hr).bound _ _ _).trans_eq ?_
  rw [lift_norm,mul_assoc]

theorem Balanced.form_bound {w : Table d n} (h : Balanced w) (hn : 0 < n)
    (hd : 3 ≤ d) (z : Vec (Fin n)) :
    ‖form w z‖ ≤ ‖writeVec z‖^d := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by omega⟩
  simpa only [form,prod_const,card_univ,Fintype.card_fin] using
    h.bound hn (by omega) (fun _ => z)

end Laws

end

end SteinerMatchings
