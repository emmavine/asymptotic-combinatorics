module

public import SteinerMatchings.Local.Uniform

@[expose] public section

/-! Uniform accuracy for finitely many orders, including the complete diagonal. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows Budget

namespace Local

variable {n r R k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {α B t K e : ℝ}

def Close (r R : ℕ) (α K e : ℝ) (j N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ {w : Table (r+2) n} {v : Vec (Fin n)} {D k h p t},
  Setting w v D R k h p t → (n:ℝ)*(1-value w v) ≤ K → j ≤ k →
    ‖discrepancy w v D k p ⌊α*n⌋₊ j‖ ≤ e

theorem Close.mono {N N' : ℕ} (h : Close r R α K e j N) (hn : N ≤ N') :
    Close r R α K e j N' :=
  fun n hu _ _ _ _ _ _ _ g hv hj => h n (hn.trans hu) g hv hj

theorem off_axial {u : Choice r j} (hu : u ∈ univ.erase (Rows.axial r j)) :
    ∃ i, u i ≠ none := by
  by_contra! hh
  exact (mem_erase.mp hu).1 (funext hh)

theorem one_order (hf : Scalar.Fixed (r+2) R (price r R) α) (hα : 0 < α)
    (hK : 0 ≤ K) (he : 0 < e) (j : ℕ) : ∃ N : ℕ, Close r R α K e j N := by
  have hh : 0 < e/2 := by positivity
  obtain ⟨N₁,h₁⟩ := fixed_setup hf hK hh j
  let c := tail (r+2) j + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (tail_pos _ _) zero_lt_one
  obtain ⟨N₂,_,h₂⟩ := Diagonal.asymptotic j (8*K) (by positivity) (e/2/c) (by positivity)
  obtain ⟨N₃,h₃⟩ := exists_nat_gt (((2*j+2:ℕ):ℝ)/α)
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro n hn w v D k h p t g hv hj
  obtain ⟨hn₁,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn'
  by_cases h0 : j+p=0
  · rw [discrepancy_zero g h0,norm_zero]
    exact he.le
  have hu := h₁ n hn₁ g hv (Nat.pos_of_ne_zero h0)
  by_cases hp : p = 2
  · subst p
    have hl : 2*j+2 ≤ ⌊α*n⌋₊ := by
      apply Nat.le_floor
      rw [mul_comm α,← div_le_iff₀ hα]
      exact h₃.le.trans (by exact_mod_cast hn₃)
    rw [diagonal_split g hj hl]
    refine (norm_add_le _ _).trans (le_trans (b := e/2+e/2) (add_le_add ?_ ?_) (by linarith))
    · rw [norm_mul,Complex.norm_natCast]
      have ht := hu (univ.erase (Rows.axial r j)) (fun _ _ hmem => by
        obtain ⟨i,hi⟩ := off_axial hmem
        exact ⟨i,Or.inl hi⟩)
      simpa only [Scalar.units,if_neg (by decide : (2:ℕ) ≠ 0)] using ht
    · have hcharge : ‖(Rows.lead w v k j:ℂ)‖ ≤ c := by
        refine (g.bound_lead rfl j).trans ?_
        exact (mul_le_of_le_one_right (tail_pos _ _) (damp_le _ _ (sub_nonneg.mpr g.data.le))).trans
          (le_add_of_nonneg_right zero_le_one)
      have hd := h₂ n hn₂ v g.data.unit (g.boundary rfl).1 g.data.amp
        ((defect_sum g.data).trans (by linarith))
      rw [norm_mul]
      exact (mul_le_mul hcharge hd (norm_nonneg _) hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')
  · rw [discrepancy_norm hp (Nat.pos_of_ne_zero h0)]
    refine (hu univ ?_).trans (by linarith)
    intro hsmall u _
    have hz : p = 0 := by have := g.cases_free; omega
    exact ⟨⟨0,by omega⟩,Or.inr (g.axis hz)⟩

theorem first_orders (hf : Scalar.Fixed (r+2) R (price r R) α) (hα : 0 < α)
    (hK : 0 ≤ K) (he : 0 < e) (J : ℕ) :
    ∃ N : ℕ, ∀ j ≤ J, Close r R α K e j N := by
  choose N hN using one_order hf hα hK he
  refine ⟨(range (J+1)).sup N,?_⟩
  intro j hj
  exact (hN j).mono (le_sup (mem_range.mpr (by omega)))

end Local

end

end SteinerMatchings
