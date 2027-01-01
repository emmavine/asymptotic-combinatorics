module

public import ProperPlex.Selection.Reserve
public import ProperPlex.Phases.Bounds

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n k K : ℕ} {ok : ℕ → Prop}
  {D G : Finset E} {θ : ι → V → ℝ} {δ : ι → E → ℝ}

def center (x : ℝ) : ℝ := x - (round x : ℝ)

def residual (A : E → Finset V) (θ : V → ℝ) (e : E) : ℝ := center (cellSum A θ e)

theorem residual_lifts (A : E → Finset V) (θ : V → ℝ) : Lifts A θ (residual A θ) := by
  intro e
  exact ⟨-round (cellSum A θ e),by simp [residual, center,sub_eq_add_neg]⟩

def restrictedEnergy (A : E → Finset V) (D : Finset E) (φ : V → ℝ) : ℝ :=
  ∑ e ∈ D, turnDist (cellSum A φ e)^2

variable {X : Finset V} {φ : V → ℝ} {r : ℕ}

theorem energy_comparison (ht : triples A) (hl : LinearTriples A)
    (X : Finset V) (φ : V → ℝ) :
    energy A φ ≤ (X.card : ℝ)^2 + restrictedEnergy A (active A X) φ := by
  unfold energy restrictedEnergy
  rw [← sum_sdiff (subset_univ (active A X))]
  apply add_le_add_left
  calc
    _ ≤ ∑ _e ∈ univ \ active A X, (1 : ℝ) := by
      exact sum_le_sum fun e _ => by
        have h := turnDist_le_half (cellSum A φ e)
        nlinarith [turnDist_nonneg (cellSum A φ e)]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,pow_two]
      exact_mod_cast reserved_card ht hl X

theorem full_energy (ht : triples A) (hl : LinearTriples A)
    (hr : 48 ≤ r) (hx : X.card ≤ r^24)
    (hφ : restrictedEnergy A (active A X) φ ≤ (r : ℝ)^4) :
    energy A φ ≤ (r : ℝ)^53 := by
  apply (energy_comparison ht hl X φ).trans
  apply (add_le_add_right hφ _).trans
  have hh : X.card^2 + r^4 ≤ r^53 := by
    calc
      _ ≤ (r^24)^2 + r^4 := Nat.add_le_add_right (Nat.pow_le_pow_left hx _) _
      _ ≤ r^48 + r^48 := by
        rw [← pow_mul]
        exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (by decide)) _
      _ ≤ r * r^48 := by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)
      _ = r^49 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact_mod_cast hh

def largeCells (A : E → Finset V) (D : Finset E) (φ : V → ℝ) (r : ℕ) : Finset E :=
  D.filter fun e => 1/(r : ℝ)^8 ≤ |residual A φ e|

def newlyReserved (A : E → Finset V) (D : Finset E) (φ : V → ℝ) (r : ℕ) : Finset V :=
  (largeCells A D φ r).biUnion A

theorem few_large (hr : 0 < r)
    (hφ : restrictedEnergy A D φ ≤ (r : ℝ)^4) : (largeCells A D φ r).card ≤ r^20 := by
  let B := largeCells A D φ r
  have he : (B.card : ℝ) * (1/(r:ℝ)^8)^2 ≤ (r:ℝ)^4 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ hφ
    unfold restrictedEnergy
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show B ⊆ D from filter_subset _ _)
      (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun e he =>
      pow_le_pow_left₀ (by positivity) (show 1/(r : ℝ)^8 ≤ turnDist (cellSum A φ e)
        from (mem_filter.mp he).2) 2
  have hp : (0 : ℝ) < r := by positivity
  have ha : (B.card : ℝ) ≤ (r : ℝ)^20 := by
    field_simp at he
    exact he
  exact_mod_cast ha

theorem few_new (ht : triples A) (hr : 48 ≤ r)
    (hφ : restrictedEnergy A D φ ≤ (r : ℝ)^4) :
    (newlyReserved A D φ r).card ≤ r^21 := by
  have h := few_large (by omega : 0 < r) hφ
  unfold newlyReserved
  apply card_biUnion_le.trans
  rw [sum_const_nat (fun e _ => ht e)]
  rw [show r^21 = r^20 * r by ring]
  exact Nat.mul_le_mul h (by omega)

theorem small_on_new (r : ℕ) {e : E}
    (he : e ∈ active A (X ∪ newlyReserved A (active A X) φ r)) :
    |residual A φ e| ≤ 1/(r : ℝ)^8 := by
  have hn := mem_active.mp he
  have hd : e ∈ active A X :=
    mem_active.mpr fun h => hn (h.trans subset_union_left)
  by_contra! h
  have hb : e ∈ largeCells A (active A X) φ r := mem_filter.mpr ⟨hd,h.le⟩
  exact hn (fun v hv => mem_union_right _ (mem_biUnion.mpr ⟨e,hb,hv⟩))

end

end ProperPlex.Selection
