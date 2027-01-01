module

public import ProperPlex.Probabilities.Degrees

@[expose] public section

namespace ProperPlex.Probabilities
open Finset

noncomputable section

open Selection
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r k : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ} {D G : Finset E} {s : Stage V E r}
  {p W : E → ℝ} {φ η : V → ℝ} {δ ε : E → ℝ}

/-- Number of unreserved vertices, with the diagonal correction. -/
def factor (A : E → Finset V) (X : Finset V) (B : Finset E) (e : E) : ℝ :=
  ((A e \ X).card : ℝ) - if e ∈ retained A X B then 1 else 0

theorem retained_factor (ht : triples A) {X : Finset V} {B : Finset E} {e : E}
    (he : e ∈ retained A X B) : factor A X B e = 2 := by
  rw [factor,if_pos he,sdiff_eq_self_of_disjoint (mem_retained.mp he).1,ht e]
  norm_num

theorem active_factor (ht : triples A) {X : Finset V} (B : Finset E) {e : E}
    (he : e ∈ active A X) : 1 ≤ factor A X B e ∧ factor A X B e ≤ 3 := by
  by_cases hg : e ∈ retained A X B
  · rw [retained_factor ht hg]
    norm_num
  have hp : 0 < (A e \ X).card := card_pos.mpr (sdiff_nonempty.mpr (mem_active.mp he))
  have hm : (A e \ X).card ≤ 3 := (card_le_card sdiff_subset).trans_eq (ht e)
  rw [factor,if_neg hg,sub_zero]
  exact ⟨by exact_mod_cast hp,by exact_mod_cast hm⟩

theorem scale_weight (hs : Scale n r) (hg : Geometry A n ρ q w)
    (h : s.Valid C n q A Γ) (e : E) :
    |(∑ f ∈ retained A s.X s.B, (weight A q f e : ℝ)) - factor A s.X s.B e * ρ| *
      (r : ℝ)^3 ≤ 21 * ρ := by
  let G := retained A s.X s.B
  have hq : |(if e ∈ G then (q : ℝ) else 0) - (if e ∈ G then (1 : ℝ) else 0) * ρ| *
      (r : ℝ)^3 ≤ 3 * ρ := by
    split
    · have hq' : (q : ℝ) ≤ ρ := by exact_mod_cast hg.q_hi
      have hq'' : (ρ : ℝ) ≤ q + 1 := by exact_mod_cast hg.q_lo
      rw [one_mul, abs_of_nonpos (sub_nonpos.mpr hq')]
      apply (mul_le_mul_of_nonneg_right (show -((q : ℝ) - ρ) ≤ 1 by linarith)
        (by positivity : 0 ≤ (r : ℝ)^3)).trans
      rw [one_mul]
      exact_mod_cast (hs.pow_le (by decide : 3 ≤ 1000)).trans hg.degree_lo
    · simp
  rw [weight_eval,factor,sub_mul,sub_sub_sub_comm]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans
  rw [add_mul]
  exact (add_le_add (degree_sum hs hg h e) hq).trans (by linarith)

theorem scale_den (hs : Scale n r) (hg : Geometry A n ρ q w)
    (h : s.Valid C n q A Γ) :
    |(w : ℝ) * (retained A s.X s.B).card - 2*ρ^2| * (r : ℝ)^3 ≤ 36*(ρ : ℝ)^2 := by
  let G := retained A s.X s.B
  let R := univ \ G
  have hR : R.card ≤ n * r^25 := h.retained_loss hs hg
  have hsize : R.card + G.card = Fintype.card E := by
    simpa [R] using card_sdiff_add_card_eq_card (subset_univ G)
  have he : w * G.card + w * R.card + q * ρ = 3 * ρ^2 := by
    rw [← Nat.mul_add,Nat.add_comm G.card,hsize,hg.balance]
  have hw : w * R.card * r^3 ≤ 27 * ρ^2 := by
    calc
      _ ≤ 3 * (n * r^25) * r^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hg.weight_hi hR)
      _ = 3*n*r^28 := by ring
      _ ≤ 3*(3*ρ)*(3*ρ) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hg.degree_lo) ((hs.pow_le (by decide)).trans hg.degree_lo)
      _ = _ := by ring
  have hq : (ρ - q) * ρ * r^3 ≤ 3 * ρ^2 := by
    calc
      _ ≤ 1 * ρ * (3*ρ) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by have := hg.q_lo; omega))
          ((hs.pow_le (by decide)).trans hg.degree_lo)
      _ = _ := by ring
  have hb : (w : ℝ) * G.card + w * R.card + q * ρ = 3 * (ρ : ℝ)^2 := by exact_mod_cast he
  have hw' : (w : ℝ) * R.card * (r : ℝ)^3 ≤ 27 * (ρ : ℝ)^2 := by exact_mod_cast hw
  have hq' : (ρ - (q : ℝ)) * ρ * (r : ℝ)^3 ≤ 3 * (ρ : ℝ)^2 := by
    rw [← Nat.cast_sub hg.q_hi]
    exact_mod_cast hq
  rw [show (w : ℝ) * (retained A s.X s.B).card - 2 * (ρ : ℝ)^2 =
    (ρ - (q : ℝ)) * ρ - w * R.card by change (w : ℝ) * G.card - _ = _; linarith]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans
  rw [abs_of_nonneg (by apply mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hg.q_hi)); positivity),
    abs_of_nonneg (by positivity), add_mul]
  linarith only [hw',hq',sq_nonneg (ρ : ℝ)]

end

end ProperPlex.Probabilities
