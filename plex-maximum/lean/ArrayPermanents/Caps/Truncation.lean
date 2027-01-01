module

public import ArrayPermanents.Direct.Transport
public import ArrayPermanents.Multi.Linear
public import SteinerMatchings.Sectors.Bounds

@[expose] public section

/-! Near and far one-part bounds and their product. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi
open NearTransversals.OneBlock (repeatPoint unit_repeat)

namespace Caps

variable {d n : ℕ} {u v z : Bundle d n} {w : Weights d n} {A : Finset (Bundle d n)}
  {α ε δ : ℝ}

structure Width (α ε : ℝ) : Prop where
  positive : 0 < α
  thin : α ≤ 1/100
  pos : 0 < ε
  small : ε ≤ α/1000000

theorem Width.tiny (g : Width α ε) : Bundles.small ε :=
  ⟨g.pos.le,by linarith [g.small,g.thin]⟩

theorem Width.unit (g : Width α ε) : ε ≤ 1 := by linarith [g.tiny.2]

theorem product_error {I : Type*} (s : Finset I) (f g : I → ℂ) {M D : ℝ}
    (hm : 0 ≤ M) (hd : 0 ≤ D) (hf : ∀ i, ‖f i‖ ≤ M) (hg : ∀ i, ‖g i‖ ≤ M)
    (he : ∀ i, ‖f i-g i‖ ≤ M*D) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card * M^s.card * D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hh : ‖∏ j ∈ s, g j‖ ≤ M^s.card := by
      rw [norm_prod,← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hg j)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,
      ← sub_add_sub_cancel _ (f i * ∏ j ∈ s, g j),← mul_sub,← sub_mul,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) hm)
      (mul_le_mul (he i) hh (norm_nonneg _) (by positivity))).trans_eq
      (by rw [pow_succ]; ring)

def join (z : Bundle d n) : Point d n := fun p => z p.1 p.2

theorem single (hz : unit z) (i : Fin d) : ‖Laws.test ∅ (z i)‖ ≤ 1 := by
  simpa [Sectors.extra] using Sectors.unit_bound (D:=∅) (hz i)

theorem projection (hu : unit u) (hz : unit z) (l : ℕ) (i : Fin d) :
    ‖Sectors.project ∅ l (u i) (z i)‖ ≤ n+1 := by
  have hp := unit_repeat (hu i)
  have he := Sectors.kept_bound (D:=∅) (hp.orth (repeatPoint (z i)) 0)
    (hp.split (unit_repeat (hz i)) 0) l
  simp only [Sectors.extra,card_empty,Nat.cast_zero,zero_div,exp_zero,mul_one] at he
  exact he

theorem omitted (hu : unit u) (hz : unit z) (i : Fin d)
    (hc : 1 - corr u z i ^ 2 ≤ α/8) :
    ‖Laws.test ∅ (z i) - Sectors.project ∅ ⌊α*n⌋₊ (u i) (z i)‖ ≤
      ((n:ℝ)+1)*exp (-(α*n/2)) := by
  have hp := unit_repeat (hu i)
  have hq := unit_repeat (hz i)
  have hh := Sectors.high (D:=∅) (hp.orth (repeatPoint (z i)) 0)
    (hp.split hq 0) (α:=α) (by rw [hp.perp_mass hq]; exact hc)
  rw [NearTransversals.perp_add] at hh
  simp only [Sectors.extra,card_empty,Nat.cast_zero,zero_div,exp_zero,one_mul] at hh
  exact hh

theorem opposite (hv : unit v) (hz : unit z) (i : Fin d) (g : Width α ε)
    (hc : corr v z i ^ 2 ≤ α/8) :
    ‖Sectors.project ∅ ⌊α*n⌋₊ (v i) (z i)‖ ≤ ((n:ℝ)+1)*exp (-(α*n/2)) := by
  have hp := unit_repeat (hv i)
  have hq := unit_repeat (hz i)
  have hh := Sectors.low_far (D:=∅) (hp.orth (repeatPoint (z i)) 0)
    (hp.split hq 0) g.positive.le g.thin (by rw [hp.parallel_mass]; exact hc)
    (by simp)
  simp only [Sectors.extra,card_empty,Nat.cast_zero,zero_div,exp_zero,one_mul] at hh
  exact hh

end Caps

end

end ArrayPermanents
