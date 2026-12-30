module

public import SteinerMaxima.Prices.Level
public import SteinerMaxima.Prices.Initial

@[expose] public section

/-! The simultaneous majorant for the marked and free recurrences. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift

namespace Prices

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ T A : ℝ} {Y : Rows n}
  {H S : Site n} {L : ℕ}

variable {f : ℕ → ℂ} {X : Readings n} {j b : ℕ}

lemma Recurrence.pinned (hx : Recurrence u t f X) (hc : Control u t τ)
    (h : Budget n T) (ha : 0 ≤ A)
    (hT : (L:ℝ) + n*τ ≤ T)
    (hy : ∀ a, Valid T A t (L+4) (children X j b a))
    (hL : H.card + S.card ≤ L) {x : Fin n} (hs : x ∈ S) :
    cost boost (X (j+1) b) H S ≤
      decay * (radius n T * factor t x) * A := by
  by_cases hh : x ∈ H
  · rw [cost,hx.vanish (j+1) b H S x hh hs,norm_zero,mul_zero]
    have := decay_pos
    have hr := h.radius_pos
    have hg := factor_pos t x
    positivity
  have he := card_erase_add_one hs
  have hi := card_insert_of_notMem hh
  have ht := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hc.pos
  have ht₁ : ((insert x H).card:ℝ)+n*τ ≤ T := by
    have hk : (insert x H).card ≤ L := by omega
    linarith only [hT,show ((insert x H).card:ℝ) ≤ L by exact_mod_cast hk]
  have ht₂ : 1 + ((S.erase x).card:ℝ) ≤ T := by
    have hk : 1 + (S.erase x).card ≤ L := by omega
    linarith only [hT,ht,show 1+((S.erase x).card:ℝ) ≤ L by exact_mod_cast hk]
  rw [cost,hx.pin j b H S x hh hs,← weight_erase boost_ge H hs,
    ← weight_insert boost (S.erase x) hh]
  convert hc.pin (L:=L+4) (Y:=children X j b) h ha (fun a => hx.fresh j (b+len a)) hy
    (H:=insert x H) (S:=S.erase x) (by omega) ht₁ ht₂ x using 1
  ring

lemma Recurrence.majorize (hx : Recurrence u t f X) (hc : Control u t τ)
    (h : Budget n T) (ha : 0 ≤ A) (j : ℕ) {b L : ℕ}
    (hT : ((L + 4*j:ℕ):ℝ) + n*τ ≤ T)
    (hf : ∀ i, b ≤ i → i ≤ b+4*j → ‖f i‖ ≤ A) :
    Valid T (level T j A) t L (X j b) := by
  induction j generalizing L b with
  | zero =>
    rw [hx.start,level_zero]
    exact initialBound hc.unit L h t (hf b le_rfl (by omega))
  | succ j ih =>
    have hT' : (L:ℝ) + n*τ ≤ T := by
      push_cast at hT
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hA := level_nonneg h.nonneg ha j
    have hA' := level_nonneg h.nonneg ha (j+1)
    have hy (a : Tail n) : Valid T (level T j A) t (L+4) (children X j b a) := by
      have he : L+4+4*j = L+4*(j+1) := by omega
      apply ih (b:=b+len a) (by rwa [he])
      have := len_le a
      intro i hi hj
      exact hf i (by omega) (by omega)
    have marked (H S : Site n) (hl : H.card+S.card ≤ L) (x : Fin n) (hs : x ∈ S) :
        cost boost (X (j+1) b) H S ≤ radius n T * factor t x * level T (j+1) A := by
      refine (hx.pinned hc h hA hT' hy hl hs).trans ?_
      rw [mul_comm decay, mul_assoc]
      exact mul_le_mul_of_nonneg_left (level_pin h.nonneg ha j)
        (mul_pos h.radius_pos (factor_pos t x)).le
    refine ⟨?_,marked⟩
    intro H S _ hl
    by_cases he : S = ∅
    · subst S
      have hnt : (H.card:ℝ) + n*τ ≤ T := by
        have hle : H.card ≤ L := by omega
        exact (add_le_add_left (Nat.cast_le.mpr hle) _).trans hT'
      apply (mul_le_mul_iff_right₀ (show 0 < (j:ℝ)+1 by positivity)).mp
      refine le_trans ?_ (level_free h.nonneg ha j)
      rw [cost,mul_left_comm]
      rw [show (j:ℝ)+1 = ‖(j:ℂ)+1‖ by rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)],← norm_mul,hx.step]
      exact hc.free h hA (fun _ => hx.fresh j _) hy (by omega) hnt
    · obtain ⟨x,hx'⟩ := nonempty_iff_ne_empty.mpr he
      refine (marked H S hl x hx').trans (mul_le_of_le_one_left hA' ?_)
      exact (mul_le_mul_of_nonneg_left (factor_le hc.rows h.order x) h.radius_pos.le).trans
        h.radius_le

end Prices

end

end SteinerMaxima
