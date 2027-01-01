module

public import SpectralFactors.Closeout.Totals
public import SpectralFactors.Closeout.Slots

@[expose] public section

/-! Signed integer quotas and the room available for a direct transition. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}
    {W : I × Bool → Edges V} {s t : I × Bool}

def quota (f : Zero.Frame G R d) (B : I → V → Bool) (U P : I → Edges V) (s : I × Bool) :=
  ((start f B P s).card:ℤ) + delta f B U P s

def cap (R d : ℕ) := tiny R 32 * per R d

def ceiling (R d : ℕ) := weight R * per R d

lemma quota_sum (h : Input f B U P) : ∑ s, quota f B U P s = ((pool f).card:ℤ) := by
  unfold quota
  rw [sum_add_distrib,delta_sum h,add_zero,← Nat.cast_sum,(start_valid h).size]

lemma quota_close (h : Input f B U P) (s : I × Bool) :
    3*|(quota f B U P s:ℝ) - (start f B P s).card| ≤ budget R d (Fintype.card V) := by
  rw [quota,Int.cast_add,Int.cast_natCast,add_sub_cancel_left]
  apply (mul_le_mul_of_nonneg_left (delta_bound h s) (by norm_num : (0:ℝ) ≤ 3)).trans
  unfold budget
  have hh := f.scale.absorb (by norm_num : (12:ℝ) ≤ 1000000) (by decide : 52 < 60)
  convert mul_le_mul_of_nonneg_right hh
    (mul_nonneg (Nat.cast_nonneg (Fintype.card V)) f.scale.per_pos.le) using 1
  ring

lemma supply (h : Input f B U P) : Transfer.Supply (pool f) (start f B P) (slots f B)
    (budget R d (Fintype.card V)) (cap R d) (ceiling R d) := by
  refine ⟨pool_simple f,start_valid h,?_,?_,Draw.row_fit f.scale (by decide),?_⟩
  · intro s x
    exact (Draw.real_card (deg_mono (inter_subset_right : start f B P s ⊆ P s.1) x)).trans
      (h.degree s.1 x)
  · exact mul_nonneg (f.scale.tiny_pos _).le
      (mul_nonneg (Nat.cast_nonneg _) f.scale.per_pos.le)
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg R) _) f.scale.per_pos.le

lemma link_price (z : Large R d) {n : ℕ} (hn : 0 < n) :
    budget R d n + (8*budget R d n / cap R d)*ceiling R d <
      tiny R 8*((n:ℝ)*per R d) := by
  let N := (n:ℝ)*per R d
  have hp := z.per_pos
  have hx := z.pos
  have hN : 0 < N := mul_pos (by exact_mod_cast hn) hp
  have h₁ : (tiny R 52*N / cap R d)*ceiling R d ≤ tiny R 16*N := by
    exact le_of_eq (by unfold tiny cap ceiling weight tiny; field_simp)
  have he := Draw.price z (by decide : 8 < 52) (by decide : 8 < 16) hN h₁
  exact he.trans_le (half_le_self (mul_pos (z.tiny_pos _) hN).le)

lemma rich [Nonempty V] (h : Input f B U P) (hs : s.1 ≠ t.1) :
    Transfer.Rich (start f B P) (slots f B) (budget R d (Fintype.card V))
      (cap R d) (ceiling R d) s t := by
  refine ⟨fun he => hs (congrArg Prod.fst he),?_⟩
  rw [start,inter_right_comm]
  exact (link_price f.scale Fintype.card_pos).trans_le (h.bridges _ _ hs s.2 t.2)
end

end SpectralFactors.Closeout
