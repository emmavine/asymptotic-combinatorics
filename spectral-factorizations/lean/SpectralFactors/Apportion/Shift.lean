module

public import SpectralFactors.Apportion.Rounding

@[expose] public section

/-! Transporting right-hand quotas to a larger left side. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse Dealer 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable {C Q : I → Edges V} {q : I → ℕ}

def addOffset (q : I → ℕ) (i : I) := q i + f.a*f.r

lemma sides_diff : f.X.card = f.Y.card + Scale.rows R*(f.a*f.r) := by
  rw [f.diffF,mul_left_comm f.a]

lemma sides_le : f.Y.card ≤ f.X.card := by rw [f.diffF]; omega

lemma sum_offset (hi : Fintype.card I = Scale.rows R)
    (ht : ∑ i, q i = f.Y.card) : ∑ i, f.addOffset q i = f.X.card := by
  simp only [addOffset,sum_add_distrib,ht,sum_const,card_univ,hi,smul_eq_mul]
  exact f.sides_diff.symm

lemma offset_eq (q : I → ℕ) (i : I) :
    (f.addOffset q i:ℝ) - f.X.card/(Scale.rows R:ℝ) =
      (q i:ℝ) - f.Y.card/(Scale.rows R:ℝ) := by
  have hl : (0:ℝ) < Scale.rows R := by exact_mod_cast f.scale.rows_pos
  rw [f.sides_diff,addOffset,Nat.cast_add,Nat.cast_add,Nat.cast_mul (Scale.rows R),
    add_div,mul_div_cancel_left₀ _ hl.ne']
  ring

lemma lift_quotas (hi : Fintype.card I = Scale.rows R) (hq : Quotas R f.Y.card q) :
    Quotas R f.X.card (f.addOffset q) := by
  refine ⟨f.sum_offset hi hq.total,?_⟩
  intro i
  rw [nearsize,f.offset_eq]
  exact (hq.close i).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (real_card f.sides_le) (by positivity))
      (f.scale.tiny_pos 100).le)

lemma zero_if_small (h : (f.X.card:ℝ) < small R) : f.a = 0 := by
  by_contra hn
  have hh : Scale.rows R*f.r ≤ f.X.card := by
    rw [f.diffF]
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)).trans (by omega)
  have he : d ≤ 2*f.X.card := f.plan.available.trans (by omega)
  have hd : (d:ℝ) ≤ 2*f.X.card := by exact_mod_cast he
  linarith only [hd,h,small_gap f.scale,f.scale.dpos]

lemma mixed_room (hx : small R ≤ f.X.card) (hy : (f.Y.card:ℝ) < small R) :
    (f.Y.card:ℝ) ≤ tiny R 100*(f.X.card/(Scale.rows R:ℝ)) := by
  have z := f.scale
  have ha : 0 < f.a := by
    by_contra! h
    rw [f.diffF,Nat.eq_zero_of_le_zero h,zero_mul,add_zero] at hx
    exact hy.not_ge hx
  have hh : Scale.rows R*f.r ≤ f.X.card := by
    rw [f.diffF]
    exact (Nat.le_mul_of_pos_left _ ha).trans (by omega)
  have he : d ≤ 2*f.X.card := f.plan.available.trans (by omega)
  have hd : (d:ℝ) ≤ 2*f.X.card := by exact_mod_cast he
  apply hy.le.trans
  apply z.small_per.trans
  have hl : (0:ℝ) < Scale.rows R := by exact_mod_cast z.rows_pos
  have hc : per R d ≤ 2*(f.X.card/(Scale.rows R:ℝ)) := by
    unfold per
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hd hl.le
  apply (mul_le_mul_of_nonneg_left hc (z.tiny_pos 1000).le).trans
  rw [← mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (z.absorb (by norm_num) (by decide)) (by positivity)

lemma mixed_quotas (hi : Fintype.card I = Scale.rows R)
    (hx : small R ≤ f.X.card) (hy : (f.Y.card:ℝ) < small R)
    (ht : ∑ i, q i = f.Y.card) : Quotas R f.X.card (f.addOffset q) := by
  refine ⟨f.sum_offset hi ht,?_⟩
  intro i
  rw [nearsize,f.offset_eq]
  have hl : (1:ℝ) ≤ Scale.rows R := by exact_mod_cast f.scale.rows_pos
  have hh : q i ≤ f.Y.card := by
    rw [← ht]
    exact single_le_sum (f:=q) (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply le_trans _ (f.mixed_room hx hy)
  have hp := div_le_self (Nat.cast_nonneg f.Y.card : (0:ℝ) ≤ _) hl
  have hn := (Nat.cast_nonneg (q i) : (0:ℝ) ≤ _)
  have he : (0:ℝ) ≤ f.Y.card/(Scale.rows R:ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith only [hp,hn,he,real_card hh]

end Zero.Frame

end

end SpectralFactors
