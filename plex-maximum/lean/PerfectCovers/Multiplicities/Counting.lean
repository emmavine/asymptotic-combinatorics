module

public import PerfectCovers.Multiplicities.Fibers

@[expose] public section

/-! Cardinality estimates from the excess second moment; no case distinction on the order. -/

namespace PerfectCovers.Labelling.Multiplicity

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half
open PerfectCovers.Rigidity (vertex badCells defect)
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {d M D ε : ℝ} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Coord n → G} {p : AddChar G ℂ → Point n} {χ : AddChar G ℂ}

theorem order_le {Q N S D : ℝ} (hn : 0 < N) (hq : 0 ≤ Q) (hQ : Q ≤ 2*N)
    (hl : N ≤ S) (hu : Q*S ≤ N^2+16*Q*D^2) : Q ≤ N + 32*D^2 := by
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_right hQ (sq_nonneg D),
    mul_le_mul_of_nonneg_left hl hq,hu]

theorem support_le {Q N S s D d : ℝ} (hn : 0 < N) (hd : 0 < d) (hq : 0 ≤ Q)
    (hdq : (1/2+d)*N ≤ Q) (hQ : Q ≤ 2*N) (hl : 3*N ≤ S+2*s)
    (hu : Q*S ≤ N^2+16*Q*D^2) (hs : s ≤ Q) (hs' : s ≤ N) : N ≤ s + 16*D^2/d := by
  have he : 2*d*N*(N-s) ≤ 32*N*D^2 := by
    have h1 := mul_le_mul_of_nonneg_right hdq (sub_nonneg.mpr hs')
    have h2 := mul_le_mul_of_nonneg_left hl hq
    have h3 := mul_le_mul_of_nonneg_left hs hn.le
    have h4 := mul_le_mul_of_nonneg_right hQ (sq_nonneg D)
    linarith only [h1,h2,h3,h4,hu]
  rw [← sub_le_iff_le_add',le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hn
  linarith only [he]

theorem counting : Counting := by
  intro n G _ _ a d D hn hd hq hQ h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := Nat.cast_nonneg (α := ℝ) (Fintype.card G)
  refine ⟨order_le hn' hp hQ (second_lb a 0) (second_upper h 0),?_⟩
  intro i
  have hs : ((support a i).card:ℝ) ≤ Fintype.card G := by
    exact_mod_cast card_le_univ (support a i)
  have ht : (support a i).card ≤ n := by
    unfold support
    exact card_image_le.trans (by simp)
  exact support_le hn' hd hp hq hQ (second_support a i) (second_upper h i) hs
    (by exact_mod_cast ht)

end

end PerfectCovers.Labelling.Multiplicity
