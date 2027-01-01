module

public import BlockLaws.Comparison.Lattice.Dual
public import BlockLaws.Covariance.Gram

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset Matrix BlockLaws.Covariance

noncomputable section

variable {n D i j k M : ℕ} {A : Array3 n D} {s : Sizes i} {t : Sizes j} {u : Sizes k}
    {L δ : ℝ}

theorem cell_bound (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u) :
    ((i*j*k : ℕ) : ℝ) ≤ scale n^12 := by
  push_cast
  calc
    _ ≤ scale n^4 * scale n^4 * scale n^4 := by
      have hi := hs.dim hn
      have hj := ht.dim hn
      have hk := hu.dim hn
      gcongr
    _ = _ := by ring

def displacement (n : ℕ) (v : Output D i j k) : RBlock D i j k := fun b => (v b : ℝ) / n

def Short (M : ℕ) (v : Output D i j k) : Prop := ∀ b, |(v b : ℝ)| ≤ M

theorem delta_add (n : ℕ) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x v : Output D i j k) :
    deltaVec n l s t u (x+v) = deltaVec n l s t u x + displacement n v := by
  funext b
  simp only [deltaVec,displacement,Pi.add_apply,Int.cast_add]
  ring

theorem short_energy (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    {v : Output D i j k} (hv : Short M v) :
    energy (displacement n v) ≤ (D:ℝ) * scale n^12 * ((M:ℝ) / n)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∑ _ : Block D i j k, ((M:ℝ) / n)^2 := by
      apply sum_le_sum
      intro b _
      rw [← sq_abs,displacement,abs_div,abs_of_pos hn']
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (hv b) hn'.le) _
    _ = (D:ℝ) * ((i*j*k:ℕ):ℝ) * ((M:ℝ)/n)^2 := by
      simp [Block,Pair,Fintype.card_prod,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cell_bound hn hs ht hu) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem short_numeric (hn : 0 < n) {J : ℝ}
    (hJ : J * D * (M:ℝ)^2 ≤ scale n) :
    (scale n ^ 36)^2 * (J * (scale n ^ 4)^6 *
      ((D:ℝ)*scale n^12*((M:ℝ)/n)^2)) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ = J * D * (M:ℝ)^2 * scale n^108 / (n:ℝ)^2 := by ring
    _ ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul,← scale_full n,← pow_mul]
      calc
        _ ≤ scale n * scale n^108 :=
          mul_le_mul_of_nonneg_right hJ (pow_nonneg (scale_pos hn).le _)
        _ = scale n^109 := by ring
        _ ≤ _ := pow_le_pow_right₀ (scale_ge hn) (by decide)

theorem radius_shift (hD : 0 < D) (hn : 0 < n) (hs : Valid n s)
    (ht : Valid n t) (hu : Valid n u) (hL : 1 ≤ L) (hδ : 0 < δ)
    (hg : Generates A L δ) (hV : IsUnit (V A s t u).det)
    (hscale : 3 ≤ scale n) (hJ : markLoss D L δ * D * (M:ℝ)^2 ≤ scale n)
    (l : Mark D) (x v : Output D i j k) (hv : Short M v)
    (hx : radiusSq A l s t u x ≤ scale n^14) :
    |radiusSq A l s t u (x+v) - radiusSq A l s t u x| ≤ 1 / scale n^21 := by
  have hl := zero_lt_one.trans_le hL
  have hn' := scale_pos hn
  have hK : 0 < markLoss D L δ * (scale n^4)^6 := by unfold markLoss; positivity
  have hc : Coercive (V A s t u) (markLoss D L δ * (scale n^4)^6) :=
    block_coercive (pair_coercive (gram_coercive hn hδ hg) (hs.law hn) (ht.law hn)
      hs.2.2 ht.2.2) (hu.law hn) hu.2.2
  have he := (dual_estimate hV hc hK (displacement n v)).2
  have hb := he.trans (mul_le_mul_of_nonneg_left (short_energy hn hs ht hu hv) hK.le)
  have hy := (mul_le_mul_of_nonneg_left hb (sq_nonneg (scale n^36))).trans (short_numeric hn hJ)
  simp only [radiusSq,delta_add]
  exact dual_shift hV hc hK hscale _ _ hx hy

end
end BlockLaws.Comparison.Lattice
