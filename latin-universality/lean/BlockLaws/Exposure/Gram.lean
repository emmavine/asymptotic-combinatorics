module

public import BlockLaws.Exposure.Quadratic

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {n D i j : ℕ} {p : Colour i → ℝ} {q : Colour j → ℝ}
    {A : Array3 n D} {L K H : ℝ}

def allowance (L : ℝ) : ℝ := 32768 * L^2

theorem allowance_large (hL : 1 ≤ L) : 64 * L ≤ allowance L := by
  unfold allowance
  nlinarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ L by linarith)]

theorem normalize_gram (hn : 0 < n) (hK : 0 < K) (hH : 1 ≤ H) {f z c : ℝ}
    (hf : |f-z| ≤ 16384 * (n:ℝ) * K * Real.sqrt n * H^3)
    (hz : |z-c| ≤ 32 * (n:ℝ) * K * Real.sqrt n * H) :
    |f / (n:ℝ)^2 - c / (n:ℝ)^2| ≤ 32768 * K * H^3 / Real.sqrt n := by
  have hh : H ≤ H^3 := by
    calc
      _ = H*1 := (mul_one _).symm
      _ ≤ H*H^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hH) (by linarith)
      _ = _ := by ring
  have hH' : 0 < H := by linarith
  have hb : |f-c| ≤ 32768 * (n:ℝ) * K * Real.sqrt n * H^3 := by
    have hc := hz.trans (mul_le_mul_of_nonneg_left hh (by positivity))
    have ht := abs_sub_le f z c
    linarith [show 0 ≤ (n:ℝ) * K * Real.sqrt n * H^3 by positivity]
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans_eq
  calc
    _ = 32768 * (n:ℝ)*K*(Real.sqrt n)^2*H^3 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring

def badEntry (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ) (H C : ℝ)
    (u v : Pair D i j) (X : Paint n i) (Y : Paint n j) : Prop :=
  C * H^3 / Real.sqrt n <
    |(∑ z, slice A p q X Y z u * slice A p q X Y z v) / (n : ℝ)^2 -
      pairCov A p q u v|

theorem gram_tail_given (hn : 0 < n) (hp : IsLaw p) (hq : IsLaw q)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (u v : Pair D i j) {X : Paint n i}
    (hX : typical A p q u v (L^2) H X) :
    mass (iid q) (badEntry A p q H (allowance L) u v X) ≤
      (n:ℝ) * (4 * risk H) + 2 * risk H := by
  have hL' : 0 < L := by linarith
  have hK : 0 < L^2 := by positivity
  refine le_trans (mass_mono (iid_law (Fin n) hq) ?_) (quadratic_tail hn hq hK hH
    u.2.2 v.2.2 hX.1)
  intro Y hy
  unfold badEntry at hy
  rw [gram_expansion,← gram_mean hp] at hy
  by_contra! h
  exact (not_lt.mpr (normalize_gram hn hK hH h hX.2)) hy

theorem gram_tail (hn : 0 < n) (hp : IsLaw p) (hq : IsLaw q) (hA : Bounded A L)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (u v : Pair D i j) :
    avg (iid p) (fun X => mass (iid q) (badEntry A p q H (allowance L) u v X)) ≤
      (2*(n:ℝ)^2 + 4*n + 4) * risk H := by
  have hr := risk_pos H
  have hc := conditional_failure (iid_law (Fin n) hp) (iid_law (Fin n) hq)
    (S := badEntry A p q H (allowance L) u v)
    (A := fun X => ¬ typical A p q u v (L^2) H X)
    (show 0 ≤ (n:ℝ) * (4 * risk H) + 2 * risk H by positivity)
    (fun _ hx => gram_tail_given hn hp hq hL hH u v (not_not.mp hx))
  refine hc.trans ((add_le_add_left (typical_tail hn hp hq hA hL hH u v) _).trans_eq ?_)
  ring

theorem all_gram_tail (hn : 0 < n) (hp : IsLaw p) (hq : IsLaw q) (hA : Bounded A L)
    (hL : 1 ≤ L) (hH : 1 ≤ H) :
    avg (iid p) (fun X => mass (iid q) (fun Y =>
      ∃ u v, badEntry A p q H (allowance L) u v X Y)) ≤
        ((D:ℝ)*i*j)^2 * ((2*(n:ℝ)^2 + 4*n + 4) * risk H) := by
  have hcard : (Fintype.card (Pair D i j × Pair D i j) : ℝ) = ((D:ℝ)*i*j)^2 := by
    simp [Fintype.card_prod,Pair,sq,mul_assoc]
  rw [← hcard]
  apply avg_mass_cover_uniform (iid_law (Fin n) hp) (iid_law (Fin n) hq)
    (fun w : Pair D i j × Pair D i j => badEntry A p q H (allowance L) w.1 w.2)
    _ (fun w => gram_tail hn hp hq hA hL hH w.1 w.2)
  rintro X Y ⟨u,v,h⟩
  exact ⟨(u,v),h⟩

end
end BlockLaws.Exposure
