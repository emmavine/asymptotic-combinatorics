module

public import SpectralFactors.Scale.Variance
public import SpectralFactors.Labels.Concentration

@[expose] public section

/-! Accuracy of independent assignments on stars and arbitrary sets. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels

namespace Draw

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {d R : ℕ} {u N m K : ℝ} {C Q E : I → Edges V}

def noise (R : ℕ) := tiny R 420

lemma small_noise (z : Large R d) : noise R ≤ Scale.error R := z.decrease (by decide)

lemma noise_split (z : Large R d) (N : ℝ) :
    noise R * N = tiny R 100 * (N / rows R) := by
  have := z.pos
  rw [rows_cast]
  unfold noise tiny
  field_simp

lemma positive (z : Large R d) (hn : small R ≤ N) : 0 < noise R*N :=
  mul_pos (z.tiny_pos _) (z.small_pos.trans_le hn)

lemma clock_bound (z : Large R d) (hn : small R ≤ N) : 16*time d ≤ noise R^2*N := by
  refine le_trans (mul_le_mul_of_nonneg_left z.clock (by norm_num : (0:ℝ) ≤ 16))
    (le_trans ?_ (mul_le_mul_of_nonneg_left hn (sq_nonneg _)))
  unfold noise tiny small
  rw [div_pow,one_pow,one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos (pow_pos z.pos _) _)]
  convert z.scale (c:=16) (i:=841) (j:=4000) (by norm_num) (by decide) using 1
  ring

lemma supp_bound (z : Large R d) : 64 ≤ noise R^2*base d^10 := by
  have hh : (d:ℝ) ≤ base d ^ 10 := (le_base d).trans (le_self_pow₀ (base_one d) (by decide))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  unfold noise tiny
  rw [div_pow,one_pow,one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos (pow_pos z.pos _) _),
    ← pow_mul]
  exact z.fit (by norm_num) (by decide)

lemma total_bound (z : Large R d) (hn : small R ≤ N) (hu : 0 ≤ u) (hle : u ≤ N) :
    4*(time d + u/base d^10)*u ≤ (noise R*N)^2 := by
  have h₀ : 0 ≤ N := hu.trans hle
  have h₁ := clock_bound z hn
  have h₂ := supp_bound z
  have hb := base_pos d
  have ht : 0 < time d := lt_of_lt_of_le zero_lt_one (time_ge z.large)
  have hh := Spread.split_clock (U:=1) (F:=1) h₀ (show 0 ≤ noise R from (z.tiny_pos _).le)
    (by simpa using h₁) (by simpa using h₂)
  apply le_trans _ hh
  simp only [one_pow,mul_one,Spread.clock]
  have hs : u / base d^10 ≤ 4*N / base d^10 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact mul_le_mul (by linarith [show 0 ≤ u / base d^10 by positivity]) hle hu (by positivity)

lemma local_bound (z : Large R d) : 4*time d*d ≤ (noise R*d)^2 := by
  have hh := mul_le_mul_of_nonneg_right (clock_bound z z.small_degree) z.dpos.le
  linarith only [hh,sq_nonneg (noise R*d)]

theorem degrees (T : Table G I) (z : Large R d) (hg : Simple G)
    (hd : ∀ x, deg G x ≤ d) (hh : H ⊆ G) (i : I) :
    Guard T.law d 1 (fun ω => ∀ x,
      |(deg (H ∩ T.part ω i) x : ℝ) - ∑ e ∈ starAt H x, T.p e i| ≤ noise R*d) :=
  T.degrees z.large hg hd hh i (positive z z.small_degree) (local_bound z)

theorem count (T : Table G I) (z : Large R d) (hh : H ⊆ G)
    (hn : small R ≤ N) (hle : (H.card:ℝ) ≤ N) (i : I) :
    Guard T.law d 1 (fun ω =>
      |((H ∩ T.part ω i).card : ℝ) - ∑ e ∈ H, T.p e i| ≤ noise R*N) :=
  T.count z.large hh i (positive z hn) (total_bound z hn (Nat.cast_nonneg _) hle)

lemma pay (z : Large R d) : 2 ≤ base d ^ 30 := by
  have hb : (d:ℝ) ≤ base d ^ 30 := (le_base d).trans (le_self_pow₀ (base_one d) (by decide))
  simpa only [pow_zero,mul_one] using (z.fit (c:=2) (i:=0) (by norm_num) (by decide)).trans hb

end Draw

end

end SpectralFactors
