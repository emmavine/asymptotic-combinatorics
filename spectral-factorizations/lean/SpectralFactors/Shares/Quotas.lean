module

public import SpectralFactors.Shares.Rates

@[expose] public section

/-! Internal quotas on the two sides, including mixed sizes. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real Budget Scale

namespace Shares

variable {R d r r₀ A B a m k : ℕ} {c : ℝ}

structure Quota (R : ℕ) (c : ℝ) (m k : ℕ) : Prop where
  little : (m:ℝ) < small R → k = 0
  big : small R ≤ m → |(k:ℝ) - c*m| ≤ Scale.error R*m

lemma error_unit (z : Large R d) : Scale.error R ≤ Scale.unit R := by
  simpa [Scale.error,Scale.unit,tiny] using z.decrease (by decide : 1 ≤ 122)

lemma Quota.le (p : Plan R d r r₀ c) (h : Quota R c m k) : k ≤ m := by
  rcases lt_or_ge (m:ℝ) (small R) with hs|hs
  · rw [h.little hs]; exact Nat.zero_le _
  have hu := (abs_le.mp (h.big hs)).2
  have he := (error_unit p.scale).trans p.low
  have hv : c + Scale.error R ≤ 1 := by linarith only [p.cap,he]
  have hh : (k:ℝ) ≤ m := by
    linarith only [hu,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  exact_mod_cast hh

lemma balance_floor (p : Plan R d r r₀ c) (B : ℕ) (hb : small R ≤ B) :
    |(⌊c*B⌋₊:ℝ)-c*B| ≤ 1 := by
  have hh := Nat.floor_le (mul_nonneg p.pos.le (Nat.cast_nonneg B))
  have hu := Nat.lt_floor_add_one (c*B)
  rw [abs_le]
  constructor <;> linarith

lemma shift (p : Plan R d r r₀ c) (h : A = B+a*d) (j : ℕ) :
    ((j+a*r₀ : ℕ):ℝ)-c*A = (j:ℝ)-c*B := by
  rw [h,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,p.fraction]
  ring

theorem quotas (p : Plan R d r r₀ c) (h : A = B+a*d) :
    ∃ j, Quota R c B j ∧ Quota R c A (j+a*r₀) := by
  have z := p.scale
  have hle : (B:ℝ) ≤ A := Nat.cast_le.mpr (by omega)
  rcases le_or_gt (small R) (B:ℝ) with hb|hb
  · refine ⟨⌊c*B⌋₊,⟨fun h => (h.not_ge hb).elim,
      fun _ => (balance_floor p B hb).trans (large_precision z hb)⟩,?_,?_⟩
    · exact fun h => (h.not_ge (hb.trans hle)).elim
    · intro ha
      rw [shift p h]
      exact (balance_floor p B hb).trans (large_precision z ha)
  · refine ⟨0,⟨fun _ => rfl,fun hh => (hb.not_ge hh).elim⟩,?_,?_⟩
    · intro ha
      by_cases hh : a = 0
      · simp [hh]
      have h₁ : d ≤ A := (Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hh)).trans (by omega)
      have hd : (d:ℝ) ≤ A := by exact_mod_cast h₁
      linarith only [small_gap z,hd,ha,z.dpos]
    · intro ha
      have hh : a ≠ 0 := by
        intro he
        have h' : A = B := by simpa [he] using h
        rw [h'] at ha
        exact hb.not_ge ha
      have h₁ : d ≤ A := (Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hh)).trans (by omega)
      have hd : (d:ℝ) ≤ A := by exact_mod_cast h₁
      rw [shift p h,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg
        (mul_nonneg p.pos.le (Nat.cast_nonneg _))]
      exact (mul_le_of_le_one_left (Nat.cast_nonneg _) p.one).trans
        (hb.le.trans ((small_error z).trans (mul_le_mul_of_nonneg_left hd (z.tiny_pos _).le)))

end Shares

end

end SpectralFactors
