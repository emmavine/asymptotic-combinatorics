module

public import PerfectCovers.Holes.Statement

@[expose] public section

/-! A finite reduction to the weighted estimate for one missing letter in each block. -/

namespace PerfectCovers.Holes

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {m : ℕ}

def scale (m d : ℕ) : ℝ := 1 + 3 * (d : ℝ) / m

/-- Line deficits for each of the three possible pairs of coordinates. -/
def xy (w : Array3 m) (i j : Fin m) : ℝ := 1 - ∑ k, w i j k
def xz (w : Array3 m) (i k : Fin m) : ℝ := 1 - ∑ j, w i j k
def yz (w : Array3 m) (j k : Fin m) : ℝ := 1 - ∑ i, w i j k

/-- Every line loses nonnegative mass and every plane loses at most d
units relative to a plane of a polystochastic array of the new order. -/
structure Deficits (w : Array3 m) (d : ℕ) : Prop where
  nonneg : ∀ i j k, 0 ≤ w i j k
  xy_nonneg : ∀ i j, 0 ≤ xy w i j
  xz_nonneg : ∀ i k, 0 ≤ xz w i k
  yz_nonneg : ∀ j k, 0 ≤ yz w j k
  x_le : ∀ i, ∑ j, xy w i j ≤ d
  y_le : ∀ j, ∑ i, xy w i j ≤ d
  z_le : ∀ k, ∑ i, xz w i k ≤ d

def goodDiagonals (w : Array3 m) (R : ℝ) (k : ℕ) : Finset (Finset (Entry m)) :=
  (diagonals m k).filter fun S => ∀ t ∈ S, 1 ≤ R * w t.1 t.2.1 t.2.2

def Compress : Prop :=
  ∀ n d : ℕ, d < n → ∀ L : Square n, IsLatin L →
    ∀ D : Fin 3 → Finset (Fin n), (∀ i, (D i).card = d) →
      ∃ w : Array3 (n-d), Deficits w d ∧
        latinHoles L D (n-d) ≤ (goodDiagonals w 1 (n-d)).card

def Complete : Prop :=
  ∀ m d : ℕ, 0 < m → ∀ w : Array3 m, Deficits w d →
    ∃ W : Array3 m, Polystochastic W ∧ ∀ i j k, w i j k ≤ scale m d * W i j k

def Delete : Prop :=
  ∀ m : ℕ, 0 < m → ∀ w W : Array3 m, Polystochastic W → ∀ R : ℝ, 1 ≤ R →
    (∀ i j k, w i j k ≤ R * W i j k) →
      (m : ℝ) * (goodDiagonals w 1 m).card ≤ R^m * permanent W (m-1)

def WeightedNear : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M, ∀ W : Array3 m, Polystochastic W →
    permanent W (m-1) ≤ A * (m:ℝ)^2 * latinFactor m m

def Normalize : Prop :=
  ∀ A : ℝ, 0 < A → ∀ b m d : ℕ, 0 < m → d ≤ b → ∀ H : ℝ,
    (m:ℝ) * H ≤ scale m d ^ m * (A * (m:ℝ)^2 * latinFactor m m) →
      H ≤ (A * Real.exp (4*b)) * (↑(m+d) : ℝ) * (m.factorial : ℝ)^2 / (↑(m+d):ℝ)^m

def RemoveSet : Prop :=
  ∀ n : ℕ, ∀ L : Square n, ∀ S : Finset (Cell n), Compatible L S →
    ∃ D : Fin 3 → Finset (Fin n), (∀ i, (D i).card = S.card) ∧
      throughSet L S ≤ latinHoles L D (n-S.card)

def CompareSet : Prop :=
  ∀ C : ℝ, 0 < C → ∀ b n r : ℕ, 2*b+1 ≤ n → r ≤ b →
    C * n * ((n-r).factorial : ℝ)^2 / (n:ℝ)^(n-r) ≤
      (C * 4^b * Real.exp (1/2)) / (n:ℝ)^r * latinTop n

theorem scale_ge_one (m d : ℕ) : 1 ≤ scale m d :=
  le_add_of_nonneg_right (by positivity)

theorem of_steps (hc : Compress) (hw : Complete) (hd : Delete)
    (hp : WeightedNear) (hs : Normalize) : LatinHoleBounds := by
  intro b
  obtain ⟨A,hA,M,hM,hP⟩ := hp
  refine ⟨A * Real.exp (4*b), by positivity, M+b, by omega, ?_⟩
  intro n hn d hdb L hL D hD
  have hm : 0 < n-d := by omega
  obtain ⟨w,hw',hl⟩ := hc n d (by omega) L hL D hD
  obtain ⟨W,hW,hdom⟩ := hw (n-d) d hm w hw'
  have hg := hd (n-d) hm w W hW _ (scale_ge_one _ _) hdom
  have h := hP (n-d) (by omega) W hW
  have hR : 0 < scale (n-d) d := zero_lt_one.trans_le (scale_ge_one _ _)
  have he := hs A hA b (n-d) d hm hdb (latinHoles L D (n-d))
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)).trans
      (hg.trans (mul_le_mul_of_nonneg_left h (by positivity))))
  rwa [Nat.sub_add_cancel (show d ≤ n by omega)] at he

theorem of_sets (hh : LatinHoleBounds) (hr : RemoveSet) (hf : CompareSet) :
    PrescribedCells := by
  intro b
  obtain ⟨C,hC,N,hN,hB⟩ := hh b
  refine ⟨C * 4^b * Real.exp (1/2), by positivity, max N (2*b+1), by omega, ?_⟩
  intro n hn L hL S hS hs
  obtain ⟨D,hD,ht⟩ := hr n L S hs
  exact (Nat.cast_le.mpr ht).trans ((hB n (by omega) _ hS L hL D hD).trans
    (hf C hC b n _ (by omega) hS))

end

end PerfectCovers.Holes
