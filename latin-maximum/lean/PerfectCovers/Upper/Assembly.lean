module

public import PerfectCovers.Statement

@[expose] public section

/-! Reduction of the two uniform upper bounds to deletion and one-step estimates. -/

namespace PerfectCovers.Upper

open NearTransversals Finset
open scoped Classical

noncomputable section

def LatinDeletion : Prop :=
  ∀ n : ℕ, ∀ L : Square n, n * count L n ≤ count L (n-1)

def SteinerDeletion : Prop :=
  ∀ n : ℕ, 3 ∣ n → ∀ E : OneBlock.System n, IsSteiner E →
    (n/3) * matchingCount E (n/3) ≤ matchingCount E (n/3-1)

def LatinTransfer : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {C x : ℝ}, 0 < C →
    |x - latinMain n (n-1)| ≤ C / Real.sqrt n * latinFactor n (n-1) →
    x ≤ (n:ℝ) * ((1 + 2*(C+1) / Real.sqrt n) * latinTop n)

def SteinerTransfer : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → 3 ∣ n → ∀ {C x : ℝ}, 0 < C →
    |x - steinerMain n (n/3-1)| ≤ C / Real.sqrt n * steinerFactor n (n/3-1) →
    x ≤ ((n/3:ℕ):ℝ) * ((1 + 2*(C+1) / Real.sqrt n) * steinerTop n)

/-- Both bounds use the same threshold as the additive estimates. -/
theorem of_steps (estimate : RefinedEstimate) (dl : LatinDeletion) (ds : SteinerDeletion)
    (tl : LatinTransfer) (ts : SteinerTransfer) : UpperBound := by
  obtain ⟨C,hC,N,hN,h⟩ := estimate
  refine ⟨2*(C+1),by positivity,N,hN,?_⟩
  intro n hn
  have hn' := hN.trans hn
  obtain ⟨hl,hs⟩ := h n hn
  constructor
  · intro L hL
    have hu := hl L hL (n-1) (by omega)
    rw [refinedRate,show 3*(n-(n-1)) = 3 by omega,if_neg (by decide : ¬4 ≤ (3:ℕ)),
      mul_one_div] at hu
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n from Nat.cast_pos.mpr hn')
    exact le_trans (by exact_mod_cast dl n L) (tl hn' hC hu)
  · intro hd E hE
    have he := Nat.mul_div_cancel' hd
    have hm : 0 < n/3 := by omega
    have hu := hs E hE (n/3-1) (by omega)
    rw [refinedRate,show n-3*(n/3-1) = 3 by omega,if_neg (by decide : ¬4 ≤ (3:ℕ)),
      mul_one_div] at hu
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((n/3:ℕ):ℝ) from Nat.cast_pos.mpr hm)
    exact le_trans (by exact_mod_cast ds n hd E hE) (ts hn' hd hC hu)

end

end PerfectCovers.Upper
