module

public import BlockLaws.High.Statement
public import BlockLaws.Model.Condition

@[expose] public section

/-!
# Large-frequency decay with exact margins

The constants are uniform in the dimensions and in the phase offset.
Neither of the first two exact colour laws is truncated.
-/

namespace BlockLaws.Outer

open Real

noncomputable section

def Decay : Prop :=
  ∀ L δ C : ℝ, 1 ≤ L → 0 < δ → 1 ≤ C →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ {D i j : ℕ} (A : Array3 n D) (s : Sizes i) (t : Sizes j)
        (T : Pair D i j → ℝ) (b : ℝ),
        Bounded A L → Generates A L δ → Valid n s → Valid n t →
        (∀ e, |T e| ≤ π) →
        (∃ e, 1 / (4 * C * sqrt n * scale n ^ 7) < |T e|) →
        avg (uniform n s) (fun X => avg (uniform n t) (fun Y =>
          exp (-High.loss A T b X Y / (4 * (scale n ^ 4)^2)))) ≤
            exp (-(c * scale n ^ 14))

end
end BlockLaws.Outer
