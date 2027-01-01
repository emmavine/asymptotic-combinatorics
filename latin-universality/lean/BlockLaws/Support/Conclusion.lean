module

public import BlockLaws.Support.Skeleton
public import BlockLaws.Support.Box
public import BlockLaws.Support.Draw

/-!
# From a pointwise tail bound to the probability of the entire tail
-/

@[expose] public section

namespace BlockLaws.Support
noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {l : Mark D}
  {s : Sizes i} {t : Sizes j} {u : Sizes k} {L R b : ℝ}

/-- The counting argument itself works for arbitrary prescribed profiles. -/
theorem tail_bound (hL : 0 ≤ L) (ha : Bounded A L) (hb : 0 ≤ b) :
    TailBound A l s t u L R b := by
  have hc := box_card_le (Block D i j k) (mul_nonneg hL (sq_nonneg (n : ℝ)))
  rw [← mul_assoc] at hc
  exact tail_of_finite_support _ (free_mem_box ha) hc (draw_finset A s t u) hb

/-- Uniform pointwise control summed over the feasible integer support.
The threshold R is applied directly to the squared radius. -/
theorem tail_le (_hn : 0 < n) (_hs : Valid n s) (_ht : Valid n t) (_hu : Valid n u)
    (hL : 1 ≤ L) (ha : Bounded A L) (hb : 0 ≤ b)
    (hx : ∀ x, R < radiusSq A l s t u x → point A s t u x ≤ b) :
    draw n s t u (fun X Y Z => R < radiusSq A l s t u (free A X Y Z)) ≤
      (2 * L * (n : ℝ) ^ 2 + 1) ^ Fintype.card (Block D i j k) * b :=
  tail_bound (zero_le_one.trans hL) ha hb hx

end
end BlockLaws.Support
