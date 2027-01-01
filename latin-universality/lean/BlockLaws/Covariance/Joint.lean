module

public import BlockLaws.Covariance.Forms

/-!
# The block and margin parts of the raw covariance

The quadratic form of the joint matrix splits exactly. This gives
strict positivity without any assumption that both summands are nonempty.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset Matrix
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

theorem form_nonneg {S : Matrix α α ℝ} (hs : S.PosDef) (x : α → ℝ) :
    0 ≤ form S x := by
  rw [← q_eq_form]
  simpa only [Gaussian.q, star_trivial] using hs.posSemidef.dotProduct_mulVec_nonneg x

theorem form_pos {S : Matrix α α ℝ} (hs : S.PosDef) {x : α → ℝ} (hx : x ≠ 0) :
    0 < form S x := by
  rw [← q_eq_form]
  simpa only [Gaussian.q, star_trivial] using hs.dotProduct_mulVec_pos hx

theorem q_from_blocks (A : Matrix α α ℝ) (B : Matrix β β ℝ) (x : α ⊕ β → ℝ) :
    Gaussian.q (Matrix.fromBlocks A 0 0 B) x =
      form A (fun a => x (.inl a)) + form B (fun b => x (.inr b)) := by
  simp [q_eq_form, form, Fintype.sum_sum_type]

theorem from_blocks_pos {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (ha : A.PosDef) (hb : B.PosDef) : (Matrix.fromBlocks A 0 0 B).PosDef := by
  have hh : (Matrix.fromBlocks A 0 0 B).IsHermitian :=
    ha.isHermitian.fromBlocks (by simp) hb.isHermitian
  refine PosDef.of_dotProduct_mulVec_pos hh fun x hx => ?_
  rw [star_trivial]
  change 0 < Gaussian.q (Matrix.fromBlocks A 0 0 B) x
  rw [q_from_blocks]
  by_cases hu : (fun a => x (.inl a)) = 0
  · have hv : (fun b => x (.inr b)) ≠ 0 := by
      intro he
      apply hx
      funext a
      rcases a with a | b
      · exact congrFun hu a
      · exact congrFun he b
    exact add_pos_of_nonneg_of_pos (form_nonneg ha _) (form_pos hb hv)
  · exact add_pos_of_pos_of_nonneg (form_pos ha hu) (form_nonneg hb _)

variable {n D i j k : ℕ} {r : Colour k → ℝ}
  {B : Matrix (Block D i j k) (Block D i j k) ℝ}

theorem scaled_margin_q (n : ℕ) (r : Colour k → ℝ) (x : Fin k → ℝ) :
    Gaussian.q ((n : ℝ) • marginCov r) x = (n : ℝ) * form (cov r) x := by
  rw [q_eq_form]
  exact form_smul _ _ _

theorem joint_q (n : ℕ) (B : Matrix (Block D i j k) (Block D i j k) ℝ)
    (r : Colour k → ℝ) (x : Coord D i j k → ℝ) :
    Gaussian.q (joint n B r) x =
      (n : ℝ) ^ 2 * form B (fun b => x (.inl b)) +
      (n : ℝ) * form (cov r) (fun b => x (.inr b)) := by
  rw [joint, q_from_blocks]
  exact congrArg₂ (· + ·) (form_smul _ _ _) (form_smul _ _ _)

theorem joint_pos (hn : 0 < n) (hb : B.PosDef) (hr : (marginCov r).PosDef) :
    (joint n B r).PosDef :=
  from_blocks_pos (hb.smul (by positivity)) (hr.smul (by positivity))

theorem block_le_joint (hr : (marginCov r).PosDef) (n : ℕ)
    (B : Matrix (Block D i j k) (Block D i j k) ℝ) (x : Coord D i j k → ℝ) :
    (n : ℝ) ^ 2 * form B (fun b => x (.inl b)) ≤ Gaussian.q (joint n B r) x := by
  rw [joint_q]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (form_nonneg hr _))

theorem margin_le_joint (hb : B.PosDef) (n : ℕ) (r : Colour k → ℝ) (x : Coord D i j k → ℝ) :
    Gaussian.q ((n : ℝ) • marginCov r) (fun b => x (.inr b)) ≤ Gaussian.q (joint n B r) x := by
  rw [joint_q, scaled_margin_q]
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (form_nonneg hb _))

end
end BlockLaws.Covariance
