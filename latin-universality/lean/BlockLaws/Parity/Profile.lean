module

public import BlockLaws.Parity.Statement

@[expose] public section

namespace BlockLaws.Parity

open Finset Matrix Comparison.Lattice

variable {n D i j k : ℕ}

noncomputable section


/-- The two weight patterns are (3,1,1,1) and twice (1,1,1,0). -/
def pattern (a b c d : Fin n) (r s : ℤ) (x : Fin n) : ℤ :=
  (if x=a then r else 0) + (if x=b then 1 else 0) +
    (if x=c then 1 else 0) + (if x=d then s else 0)

structure Distinct (a b c d : Fin n) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

theorem four (hn : 4 ≤ n) : ∃ a b c d : Fin n, Distinct a b c d := by
  refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,?_⟩
  constructor <;> simp

variable {a b c d : Fin n}

theorem pattern_nonneg (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) (x : Fin n) :
    0 ≤ pattern a b c d r s x := by
  unfold pattern
  split_ifs <;> omega

theorem Distinct.unit (h : Distinct a b c d) (r s : ℤ) : pattern a b c d r s b = 1 := by
  simp [pattern,h.ab.symm,h.bc,h.bd]

theorem pattern_sum (a b c d : Fin n) (r s : ℤ) :
    ∑ t, pattern a b c d r s t = r+1+1+s := by
  simp [pattern,sum_add_distrib]

theorem Distinct.pattern_weight (h : Distinct a b c d) (r s : ℤ) (φ : ℤ → ℝ)
    (h₀ : φ 0 = 0) :
    ∑ t, φ (pattern a b c d r s t) = φ r + φ 1 + φ 1 + φ s := by
  have hh (t : Fin n) : φ (pattern a b c d r s t) =
      (if t=a then φ r else 0) + (if t=b then φ 1 else 0) +
        (if t=c then φ 1 else 0) + (if t=d then φ s else 0) := by
    by_cases ha : t = a
    · subst t
      simp [pattern,h.ab,h.ac,h.ad]
    by_cases hb : t = b
    · subst t
      simp [pattern,ha,h.bc,h.bd]
    by_cases hc : t = c
    · subst t
      simp [pattern,ha,hb,h.cd]
    by_cases hd : t = d
    · subst t
      simp [pattern,ha,hb,hc]
    · simp [pattern,ha,hb,hc,hd,h₀]
  simp [hh,sum_add_distrib]

variable [NeZero n]

theorem first_array (h : Distinct a b c d) :
    Presented (periodic (pattern a b c d 3 1)) (fun _ => 6) standard 6 1 ∧
    gram (periodic (pattern a b c d 3 1)) = (fun _ _ => 12) := by
  refine ⟨⟨periodic (pattern a b c d 3 1),fun _ => 6,rfl,rfl,?_,?_,periodic_generates _ b (h.unit _ _)⟩,?_⟩
  · apply periodic_bounded
    have hh := h.pattern_weight 3 1 (fun z => |(z:ℝ)|) (by simp)
    norm_num at hh
    exact hh.le
  · simpa only [pattern_sum,show (3:ℤ)+1+1+1 = 6 by decide] using
      periodic_lines (pattern a b c d 3 1)
  · apply periodic_gram
    have hh := h.pattern_weight 3 1 (fun z => (z:ℝ)*z) (by simp)
    norm_num at hh
    exact hh

theorem second_array (h : Distinct a b c d) :
    Presented (periodic (fun t => 2 * pattern a b c d 1 0 t)) (fun _ => 6) even 6 1 ∧
    gram (periodic (fun t => 2 * pattern a b c d 1 0 t)) = (fun _ _ => 12) := by
  refine ⟨⟨periodic (pattern a b c d 1 0),fun _ => 3,rfl,?_,?_,?_,
    periodic_generates _ b (h.unit _ _)⟩,?_⟩
  · ext
    exact (by norm_num : (6:ℤ) = 2*3)
  · apply periodic_bounded
    have hh := h.pattern_weight 1 0 (fun z => |(z:ℝ)|) (by simp)
    norm_num at hh
    exact hh.le.trans (by norm_num)
  · simpa only [pattern_sum,show (1:ℤ)+1+1+0 = 3 by decide] using
      periodic_lines (pattern a b c d 1 0)
  · apply periodic_gram
    have hh := h.pattern_weight 1 0 (fun z => ((2*z:ℤ):ℝ)*((2*z:ℤ):ℝ)) (by simp)
    norm_num at hh ⊢
    exact hh

end
end BlockLaws.Parity
