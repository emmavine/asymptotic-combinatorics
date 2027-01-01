module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.Growth

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

/-- The order threshold is independent of every partition and array. -/
theorem eventually_large (D : ℕ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hC : 1 ≤ C) (hT : 1 ≤ T)
    (ha : 0 < a) (ha' : a ≤ 1 / 16) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Large D n L K C T a := by
  let m := max (500 * ((D:ℝ) + 1) / a) (max (2 * Real.pi) (max ((D:ℝ) + 2)
    (max (2 * L + 1) (max K (max C (max 4 (8 * factor K C T)))))))
  have hm : 0 ≤ m := le_max_of_le_left (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (m ^ 160)
  refine ⟨N, by exact_mod_cast (show 0 < (N:ℝ) from (pow_nonneg hm _).trans_lt hN),?_⟩
  intro n hn
  have hn' : 0 < n := by
    have hh : 0 < (N:ℝ) := (pow_nonneg hm _).trans_lt hN
    exact (show 0 < N by exact_mod_cast hh).trans_le hn
  have hs : m ≤ scale n := scale_cut hm (hN.le.trans (by exact_mod_cast hn))
  simp only [m,max_le_iff] at hs
  obtain ⟨hg,hp,hd,hl,hk,hc,h4,hf⟩ := hs
  exact ⟨widths hK hC hT hn' hk hf,ha,ha',(div_le_iff₀' ha).mp hg,hp,hd,hl,hk,hc,h4⟩

theorem shrink_suppression {d : ℝ} (hd : c ≤ d) (ho : Suppression A s t C d) :
    Suppression A s t C c := by
  intro v b hv he
  refine (ho v b hv he).trans ?_
  rw [Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hd (by positivity))

end
end BlockLaws.Resolution
