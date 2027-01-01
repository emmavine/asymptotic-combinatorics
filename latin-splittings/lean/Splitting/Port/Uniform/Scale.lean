module

/- Adapted from ProperPlex/Uniform/Scale.lean of the library ProperPlex. -/

public import Splitting.Port.Cubic.Main
public import Splitting.Port.Tails.Scale
public import Splitting.Port.Colors.Families
public import Splitting.Port.Counting.Reduction

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Selection Probabilities Fourier Covariance Window Stein
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Γ : Gauges A ok}
  {U : Directions b A q w D p} {M : ℕ} [NeZero M] {L : ℝ} {a z : Domain b V M}
  {e : E} {i j : Fin m}

variable {K : ℝ}

variable {η : ℝ}

structure Large (α : ℝ) (m : ℕ) (η L : ℝ) (n r : ℕ) : Prop where
  scale : Scale n r
  nine : 9 ≤ n
  colors : colorOrder α m η ≤ r
  tails : tailOrder α m ≤ r
  ready : Ready n r L
  fine : Fine n r (modulus n)

theorem large_eventually (hL : Adequate m α L) (η : ℝ) (J : ℕ) :
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀, Large α m η L n (logLevel n) ∧ J ≤ logLevel n := by
  let R := max (max (colorOrder α m η) (tailOrder α m))
    (max (max ⌈L⌉₊ ⌈requirement L⌉₊) (max 100000000 J))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (scale_atTop R)
  refine ⟨max 9 N,le_max_left _ _,fun n hn => ?_⟩
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨hs,hr⟩ := hN n hn₂
  simp only [R,max_le_iff] at hr
  have he := growth_of_scale hs
  have hl : L ≤ (logLevel n : ℝ) := (Nat.le_ceil L).trans (by exact_mod_cast hr.2.1.1)
  have hc : requirement L ≤ (logLevel n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr.2.1.2)
  have hw : (100000000 : ℝ) ≤ logLevel n := by exact_mod_cast hr.2.2.1
  have hm : (n : ℝ)^100 ≤ modulus n := by
    unfold modulus
    push_cast
    linarith only [pow_nonneg he.n_pos.le 100]
  exact ⟨⟨hs,hn₁,hr.1.1,hr.1.2,⟨he,hL.one,hl,hc⟩,⟨he,hw,hm⟩⟩,hr.2.2.2⟩

theorem admissible_le (hk : Splitting.Sizes α ρ ok k) (hρ : 0 < ρ) (i : Fin m) : α ≤ 1 := by
  have hi : k i ≤ ρ :=
    (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hk.1
  have hu : (k i : ℝ) ≤ ρ := by exact_mod_cast hi
  exact le_of_mul_le_mul_right (((hk.2 i).1.trans hu).trans_eq (one_mul _).symm)
    (by exact_mod_cast hρ : 0 < (ρ : ℝ))

end

end ProperPlex.Central
