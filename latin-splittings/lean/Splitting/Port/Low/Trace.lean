module

/- Adapted from ProperPlex/Low/Trace.lean of the library ProperPlex. -/

public import Splitting.Port.Low.Test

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

theorem weighted_trace {T : Finset E} {c : E × Fin m → ℝ} {d : E → Fin m → ℝ}
    {s t : ℝ} (ht : 0 ≤ t)
    (hc : ∑ e ∈ T, ∑ i, |c (e,i)| ≤ s)
    (hd : ∀ e ∈ T, ∀ i, |d e i| ≤ t) :
    |∑ e ∈ T, ∑ i, c (e,i) * d e i| ≤ s*t := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc ht)
  rw [sum_mul]
  refine sum_le_sum fun e he => (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd e he i) (abs_nonneg _)

theorem principal_trace (hs : Scale n r) (ha : 0 < α) (hg : Geometry A n ρ q w)
    (hh : Splitting.Sizes α ρ ok k) {c : E × Fin m → ℝ}
    (hc : ∀ i, |∑ e, c (e,i)| ≤ 1 / (r : ℝ)) :
    |∑ e, ∑ i, c (e,i) * comparison ρ k i| ≤ (m : ℝ) * (9/α) / r := by
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun _ => 1 / (r : ℝ) * (9/α)) ?_).trans_eq
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · intro i _
    rw [← sum_mul,abs_mul]
    exact mul_le_mul (hc i) ((comparison_bound hg hs.n_pos ha hh i).trans
      (div_le_self (by positivity) (by exact_mod_cast hs.n_pos)))
      (abs_nonneg _) (by positivity)

def traceC (m : ℕ) (α : ℝ) :=
  (m : ℝ) * (48 * pointC α + 9/α) + m * diagonalC m α + m * (9/α)

theorem trace_bound (hs : Scale n r) (ha : 0 < α) (hu : α ≤ 1) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hV : Fintype.card V ≤ 3*n)
    (hh : Splitting.Sizes α ρ ok k) (hl : Law A n r ρ α k b (active A X) G p)
    (U : Directions b A q w (active A X) p) {c : E × Fin m → ℝ}
    (hsq : ∑ j, c j ^ 2 ≤ (r : ℝ)^4)
    (hcol : ∀ i, |∑ e, c (e,i)| ≤ 1 / (r : ℝ)) :
    |∑ e, ∑ i, c (e,i) * U.sigma e i e i| ≤ traceC m α / r := by
  let d e i := U.sigma e i e i - comparison ρ k i
  have hn : 0 < (n : ℝ) := by exact_mod_cast hs.n_pos
  have hr : 0 < (r : ℝ) := by exact_mod_cast hs.r_pos
  have hd := diagonalC_nonneg m ha
  have hx := pointC_pos ha
  have h1 : |∑ e ∈ G, ∑ i, c (e,i) * d e i| ≤ (m : ℝ) * diagonalC m α / r := by
    have hz := size_all hg hsq
    rw [Fintype.sum_prod_type] at hz
    have hi := sum_le_sum_of_subset_of_nonneg (subset_univ G)
      (f := fun e => ∑ i, |c (e,i)|) (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    apply (weighted_trace (d := d) (c := c) (by positivity : 0 ≤ diagonalC m α /
      (n * (r : ℝ)^3)) (hi.trans hz) (fun _ he => U.diagonal hg hs hc hV ha hh hl he)).trans_eq
    field_simp
  have h2 : |∑ e ∈ univ \ G, ∑ i, c (e,i) * d e i| ≤ (m : ℝ) * (48*pointC α + 9/α) / r := by
    have hz : ∀ e ∈ univ \ G, ∀ i, |d e i| ≤ (48 * pointC α + 9/α)/n := by
      intro e _ i
      apply (abs_sub _ _).trans
      rw [add_div]
      exact add_le_add (U.entry hg hs hc ha hu hl _ _ _ _) (comparison_bound hg hs.n_pos ha hh i)
    apply (weighted_trace (c := c) (by positivity) (size_bad hs hc.loss hsq) hz).trans_eq
    field_simp
  have h3 := principal_trace hs ha hg hh hcol
  have eq : (∑ e, ∑ i, c (e,i) * U.sigma e i e i) =
      (∑ e ∈ univ \ G, ∑ i, c (e,i) * d e i) + (∑ e ∈ G, ∑ i, c (e,i) * d e i) +
      (∑ e, ∑ i, c (e,i) * comparison ρ k i) := by
    rw [sum_sdiff (subset_univ G),← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp [d,mul_sub]
  rw [eq,traceC,add_div,add_div]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h1)) h3)

end

end ProperPlex.Central
