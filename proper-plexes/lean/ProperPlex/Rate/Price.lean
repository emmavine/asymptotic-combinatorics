module

public import ProperPlex.Rate.Statement
public import ProperPlex.Uniform.Main

@[expose] public section

namespace ProperPlex.Rate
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

open Central Colors

def constant (α : ℝ) (m : ℕ) := 10000 * ((m : ℝ)+1) / α

def perCell (α : ℝ) (m r : ℕ) := constant α m / (r : ℝ)^3

theorem constant_pos (ha : 0 < α) (m : ℕ) : 0 < constant α m := by
  unfold constant
  positivity

theorem cell_pos (ha : 0 < α) (m : ℕ) (hr : 0 < r) : 0 < perCell α m r :=
  div_pos (constant_pos ha _) (by positivity)

theorem constant_id (ha : 0 < α) (m : ℕ) :
    α * constant α m = 10000 * ((m : ℝ)+1) := by
  unfold constant
  field_simp

theorem single_price (ha : 0 < α) (hs : Scale n r) (hk : PartSizes α ρ ok k)
    (hρ : 0 < ρ) (hp : Law A n r ρ α k b D G p) (e : E) (i : Fin m) :
    p e i ≤ ((k i : ℝ) / ρ) * Real.exp (price α (perCell α m r) G e) := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast hs.r_pos
  have hη := cell_pos ha m hs.r_pos
  have hi := share_ge hk hρ i
  have hpos := ha.trans_le hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hpos.le)
  by_cases he : e ∈ G
  · simp only [price,mem_sdiff,he,not_true_eq_false,and_false,if_false,add_zero]
    have hu : 100 * m / (r : ℝ)^3 ≤ α * perCell α m r / 2 := by
      rw [perCell,← mul_div_assoc,constant_id ha]
      field_simp
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    linarith only [(abs_le.mp (hp.typical e he i)).2,hu,mul_le_mul_of_nonneg_right hi hη.le]
  · simp only [price,mem_sdiff,mem_univ,he,not_false_eq_true,and_self,if_true]
    apply (hp.le_one _ _).trans
    have hu : (1 : ℝ) ≤ ((k i : ℝ)/ρ) * (1 / α) := by
      rw [← mul_div_assoc,mul_one]
      exact (le_div_iff₀ ha).mpr (by simpa using hi)
    linarith only [hu,hpos,mul_pos hpos hη]

theorem few_bad (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) : (univ \ G).card * r^3 ≤ 9 * Fintype.card E := by
  calc
    _ ≤ n * r^25 * r^3 := Nat.mul_le_mul_right _ hc.loss
    _ = n * r^28 := by ring
    _ ≤ n * n := Nat.mul_le_mul_left n (hs.pow_le (by decide))
    _ ≤ _ := by simpa [sq] using hg.size_lo

theorem price_bound (ha : 0 < α) (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (m : ℕ) :
    ∑ e, price α (perCell α m r) G e ≤ perCell α m r * Fintype.card E := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast hs.r_pos
  have hb : ((univ \ G).card : ℝ) * (r : ℝ)^3 ≤ 9 * Fintype.card E := by
    exact_mod_cast few_bad hs hg hc
  have he : ((univ \ G).card : ℝ) * (1 / α) ≤
      perCell α m r * Fintype.card E / 2 := by
    rw [perCell,constant]
    field_simp
    linarith only [hb,Nat.cast_nonneg (α := ℝ) (Fintype.card E),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (Fintype.card E))]
  unfold price
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_of_subset (subset_univ _),
    sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [he]

end

end ProperPlex.Rate
