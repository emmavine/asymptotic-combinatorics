module

public import ProperPlex.Rate.Price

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

theorem scale_cost (ha : 0 < α) (hu : α ≤ 1) (hs : Scale n r)
    (hg : Geometry A n ρ q w) (m : ℕ) :
    (400 * (m : ℝ) + 1) * n * r ≤ perCell α m r * Fintype.card E := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast hs.r_pos
  have hx : (n : ℝ) * (r : ℝ)^4 ≤ 9 * Fintype.card E := by
    exact_mod_cast (Nat.mul_le_mul_left n (hs.pow_le (by decide : 4 ≤ 1000))).trans
      (by simpa [sq] using hg.size_lo)
  have hc : (400 * (m : ℝ) + 1) * 9 ≤ constant α m := by
    apply le_trans _ (mul_le_of_le_one_left (constant_pos ha m).le hu)
    rw [constant_id ha]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  rw [perCell,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 400 * (m : ℝ) + 1)
  linarith only [he,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (Fintype.card E))]

theorem witness (ha : 0 < α) (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hk : PartSizes α ρ ok k) (hc : Common A n r X G)
    (hp : Law A n r ρ α k b (active A X) G p)
    (hm : Real.exp (-(400 * (m:ℝ) + 1) * n * r) ≤ mass A k p) :
    ProductWitness A ρ k (perCell α m r) := by
  have hρ := hg.degree_pos hs.n_pos
  have hu := admissible_le hk hρ
  refine hp.witness ⟨price α (perCell α m r) G,single_price ha hs hk hρ hp,
    price_bound ha hs hg hc m⟩ ?_
  apply le_trans _ hm
  rw [Real.exp_le_exp]
  linarith only [scale_cost ha hu hs hg m]

theorem rate_cost (ha : 0 < α) (hn : 9 ≤ n) (hg : Geometry A n ρ q w) (m : ℕ) :
    2 * perCell α m (logLevel n) * Fintype.card E ≤
    2 * constant α m * (n : ℝ)^2 / (Real.log n)^3 := by
  have hl := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : 1 < (n : ℝ))
  have hr : Real.log (n : ℝ) ≤ (logLevel n : ℝ) :=
    le_trans (by linarith : Real.log n ≤ 4 * Real.log n) (Nat.le_ceil _)
  have he : (Fintype.card E : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hg.size_hi
  have hc := constant_pos ha m
  rw [perCell,← mul_div_assoc,div_mul_eq_mul_div]
  gcongr

theorem ordered (ha : 0 < α) (h : Large α m η L n (logLevel n))
    (hg : Geometry A n ρ q w) (hk : PartSizes α ρ ok k)
    (hc : Common A n (logLevel n) X G) (hp : Law A n (logLevel n) ρ α k b (active A X) G p)
    (hm : Real.exp (-(400 * (m:ℝ) + 1) * n * (logLevel n : ℝ)) ≤ mass A k p) :
    Ordered A (2*constant α m) n ρ k := by
  have hρ := hg.degree_pos h.scale.n_pos
  have he := witness ha h.scale hg hk hc hp hm
  have hi := hk.positive ha hρ
  refine ⟨?_,partition_upper hg.three hg.reg hρ hk.1 hi⟩
  apply le_trans _ (he.lower hg.three hg.reg hρ hi)
  rw [Real.exp_le_exp,sub_mul]
  exact sub_le_sub_left (rate_cost ha h.nine hg m) _

end

end ProperPlex.Rate
