module

public import Duplex.Gains.Scales
public import Duplex.Signs.Paint
public import NearTransversals.ScaledStationary

@[expose] public section

/-!
# From laws on triples to the library on row laws

`table μ` is the array `m² μ`. A law which satisfies `Regular` gives a `RowLaw`, and both notions of stationary point agree:
the library divides the functions by `√m` and asks for a value at most one.
-/

namespace Duplex.Gains
open Finset NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ}

def table (μ : Triple m → ℝ) : Array3 m := fun x y z => (m : ℝ) ^ 2 * μ ![x, y, z]

theorem raw_table (μ : Triple m → ℝ) (v : Box m) : raw (table μ) v = (m : ℝ) ^ 2 * μ v := by
  rw [raw, table]; congr 2; funext i; fin_cases i <;> rfl

theorem probability_table (hm : 0 < m) (μ : Triple m → ℝ) (v : Box m) : probability (table μ) v = μ v := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [probability, raw_table]; field_simp

theorem rowLaw_of_regular (hm : 0 < m) {g J : ℝ} (hJ : 1 ≤ J) (h : Regular g J μ) : RowLaw J μ where
  pos := hm
  one := hJ
  nonneg := h.nonneg
  line i y z := by
    have hm' : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have hi : i + 1 ≠ i + 2 := by revert i; decide
    have e : ∑ v : Triple m with v (i + 1) = y ∧ v (i + 2) = z, μ v = ∑ x, μ (put i x y z) := by
      rw [sum_filter, box_sum_last i, sum_eq_single y (fun y' _ hy => ?_) (by simp),
        sum_eq_single z (fun z' _ hz => ?_) (by simp)]
      · simp
      · exact sum_eq_zero fun x _ => by rw [put_second, put_third, if_neg fun h => hz h.2]
      · exact sum_eq_zero fun z' _ => sum_eq_zero fun x _ => by rw [put_second, put_third, if_neg fun h => hy h.1]
    rw [le_div_iff₀ hm', mul_comm, ← e]
    exact h.bounded _ _ hi y z

theorem prod_others (i : Fin 3) (g : Fin 3 → ℂ) : ∏ j ∈ univ.erase i, g j = g (i + 1) * g (i + 2) := by
  fin_cases i
  · rw [show (univ : Finset (Fin 3)).erase ((fun i => i) ⟨0, by decide⟩) = {1, 2} by decide, prod_pair (by decide)]; rfl
  · rw [show (univ : Finset (Fin 3)).erase ((fun i => i) ⟨1, by decide⟩) = {2, 0} by decide, prod_pair (by decide)]; rfl
  · rw [show (univ : Finset (Fin 3)).erase ((fun i => i) ⟨2, by decide⟩) = {0, 1} by decide, prod_pair (by decide)]; rfl

theorem contract_table (μ : Triple m → ℝ) (u : Vect m) (i : Fin 3) (x : Fin m) :
    contract (table μ) (fun v => u v.1 v.2) i x =
      (m : ℂ) ^ 2 * ∑ e : Triple m with e i = x, (μ e : ℂ) * ∏ j ∈ univ.erase i, u j (e j) := by
  have e : ∑ e : Triple m with e i = x, (μ e : ℂ) * ∏ j ∈ univ.erase i, u j (e j) =
      ∑ y, ∑ z, (μ (put i x y z) : ℂ) * (u (i + 1) y * u (i + 2) z) := by
    rw [sum_filter, box_sum i, sum_eq_single x (fun x' _ hx => ?_) (by simp)]
    · refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rw [if_pos (put_first ..), prod_others, put_second, put_third]
    · exact sum_eq_zero fun y _ => sum_eq_zero fun z _ => if_neg (by rw [put_first]; exact hx)
  rw [e, contract, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [wheel, raw_table]
  push_cast; ring

/-- The point of the library. -/
def point (u : Vect m) : Point m := fun v => u v.1 v.2 / (√(m : ℝ) : ℂ)

theorem scaled_point (hm : 0 < m) (u : Vect m) : scaled (point u) = fun v => u v.1 v.2 := by
  funext v
  rw [scaled, point, mul_div_cancel₀ _ (sqrt_complex_ne hm)]

/-- **Both notions of stationary point agree.** -/
theorem stationary_table (hm : 0 < m) (μ : Triple m → ℝ) (u : Vect m) (lam : ℝ) :
    NearTransversals.Stationary (table μ) (point u) lam ↔ Duplex.Stationary μ u lam ∧ lam ≤ 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs := sqrt_complex_ne hm
  have hsq := sqrt_sq_complex m
  have hu : UnitBlocks (point u) ↔ Unit u := by
    refine forall_congr' fun i => ?_
    have : ∑ x, ‖point u (i, x)‖ ^ 2 = (∑ a, ‖u i a‖ ^ 2) / m := by
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [point, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg m)]
    rw [this, div_eq_one_iff_eq hm']
  have hc : ∀ i x, form (table μ) (replaceBlock (point u) i (Pi.single x 1)) = (lam : ℂ) * conj (point u (i, x)) ↔
      (m : ℂ) * ∑ e : Triple m with e i = x, (μ e : ℂ) * ∏ j ∈ univ.erase i, u j (e j) = lam * conj (u i x) := by
    intro i x
    have h1 := contract_scale (table μ) (point u) i x
    rw [scaled_point hm, contract_table] at h1
    have h2 : contract (table μ) (point u) i x =
        (m : ℂ) * ∑ e : Triple m with e i = x, (μ e : ℂ) * ∏ j ∈ univ.erase i, u j (e j) :=
      mul_left_cancel₀ hmc (by rw [← h1]; ring)
    rw [form_coord, h2, point, map_div₀, Complex.conj_ofReal, ← mul_div_assoc, div_left_inj' hs]
  rw [NearTransversals.Stationary, Duplex.Stationary, hu]
  simp only [hc]
  tauto

/-- The sum over the words of triples for a regular law. -/
theorem triples_regular {κ η : ℝ} (hη : 0 < η) (hκ : 600 * η ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (g d : ℝ) (μ : Triple m → ℝ) (a : Coord m → ℝ), 1 ≤ d → d ≤ (m : ℝ) ^ η → Regular g d μ →
      (∀ v, 0 ≤ a v) → (∀ v, a v ≤ 2) → ∀ J j : ℕ, 1 ≤ J → J ≤ Words.cutoff κ m → j ≤ J →
        (m : ℝ) ^ j / j.factorial * ∑ f : Fin j → Box m, (∏ t, probability (table μ) (f t)) *
            ∏ v ∈ Words.ones (Words.tally f), (Words.drop a v + (m : ℝ) ^ η * √(J / m)) ≤
          Real.exp ((2 + Real.log (2 ^ 20)) * J + (m : ℝ) ^ (-κ / 8) * ∑ v, Words.drop a v) *
            ∑ l ∈ range (j / 2 + 1), (energy μ / 2) ^ l / l.factorial * ((m : ℝ) ^ (-κ / 100)) ^ (j - 2 * l) := by
  obtain ⟨m₀, hm⟩ := triples_scaled hη hκ hκ1
  refine ⟨max m₀ 1, fun m hm₀ g d μ a hd hdm hr ha ha2 J j hJ hJK hj => ?_⟩
  have h0 : 0 < m := le_of_max_le_right hm₀
  have h1 := rowLaw_of_regular h0 (hd.trans hdm)
    (⟨hr.nonneg, hr.uniform, fun i j hij a b => (hr.bounded i j hij a b).trans hdm, hr.close, hr.gap, hr.norm⟩ :
      Regular g ((m : ℝ) ^ η) μ)
  simp only [probability_table h0]
  exact hm m (le_of_max_le_left hm₀) μ a h1 ha ha2 J j hJ hJK hj

end

end Duplex.Gains
