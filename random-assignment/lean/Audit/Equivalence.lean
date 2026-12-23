module

public import Audit.Sanity

/-!
# The statements of `Audit/Statement.lean`, proved from the library

The definitions are those of the library (`RandomAssignment/Statement.lean`), copied. The uniform limit and the formula
for the complete graph are theorems of the library; the other two statements are consequences.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace AssignmentStatement

/-- The uniform limit. -/
theorem uniformLimit : UniformLimit :=
  RandomAssignment.theorem_one

/-- The exact expectation for the complete bipartite graph. -/
theorem completeGraphFormula : CompleteGraphFormula :=
  RandomAssignment.expected_minCost_completeGraph

/-- The uniform limit for the expected value. -/
theorem uniform_expectation :
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n → IsRegular d E →
      |∫ w, (d : ℝ) / n * minCost E w ∂costLaw n - Real.pi ^ 2 / 6| ≤ ε := by
  intro ε hε
  obtain ⟨d₀, c, -, h⟩ := uniformLimit 1 le_rfl ENNReal.one_ne_top ε hε
  refine ⟨d₀, fun n d E hd hdn hE => ?_⟩
  have h1 := (h n d E hd hdn hE).1
  have hi : Integrable (err d E) (costLaw n) :=
    memLp_one_iff_integrable.1 (memLp_err d E 1 ENNReal.one_ne_top)
  have he : ∫ w, err d E w ∂costLaw n = ∫ w, (d : ℝ) / n * minCost E w ∂costLaw n - Real.pi ^ 2 / 6 := by
    unfold err
    rw [integral_sub ((integrable_minCost E).const_mul _) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  rw [← he, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hε.le h1

/-- Conjecture 1 of Frieze and Johansson. -/
theorem conjectureOne : ConjectureOne := by
  intro n d E hd hdn hE
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d₀, h⟩ := uniform_expectation (ε / 2) (by linarith)
  obtain ⟨m₀, hm⟩ := eventually_atTop.1 (hd.eventually_ge_atTop d₀)
  refine ⟨m₀, fun m hmm => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (h (n m) (d m) (E m) (hm m hmm) (hdn m) (hE m)) (by linarith)

/-! ## The ring of blocks -/

/-- Adjacency in the ring, in the coordinates (block, vertex in the block). -/
def RingAdj {k d : ℕ} (a b : Fin k × Fin d) : Prop :=
  (b.1 : ℕ) = if (a.2 : ℕ) = 0 ∧ (b.2 : ℕ) = 0 then ((a.1 : ℕ) + 1) % k else (a.1 : ℕ)

instance {k d : ℕ} (a b : Fin k × Fin d) : Decidable (RingAdj a b) := by unfold RingAdj; infer_instance

lemma mem_ring {k d : ℕ} (i j : Fin (k * d)) :
    (i, j) ∈ ring k d ↔ RingAdj (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := by
  unfold ring RingAdj
  simp only [mem_filter, mem_univ, true_and]

/-- The right neighbours of the left vertex `a`. -/
def rightNbr {k d : ℕ} (a : Fin k × Fin d) (s : Fin d) : Fin k × Fin d :=
  (if (a.2 : ℕ) = 0 ∧ (s : ℕ) = 0 then ⟨((a.1 : ℕ) + 1) % k, Nat.mod_lt _ a.1.pos⟩ else a.1, s)

/-- The left neighbours of the right vertex `b`. -/
def leftNbr {k d : ℕ} (b : Fin k × Fin d) (r : Fin d) : Fin k × Fin d :=
  (if (r : ℕ) = 0 ∧ (b.2 : ℕ) = 0 then ⟨((b.1 : ℕ) + (k - 1)) % k, Nat.mod_lt _ b.1.pos⟩ else b.1, r)

lemma ringAdj_iff_right {k d : ℕ} (a b : Fin k × Fin d) : RingAdj a b ↔ rightNbr a b.2 = b := by
  unfold RingAdj rightNbr
  rw [Prod.ext_iff]
  split_ifs <;> simp [Fin.ext_iff, eq_comm]

lemma succ_pred_mod {k x : ℕ} (hx : x < k) : ((x + 1) % k + (k - 1)) % k = x := by
  rw [Nat.mod_add_mod, show x + 1 + (k - 1) = x + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

lemma pred_succ_mod {k x : ℕ} (hx : x < k) : ((x + (k - 1)) % k + 1) % k = x := by
  rw [Nat.mod_add_mod, show x + (k - 1) + 1 = x + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

lemma ringAdj_iff_left {k d : ℕ} (a b : Fin k × Fin d) : RingAdj a b ↔ leftNbr b a.2 = a := by
  unfold RingAdj leftNbr
  rw [Prod.ext_iff]
  split_ifs with h
  · simp only [Fin.ext_iff, and_true]
    constructor
    · intro e; rw [e]; exact succ_pred_mod a.1.isLt
    · intro e; rw [← e]; exact (pred_succ_mod b.1.isLt).symm
  · simp [Fin.ext_iff, eq_comm]

lemma card_ring_nbr {k d : ℕ} (P : Fin (k * d) → Prop) [DecidablePred P] (f : Fin d → Fin k × Fin d)
    (hf : ∀ s, (f s).2 = s) (hP : ∀ j, P j ↔ f (finProdFinEquiv.symm j).2 = finProdFinEquiv.symm j) :
    #{j | P j} = d := by
  have h : ({j | P j} : Finset (Fin (k * d))) = univ.image fun s => finProdFinEquiv (f s) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image, hP]
    constructor
    · intro e
      exact ⟨_, by rw [e, Equiv.apply_symm_apply]⟩
    · rintro ⟨s, rfl⟩
      rw [Equiv.symm_apply_apply, hf]
  rw [h, card_image_of_injective, card_univ, Fintype.card_fin]
  intro s t e
  have := congrArg Prod.snd (finProdFinEquiv.injective e)
  rwa [hf, hf] at this

/-- The ring is `d`-regular. -/
theorem isRegular_ring (k d : ℕ) : IsRegular d (ring k d) := by
  constructor
  · intro i
    exact card_ring_nbr _ (rightNbr (finProdFinEquiv.symm i)) (fun _ => rfl) fun j =>
      (mem_ring i j).trans (ringAdj_iff_right _ _)
  · intro j
    exact card_ring_nbr _ (leftNbr (finProdFinEquiv.symm j)) (fun _ => rfl) fun i =>
      (mem_ring i j).trans (ringAdj_iff_left _ _)

/-- The ring of blocks. -/
theorem ringExample : RingExample := by
  refine ⟨isRegular_ring, fun ε hε => ?_⟩
  obtain ⟨d₀, h⟩ := uniform_expectation ε hε
  refine ⟨d₀, fun k d hk hd => ?_⟩
  exact h (k * d) d (ring k d) hd (Nat.le_mul_of_pos_left d hk) (isRegular_ring k d)

end AssignmentStatement
