/-
Ported from nimaanari/formalization-beyond-bethe, commit 325cda6,
file BeyondBethe/SourceBetheLower.lean (Lean v4.30.0 / Mathlib v4.30.0),
to Lean v4.36.0 / Mathlib v4.36.0.

Copyright (c) 2026 Nima Anari. Licensed under the Apache License, Version 2.0
(see ArcMarginals/VdW/LICENSE-Apache-2.0.txt or http://www.apache.org/licenses/LICENSE-2.0).
THIS FILE HAS BEEN MODIFIED from the original: it was ported to Lean v4.36.0, and
the module paths were renamed BeyondBethe.* -> ArcMarginals.VdW.*. Changes to the code
are marked with a comment "PORT:". The header was also converted to the Lean module system
(`module`, `public import`, `@[expose] public section`).
-/
module

public import ArcMarginals.VdW.ClusterCertificate
-- PORT: `import BeyondBethe.Optimizer` removed; it was only used by the
-- theorem `bethePermanent_le_permanent_of_positive`, which is not ported.

@[expose] public section

open scoped BigOperators

namespace BeyondBethe

/-!
# The lower half of the Bethe sandwich

The stable-coefficient theorem contains Gurvits's Bethe lower bound as the
special case in which every row is a singleton cluster.  This file makes that
reduction explicit.  Once the stable-coefficient theorem is closed, there is
no separate Schrijver/Gurvits interface left in the development.
-/

/-- The clustering with one named singleton cluster for each row. -/
noncomputable def singletonRowClustering (n : ℕ) : RowClustering n where
  Cluster := Fin n
  clusterFintype := inferInstance
  clusterDecidableEq := inferInstance
  size := fun _ ↦ 1
  rows := Equiv.sigmaUnique (Fin n) (fun _ ↦ Fin 1)

@[simp] theorem singletonRowClustering_size (n : ℕ)
    (i : (singletonRowClustering n).Cluster) :
    (singletonRowClustering n).size i = 1 := rfl

@[simp] theorem singletonRowClustering_rows (n : ℕ)
    (s : Σ c : (singletonRowClustering n).Cluster,
      Fin ((singletonRowClustering n).size c)) :
    (singletonRowClustering n).rows s = s.1 := by
  rfl

theorem singletonRowClustering_singletonPairs (n : ℕ) :
    IsSingletonPairClustering (singletonRowClustering n) := by
  intro i
  exact Or.inl rfl

@[simp] theorem singletonClusterRow_singletonRowClustering
    {n : ℕ} (i : Fin n) :
    singletonClusterRow (singletonRowClustering n) i rfl = i := by
  rfl

theorem paperClusterFactor_singletonRowClustering
    {n : ℕ} (hn : 2 ≤ n)
    {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : Matrix.Positive A) (hX : IsDoublyStochastic X)
    (hXpos : ∀ i j, 0 < X i j) (i : Fin n) :
    paperClusterFactor A X (singletonRowClustering n)
        (singletonRowClustering_singletonPairs n) i =
      singletonFactor A X i := by
  unfold paperClusterFactor -- PORT: was `rw [paperClusterFactor]`
  simp
  intro h -- PORT: the `else` branch is no longer discharged by simp
  exact absurd rfl h

/-- Gurvits's pointwise Bethe lower certificate, obtained from the
stable-coefficient theorem with singleton clusters. -/
theorem exp_betheObjective_le_permanent_of_stableCoefficient
    {n : ℕ} (hn : 2 ≤ n)
    (stableCoefficient : AnariOveisGharanStableCoefficient.{0})
    {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : Matrix.Positive A) (hX : IsDoublyStochastic X)
    (hXpos : ∀ i j, 0 < X i j) :
    Real.exp (betheObjective A X) ≤ Matrix.permanent A := by
  have hcert := pairedLowerCertificate_for_clustering stableCoefficient
    (singletonRowClustering n) hn hA hX hXpos
    (singletonRowClustering_singletonPairs n)
  rw [← prod_singletonFactor_eq_exp_betheObjective]
  calc
    (∏ i, singletonFactor A X i) =
        ∏ i, paperClusterFactor A X (singletonRowClustering n)
          (singletonRowClustering_singletonPairs n) i := by
            apply Finset.prod_congr rfl
            intro i _
            exact (paperClusterFactor_singletonRowClustering hn hA hX hXpos i).symm
    _ ≤ Matrix.permanent A := hcert

-- PORT: theorem `bethePermanent_le_permanent_of_positive` (upper half of the
-- source file's Bethe sandwich, needing `Optimizer`) omitted from this port.

end BeyondBethe
