module

public import Audit.Standalone
public import RuskeySavage.Main

@[expose] public section

/-!
# The main theorem, stated with Mathlib only

`RSAudit.AsymptoticRuskeySavage` (`Audit/Standalone.lean`) is equivalent to the statement `Combined.AsymptoticRS` used in
the proof. Hence the theorem `asymptoticRuskeySavage`, without hypotheses.
-/

namespace RSAudit

theorem hypercube_eq_Q (n : ℕ) : hypercube n = RuskeySavage.Q n := by
  ext x y
  exact hypercube_adj x y

theorem asymptoticRS_iff_standalone : Combined.AsymptoticRS ↔ AsymptoticRuskeySavage := by
  have h : ∀ n, hypercube n = Combined.cube n := fun n =>
    (hypercube_eq_Q n).trans (Combined.cube_eq n).symm
  rw [Combined.asymptoticRS_iff_mathlib]
  unfold Combined.AsymptoticRSMathlib AsymptoticRuskeySavage LiesOnHamiltonianCycle
  refine exists_congr fun n0 => forall_congr' fun n => forall_congr' fun _ => ?_
  rw [h n]

/-- **Main theorem, stated with Mathlib only**: for all sufficiently large `n`, every matching of the hypercube `Q_n` is
contained in a Hamiltonian cycle. -/
theorem asymptoticRuskeySavage : AsymptoticRuskeySavage :=
  asymptoticRS_iff_standalone.1 Combined.asymptoticRS

end RSAudit
