module

public import SpectralFactors.Budget.Rules

@[expose] public section

/-! Budgets for repeated simultaneous tests. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

variable {P : FinProd} {r : ℝ}

open Budget

/-- A property certified at the cost of u units per coordinate. -/
def Guard (P : FinProd) (d : ℕ) (u : ℝ) (g : P.Outcome → Prop) : Prop :=
  Cert P (Budget.rate d) (fun _ => u * fee d) g

namespace Guard

variable {d : ℕ} {u v : ℝ} {f g : P.Outcome → Prop}

theorem imp (h : Guard P d u f) (hfg : ∀ ω, f ω → g ω) : Guard P d u g :=
  Cert.imp h hfg

theorem mono (h : Guard P d u f) (hu : u ≤ v) : Guard P d v f :=
  Cert.mono h (fun _ => mul_le_mul_of_nonneg_right hu (fee_pos _).le)

theorem both (hf : Guard P d u f) (hg : Guard P d v g) :
    Guard P d (u+v) (fun ω => f ω ∧ g ω) := by
  simpa only [Guard,add_mul] using Cert.both hf hg

theorem all {I : Type} (A : Finset I) (f : I → P.Outcome → Prop)
    (h : ∀ a ∈ A, Guard P d u (f a)) :
    Guard P d (A.card * u) (fun ω => ∀ a ∈ A, f a ω) := by
  simpa only [Guard,mul_assoc] using Cert.all A (u * fee d) f h

theorem prob (hf : Guard P d u f) (hu : u ≤ base d ^ 30) :
    exp (-(2 * Budget.rate d * Fintype.card P.ι)) ≤ P.prob f :=
  Cert.prob hf (fun _ => (mul_le_mul_of_nonneg_right hu (fee_pos _).le).trans_eq (fee_weight _))

theorem exists_pos (hf : Guard P d u f) (hu : u ≤ base d ^ 30) :
    ∃ ω, 0 < P.weight ω ∧ f ω :=
  Cert.exists_pos hf (fun _ =>
    (mul_le_mul_of_nonneg_right hu (fee_pos _).le).trans_eq (fee_weight _))

theorem cheap (hd : 1 ≤ d) {t : ℝ} (ht : time d ≤ t) :
    base d^10 * exp (-t) ≤ fee d := by
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht))
    (pow_nonneg (base_pos d).le 10)
  linarith [cost hd,fee_pos d]

theorem local_family {I : Type} (hd : 1 ≤ d) (s : Finset I) (L : I → Finset P.ι)
    (g : I → P.Outcome → Prop) {t : ℝ} (ht : time d ≤ t)
    (h : ∀ j ∈ s, Cert P (Budget.rate d)
      (fun i => if i ∈ L j then exp (-t) else 0) (g j))
    (hc : ∀ i, ((s.filter (fun j => i ∈ L j)).card : ℝ) ≤ base d ^ 10) :
    Guard P d 1 (fun ω => ∀ j ∈ s, g j ω) :=
  (Cert.indexed s L _ _ g h (exp_pos _).le hc).mono (fun _ => by
    rw [one_mul]; exact cheap hd ht)

theorem single (hd : 1 ≤ d) {t : ℝ} {S : Finset P.ι} (ht : time d ≤ t)
    (h : Cert P (Budget.rate d) (fun i => if i ∈ S then exp (-t) else 0) g) :
    Guard P d 1 g := by
  apply (Cert.lift (exp_pos _).le h).mono
  intro i
  rw [one_mul]
  exact (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (base_one d))).trans (cheap hd ht)

theorem concentration (hd : 1 ≤ d) {S : Finset P.ι} {f : P.Outcome → ℝ} {c : P.ι → ℝ}
    (dep : P.DependsOn f S) (bd : P.BoundedDiff f c) {u : ℝ} (hu : 0 < u)
    (hv : 2 * (time d + S.card / base d^10) * (∑ i, c i ^ 2) ≤ u^2) :
    Guard P d 1 (fun ω => |f ω - P.expect f| ≤ u) := by
  have hh : time d ≤ time d + S.card / base d^10 :=
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (base_pos d).le _))
  exact single hd hh (Cert.bounded dep bd hu ((time_ge hd).trans hh) (global_pay hd S.card) hv)

theorem expansion {V : Type} [Fintype V] {G : Edges V} {U : Finset V}
    {R : Sample P V} {D a B p q h L : ℝ}
    (hd : 1 ≤ d) (hL : 1000 ≤ L) (hD : L^30 ≤ D)
    (hcap : D ≤ d) (ht : time d ≤ L) (hB : B ≤ L) (hB0 : 0 ≤ B) (hp : 0 < p)
    (ha : 0 < a) (hc : 2*B ≤ a) (hh : D/L ≤ h) (hm : 64*h ≤ p*a)
    (hhD : 32*h ≤ D) (hg : 64*h*q ≤ p^2*a) (z : Restrict.Input G U R D a B p q) :
    Guard P d 2 (fun ω => Expands (induced G (R.sel U ω)) (R.sel U ω) h) :=
  Restrict.expansion (rules hd hL hD hcap ht hB hB0 hp ha hc hh hm hhD hg) z

end Guard

end

end SpectralFactors
