module

public import SpectralFactors.Bonds.Expansion

@[expose] public section

/-! Simultaneous degree and size control in an edge sample. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Bonds

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G : Edges V} {U T S : Finset V} {d j : ℕ}
variable {R : Sample P (Finset V)}

open Budget

lemma stars (hd1 : 1 ≤ d) (hg : Simple G) (hb : ∀ i, (R.bag G i).card ≤ 2)
    (U : Finset V) (g : V → P.Outcome → Prop)
    (h : ∀ x ∈ U, Cert P (Budget.rate d)
      (fun i => if i ∈ R.uses (starAt G x) then exp (-time d) else 0) (g x)) :
    Guard P d 1 (fun ω => ∀ x ∈ U, g x ω) := by
  apply Guard.local_family hd1 U (fun x => R.uses (starAt G x)) g le_rfl h
  intro i
  have hh : ((U.filter (fun x => i ∈ R.uses (starAt G x))).card : ℝ) ≤ 4 :=
    by exact_mod_cast star_count hg hb U i
  have h2 := base_two hd1
  exact hh.trans ((show (4:ℝ) ≤ 2^10 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h2 _))

lemma star_pay (hd1 : 1 ≤ d) (hd : ∀ x, deg G x ≤ d) (x : V) :
    2*Budget.rate d*(R.uses (starAt G x)).card ≤ time d := by
  have hh := (R.uses_card (starAt G x)).trans (hd x)
  simpa only [Nat.cast_one,mul_one] using support (k:=1) hd1 (hh.trans (by simp))

theorem degrees (hd1 : 1 ≤ d) (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    (hb : ∀ i, (R.bag G i).card ≤ 2) {η u : ℝ}
    (hη : 0 < η) (h1 : η ≤ 1) (hu : ∀ x ∈ U, η * R.mass (starAt G x) ≤ u)
    (ht : 24*time d ≤ η*u) :
    Guard P d 1 (fun ω => ∀ x ∈ U, |(deg (R.sel G ω) x : ℝ) - R.mass (starAt G x)| ≤ u) := by
  apply stars hd1 hg hb U
  intro x hx
  simp only [deg,star_sel]
  exact Rare.certified R _ (fun i =>
    (card_le_card (R.bag_mono (star_sub _ _) i)).trans (hb i))
    hη h1 (time_ge hd1) (hu x hx) ht (star_pay hd1 hd x)

theorem additive (hd1 : 1 ≤ d) (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    (hb : ∀ i, (R.bag G i).card ≤ 2) {u : ℝ} (hu : 0 < u) (ht : 4*time d*d ≤ u^2) :
    Guard P d 1 (fun ω => ∀ x ∈ U, |(deg (R.sel G ω) x : ℝ) - R.mass (starAt G x)| ≤ u) := by
  apply stars hd1 hg hb U
  intro x hx
  simp only [deg,star_sel]
  have hv : 2*time d*(2*(starAt G x).card) ≤ u^2 := by
    have hh : ((starAt G x).card : ℝ) ≤ d := by exact_mod_cast hd x
    linarith only [ht,mul_le_mul_of_nonneg_left hh (show 0 ≤ time d by linarith [time_ge hd1])]
  refine R.count_cert (by norm_num : (0:ℝ) ≤ 2) ?_ hu (time_ge hd1) (star_pay hd1 hd x) hv
  intro i
  exact_mod_cast (card_le_card (R.bag_mono (star_sub G x) i)).trans (hb i)

theorem total {E : Edges V} (hd1 : 1 ≤ d)
    (hb : ∀ i, (R.bag E i).card ≤ 2) {u : ℝ} (hu : 0 < u)
    (ht : 4*(time d + E.card / base d^10)*E.card ≤ u^2) :
    Guard P d 1 (fun ω => |((R.sel E ω).card : ℝ) - R.mass E| ≤ u) := by
  have ht' : time d ≤ time d + E.card / base d^10 :=
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (base_pos _).le _))
  have hr := rate_pos d
  refine Guard.single hd1 ht' (R.count_cert (by norm_num : (0:ℝ) ≤ 2)
    (fun i => by exact_mod_cast hb i) hu ((time_ge hd1).trans ht') ?_ (by linarith only [ht]))
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (R.uses_card E)) (by positivity)).trans
    (global_pay hd1 E.card)

end Bonds

end

end SpectralFactors
