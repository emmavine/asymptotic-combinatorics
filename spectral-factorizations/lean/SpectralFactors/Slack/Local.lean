module

public import SpectralFactors.Slack.Choices

@[expose] public section

/-! One- and two-vertex marginals after filling the quota. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Slack

variable {V : Type} [Fintype V] {A S T : Finset V} {B k : ℕ} {p : V → ℝ} {η : ℝ} {x y : V}

/-- Compare products of two probabilities by a telescoping inequality. -/
lemma mul_close {a b c d u v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hu : |a - c| ≤ u) (hv : |b - d| ≤ v) : |a*b-c*d| ≤ u+v := by
  rw [show a*b-c*d = a*(b-d) + (a-c)*d by ring]
  rw [add_comm u v]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hv
  · rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd').trans hu

lemma prob_upper (P : FinProd) (A : P.Outcome → Prop) : P.prob A ≤ 1 := by
  rw [← P.sum_weight]
  exact sum_le_sum (fun ω _ => by
    split <;> first | exact le_rfl | exact P.weight_nonneg ω)

lemma except (P : FinProd) (A B E : P.Outcome → Prop)
    (h : ∀ ω, ¬E ω → A ω → B ω) : P.prob A ≤ P.prob B + P.prob E := by
  refine (P.prob_mono ?_).trans (ProbTools.prob_or_le P B E)
  intro ω ha
  exact or_iff_not_imp_right.mpr (fun he => h ω he ha)

namespace Margin

variable (h : Margin p η)
include h

lemma allow_prob (x : V) (b : Bool) :
    h.law.prob (fun ω => ω x ≠ some (!b)) = side (p x) b + η := by
  rw [FinProd.prob_eq_expect]
  apply (ExpectTools.expect_coord h.law x (fun a => if a ≠ some (!b) then 1 else 0)).trans
  change (∑ a : Option Bool, (match a with
    | none => 2*η
    | some c => side (p x) c - η) * (if a ≠ some (!b) then (1:ℝ) else 0)) = _
  cases b <;> simp [Fintype.sum_option,Fintype.sum_bool] <;> ring

lemma allow_dep (x : V) (b : Bool) :
    h.law.DependsOn (fun ω => ω x ≠ some (!b)) ↑({x} : Finset V) := by
  intro ω ω' he
  dsimp only
  rw [he x (by simp)]

omit h in
lemma allowed (hk : k ≤ S.card) (ω : V → Option Bool)
    (hg : ¬bad S k ω) (hx : x ∈ S) {b : Bool} (he : answer (pick hk ω) x = b) :
    ω x ≠ some (!b) := by
  intro h'
  have hu := pick_forced hk ω hg hx _ h'
  rw [he] at hu
  cases b <;> contradiction

theorem single (hS : 8 ≤ η^3*S.card)
    (hclose : |(k:ℝ) - ∑ x ∈ S, p x| ≤ 1) (hk : k ≤ S.card) (hx : x ∈ S) (b : Bool) :
    |h.law.prob (fun ω => answer (pick hk ω) x = b) - side (p x) b| ≤ 3*η := by
  let f (ω : V → Option Bool) := answer (pick hk ω) x = b
  have hb := bad_prob h hS hclose hk
  have hl := except h.law (fun ω => ω x = some b) f (bad S k)
    (fun ω hg => pick_forced hk ω hg hx b)
  have hu := except h.law f (fun ω => ω x ≠ some (!b)) (bad S k)
    (fun ω hg => allowed hk ω hg hx)
  rw [h.forced_prob] at hl
  rw [h.allow_prob] at hu
  change |h.law.prob f - _| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hb,hl,hu]

theorem pair (hS : 8 ≤ η^3*S.card)
    (hclose : |(k:ℝ) - ∑ x ∈ S, p x| ≤ 1) (hk : k ≤ S.card)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (b c : Bool) :
    |h.law.prob (fun ω => answer (pick hk ω) x = b ∧ answer (pick hk ω) y = c) -
      side (p x) b * side (p y) c| ≤ 4*η := by
  let f (ω : V → Option Bool) := answer (pick hk ω) x = b ∧ answer (pick hk ω) y = c
  have hb := bad_prob h hS hclose hk
  have hl := except h.law (fun ω => ω x = some b ∧ ω y = some c) f (bad S k)
    (fun ω hg ha => ⟨pick_forced hk ω hg hx b ha.1, pick_forced hk ω hg hy c ha.2⟩)
  have hu := except h.law f (fun ω => ω x ≠ some (!b) ∧ ω y ≠ some (!c)) (bad S k)
    (fun ω hg ha => ⟨allowed hk ω hg hx ha.1,allowed hk ω hg hy ha.2⟩)
  rw [h.law.prob_independent (h.forced_dep x b) (h.forced_dep y c) (by simpa using hne),
    h.forced_prob,h.forced_prob] at hl
  rw [h.law.prob_independent (h.allow_dep x b) (h.allow_dep y c) (by simpa using hne),
    h.allow_prob,h.allow_prob] at hu
  have hη := h.pos.le
  obtain ⟨hx₁,hx₂⟩ := h.both x b
  obtain ⟨hy₁,hy₂⟩ := h.both y c
  have lo : |(side (p x) b-η)*(side (p y) c-η)-side (p x) b*side (p y) c| ≤ η+η :=
    mul_close (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have up : |(side (p x) b+η)*(side (p y) c+η)-side (p x) b*side (p y) c| ≤ η+η :=
    mul_close (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  change |h.law.prob f - _| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hb,hl,hu,(abs_le.mp lo).1,(abs_le.mp up).2]

end Margin

end Slack

end

end SpectralFactors
