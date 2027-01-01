module

public import BlockLaws.Exposure.Exponential

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {p : β → ℝ}

/-- The values on s determine the function. -/
def Reads (s : Finset α) (f : (α → β) → ℝ) : Prop :=
  ∀ X Y : α → β, (∀ a ∈ s, X a = Y a) → f X = f Y

/-- Average over one letter. -/
def smooth (p : β → ℝ) (a : α) (f : (α → β) → ℝ) (X : α → β) : ℝ :=
  avg p fun b => f (Function.update X a b)

theorem smooth_reads {s : Finset α} {a : α} {f : (α → β) → ℝ}
    (hs : Reads (insert a s) f) : Reads s (smooth p a f) := by
  intro X Y h
  unfold smooth
  congr 1
  funext b
  apply hs
  intro k hk
  by_cases e : k = a
  · simp [e]
  rw [Function.update_of_ne e, Function.update_of_ne e]
  exact h k ((mem_insert.mp hk).resolve_left e)

theorem smooth_stable (p : β → ℝ) (a : α) (f : (α → β) → ℝ) (X : α → β) (b : β) :
    smooth p a f (Function.update X a b) = smooth p a f X := by
  simp [smooth]

theorem subG_reads (hp : IsLaw p) (d : α → ℝ) (s : Finset α) (f : (α → β) → ℝ)
    (hs : Reads s f)
    (hd : ∀ a (X Y : α → β), (∀ b, b ≠ a → X b = Y b) → |f X - f Y| ≤ d a) :
    SubG (iid p) (fun X => f X - avg (iid p) f) (∑ a ∈ s, (d a)^2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he (X : α → β) : avg (iid p) f = f X := by
      exact (congrArg (avg (iid p)) (funext fun Y => hs Y X (by simp))).trans
        (avg_const (iid_law α hp) _)
    intro r
    have hz : (fun X => Real.exp (r * (f X - avg (iid p) f))) = fun _ => 1 := by
      funext X
      rw [he X]
      simp
    rw [hz,avg_const (iid_law α hp)]
    simp
  | @insert a s ha ih =>
    let g := smooth p a f
    have hgd : ∀ i (X Y : α → β), (∀ k, k ≠ i → X k = Y k) → |g X - g Y| ≤ d i := by
      intro i X Y he
      dsimp [g,smooth]
      rw [← avg_sub]
      apply avg_abs_bound hp
      intro b
      apply hd
      intro k hk
      by_cases h : k = a
      · simp [h]
      rw [Function.update_of_ne h,Function.update_of_ne h, he k hk]
    have hc := ih g (smooth_reads hs) hgd
    have he : avg (iid p) g = avg (iid p) f := resample hp a f
    rw [he] at hc
    have centered (X : α → β) :
        avg p (fun b => f (Function.update X a b) - g (Function.update X a b)) = 0 := by
      simp only [g,smooth_stable,avg_sub,avg_const hp]
      exact sub_self _
    have bound (X : α → β) : |f X - g X| ≤ d a := by
      have hh := avg_abs_bound hp (f := fun b => f X - f (Function.update X a b))
        (a := d a) (fun b => hd a X _ fun k hk => (Function.update_of_ne hk _ _).symm)
      rw [avg_sub,avg_const hp] at hh
      exact hh
    have result := subG_step hp a (g := fun X => f X - g X) hc
      (fun X b => by rw [show g (Function.update X a b) = g X from smooth_stable _ _ _ _ _])
      centered bound
    rw [sum_insert ha,add_comm]
    convert result using 1
    funext X
    ring

/-- A two-sided estimate in terms of any positive upper bound for
    the sum of the squares of the coordinate oscillations. -/
theorem mcdiarmid (hp : IsLaw p) (f : (α → β) → ℝ) (d : α → ℝ)
    (hd : ∀ a (X Y : α → β), (∀ b, b ≠ a → X b = Y b) → |f X - f Y| ≤ d a)
    {V t : ℝ} (hv : (∑ a, (d a)^2) ≤ V) (hV : 0 < V) (ht : 0 < t) :
    mass (iid p) (fun X => t ≤ |f X - avg (iid p) f|) ≤ 2 * Real.exp (-(t^2 / (2*V))) := by
  have hs : Reads univ f := fun X Y h => congrArg f (funext fun a => h a (mem_univ a))
  exact subG_tail (iid_law α hp) (subG_mono (subG_reads hp d univ f hs hd) hv) hV ht

theorem finite_exposure : FiniteExposure := @mcdiarmid

end
end BlockLaws.Exposure
