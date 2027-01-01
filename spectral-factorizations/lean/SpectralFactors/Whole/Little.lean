module

public import SpectralFactors.Whole.Frequency

@[expose] public section

/-! Small sides and the budget for simultaneous selection. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable (T : Rows.Survey P I f.A (tile R) f.k f.p (slack R))

def Compatible (B : I → V → Bool) :=
  (f.X.card:ℝ) < small R → (f.Y.card:ℝ) < small R →
    ∀ e ∈ f.X, ∀ g ∈ f.Y, ∃ i, e ∈ apart f.X (B i) ∧ g ∈ apart f.Y (B i)

lemma little_pairs (hi : Fintype.card I = Scale.rows R) :
    Guard P d d (fun ω => f.Compatible (f.realized T ω)) := by
  by_cases hn : (f.X.card:ℝ) < small R ∧ (f.Y.card:ℝ) < small R
  · have hs : (f.X.card:ℝ)*(f.Y.card:ℝ) ≤ d := by
      apply le_trans _ f.scale.small_fit
      rw [sq]
      exact mul_le_mul hn.1.le hn.2.le (by positivity) f.scale.small_pos.le
    let ask (e g : Finset V) (ω : P.Outcome) :=
      ∃ i, e ∈ apart f.X (f.realized T ω i) ∧ g ∈ apart f.Y (f.realized T ω i)
    have hh := Guard.all f.X (fun e ω => ∀ g ∈ f.Y, ask e g ω)
      (fun e he => Guard.all f.Y (ask e) fun _ hg => f.matched T hi he hg)
    rw [mul_one] at hh
    exact (hh.mono hs).imp fun _ h _ _ => h
  · exact Spread.pure_guard d (Nat.cast_nonneg _) (fun _ hx hy => (hn ⟨hx,hy⟩).elim)

lemma pay_all (z : Large R d) {α : ℝ} (ha : α ≤ 100*(d:ℝ)^3) : α ≤ Budget.base d ^ 30 := by
  have hh : (100:ℝ) ≤ d := by simpa using z.fit (c:=100) (i:=0) (by norm_num) (by decide)
  apply ha.trans
  apply (mul_le_mul_of_nonneg_right hh (pow_nonneg (Nat.cast_nonneg d) 3)).trans
  rw [← pow_succ']
  exact (pow_le_pow_left₀ (by positivity) (le_base d) _).trans
    (pow_le_pow_right₀ (base_one d) (by decide))

lemma pay_rows (z : Large R d) :
    d*(20+2*(d:ℝ))+d*(d*(d+(d:ℝ)+4))+3+d ≤ Budget.base d^30 := by
  apply pay_all z
  have hd : (1:ℝ) ≤ d := by exact_mod_cast z.large
  have h₁ : (1:ℝ) ≤ (d:ℝ)^3 := one_le_pow₀ hd
  have h₂ : (d:ℝ) ≤ (d:ℝ)^3 := le_self_pow₀ hd (by decide)
  have h₃ : (d:ℝ)^2 ≤ (d:ℝ)^3 := pow_le_pow_right₀ hd (by decide)
  linarith only [h₁,h₂,h₃]

end Zero.Frame

end

end SpectralFactors
