module

public import SpectralFactors.Rows.Copies

@[expose] public section

/-! Local estimates inside and across independent tiles. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack

namespace Rows

variable {V I : Type} [Fintype V] [Fintype I] {A S T : Finset V} {B k : ℕ}
variable {p : V → ℝ} {η : ℝ} {x y : V} {P : FinProd}

namespace Local

open Slack.Margin

variable {L : Tiles.Layout A B}

lemma level (L : Tiles.Layout A B) (h : Margin p η)
    (hB : 8 ≤ η^3*B) (j : L.tiles) : 8 ≤ η^3*j.val.card :=
  hB.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (L.bounds j).1) (pow_nonneg h.pos.le _))

lemma one (Q : L.Quota p k) (h : Margin p η) (hB : 8 ≤ η^3*B)
    (i : I) (x : V) (b : Bool) :
    |(space I L h).prob (fun ω => bits Q h i x ω = b) - side (p x) b| ≤ 3*η := by
  have he := copy_prob (i,L.key x) h.law (fun w => read Q x w = b)
  unfold bits
  rw [he]
  exact h.single (level L h hB _) (Q.close _) (Q.bound _) (L.mem x) b

lemma two (Q : L.Quota p k) (h : Margin p η) (hB : 8 ≤ η^3*B)
    (i : I) (x y : V) (b c : Bool) (hne : x ≠ y) :
    |(space I L h).prob (fun ω => bits Q h i x ω = b ∧ bits Q h i y ω = c) -
      side (p x) b * side (p y) c| ≤ 6*η := by
  have hη := h.pos
  by_cases hk : L.key x = L.key y
  · have he (ω : (space I L h).Outcome) :
        bits Q h i x ω = answer (pick (Q.bound (L.key y)) (ω (i,L.key y))) x := by
      unfold bits
      rw [local_read Q _ x _ hk,hk]
    simp_rw [he]
    change |(copies (I × L.tiles) h.law).prob (fun ω =>
      answer (pick (Q.bound (L.key y)) (ω (i,L.key y))) x = b ∧
      answer (pick (Q.bound (L.key y)) (ω (i,L.key y))) y = c) - _| ≤ _
    rw [copy_prob (i,L.key y) h.law (fun w => answer (pick (Q.bound (L.key y)) w) x = b ∧
      answer (pick (Q.bound (L.key y)) w) y = c)]
    exact (h.pair (level L h hB _) (Q.close _) (Q.bound _) (L.key_eq.mp hk) (L.mem y)
      hne b c).trans (by linarith)
  · have hd (z : V) (a : Bool) :
        (space I L h).DependsOn (fun ω => bits Q h i z ω = a)
          ↑({(i,L.key z)} : Finset (I × L.tiles)) := by
      intro ω ω' he
      dsimp only
      rw [local_dep Q h i z ω ω' he]
    rw [(space I L h).prob_independent (hd x b) (hd y c) (by simp [hk])]
    have hc := h.both y c
    exact (mul_close ((space I L h).prob_nonneg _) (prob_upper _ _)
      (hη.le.trans hc.1) (by linarith [hc.2]) (one Q h hB i x b)
      (one Q h hB i y c)).trans (by linarith)

end Local

end Rows

end

end SpectralFactors
