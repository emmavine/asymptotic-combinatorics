module

public import IndepGray.Statement

/-!
# Necessity of the parity condition, and the signed obstruction

* `cycle_necessary`, `path_necessary` : a Hamiltonian cycle forces `I(H; -1) = 0`, a Hamiltonian
  path forces `|I(H; -1)| ≤ 1`.
* `no_path_of_boundary` : if `I(H; -1) = 0` and a height function `h`, changing by at most one
  along each edge, satisfies `#{h = 0} < |∑_{h > 0} (-1)^|S||`, there is no Hamiltonian path.
-/

@[expose] public section

namespace IndepGray

open Finset Polynomial

section Chains

variable {W : Type*} {R : W → W → Prop} {sgn : W → ℤ}

theorem chain_sum (hR : ∀ x y, R x y → sgn y = - sgn x) :
    ∀ l : List W, l.IsChain R → (Even l.length → (l.map sgn).sum = 0) ∧
      (¬ Even l.length → ∃ x, (l.map sgn).sum = sgn x)
  | [], _ => by simp
  | [x], _ => ⟨by simp, fun _ => ⟨x, by simp⟩⟩
  | x :: y :: l, h => by
    rw [List.isChain_cons_cons] at h
    have h1 := hR x y h.1
    have ih := chain_sum hR l h.2.tail
    have hl : Even (x :: y :: l).length ↔ Even l.length := by
      simp only [List.length_cons, Nat.even_add_one, not_not]
    have hs : ((x :: y :: l).map sgn).sum = (l.map sgn).sum := by
      simp only [List.map_cons, List.sum_cons]; rw [h1]; ring
    rw [hl, hs]; exact ih

theorem chain_boundary (hR : ∀ x y, R x y → sgn y = - sgn x) (h1 : ∀ x, |sgn x| = 1)
    (A Z : W → Prop) [DecidablePred A] [DecidablePred Z]
    (hl : ∀ x y, R x y → A x → ¬ A y → Z y) (hr : ∀ x y, R x y → A y → ¬ A x → Z x) :
    ∀ l : List W, l.IsChain R → Even l.length →
      |(l.map fun x => if A x then sgn x else 0).sum| ≤ (l.map fun x => if Z x then (1 : ℤ) else 0).sum
  | [], _, _ => by simp
  | [x], _, h => by simp at h
  | x :: y :: l, h, he => by
    rw [List.isChain_cons_cons] at h
    have h2 := hR x y h.1
    have ih := chain_boundary hR h1 A Z hl hr l h.2.tail (by
      simpa only [List.length_cons, Nat.even_add_one, not_not] using he)
    simp only [List.map_cons, List.sum_cons]
    set s := (l.map fun x => if A x then sgn x else 0).sum
    set t := (l.map fun x => if Z x then (1 : ℤ) else 0).sum
    have hx := h1 x
    have hy := h1 y
    have key : |(if A x then sgn x else 0) + (if A y then sgn y else 0)| ≤
        (if Z x then (1 : ℤ) else 0) + (if Z y then 1 else 0) := by
      have := hl x y h.1
      have := hr x y h.1
      by_cases ax : A x <;> by_cases ay : A y <;> by_cases zx : Z x <;> by_cases zy : Z y <;>
        simp_all
    calc _ = |((if A x then sgn x else 0) + (if A y then sgn y else 0)) + s| := by
            rw [add_assoc]
      _ ≤ |(if A x then sgn x else 0) + (if A y then sgn y else 0)| + |s| := abs_add_le _ _
      _ ≤ _ := by linarith

end Chains

section Graph

/-- The value at `-1` as a plain signed count. -/
theorem eval_indepPoly {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    (indepPoly H).eval (-1) = ∑ S : IndepSet H, (-1 : ℤ) ^ S.1.card := by
  rw [indepPoly, ← coe_evalRingHom, map_sum]; simp

variable {V : Type*} [DecidableEq V] {H : SimpleGraph V}

/-- The sign of an independent set. -/
def sgn (S : IndepSet H) : ℤ := (-1) ^ S.1.card

omit [DecidableEq V] in
theorem abs_sgn (S : IndepSet H) : |sgn S| = 1 := by simp [sgn, abs_pow]

/-- Adjacent independent sets: one is obtained from the other by inserting a vertex. -/
theorem adj_cases {S T : IndepSet H} (h : (indepGraph H).Adj S T) :
    (∃ v, v ∉ S.1 ∧ T.1 = insert v S.1) ∨ (∃ v, v ∉ T.1 ∧ S.1 = insert v T.1) := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (symmDiff S.1 T.1).card = 1 from h)
  have hT : T.1 = symmDiff S.1 {v} := by rw [← hv, symmDiff_symmDiff_cancel_left]
  by_cases hvS : v ∈ S.1
  · right
    refine ⟨v, ?_, ?_⟩
    · rw [hT]; simp [Finset.mem_symmDiff, hvS]
    · ext x; rw [hT]; by_cases hx : x = v <;> simp [Finset.mem_symmDiff, hx, hvS]
  · left
    refine ⟨v, hvS, ?_⟩
    ext x; rw [hT]; by_cases hx : x = v <;> simp [Finset.mem_symmDiff, hx, hvS]

theorem sgn_adj {S T : IndepSet H} (h : (indepGraph H).Adj S T) : sgn T = - sgn S := by
  rcases adj_cases h with ⟨v, hv, e⟩ | ⟨v, hv, e⟩ <;>
    simp only [sgn, e, card_insert_of_notMem hv, pow_succ] <;> ring

variable [Fintype V] [DecidableRel H.Adj]

theorem eval_eq_sum_sgn : (indepPoly H).eval (-1) = ∑ S : IndepSet H, sgn S := eval_indepPoly H

theorem sum_support {a b : IndepSet H} {p : (indepGraph H).Walk a b} (hp : p.IsHamiltonian)
    (f : IndepSet H → ℤ) : (p.support.map f).sum = ∑ S, f S := by
  rw [← List.sum_toFinset f hp.isPath.support_nodup, hp.toFinset_support]

/-- **Necessity, paths.** -/
theorem path_necessary (h : HasHamiltonianPath (indepGraph H)) :
    |(indepPoly H).eval (-1)| ≤ 1 := by
  obtain ⟨a, b, p, hp⟩ := h
  have := chain_sum (R := (indepGraph H).Adj) (sgn := sgn) (fun _ _ h => sgn_adj h) p.support
    p.isChain_adj_support
  rw [eval_eq_sum_sgn, ← sum_support hp]
  by_cases he : Even p.support.length
  · rw [this.1 he]; simp
  · obtain ⟨x, hx⟩ := this.2 he
    rw [hx, abs_sgn]

/-- **Necessity, cycles.** -/
theorem cycle_necessary (h : HasHamiltonianCycle (indepGraph H)) :
    (indepPoly H).eval (-1) = 0 := by
  obtain ⟨a, p, hp⟩ := h
  have key : ∀ {x y : IndepSet H} (q : (indepGraph H).Walk x y), sgn y = (-1) ^ q.length * sgn x := by
    intro x y q
    induction q with
    | nil => simp
    | cons h q ih => rw [ih, sgn_adj h, SimpleGraph.Walk.length_cons, pow_succ]; ring
  have he : Even p.length := by
    by_contra hodd
    have := key p
    rw [(Nat.not_even_iff_odd.1 hodd).neg_one_pow] at this
    have h1 := abs_sgn a
    have h2 : sgn a = 0 := by linarith
    rw [h2] at h1; simp at h1
  have hp' := hp.isHamiltonian_tail
  rw [eval_eq_sum_sgn, ← sum_support hp']
  refine (chain_sum (R := (indepGraph H).Adj) (sgn := sgn) (fun _ _ h => sgn_adj h) _
    p.tail.isChain_adj_support).1 ?_
  rwa [hp'.length_support, ← hp.length_eq]

/-- A Hamiltonian cycle gives a Hamiltonian path. -/
theorem HasHamiltonianCycle.path {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (h : HasHamiltonianCycle G) : HasHamiltonianPath G := by
  obtain ⟨a, p, hp⟩ := h
  exact ⟨_, _, p.tail, hp.isHamiltonian_tail⟩

/-- **Signed obstruction.** -/
theorem no_path_of_boundary (h0 : (indepPoly H).eval (-1) = 0) (h : IndepSet H → ℤ)
    (hh : ∀ S T, (indepGraph H).Adj S T → |h S - h T| ≤ 1)
    (hb : ((univ.filter fun S => h S = 0).card : ℤ) < |∑ S ∈ univ.filter (fun S => 0 < h S), sgn S|) :
    ¬ HasHamiltonianPath (indepGraph H) := by
  rintro ⟨a, b, p, hp⟩
  have hc := p.isChain_adj_support
  have hs := chain_sum (R := (indepGraph H).Adj) (sgn := sgn) (fun _ _ h => sgn_adj h) _ hc
  have he : Even p.support.length := by
    by_contra hodd
    obtain ⟨x, hx⟩ := hs.2 hodd
    rw [sum_support hp, ← eval_eq_sum_sgn, h0] at hx
    have := abs_sgn x
    rw [← hx] at this; simp at this
  have := chain_boundary (R := (indepGraph H).Adj) (sgn := sgn) (fun _ _ h => sgn_adj h) abs_sgn
    (fun S => 0 < h S) (fun S => h S = 0)
    (fun x y hxy h1 h2 => by have := abs_le.1 (hh x y hxy); omega)
    (fun x y hxy h1 h2 => by have := abs_le.1 (hh x y hxy); omega) _ hc he
  rw [sum_support hp, sum_support hp, ← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at this
  exact absurd hb (not_lt.2 this)

end Graph

end IndepGray
