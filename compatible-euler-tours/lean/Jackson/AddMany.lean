module

public import Jackson.LinkAll

/-! # Adding a list of edges, one after the other -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- Number of free points with property `p`. -/
noncomputable def frees (f : V → V) (p : V → Prop) : ℕ := (univ.filter fun z => f z ≠ z ∧ p z).card

open Classical in
lemma cov_add_frees (β : V → ℕ) (f : V → V) (j : ℕ) :
    (cov β f j).card + frees f (fun z => β z = j) = (univ.filter fun z => β z = j).card := by
  rw [cov, frees, ← card_filter_add_card_filter_not (s := univ.filter fun z => β z = j) (fun z => f z = z)]
  congr 2
  · ext z; simp only [mem_filter, mem_univ, true_and]; tauto
  · ext z; simp only [mem_filter, mem_univ, true_and]; tauto

open Classical in
lemma frees_red {f : V → V} (hf : Involutive f) {x y : V} (hx : f x ≠ x) (hy : f y ≠ y) (hxy : x ≠ y) (h : f x ≠ y) (p : V → Prop) :
    frees f p = frees (red f x y) p + ((if p x then 1 else 0) + (if p y then 1 else 0)) := by
  have s := red_supp hf hx hy hxy h
  have e : (univ.filter fun z => f z ≠ z ∧ p z) =
      (univ.filter fun z => red f x y z ≠ z ∧ p z) ∪ (({x} : Finset V).filter p ∪ ({y} : Finset V).filter p) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, s]
    constructor
    · rintro ⟨a, b⟩
      by_cases h1 : z = x
      · exact Or.inr (Or.inl ⟨h1, b⟩)
      by_cases h2 : z = y
      · exact Or.inr (Or.inr ⟨h2, b⟩)
      exact Or.inl ⟨⟨a, h1, h2⟩, b⟩
    · rintro (⟨⟨a, -, -⟩, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩)
      exacts [⟨a, b⟩, ⟨hx, b⟩, ⟨hy, b⟩]
  rw [frees, frees, e, card_union_of_disjoint, card_union_of_disjoint]
  · congr 2
    · by_cases h : p x <;> simp [filter_singleton, h]
    · by_cases h : p y <;> simp [filter_singleton, h]
  · rw [disjoint_left]; intro z h1 h2
    exact hxy ((mem_singleton.1 (mem_filter.1 h1).1).symm.trans (mem_singleton.1 (mem_filter.1 h2).1))
  · rw [disjoint_left]; intro z h1 h2
    have h3 := (s z).1 (mem_filter.1 h1).2.1
    rcases mem_union.1 h2 with h | h
    · exact h3.2.1 (mem_singleton.1 (mem_filter.1 h).1)
    · exact h3.2.2 (mem_singleton.1 (mem_filter.1 h).1)

open Classical in
theorem addMany (v : V) {K : SimpleGraph V} (hK : IsBoard K) (β : V → ℕ) (E : ℕ → V → V → Prop) (src dst : ℕ → ℕ) (Z : SimpleGraph V)
    {q c₁ : ℕ} (hq : 2 * c₁ ≤ q) {F f₀ J₀ : V → V} (hP : Part K F f₀ J₀) (n : ℕ)
    (hE : ∀ l < n, ∀ x x', E l x x' → K.Adj x x' ∧ β x = src l ∧ β x' = dst l) (rob : ∀ l < n, Robust Z q (E l))
    (hc : ∀ j, (cov β f₀ j).card + ∑ l ∈ range n, ((if src l = j then 1 else 0) + (if dst l = j then 1 else 0)) ≤ c₁) :
    ∃ (f J : V → V) (a a' : ℕ → V), Part K F f J ∧ (∀ l < n, E l (a l) (a' l) ∧ ¬ Z.Adj (a l) (a' l)) ∧
      (∀ p : V → Prop, frees f₀ p = frees f p + ∑ l ∈ range n, ((if p (a l) then 1 else 0) + (if p (a' l) then 1 else 0))) ∧
      (∀ z, J₀ z ≠ z → J z = J₀ z) ∧
      ∀ z, J z ≠ z → J₀ z = J z ∨ ∃ l < n, (z = a l ∧ J z = a' l) ∨ (z = a' l ∧ J z = a l) := by
  induction n with
  | zero =>
    exact ⟨f₀, J₀, fun _ => v, fun _ => v, hP, by simp, by simp, fun _ _ => rfl, fun z _ => Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨f, J, a, a', pf, e1, e2, e3, e4⟩ := ih (fun l hl => hE l (by omega)) (fun l hl => rob l (by omega))
      (fun j => le_trans (by rw [sum_range_succ]; omega) (hc j))
    have hf := pf.finv
    have cv : ∀ j, (cov β f j).card ≤ c₁ := fun j => by
      have h1 := cov_add_frees β f j
      have h2 := cov_add_frees β f₀ j
      have h3 := e2 fun z => β z = j
      have h4 := hc j
      rw [sum_range_succ] at h4
      have h5 : ∑ l ∈ range n, ((if β (a l) = j then 1 else 0) + (if β (a' l) = j then 1 else 0)) =
          ∑ l ∈ range n, ((if src l = j then 1 else 0) + (if dst l = j then 1 else 0)) := sum_congr rfl fun l hl => by
        have hl' := mem_range.1 hl
        obtain ⟨-, b1, b2⟩ := hE l (by omega) _ _ (e1 l hl').1
        rw [b1, b2]
      have h6 := h3.trans (congrArg (frees f (fun z => β z = j) + ·) (Eq.trans (sum_congr rfl fun _ _ => by congr) h5))
      omega
    let S := cov β f (src n) ∪ cov β f (dst n)
    have hS : S.card ≤ q := (card_union_le _ _).trans (by have := cv (src n); have := cv (dst n); omega)
    obtain ⟨x, x', ex, nx, nx', zx, fxx'⟩ := rob n (by omega) S f hS hf
    obtain ⟨kx, bx, bx'⟩ := hE n (by omega) x x' ex
    have hx : f x ≠ x := fun e => nx (mem_union_left _ (mem_filter.2 ⟨mem_univ _, e, bx⟩))
    have hx' : f x' ≠ x' := fun e => nx' (mem_union_right _ (mem_filter.2 ⟨mem_univ _, e, bx'⟩))
    refine ⟨red f x x', add J x x', update a n x, update a' n x', pf.add hK hx hx' kx fxx', fun l hl => ?_, fun p => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | rfl
      · rw [update_of_ne h.ne, update_of_ne h.ne]; exact e1 l h
      · rw [update_self, update_self]; exact ⟨ex, zx⟩
    · have h5 : ∑ l ∈ range n, ((if p (update a n x l) then 1 else 0) + (if p (update a' n x' l) then 1 else 0)) =
          ∑ l ∈ range n, ((if p (a l) then 1 else 0) + (if p (a' l) then 1 else 0)) := sum_congr rfl fun l hl => by
        rw [update_of_ne (mem_range.1 hl).ne, update_of_ne (mem_range.1 hl).ne]
      rw [e2 p, frees_red hf hx hx' kx.ne fxx' p, sum_range_succ, h5, update_self, update_self]; ring
    · have h3 := e3 z hz
      have jz : J z ≠ z := by rw [h3]; exact hz
      have fz : f z = z := by by_contra h; exact jz (pf.disj z h)
      have a1 : z ≠ x := fun e => hx (e ▸ fz)
      have a2 : z ≠ x' := fun e => hx' (e ▸ fz)
      simp [add, a1, a2, h3]
    · by_cases a1 : z = x
      · refine Or.inr ⟨n, by omega, Or.inl ?_⟩; simp [add, a1]
      by_cases a2 : z = x'
      · refine Or.inr ⟨n, by omega, Or.inr ?_⟩; simp [add, a2, kx.ne']
      have e : add J x x' z = J z := by simp [add, a1, a2]
      rw [e] at hz ⊢
      rcases e4 z hz with h | ⟨l, hl, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨l, by omega, ?_⟩
        rw [update_of_ne hl.ne, update_of_ne hl.ne]; exact h

end Jackson
