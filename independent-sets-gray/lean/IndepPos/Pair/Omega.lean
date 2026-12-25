module

public import IndepPos.Pair.Pick

/-!
# Approximate weights (general case)

`omega m S x` is the probability that `S` is matched with `tog x S` for a uniform sequence of `m + 1` vertices.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Pack

variable {s : Pack V} {m : ℕ}

open Classical in
/-- Number of sequences which match `S` with `tog x S`. -/
noncomputable def cnt (s : Pack V) (m : ℕ) (S : Finset V) (x : V) : ℕ :=
  (univ.filter fun v : Fin (m + 1) → V => s.Pick v S x).card

/-- The approximate weight of the move of `x` at `S`. -/
noncomputable def omega (s : Pack V) (m : ℕ) (S : Finset V) (x : V) : ℝ :=
  if S ∈ s.Γ then (s.cnt m S x : ℝ) / (Fintype.card V : ℝ) ^ (m + 1) else 0

lemma omega_nonneg (S : Finset V) (x : V) : 0 ≤ s.omega m S x := by
  unfold omega; split_ifs
  · positivity
  · exact le_rfl

lemma omega_supp (hs : s.Good) {S : Finset V} {x : V} (h : s.omega m S x ≠ 0) :
    S ∈ s.Γ ∧ tog x S ∈ s.Γ ∧ ∃ v : Fin (m + 1) → V, s.Pick v S x := by
  classical
  unfold omega at h
  split_ifs at h with hS
  · have h1 : s.cnt m S x ≠ 0 := fun hc => h (by rw [hc]; simp)
    obtain ⟨v, hv⟩ := card_pos.1 (Nat.pos_of_ne_zero h1)
    have hv := (mem_filter.1 hv).2
    exact ⟨hS, hv.mem_Γ hs hS, v, hv⟩
  · exact absurd rfl h

lemma omega_symm (hs : s.Good) (S : Finset V) (x : V) : s.omega m (tog x S) x = s.omega m S x := by
  classical
  have key : ∀ S, s.omega m S x ≠ 0 → s.omega m (tog x S) x = s.omega m S x := by
    intro S h
    obtain ⟨h1, h2, -⟩ := omega_supp hs h
    unfold omega
    rw [if_pos h1, if_pos h2]
    congr 2
    unfold cnt
    refine congrArg card (Finset.ext fun v => ?_)
    rw [mem_filter, mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => Pick.symm hs h⟩
    have h' := Pick.symm hs h
    rwa [tog_tog] at h'
  by_cases h : s.omega m S x = 0
  · by_cases h' : s.omega m (tog x S) x = 0
    · rw [h, h']
    · have := key _ h'
      rw [tog_tog] at this
      exact this.symm
  · exact key S h

lemma omega_le (hV : 0 < Fintype.card V) (S : Finset V) (x : V) :
    s.omega m S x ≤ ((m : ℝ) + 1) / Fintype.card V := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  unfold omega; split_ifs
  · rw [div_le_div_iff₀ (by positivity) hN, pow_succ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    have h1 : s.cnt m S x ≤ (m + 1) * Fintype.card V ^ m :=
      (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.mem_dr⟩).trans (Setup.card_contains_le x)
    exact_mod_cast h1
  · positivity

lemma omega_est (hs : s.Good) (hV : 0 < Fintype.card V) {S : Finset V} (hS : S ∈ s.Γ) {x : V} (hx : s.Est S x) :
    1 / (Fintype.card V : ℝ) ^ 2 ≤ s.omega m S x := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hN1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  unfold omega
  rw [if_pos hS, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ]
  have h1 : Fintype.card V ^ m ≤ s.cnt m S x :=
    (card_zero_ge x).trans (card_le_card fun v hv => by
      have := (mem_filter.1 hv).2
      subst this
      exact mem_filter.2 ⟨mem_univ _, est_pick hs hx⟩)
  have h2 : (Fintype.card V : ℝ) ^ m ≤ s.cnt m S x := by exact_mod_cast h1
  have h3 : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
  exact mul_le_mul h2 h3 hN.le (by positivity)

lemma omega_reserved (hs : s.Good) {S : Finset V} {x r : V} (hw : 2 ^ s.θ ≤ s.sz S) (hr : r ∈ s.dd S) (hrR : r ∈ s.R)
    (hrS : r ∈ S) (h : s.omega m S x ≠ 0) : x ∈ s.kept S := by
  obtain ⟨-, -, v, hv⟩ := omega_supp hs h
  exact pick_reserved hs hw hr hrR hrS hv

lemma sum_cnt (S : Finset V) : (∑ x, s.cnt m S x) + (by classical exact
    (univ.filter fun v : Fin (m + 1) → V => ∀ x, ¬ s.Pick v S x).card) = Fintype.card V ^ (m + 1) := by
  classical
  have h1 : ∑ x, s.cnt m S x = (univ.filter fun v : Fin (m + 1) → V => ∃ x, s.Pick v S x).card := by
    unfold cnt
    rw [← card_biUnion]
    · congr 1; ext v; simp
    · intro x _ y _ hxy
      rw [Function.onFun, disjoint_left]
      intro v hv hv'
      exact hxy ((mem_filter.1 hv).2.unique (mem_filter.1 hv').2)
  rw [h1]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (m + 1) → V))) (fun v => ∃ x, s.Pick v S x)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h2
  rw [← h2]
  congr 2
  ext v; simp

lemma omega_row_le (hV : 0 < Fintype.card V) (S : Finset V) : ∑ x, s.omega m S x ≤ 1 := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  unfold omega
  split_ifs
  · rw [← sum_div, div_le_one (by positivity)]
    have := sum_cnt (s := s) (m := m) S
    exact_mod_cast (Nat.le_add_right _ _).trans_eq this
  · simp

lemma omega_row_ge (hs : s.Good) (hV : 0 < Fintype.card V) {S : Finset V} (hS : S ∈ s.Γ) {c : ℕ} (hc : c ≤ Fintype.card V)
    (h1 : c + s.Δ * (m + 1) ≤ (s.mob S).card) (h2 : 2 * (c + s.Δ * (m + 1)) + s.Δ * (m + 1) + s.c ≤ s.θ) :
    1 - 2 * (1 - (c : ℝ) / Fintype.card V) ^ m ≤ ∑ x, s.omega m S x := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  unfold omega
  simp only [if_pos hS]
  rw [← sum_div, le_div_iff₀ (by positivity)]
  have h3 := sum_cnt (s := s) (m := m) S
  have h4 := card_fail_le hs hS h1 h2
  have h5 : (Fintype.card V : ℝ) ^ (m + 1) ≤ ∑ x, (s.cnt m S x : ℝ) +
      2 * (Fintype.card V * ((Fintype.card V : ℝ) - c) ^ m) := by
    have : Fintype.card V ^ (m + 1) ≤ ∑ x, s.cnt m S x + 2 * (Fintype.card V * (Fintype.card V - c) ^ m) := by
      rw [← h3]; exact Nat.add_le_add_left (by convert h4) _
    have h6 : ((Fintype.card V ^ (m + 1) : ℕ) : ℝ) ≤
        ((∑ x, s.cnt m S x + 2 * (Fintype.card V * (Fintype.card V - c) ^ m) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [Nat.cast_sub hc] at h6
    exact h6
  have e : (1 - 2 * (1 - (c : ℝ) / Fintype.card V) ^ m) * (Fintype.card V : ℝ) ^ (m + 1) =
      (Fintype.card V : ℝ) ^ (m + 1) - 2 * (Fintype.card V * ((Fintype.card V : ℝ) - c) ^ m) := by
    have : ((Fintype.card V : ℝ) - c) = (1 - (c : ℝ) / Fintype.card V) * Fintype.card V := by field_simp
    rw [this, mul_pow]; ring
  rw [e]; linarith

end Pack

end IndepPos
