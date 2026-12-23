module

public import MatchingPositivity.Means

/-! # The matching numbers of the complete graph -/

@[expose] public section


open Finset

namespace MatchingPositivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- pairwise without common vertex -/
def Sep (M : Finset (Sym2 V)) : Prop := ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v, v ∈ e → v ∉ f

/-- the edges of the complete graph -/
def Ed (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) := univ.filter fun e => ¬ e.IsDiag

def cov (M : Finset (Sym2 V)) : Finset V := M.biUnion Sym2.toFinset

lemma mem_cov {M : Finset (Sym2 V)} {v : V} : v ∈ cov M ↔ ∃ e ∈ M, v ∈ e := by
  simp [cov]

omit [Fintype V] in
lemma card_cov {M : Finset (Sym2 V)} (h1 : ∀ e ∈ M, ¬ e.IsDiag) (h2 : Sep M) :
    #(M.biUnion Sym2.toFinset) = 2 * #M := by
  rw [card_biUnion, sum_congr rfl fun e he => Sym2.card_toFinset_of_not_isDiag e (h1 e he), sum_const,
    smul_eq_mul, mul_comm]
  intro e he f hf hef
  rw [Function.onFun, disjoint_left]
  intro v hv hv'
  exact h2 e he f hf hef v (Sym2.mem_toFinset.1 hv) (Sym2.mem_toFinset.1 hv')

lemma Sep_insert {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ M) :
    Sep (insert e M) ↔ Sep M ∧ ∀ v ∈ e, v ∉ cov M := by
  constructor
  · intro h
    refine ⟨fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb), fun v hv hc => ?_⟩
    obtain ⟨f, hf, hvf⟩ := mem_cov.1 hc
    exact h e (mem_insert_self _ _) f (mem_insert_of_mem hf) (by rintro rfl; exact he hf) v hv hvf
  · rintro ⟨h1, h2⟩ a ha b hb hab v hva hvb
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact hab (ha'.trans hb'.symm)
    · exact h2 v (ha' ▸ hva) (mem_cov.2 ⟨b, hb', hvb⟩)
    · exact h2 v (hb' ▸ hvb) (mem_cov.2 ⟨a, ha', hva⟩)
    · exact h1 a ha' b hb' hab v hva hvb

open Classical in
lemma matchingNumber_top (i : ℕ) : matchingNumber (⊤ : SimpleGraph V) i =
    #{M ∈ powersetCard i (Ed V) | Sep M} := by
  rw [matchingNumber, ← Set.ncard_coe_finset]
  congr 1
  ext M
  rw [mem_coe, mem_filter]
  simp only [Set.mem_ofPred_eq, mem_powersetCard, Sep, SimpleGraph.edgeSet_top, Ed,
    subset_iff, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨fun e he => by simpa using a e he, b⟩, c⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨fun e he => by simpa using a he, b, c⟩

lemma top_step (i : ℕ) : (i + 1) * matchingNumber (⊤ : SimpleGraph V) (i + 1) =
    matchingNumber (⊤ : SimpleGraph V) i * (Fintype.card V - 2 * i).choose 2 := by
  classical
  have h := sum_erase_eq (Ed V) i (fun e Q => if Sep (insert e Q) then 1 else 0)
  have h1 : ∑ S ∈ powersetCard (i + 1) (Ed V), ∑ e ∈ S,
      (if Sep (insert e (S.erase e)) then (1 : ℝ) else 0) =
      (i + 1) * matchingNumber (⊤ : SimpleGraph V) (i + 1) := by
    rw [matchingNumber_top, card_filter]; push_cast; rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [sum_congr rfl fun e he => by rw [insert_erase he], sum_const, (mem_powersetCard.1 hS).2,
      nsmul_eq_mul]
    push_cast; rfl
  have h2 : ∑ Q ∈ powersetCard i (Ed V), ∑ e ∈ Ed V \ Q,
      (if Sep (insert e Q) then (1 : ℝ) else 0) =
      matchingNumber (⊤ : SimpleGraph V) i * (Fintype.card V - 2 * i).choose 2 := by
    rw [matchingNumber_top, card_filter]; push_cast; rw [sum_mul]
    refine sum_congr rfl fun Q hQ => ?_
    obtain ⟨hQE, hQi⟩ := mem_powersetCard.1 hQ
    have hnd : ∀ e ∈ Q, ¬ e.IsDiag := fun e he => (mem_filter.1 (hQE he)).2
    by_cases hs : Sep Q
    · have e1 : ((Ed V \ Q).filter fun e => Sep (insert e Q)) =
          ((univ \ cov Q).offDiag).image (Function.uncurry Sym2.mk) := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
        simp only [mem_filter, mem_sdiff, mem_image, mem_offDiag, mem_univ, true_and, Ed]
        constructor
        · rintro ⟨⟨h3, h4⟩, h5⟩
          obtain ⟨-, h6⟩ := (Sep_insert h4).1 h5
          exact ⟨(a, b), ⟨h6 a (Sym2.mem_mk_left _ _), h6 b (Sym2.mem_mk_right _ _), by simpa using h3⟩, rfl⟩
        · rintro ⟨⟨x, y⟩, ⟨h3, h4, h5⟩, h6⟩
          rw [← h6]
          have h7 : s(x, y) ∉ Q := fun h => h3 (mem_cov.2 ⟨_, h, Sym2.mem_mk_left _ _⟩)
          refine ⟨⟨by simpa using h5, h7⟩, (Sep_insert h7).2 ⟨hs, fun v hv => ?_⟩⟩
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact h3
          · exact h4
      rw [← sum_filter, e1, sum_const, Sym2.card_image_offDiag, card_sdiff_of_subset (subset_univ _),
        card_univ, cov, card_cov hnd hs, hQi]
      simp [hs]
    · rw [if_neg hs, zero_mul]
      refine sum_eq_zero fun e he => if_neg fun h => hs ?_
      exact ((Sep_insert (mem_sdiff.1 he).2).1 h).1
  rw [h1, h2] at h
  exact_mod_cast h

theorem matchingNumber_complete (i : ℕ) (hi : 2 * i ≤ Fintype.card V) :
    (matchingNumber (⊤ : SimpleGraph V) i : ℝ) = kk (Fintype.card V) i := by
  induction i with
  | zero =>
    have : matchingNumber (⊤ : SimpleGraph V) 0 = 1 := by
      classical
      rw [matchingNumber_top, powersetCard_zero, filter_singleton, if_pos]
      · simp
      · intro e he; simp at he
    rw [this]; simp [kk]
  | succ i ih =>
    have h := top_step (V := V) i
    have h' : ((i : ℝ) + 1) * matchingNumber (⊤ : SimpleGraph V) (i + 1) =
        matchingNumber (⊤ : SimpleGraph V) i * ((Fintype.card V - 2 * i).choose 2 : ℕ) := by
      exact_mod_cast h
    rw [ih (by omega), Nat.cast_choose_two] at h'
    have h0 : ((i : ℝ) + 1) ≠ 0 := by positivity
    refine mul_left_cancel₀ h0 (h'.trans ?_)
    rw [kk, kk, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.factorial_succ, pow_succ]
    push_cast [Nat.cast_sub (show 2 * i ≤ Fintype.card V by omega),
      Nat.cast_sub (show 2 * i + 1 ≤ Fintype.card V by omega)]
    field_simp; ring

end MatchingPositivity
