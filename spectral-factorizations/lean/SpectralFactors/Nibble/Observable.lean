module

public import SpectralFactors.Nibble.Terms
public import SpectralFactors.Nibble.Weight
public import SpectralFactors.Nibble.ProbScale

@[expose] public section

/-! Locality and oscillation of survivor counts. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

variable {C B L : Type} [Fintype C] [Fintype B] [Fintype L] {d D : ℕ} {a z : ℝ}

namespace Frame

variable (A : Frame C B L d D)

/-- The survivor count is defined also on outcomes with collisions. -/
def score (V : Finset C) (j : C ⊕ L) (ω : B → Bool) : ℝ :=
  (A.termsLeft (A.lose V (marks ω)) j).card

lemma kept {V s : Finset C} {j : C ⊕ L} {ω : B → Bool} :
    s ∈ A.termsLeft (A.lose V (marks ω)) j ↔
      s ∈ A.termsLeft V j ∧ ∀ b ∈ A.touch s, ω b = false := by
  simp only [termsLeft, mem_filter, A.mem_of_lose, disjoint_right, mem_marks]
  simp [and_assoc]

lemma score_dep (R : Coins B) (V : Finset C) (j : C ⊕ L) :
    R.space.DependsOn (A.score V j) ↑(A.support j) := by
  intro ω η h
  have he : A.termsLeft (A.lose V (marks ω)) j = A.termsLeft (A.lose V (marks η)) j := by
    ext s
    rw [A.kept, A.kept]
    apply and_congr_right
    intro hs
    refine forall_congr' fun b => forall_congr' fun hb => ?_
    have hb' : b ∈ A.support j := by
      obtain ⟨c,hc,hbc⟩ := A.mem_touch.mp hb
      exact A.mem_touch.mpr ⟨c, A.mem_points.mpr ⟨s,(mem_filter.mp hs).1,hc⟩, hbc⟩
    rw [h b hb']
  unfold score
  rw [he]

lemma loss_size {V : Finset C} {j : C ⊕ L} {ω η : B → Bool} {b : B}
    (h : ∀ b' : B, b' ≠ b → ω b' = η b') :
    (A.termsLeft (A.lose V (marks ω)) j \ A.termsLeft (A.lose V (marks η)) j).card ≤ 3 := by
  let s := A.termsLeft (A.lose V (marks ω)) j \ A.termsLeft (A.lose V (marks η)) j
  have wit (u : Finset C) (hu : u ∈ s) : ∃ c ∈ u, c ∈ A.cells b := by
    have hu' := A.kept.mp (mem_sdiff.mp hu).1
    by_contra hn
    apply (mem_sdiff.mp hu).2
    refine A.kept.mpr ⟨hu'.1, fun b' hb' => ?_⟩
    have hne : b' ≠ b := by
      intro he
      subst b'
      exact hn (A.mem_touch.mp hb')
    rw [← h _ hne]
    exact hu'.2 _ hb'
  by_cases hs : s.Nonempty
  · obtain ⟨u, hu⟩ := hs
    obtain ⟨c, _, _⟩ := wit u hu
    let : Nonempty C := ⟨c⟩
    choose! f hf hf' using wit
    have hinj : Set.InjOn f ↑s := by
      intro u hu v hv he
      by_contra hne
      have hdis := A.term_disjoint j (mem_filter.mp (mem_sdiff.mp hu).1).1
        (mem_filter.mp (mem_sdiff.mp hv).1).1 hne
      exact disjoint_left.mp hdis (hf u hu) (by rw [he]; exact hf v hv)
    rw [← A.triple b]
    exact card_le_card_of_injOn f (fun u hu => hf' u hu) hinj
  · change s.card ≤ 3
    rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
    decide

lemma score_bd (R : Coins B) (V : Finset C) (j : C ⊕ L) :
    R.space.BoundedDiff (A.score V j) (fun _ => 3) := by
  have one (ω η : B → Bool) (b : B) (h : ∀ b', b' ≠ b → ω b' = η b') :
      A.score V j ω ≤ A.score V j η + 3 := by
    let s := A.termsLeft (A.lose V (marks ω)) j
    let t := A.termsLeft (A.lose V (marks η)) j
    have hs : s ⊆ t ∪ (s \ t) := by
      intro u hu
      by_cases ht : u ∈ t
      · exact mem_union_left _ ht
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,ht⟩)
    have hh := (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (A.loss_size (V := V) (j := j) h) _))
    unfold score
    exact_mod_cast hh
  intro b ω η h
  exact abs_le.mpr ⟨by linarith [one η ω b (fun j hj => (h j hj).symm)],
    by linarith [one ω η b h]⟩

lemma score_tails (q : Scale d D a) (hz : a ≤ z)
    (R : Coins B) (hr : R.rate = rate D a z) (V : Finset C) (j : C ⊕ L) :
    R.space.prob (fun ω => tol d a ≤ |A.score V j ω - R.space.expect (A.score V j)|) ≤
      ticket a * exp (-(2 * load a * (A.support j).card)) := by
  have ht := (pow_pos q.pos 24).le
  have ht' : a ^ 24 ≤ 1 / 3 := (q.pow_small (by decide)).trans (by norm_num)
  refine (R.tails (A.score_bd R V j) (A.score_dep R V j) (tol d a) ht ht').trans ?_
  rw [hr]
  exact q.test_rule hz (A.support_size q j)

end Frame

end

end SpectralFactors.Nibble
