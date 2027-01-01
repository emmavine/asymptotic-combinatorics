module

public import SpectralFactors.Nibble.Frame
public import ArcMarginals.Common.LocalLemma

@[expose] public section

/-! Local lemma with a uniform incidence budget. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals ArcMarginals.LocalLemma

/-- Cost of excluding events with a common local lemma weight. -/
lemma factor_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    exp (-(2 * x)) ≤ 1 - x := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * x))
    (show 0 ≤ 1 - x by linarith)]

lemma product_lower {E : Type} (s : Finset E) {x w : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (h : x * s.card ≤ w) :
    exp (-(2 * w)) ≤ ∏ _e ∈ s, (1 - x) := by
  refine le_trans ?_ (prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun _ _ => factor_lower hx hx'))
  rw [prod_const, ← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith)

lemma support_bound {E I : Type} [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq I] (dep : E → Finset I)
    {k : ℕ} (h : ∀ i, (univ.filter fun e => i ∈ dep e).card ≤ k)
    (s : Finset I) (t : Finset E) (ht : ∀ e ∈ t, ∃ i ∈ s, i ∈ dep e) :
    t.card ≤ s.card * k := by
  have hs : t ⊆ s.biUnion (fun i => univ.filter fun e => i ∈ dep e) := by
    intro e he
    obtain ⟨i,hi,hei⟩ := ht e he
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hei⟩⟩
  exact (card_le_card hs).trans (union_size _ _ _ (fun i _ => h i))

theorem local_mass (P : FinProd) {E : Type} [Fintype E]
    (A : E → P.Outcome → Prop) (dep : E → Finset P.ι)
    (hdep : ∀ e, P.DependsOn (A e) (dep e)) (hne : ∀ e, (dep e).Nonempty)
    {k : ℕ} (hcnt : ∀ i, (univ.filter fun e => i ∈ dep e).card ≤ k)
    {x w : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hw : x * k ≤ w)
    (hp : ∀ e, P.prob (A e) ≤ x * exp (-(2 * w * (dep e).card))) :
    exp (-(2 * w * Fintype.card P.ι)) ≤ P.prob (fun ω => ∀ e, ¬ A e ω) := by
  have estimate (s : Finset P.ι) (t : Finset E)
      (ht : ∀ e ∈ t, ∃ i ∈ s, i ∈ dep e) :
      exp (-(2 * w * s.card)) ≤ ∏ _e ∈ t, (1 - x) := by
    rw [mul_assoc]
    apply product_lower t hx hx'
    have hc : (t.card : ℝ) ≤ s.card * (k : ℝ) := by
      exact_mod_cast support_bound dep hcnt s t ht
    calc
      _ ≤ x * (s.card * (k : ℝ)) := mul_le_mul_of_nonneg_left hc hx
      _ = x * k * s.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)
  have hn (e : E) :
      P.prob (A e) ≤ x * ∏ _f ∈ neighbors P dep e, (1 - x) := by
    refine (hp e).trans (mul_le_mul_of_nonneg_left (estimate _ _ ?_) hx)
    intro f hf
    exact not_disjoint_iff.mp (mem_filter.mp hf).2.2
  have hfull := estimate univ univ (by
    intro e _
    obtain ⟨i,hi⟩ := hne e
    exact ⟨i, mem_univ _, hi⟩)
  rw [card_univ] at hfull
  refine hfull.trans ?_
  simpa only [mem_univ, forall_true_left] using
    asymmetric P A dep hdep (fun _ => x) (fun _ => ⟨hx,by linarith⟩) hn univ

end

end SpectralFactors.Nibble
