module

public import SpectralFactors.Vertex.Wall

@[expose] public section

/-! Mean and coordinate oscillations of the boundary test. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Sample

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G H : Edges V} {U T S e : Finset V} {x y : V} {B D a p q h k : ℝ}
variable (R : Sample P V)

def score (G : Edges V) (T : Finset V) (h : ℝ) (ω : P.Outcome) :=
  R.wall G T ω - 32*h*(R.sel T ω).card

lemma score_mean (hg : Simple G) (hu : Carried G U)
    (hb : ∀ i, ((R.bag U i).card : ℝ) ≤ B)
    (hp : 0 ≤ p) (hlo : ∀ x ∈ U, p ≤ R.density x ∧ R.density x ≤ q)
    (hex : Expands G U a) (hc : 2*B ≤ a) (hh : 0 ≤ h)
    (hhq : 64*h*q ≤ p^2*a) (hs : T ⊆ U) (ht : T.card ≤ (U \ T).card) :
    0 ≤ P.expect (R.score G T h) := by
  have hw := R.wall_mean hg hu hb hp (fun x hx => (hlo x hx).1) T
  have hl := (expands_small hg hu).mp hex T hs ht
  have hm := (R.interval (S:=T) fun x hx => hlo x (hs hx)).2
  have h₁ := mul_le_mul_of_nonneg_left hl (sq_nonneg p)
  have h₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 32*h by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hhq (Nat.cast_nonneg T.card)
  have h₄ := mul_le_mul_of_nonneg_right hc (show 0 ≤ p^2 * T.card by positivity)
  unfold score
  rw [Average.sub, Average.smul, R.mean]
  linarith only [hw,h₁,h₂,h₃,h₄]

def effect (G : Edges V) (T : Finset V) (h : ℝ) (i : P.ι) :=
  Blocks.freq (cut G T) R.uses i + 32*h*(R.bag T i).card

lemma score_bd (G : Edges V) (T : Finset V) (hh : 0 ≤ h) :
    P.BoundedDiff (R.score G T h) (R.effect G T h) := by
  intro i ω η he
  have hw := Blocks.count (cut G T) R.uses R.survives (fun e _ => R.survival_dep e) i ω η he
  have hc := R.count_diff T i ω η he
  have ha := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 32*h)
  have hw' : |R.wall G T ω - R.wall G T η| ≤ Blocks.freq (cut G T) R.uses i := hw
  change 32*h * |((R.sel T ω).card : ℝ) - (R.sel T η).card| ≤ 32*h * (R.bag T i).card at ha
  have hv : |32*h*(R.sel T ω).card - 32*h*(R.sel T η).card| ≤ 32*h*(R.bag T i).card := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 32*h)]
    exact ha
  unfold score effect
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hw' hv)

lemma effect_nonneg (G : Edges V) (T : Finset V) (hh : 0 ≤ h) (i : P.ι) :
    0 ≤ R.effect G T h i :=
  add_nonneg (Blocks.freq_nonneg _ _ _) (by positivity)

lemma effect_upper (hu : Carried G U) (ht : T ⊆ U)
    (hb : ∀ i, ((R.bag U i).card : ℝ) ≤ B)
    (hd : ∀ x, (deg G x : ℝ) ≤ D) (hh : 0 ≤ h) (hhD : 32*h ≤ D)
    (i : P.ι) : R.effect G T h i ≤ 2 * B * D := by
  have hF : Blocks.freq (cut G T) R.uses i ≤ B*D := by
    refine (Blocks.cover ((R.bag U i).biUnion (starAt G)) ?_).trans ?_
    · intro e he hi
      obtain ⟨x,hx,hkey⟩ := mem_image.mp hi
      have heg := cut_sub _ _ he
      exact mem_biUnion.mpr ⟨x,(R.mem_bag).mpr ⟨hu _ heg hx,hkey⟩,mem_star.mpr ⟨heg,hx⟩⟩
    · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      apply (sum_le_sum (s:=R.bag U i) (fun x _ => hd x)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hb i) (by linarith)
  have hc := (Nat.cast_le.mpr (card_le_card (R.bag_mono ht i))).trans (hb i)
  have hh' := mul_le_mul hhD hc (Nat.cast_nonneg _) (by linarith)
  unfold effect
  linarith only [hF,hh']

lemma effect_total (hg : Simple G) (T : Finset V)
    (hd : ∀ x, (deg G x : ℝ) ≤ D) (hhD : 32*h ≤ D) :
    (∑ i, R.effect G T h i) ≤ 3 * D * T.card := by
  have hF : (∑ i, Blocks.freq (cut G T) R.uses i) ≤ 2 * (cut G T).card :=
    Blocks.total_le _ _ (fun e he => by
      exact_mod_cast (R.uses_card e).trans_eq (hg e (cut_sub _ _ he)))
  have ht : ((cut G T).card : ℝ) ≤ D * T.card := by
    refine (Nat.cast_le.mpr (deg_le_cut_sum G T)).trans ?_
    rw [Nat.cast_sum]
    exact (sum_le_sum (s:=T) (fun x _ => hd x)).trans_eq (by simp [mul_comm])
  unfold effect
  rw [sum_add_distrib,← mul_sum,R.spread]
  linarith only [ht,hF,mul_le_mul_of_nonneg_right hhD (Nat.cast_nonneg T.card)]

end Sample

end

end SpectralFactors
