module

public import PerfectCovers.Rounding.Statement

@[expose] public section

/-! Quantifier order and the three reductions needed to construct the catalogue. -/

namespace PerfectCovers.Half.Round

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {u v w z : Point n}
  {A B : Finset (Point n)} {K M N P R δ ε : ℝ}

def AnalysisStep : Prop :=
  ∀ {n : ℕ} {L : Square n} {A : Finset (Point n)} {K δ ε : ℝ},
    0 < n → IsLatin L → 0 < δ → 0 < K → ε ≤ δ/16 → ε ≤ 1/10000 →
    2000000*(120*K) < n → 34*(120*K)/n ≤ ε →
    SeparationFacts (graph L) ε AllBlocks → Dense L δ K ε A →
    Pool L A (Stability.keep L A K) (120*K)

def ClosureStep : Prop :=
  ∀ {n : ℕ} {L : Square n} {A B : Finset (Point n)} {P : ℝ}, Pool L A B P →
    ∃ (H : Type) (_ : Fintype H) (p s : H → Point n),
      Function.Injective p ∧ (∀ g, p g ∈ A) ∧ (∀ u ∈ B, ∃ g, p g = u) ∧
      (∀ g, Rays (400*P) (scaled (p g)) (s g)) ∧ ClosedFamily L P s

def AlgebraStep : Prop :=
  ∀ {n : ℕ} {L : Square n} {P : ℝ} {H : Type} {s : H → Point n}, ClosedFamily L P s →
    ∃ _ : AddCommGroup H, ∀ g h : H, Rays (20000*P) (s (g+h)) (s g * s h)

theorem of_steps (hs : FineSeparation) (ha : AnalysisStep)
    (hc : ClosureStep) (hg : AlgebraStep) : Rounding := by
  intro δ K hd hk
  obtain ⟨t,ht,sep⟩ := hs
  refine ⟨min t (min (δ/16) (1/10000)),20000*(120*K),by positivity,by positivity,?_⟩
  intro ε he he'
  obtain ⟨het,hed,hec⟩ : ε ≤ t ∧ ε ≤ δ/16 ∧ ε ≤ 1/10000 := by
    simpa only [le_min_iff] using he'
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2000000*(120*K)) (34*(120*K)/ε))
  refine ⟨N+1,by omega,?_⟩
  intro n hn L A hL den
  have hn' : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn'
  have hl := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast (show N ≤ n by omega))
  obtain ⟨hp,hq⟩ := max_lt_iff.mp hl
  have hr : 34*(120*K)/n ≤ ε := by
    rw [div_le_iff₀ hnr,mul_comm ε]
    exact (div_lt_iff₀ he).mp hq |>.le
  have fs := (sep ε he het n hn').1 _ (graph_polystochastic hL)
  obtain ⟨H,fin,p,s,hi,hm,hu,hray,cl⟩ := hc (ha hn' hL hd hk hed hec hp hr fs den)
  obtain ⟨grp,hmul⟩ := hg cl
  refine ⟨H,grp,fin,p,s,hi,hm,hu,?_,?_,hmul⟩
  · intro g
    exact ⟨(cl.good g).1,(cl.good g).2.trans
      (mul_le_mul_of_nonneg_right (by linarith : 4*(120*K) ≤ 20000*(120*K)) hnr.le)⟩
  intro g i
  obtain ⟨c,hc,he⟩ := hray g i
  exact ⟨c,hc,he.trans (by linarith)⟩

end

end PerfectCovers.Half.Round
