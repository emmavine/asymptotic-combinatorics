module

public import PlexMaximum.Rigidity.Statement
public import PerfectCovers.Rigidity.Extraction

@[expose] public section

/-! Separate geometric bounds from the Fourier target and from exact balance.
The thresholds are those of PerfectCovers.Rigidity.Skeleton. -/

namespace PlexMaximum.Rigidity

open Finset
open NearTransversals (Cell Coord Square IsLatin)
open PerfectCovers (editDistance)
open PerfectCovers.Rigidity
open scoped Classical

noncomputable section

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

/-- Geometric input. The first power need not have an atom at the sum of the labels. -/
structure Bounds (L : Square n) (a : Coord n → G) (E : Finset (Coord n))
    (C : ℕ) (δ : ℝ) : Prop where
  latin : IsLatin L
  large : 100 ≤ n
  sparse : 100 * (C^2 + 10*C) ≤ n
  gap : 3 * (C:ℝ) < δ*n
  pos : 0 < δ
  order : Fintype.card G ≤ n+C
  images : ∀ i, n ≤ (univ.image (part a i)).card + C
  bound : E.card ≤ C
  total : (badCells L a).card ≤ C*n
  localRate : ∀ v ∉ E, ((badStar L a v).card : ℝ) ≤ (1/100)*n

/-- Only the local majority assertions, without a prescribed target. -/
structure Profile (L : Square n) (a : Coord n → G) (E : Finset (Coord n))
    (δ : ℝ) (μ : Coord n → G) : Prop where
  outside : ∀ v ∉ E, μ v = 0
  small : ∀ v ∈ E, ((centered L a μ v).card : ℝ) ≤ (1/2-δ)*n

def Pullback (r : ℕ) : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {L : Square n} {a : Coord n → G}
    {E : Finset (Coord n)} {C : ℕ} {δ : ℝ}, Bounds L a E C δ → 1/2+δ ≤ powerLaw r L a E →
      ∃ μ, Profile L a E δ μ ∧ r • (∑ v, (a-μ) v) = 0 ∧
        1/2+δ ≤ PerfectCovers.Rigidity.mass (joint L a (ordinary L E) E) (∑ v, μ v)

def CorrectLabels : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {L : Square n} {a μ : Coord n → G}
    {E : Finset (Coord n)} {C : ℕ} {δ : ℝ}, Bounds L a E C δ → Profile L a E δ μ →
      Regular L (a - μ)

def BoundAtoms : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {L : Square n} {a μ : Coord n → G}
    {E : Finset (Coord n)} {C : ℕ} {δ : ℝ}, Bounds L a E C δ → Profile L a E δ μ →
      Regular L (a - μ) → n < Fintype.card G → ∀ x : G,
        PerfectCovers.Rigidity.mass (joint L a (ordinary L E) E) x ≤ 1/2

def Rebuild (r : ℕ) : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {L : Square n} {a μ : Coord n → G}
    {E : Finset (Coord n)} {C : ℕ} {δ : ℝ}, Bounds L a E C δ → Profile L a E δ μ →
      r • (∑ v, (a-μ) v) = 0 → Regular L (a - μ) → Fintype.card G ≤ n →
      ∃ A : Square n, Admissible r A ∧ (editDistance L A:ℝ) ≤ (2*C+1)*n

theorem assemble {r : ℕ} (ex : Pullback r) (corr : CorrectLabels) (no : BoundAtoms)
    (recn : Rebuild r) : PowerRigidity r := by
  intro δ hδ
  refine ⟨1/100,by norm_num,?_⟩
  intro C
  obtain ⟨k,hk⟩ := exists_nat_gt (3*(C:ℝ)/δ)
  refine ⟨2*C+1,by positivity,100 + 100*(C^2+10*C) + k,by omega,?_⟩
  intro n hn L G _ _ a E hL hQ hi hE hm hs hp
  have hn' : 3 * (C:ℝ) < δ*n := by
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp (hk.trans_le (by exact_mod_cast (show k ≤ n by omega)))
  have d : Bounds L a E C δ := ⟨hL,by omega,by omega,hn',hδ,hQ,hi,hE,hm,hs⟩
  obtain ⟨μ,u,hbal,hh⟩ := ex d hp
  have t := corr d u
  by_cases h : n < Fintype.card G
  · linarith [no d u t h (∑ v, μ v)]
  exact recn d u hbal t (le_of_not_gt h)

end

end PlexMaximum.Rigidity
