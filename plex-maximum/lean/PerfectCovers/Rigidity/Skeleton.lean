module

public import PerfectCovers.Rigidity.Statement

@[expose] public section

/-! Quantitative steps separating the law, incidence arguments and reconstruction. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

def part (a : Coord n → G) (i : Fin 3) : Fin n → G := fun x => a (i,x)

def centered (L : Square n) (a μ : Coord n → G) (v : Coord n) : Finset (Cell n) :=
  (cells L v).filter fun p => defect L a p - μ v ≠ 0

structure Data (L : Square n) (a : Coord n → G) (E : Finset (Coord n))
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
  high : 1/2+δ ≤ law L a E

structure Majorities (L : Square n) (a : Coord n → G) (E : Finset (Coord n))
    (δ : ℝ) (μ : Coord n → G) : Prop where
  outside : ∀ v ∉ E, μ v = 0
  balance : ∑ v, a v = ∑ v, μ v
  small : ∀ v ∈ E, ((centered L a μ v).card : ℝ) ≤ (1/2-δ)*n

structure Regular (L : Square n) (b : Coord n → G) : Prop where
  inj : ∀ i, Function.Injective (part b i)
  small : ∀ v, ((badStar L b v).card : ℝ) ≤ (1/2)*n

def Extraction : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {L : Square n} {a : Coord n → G}
    {E : Finset (Coord n)} {C : ℕ} {δ : ℝ}, Data L a E C δ → ∃ μ, Majorities L a E δ μ

def Correction : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {L : Square n} {a μ : Coord n → G}
    {E : Finset (Coord n)} {C : ℕ} {δ : ℝ}, Data L a E C δ → Majorities L a E δ μ →
      Regular L (a - μ)

def NoExcess : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {L : Square n} {a μ : Coord n → G}
    {E : Finset (Coord n)} {C : ℕ} {δ : ℝ}, Data L a E C δ → Majorities L a E δ μ →
      Regular L (a - μ) → n < Fintype.card G → law L a E ≤ 1/2

def Reconstruction : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {L : Square n} {a μ : Coord n → G}
    {E : Finset (Coord n)} {C : ℕ} {δ : ℝ}, Data L a E C δ → Majorities L a E δ μ →
      Regular L (a - μ) → Fintype.card G ≤ n →
      ∃ A : Square n, Admissible A ∧ (editDistance L A:ℝ) ≤ (2*C+1)*n

theorem of_steps (ex : Extraction) (corr : Correction) (no : NoExcess)
    (recn : Reconstruction) : DefectRigidity := by
  intro δ hδ
  refine ⟨1/100,by norm_num,?_⟩
  intro C
  obtain ⟨k,hk⟩ := exists_nat_gt (3*(C:ℝ)/δ)
  refine ⟨2*C+1,by positivity,100 + 100*(C^2+10*C) + k,by omega,?_⟩
  intro n hn L G _ _ a E hL hQ hi hE hm hs hp
  have hn' : 3 * (C:ℝ) < δ*n := by
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp (hk.trans_le (by exact_mod_cast (show k ≤ n by omega)))
  have d : Data L a E C δ := ⟨hL,by omega,by omega,hn',hδ,hQ,hi,hE,hm,hs,hp⟩
  obtain ⟨μ,u⟩ := ex d
  have r := corr d u
  by_cases h : n < Fintype.card G
  · linarith [no d u r h]
  exact recn d u r (le_of_not_gt h)

end

end PerfectCovers.Rigidity
