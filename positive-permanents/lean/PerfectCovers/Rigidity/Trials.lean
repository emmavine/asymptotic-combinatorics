module

public import PerfectCovers.Rigidity.Peaks
public import PerfectCovers.Rigidity.Incidence

@[expose] public section

/-! The distinguished atom forces all exceptional modes and their exact sum. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

open PerfectCovers.Half

def trial (L : Square n) (a : Coord n → G) (p q : Cell n) : G :=
  if q = p then defect L a p else 0

def sample (L : Square n) (p : Cell n) : Finset (Cell n) := cells L (vertex L p 0)

def trials (L : Square n) (a : Coord n → G) (S : Finset (Cell n)) (χ : AddChar G ℂ) : ℂ :=
  ∏ p ∈ S, cellFactor L a χ p

def joint (L : Square n) (a : Coord n → G) (S : Finset (Cell n))
    (T : Finset (Coord n)) (χ : AddChar G ℂ) : ℂ :=
  (∏ v ∈ T, starFactor L a χ v)*trials L a S χ

theorem empirical_eq {ι : Type} {s : Finset ι} (d : ι → G) (χ : AddChar G ℂ)
    (hs : 0 < s.card) : empirical s d χ =
      1 + (∑ p ∈ s, (χ (d p) - 1)) / (s.card:ℂ) := by
  rw [empirical,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_div,
    div_self (by exact_mod_cast hs.ne' : (s.card:ℂ) ≠ 0)]
  ring

theorem sample_card (hL : IsLatin L) (p : Cell n) : (sample L p).card = n := card_cells hL _

theorem trial_eq (hL : IsLatin L) (hn : 2 ≤ n) (p : Cell n) (χ : AddChar G ℂ) :
    cellFactor L a χ p = empirical (sample L p) (trial L a p) χ := by
  rw [empirical_eq _ _ (by rw [sample_card hL]; omega),sample_card hL,cellFactor,
    sum_eq_single_of_mem p (show p ∈ sample L p from incident _ _ _)]
  · simp [trial]
  intro q _ h
  simp [trial,h]

theorem star_eq (hL : IsLatin L) (hn : 2 ≤ n) (v : Coord n) (χ : AddChar G ℂ) :
    starFactor L a χ v = empirical (cells L v) (defect L a) χ := by
  rw [empirical_eq _ _ (by rw [card_cells hL]; omega),card_cells hL,starFactor]

theorem trial_zero (hL : IsLatin L) (hn : 2 ≤ n) (hδ : 0 < δ) (p : Cell n) (z : G)
    (hz : (((sample L p).filter fun q => trial L a p q - z ≠ 0).card : ℝ)
      ≤ (1/2-δ)*(sample L p).card) : z = 0 := by
  by_contra he
  have hsub : (sample L p).erase p ⊆ (sample L p).filter fun q => trial L a p q - z ≠ 0 := by
    intro q hq
    obtain ⟨hne,hm⟩ := mem_erase.mp hq
    exact mem_filter.mpr ⟨hm,by simp [trial,hne,he]⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (show p ∈ sample L p from incident _ _ _),sample_card hL] at hc
  rw [sample_card hL] at hz
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_sub (by omega),Nat.cast_one] at ht
  nlinarith

theorem trials_bounded (hL : IsLatin L) (hn : 2 ≤ n) (hδ : 0 < δ)
    (S : Finset (Cell n)) :
    Bounded (trials L a S) ∧ ∀ x, 1/2+δ ≤ mass (trials L a S) x → x = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    have he : trials L a ∅ = fun _ => 1 := by ext; simp [trials]
    rw [he]
    refine ⟨bounded_empty,fun x h => ?_⟩
    by_contra hne
    rw [mass_empty,if_neg hne] at h
    linarith
  | @insert p S hp ih =>
    have he : trials L a (insert p S) =
        fun χ => empirical (sample L p) (trial L a p) χ * trials L a S χ := by
      funext χ
      rw [trials,prod_insert hp,trial_eq hL hn]
      rfl
    rw [he]
    have hs : 0 < (sample L p).card := by rw [sample_card hL]; omega
    refine ⟨ih.1.mul hs _,fun x hx => ?_⟩
    obtain ⟨z,hz,hz'⟩ := ih.1.extract hδ hs x hx
    exact (sub_eq_zero.mp (ih.2 _ hz)).trans (trial_zero hL hn hδ p z hz')

end

end PerfectCovers.Rigidity
