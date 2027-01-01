module

public import PlexMaximum.Rigidity.Skeleton

@[expose] public section

/-! Strip one copy at a time, keeping an arbitrary bounded residual law.
The empirical identities and insertion of a mode are from PerfectCovers.Rigidity. -/

namespace PlexMaximum.Rigidity

open Finset
open NearTransversals (Cell Coord Square IsLatin)
open PerfectCovers.Rigidity
open PerfectCovers.Half (card_cells)
open scoped Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}
variable {f : AddChar G ℂ → ℂ}

/-- Ordinary trials may be removed without moving a heavy atom. -/
theorem remove_trials (hL : IsLatin L) (hn : 2 ≤ n) (hδ : 0 < δ)
    (hf : Bounded f) (S : Finset (Cell n)) :
    Bounded (fun χ => trials L a S χ * f χ) ∧
      ∀ x, 1/2+δ ≤ mass (fun χ => trials L a S χ * f χ) x → 1/2+δ ≤ mass f x := by
  induction S using Finset.induction_on with
  | empty => simpa [trials] using hf
  | @insert p S hp ih =>
    have he : (fun χ => trials L a (insert p S) χ * f χ) =
        fun χ => empirical (sample L p) (trial L a p) χ * (trials L a S χ * f χ) := by
      funext χ
      rw [trials,prod_insert hp,trial_eq hL hn,mul_assoc]
      rfl
    rw [he]
    have hs : 0 < (sample L p).card := by rw [sample_card hL]; omega
    refine ⟨ih.1.mul hs _,fun x hx => ?_⟩
    obtain ⟨z,hz,hz'⟩ := ih.1.extract hδ hs x hx
    rw [trial_zero hL hn hδ p z hz',sub_zero] at hz
    exact ih.2 x hz

/-- Removing the stars records the displacement, even with other copies present. -/
theorem remove_joint (hL : IsLatin L) (hn : 2 ≤ n) (hδ : 0 < δ)
    (hf : Bounded f) (S : Finset (Cell n)) (T : Finset (Coord n)) :
    Bounded (fun χ => joint L a S T χ * f χ) ∧
      ∀ x, 1/2+δ ≤ mass (fun χ => joint L a S T χ * f χ) x →
        ∃ y, 1/2+δ ≤ mass f y ∧ Modes L a T δ (x-y) := by
  induction T using Finset.induction_on with
  | empty =>
    have he : joint L a S ∅ = trials L a S := by funext; simp [joint]
    rw [he]
    obtain ⟨hb,hp⟩ := remove_trials (a := a) hL hn hδ hf S
    refine ⟨hb,fun x hx => ⟨x,hp x hx,0,fun _ _ => rfl,?_,by simp⟩⟩
    simp
  | @insert v T hv ih =>
    have he : (fun χ => joint L a S (insert v T) χ * f χ) =
        fun χ => empirical (cells L v) (defect L a) χ * (joint L a S T χ * f χ) := by
      funext χ
      simp only [joint,prod_insert hv,star_eq hL hn,mul_assoc]
    rw [he]
    have hs : 0 < (cells L v).card := by rw [card_cells hL]; omega
    refine ⟨ih.1.mul hs _,fun x hx => ?_⟩
    obtain ⟨z,hz,hz'⟩ := ih.1.extract hδ hs x hx
    rw [card_cells hL] at hz'
    obtain ⟨y,hy,hu⟩ := ih.2 _ hz
    rw [show x - z - y = x - y - z by abel] at hu
    exact ⟨y,hy,hu.insert hv hz'⟩

/-- A strict majority is unique, so all copies have the same total displacement. -/
theorem modes_unique (hL : IsLatin L) (hn : 2 ≤ n) (hδ : 0 < δ)
    {x y : G} (hx : Modes L a E δ x) (hy : Modes L a E δ y) : x = y := by
  obtain ⟨μ,hμ,rfl,bμ⟩ := hx
  obtain ⟨ν,hν,rfl,bν⟩ := hy
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ E
  · by_contra he
    have hs : cells L v ⊆ centered L a μ v ∪ centered L a ν v := by
      intro p hp
      by_cases h : defect L a p = μ v
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,sub_ne_zero.mpr (fun hh => he (h.symm.trans hh))⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hp,sub_ne_zero.mpr h⟩)
    have hc := (card_le_card hs).trans (card_union_le _ _)
    rw [card_cells hL] at hc
    have hi : (n:ℝ) ≤ ((centered L a μ v).card:ℝ) + (centered L a ν v).card := by
      exact_mod_cast hc
    have hn' : 0 < n := by omega
    linarith [bμ _ hv,bν _ hv,mul_pos hδ (show (0:ℝ) < n by positivity)]
  exact (hμ v hv).trans (hν v hv).symm

/-- A heavy atom of a positive convolution power is an integer multiple
of the heavy atom of a single copy. No cancellation of that integer is used. -/
theorem power_modes (hL : IsLatin L) (hn : 2 ≤ n) (hδ : 0 < δ)
    (S : Finset (Cell n)) (T : Finset (Coord n)) {r : ℕ} (hr : 1 ≤ r) :
    Bounded (fun χ => joint L a S T χ ^ r) ∧
      ∀ x, 1/2+δ ≤ mass (fun χ => joint L a S T χ ^ r) x →
        ∃ s, Modes L a T δ s ∧ x = r • s ∧ 1/2+δ ≤ mass (joint L a S T) s := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp only [pow_one,one_smul]
    obtain ⟨hb,hm⟩ := joint_modes (a := a) hL hn hδ S T
    exact ⟨hb,fun x hx => ⟨x,hm x hx,rfl,hx⟩⟩
  | succ k _ ih =>
    simp only [pow_succ']
    obtain ⟨hb,hm⟩ := remove_joint (a := a) hL hn hδ ih.1 S T
    refine ⟨hb,fun x hx => ?_⟩
    obtain ⟨y,hy,hu⟩ := hm x hx
    obtain ⟨s,hs,hy',hh⟩ := ih.2 y hy
    have he := modes_unique hL hn hδ hu hs
    refine ⟨s,hs,?_,hh⟩
    rw [succ_nsmul,add_comm,← hy']
    exact sub_eq_iff_eq_add.mp he

/-- Moving the target through the power in the inverse transform. -/
theorem powerLaw_joint (r : ℕ) (L : Square n) (a : Coord n → G) (E : Finset (Coord n)) :
    powerLaw r L a E =
      mass (fun χ => joint L a (ordinary L E) E χ ^ r) (r • (∑ v, a v)) := by
  have he (χ : AddChar G ℂ) (z : G) : χ (r • z) = (χ z)^r := by
    induction r with
    | zero => simp
    | succ k ih => rw [succ_nsmul,χ.map_add_eq_mul,ih,pow_succ]
  simp only [powerLaw,mass,term,mul_assoc,joint,trials,he,map_pow,mul_pow]

theorem pullback {r : ℕ} (hr : 1 ≤ r) : Pullback r := by
  intro n G _ _ L a E C δ d hh
  have hn : 2 ≤ n := le_trans (by decide : 2 ≤ 100) d.large
  rw [powerLaw_joint] at hh
  obtain ⟨s,⟨μ,ho,rfl,hb⟩,he,hp⟩ :=
    (power_modes (a := a) d.latin hn d.pos (ordinary L E) E hr).2 _ hh
  refine ⟨μ,⟨ho,hb⟩,?_,hp⟩
  simp only [Pi.sub_apply,sum_sub_distrib,smul_sub,he,sub_self]

end

end PlexMaximum.Rigidity
