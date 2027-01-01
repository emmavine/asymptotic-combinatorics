module

public import ArrayPermanents.Extrema.Independent

@[expose] public section

/-! Majority shifts and the loss of concentration under successive convolutions. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open PerfectCovers.Rigidity (mass)

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G}

def starMiss (w : Weights d n) (a : Labels d n G) (μ : Coord d n → G) (p : Coord d n) :=
  miss (star p) (toss w) (defect a) (μ p)

def excess (w : Weights d n) (a : Labels d n G) (μ : Coord d n → G)
    (S : Finset (Cell d n)) (E : Finset (Coord d n)) :=
  (∑ x ∈ S, toss w x * outside a x) + ∑ p ∈ E, starMiss w a μ p

structure Shifts (w : Weights d n) (a : Labels d n G) (E : Finset (Coord d n))
    (μ : Coord d n → G) (α : ℝ) : Prop where
  fixed : ∀ p ∉ E, μ p = 0
  total : ∑ p, μ p = balance a
  small : ∀ p ∈ E, starMiss w a μ p ≤ 1-α
  penalty : law w a E + (2*α-1)*excess w a μ (ordinary E) E ≤ 1

theorem extract_all (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (S : Finset (Cell d n)) (E : Finset (Coord d n)) (hα : 1/2 < α) :
    ∀ z, α ≤ mass (joint w a S E) z →
      ∃ μ : Coord d n → G, (∀ p ∉ E, μ p = 0) ∧ (∑ p, μ p) = z ∧
        (∀ p ∈ E, starMiss w a μ p ≤ 1-α) ∧
        mass (joint w a S E) z + (2*α-1)*excess w a μ S E ≤ 1 := by
  induction E using Finset.induction_on with
  | empty =>
    rw [show joint w a S ∅ = trialProduct w a S by funext; simp [joint]]
    intro z hz
    obtain ⟨h0,hp⟩ := (trial_bounded hd hn hw a S).2 α hα z hz
    exact ⟨0,fun _ _ => rfl,by simp [h0],by simp,by simpa [excess] using hp⟩
  | @insert p E hp ih =>
    rw [joint_insert hd hn hw a S hp]
    intro z hz
    obtain ⟨r,hr,hr',hh⟩ := sampling_extract (star_sample hd hn hw p)
      (joint_bounded hd hn hw a S E) hα z hz
    obtain ⟨μ,hμ,hz',hs,he⟩ := ih _ hr
    let ν := Function.update μ p r
    have hu (q : Coord d n) (hq : q ≠ p) : starMiss w a ν q = starMiss w a μ q := by
      simp only [starMiss,ν,Function.update_of_ne hq]
    have hv : starMiss w a ν p = miss (star p) (toss w) (defect a) r := by
      simp only [starMiss,ν,Function.update_self]
    refine ⟨ν,?_,?_,?_,?_⟩
    · intro q hq
      rw [mem_insert,not_or] at hq
      obtain ⟨hne,hout⟩ := hq
      rw [show ν q = μ q from Function.update_of_ne hne _ _,hμ q hout]
    · have hsum : ∑ q, ν q = r + ∑ q, μ q := by
        rw [← add_sum_erase _ ν (mem_univ p),← add_sum_erase _ μ (mem_univ p),hμ p hp,
          zero_add,show ν p = r from Function.update_self _ _ _]
        exact congrArg (r + ·) (sum_congr rfl fun q hq =>
          Function.update_of_ne (mem_erase.mp hq).1 _ _)
      rw [hsum,hz',add_sub_cancel]
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq'
      · exact hv.trans_le hr'
      exact (hu q (fun h => hp (h ▸ hq'))).trans_le (hs q hq')
    have ht : excess w a ν S (insert p E) =
        excess w a μ S E + miss (star p) (toss w) (defect a) r := by
      have hh' : ∑ q ∈ E, starMiss w a ν q = ∑ q ∈ E, starMiss w a μ q :=
        sum_congr rfl fun q hq => hu q (fun h => hp (h ▸ hq))
      rw [excess,excess,sum_insert hp,hh',hv]
      ring
    rw [ht]
    linarith

theorem shifts_exist (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (hα : 1/2 < α) (hl : α ≤ law w a E) :
    ∃ μ : Coord d n → G, Shifts w a E μ α := by
  obtain ⟨μ,hf,ht,hs,hp⟩ := extract_all hd hn hw a (ordinary E) E hα (balance a) hl
  exact ⟨μ,hf,ht,hs,hp⟩

def corrected (a : Labels d n G) (μ : Coord d n → G) : Labels d n G :=
  fun i t => a i t - μ (i,t)

theorem Shifts.balanced (hs : Shifts w a E μ α) : balance (corrected a μ) = 0 := by
  simp only [balance,corrected,sum_sub_distrib]
  have hh := hs.total
  rw [Fintype.sum_prod_type] at hh
  exact sub_eq_zero.mpr hh.symm

end

end ArrayPermanents.Extrema
