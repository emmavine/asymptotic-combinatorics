module

public import PerfectCovers.Rigidity.Trials

@[expose] public section

/-! Removing the observed modes gives a labeling of total sum zero. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

open PerfectCovers.Half

def Modes (L : Square n) (a : Coord n → G) (T : Finset (Coord n)) (δ : ℝ)
    (x : G) : Prop :=
  ∃ μ : Coord n → G, (∀ v ∉ T, μ v = 0) ∧ x = ∑ v, μ v ∧
    ∀ v ∈ T, ((centered L a μ v).card : ℝ) ≤ (1/2-δ)*n

theorem Modes.insert {T : Finset (Coord n)} {x z : G} {v : Coord n}
    (h : Modes L a T δ (x-z)) (hv : v ∉ T)
    (hz : (((cells L v).filter fun p => defect L a p - z ≠ 0).card : ℝ) ≤ (1/2-δ)*n) :
    Modes L a (insert v T) δ x := by
  obtain ⟨u,ho,hs,hb⟩ := h
  let μ : Coord n → G := fun w => u w + if v = w then z else 0
  refine ⟨μ,?_,?_,?_⟩
  · intro w hw
    rw [mem_insert,not_or] at hw
    simp [μ,ho w hw.2,Ne.symm hw.1]
  · simp only [μ,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    exact (sub_eq_iff_eq_add.mp hs)
  intro w hw
  rcases mem_insert.mp hw with he | hm
  · subst w
    simpa [centered,μ,ho v hv] using hz
  have he : v ≠ w := fun h => hv (h ▸ hm)
  simpa [centered,μ,he] using hb w hm

theorem joint_modes (hL : IsLatin L) (hn : 2 ≤ n) (hδ : 0 < δ)
    (S : Finset (Cell n)) (T : Finset (Coord n)) :
    Bounded (joint L a S T) ∧ ∀ x, 1/2+δ ≤ mass (joint L a S T) x → Modes L a T δ x := by
  induction T using Finset.induction_on with
  | empty =>
    have he : joint L a S ∅ = trials L a S := by funext; simp [joint]
    rw [he]
    obtain ⟨hb,hp⟩ := trials_bounded (a := a) hL hn hδ S
    refine ⟨hb,fun x hx => ⟨0,fun _ _ => rfl,?_,by simp⟩⟩
    simp [hp x hx]
  | @insert v T hv ih =>
    have he : joint L a S (insert v T) =
        fun χ => empirical (cells L v) (defect L a) χ * joint L a S T χ := by
      funext χ
      rw [joint,prod_insert hv,star_eq hL hn,mul_assoc]
      rfl
    rw [he]
    have hs : 0 < (cells L v).card := by rw [card_cells hL]; omega
    refine ⟨ih.1.mul hs _,fun x hx => ?_⟩
    obtain ⟨z,hz,hz'⟩ := ih.1.extract hδ hs x hx
    rw [card_cells hL] at hz'
    exact (ih.2 _ hz).insert hv hz'

theorem law_joint (L : Square n) (a : Coord n → G) (E : Finset (Coord n)) :
    law L a E = mass (joint L a (ordinary L E) E) (∑ v, a v) := by
  simp only [law,mass,term,mul_assoc,joint,trials]

theorem extraction : Extraction := by
  intro n G _ _ L a E C δ d
  have hh := d.high
  rw [law_joint] at hh
  have hn : 2 ≤ n := le_trans (by decide : 2 ≤ 100) d.large
  obtain ⟨μ,ho,hs,hb⟩ := (joint_modes d.latin hn d.pos _ _).2 _ hh
  exact ⟨μ,ho,hs,hb⟩

end

end PerfectCovers.Rigidity
