module

public import ArrayPermanents.Extrema.Decode

@[expose] public section

/-! A common origin and an injective catalogue indexed by all characters of a label group. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {u : Point d n} {A B : Finset (Point d n)} {C M : ℝ}
  {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  {a : Labels d n G}

open PerfectCovers.Labelling (error control Block decode)

theorem correct_origin (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (hc : 1 ≤ C)
    (s : AddChar G ℂ → Point d n) (hs : ∀ χ, faithful (tilt w C) M (s χ))
    (hr : ∀ χ, Rays (34*M) (s χ) (phase a χ)) :
    ∃ b : Labels d n G, cost w b ≤ 4*((d:ℝ)^2*(34*M)+M) ∧
      ∀ χ, Rays (34*M) (s χ) (phase b χ) := by
  choose c hc' he using fun χ => scalar_error hd hn hw hc χ (hs χ) (hr χ)
  obtain ⟨t,_,ht⟩ := exists_min_image univ (error c) univ_nonempty
  let j : Fin d := ⟨0,by omega⟩
  refine ⟨shift a j t,?_,fun χ => shift_rays j t χ (hr χ)⟩
  have hh (x : Cell d n) :
      2*(Fintype.card G:ℝ) * outside (shift a j t) x ≤ 4*error c (defect a x) := by
    have hu := control c hc' (defect a x) t (ht _ (mem_univ _))
    by_cases hz : defect a x = t <;>
      simpa [outside,shift_defect,sub_eq_zero,hz] using hu
  have hu : ∑ x, toss w x * error c (defect a x) ≤
      (Fintype.card G:ℝ) * (2*((d:ℝ)^2*(34*M)+M)) := by
    simp only [error,mul_sum]
    rw [sum_comm]
    exact (sum_le_sum fun χ _ => he χ).trans_eq (by simp [AddChar.card_eq])
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(Fintype.card G:ℝ))
  rw [cost_sum hd hn,mul_sum]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm,mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (hh x) (toss_nonneg hw x)

/-- A phase assignment to every character, with all errors on the counting scale. -/
structure Reading (w : Weights d n) (A B : Finset (Point d n)) (M : ℝ)
    (a : Labels d n G) (p : AddChar G ℂ → Point d n) : Prop where
  inj : Function.Injective p
  mem : ∀ χ, p χ ∈ A
  covers : ∀ b ∈ B, ∃ χ, p χ = b
  bad : cost w a ≤ M
  near : ∀ χ, Rays M (p χ) (phase a χ)

def readingBound (d : ℕ) (M : ℝ) : ℝ := 70*M + 4*((d:ℝ)^2*(34*M)+M)

theorem read_labels (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (hc : 1 ≤ C)
    (hm : 0 < M) {p s : H → Point d n} (h : Catalogue (tilt w C) A B M p s) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : Labels d n G)
      (q : AddChar G ℂ → Point d n), Reading w A B (readingBound d M) a q := by
  have hh (i : Fin d) : ∃ a : Fin n → AddChar H ℂ, ∀ g,
      Block (fun x => s g (i,x)) (fun x => a x g) (34*M) :=
    decode H n hn M hm (fun g x => s g (i,x))
      (fun g x => (h.good g).1 _) (fun g j => h.mul g j i)
  choose a ha using hh
  let G := AddChar H ℂ
  let e : AddChar G ℂ ≃+ H := AddChar.doubleDualEquiv.symm
  have ht (χ : AddChar G ℂ) : Rays (34*M) (s (e χ)) (phase a χ) := by
    have he (v : Coord d n) : phase a χ v = a v.1 v.2 (e χ) := by
      exact (congrArg (fun θ : AddChar G ℂ => θ (a v.1 v.2))
        (AddChar.doubleDualEquiv.apply_symm_apply χ)).symm
    intro i
    simp only [he]
    exact ha i (e χ)
  obtain ⟨b,hb,hb'⟩ := correct_origin hd hn hw hc (s ∘ e) (fun _ => h.good _) ht
  refine ⟨G,inferInstance,inferInstance,b,p ∘ e,h.inj.comp e.injective,
    fun _ => h.mem _,?_,?_,?_⟩
  · intro u hu
    obtain ⟨g,hg⟩ := h.covers u hu
    exact ⟨e.symm g,by simp [hg]⟩
  · exact hb.trans (le_add_of_nonneg_left (by positivity))
  · intro χ
    exact ((h.close (e χ)).trans (hb' χ)).mono (by
      unfold readingBound
      have hh : 0 ≤ 4*((d:ℝ)^2*(34*M)+M) := by positivity
      linarith)

end

end ArrayPermanents.Extrema
