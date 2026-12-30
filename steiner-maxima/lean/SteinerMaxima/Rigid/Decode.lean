module

public import SteinerMaxima.Rigid.Count
public import SteinerMaxima.Rigid.Gram
public import PerfectCovers.Labels.Decode

@[expose] public section

/-! Decoding the representatives by characters and controlling coincident labels. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]
  {s : H → Column n} {a : Fin n → G} {C : G}

theorem label_distance (h : Scale d n δ) {f : Column n} {χ : AddChar G ℂ}
    (hc : Block f (fun x => χ (a x)) (34*(40000*δ))) {x y : Fin n}
    (he : a y = a x) : ‖f y-f x‖ ≤ 1/2 := by
  obtain ⟨z,_,hz⟩ := hc
  have hh (i : Fin n) : ‖f i-z*χ (a i)‖ ≤ 1/4 := by
    have hu := single_le_sum (f := fun j => ‖f j-z*χ (a j)‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    nlinarith only [hu.trans hz,h.small]
  have hy := hh y
  rw [he] at hy
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z*χ (a x)) _).trans ?_
  rw [norm_sub_rev (z * χ (a x)) (f x)]
  linarith only [hy,hh x]

theorem identify : Identify := by
  intro b m ε h F he J hJ hAdd u hu
  obtain ⟨a,ha⟩ := decode J m h.nat (40000*ε) (by linarith only [h.pos])
    u (fun i => (hu.sound i).1) hu.approx
  let A := AddChar J ℂ
  let e : AddChar A ℂ ≃+ J := AddChar.doubleDualEquiv.symm
  have hb (χ : AddChar A ℂ) : Block (u (e χ)) (fun x => χ (a x)) (34*(40000*ε)) := by
    have heq (x : Fin m) : χ (a x) = a x (e χ) :=
      (congrArg (fun θ : AddChar A ℂ => θ (a x))
        (AddChar.doubleDualEquiv.apply_symm_apply χ)).symm
    simp only [heq]
    exact ha (e χ)
  obtain ⟨C,hC⟩ := common_sum (h.law he) a
    (fun χ => scalar_cost h he (hu.sound (e χ)) a χ (hb χ))
  refine ⟨A,inferInstance,inferInstance,a,C,?_,?_,error_count h he a C hC⟩
  · unfold A
    rw [AddChar.card_eq]
    exact_mod_cast hu.few
  · apply repeated_bound h.npos (fun i => (hu.sound i).1) hu.sep hu.many
    intro i x y hxy
    obtain ⟨χ,rfl⟩ := e.surjective i
    exact label_distance h (hb χ) hxy

end

end SteinerMaxima.Rigid
