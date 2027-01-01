module

public import ArrayPermanents.Extrema.Allocation

@[expose] public section

/-! A missing label in each part forces all atoms below the majority threshold. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open PerfectCovers.Rigidity (gap gap_nonneg norm_increment norm_gap penalty)

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {D : ℝ} {i j k : Fin d} {b : Fin d → G} {I : Finset (Fin d)}

theorem Shifts.damped (hs : Shifts w a E μ α) (hd : 3 ≤ d) (hn : 100 ≤ n)
    (hw : Polystochastic w) (hα : 1/2 ≤ α) (χ : AddChar G ℂ) :
    ‖Local.term w a E χ‖ ≤ Real.exp (-(99/100*ordGap w a E χ + 1/2*rareGap w a E μ χ)) := by
  rw [Local.term,norm_mul,Complex.norm_conj,χ.norm_apply,one_mul,norm_mul,
    norm_prod,Local.ordinaryProduct,norm_prod]
  have hr := prod_le_prod₀ (s:=E) (fun p _ => norm_nonneg _)
    (fun p hp => hs.star_damping hd (by omega) hw hα χ hp)
  have hc := prod_le_prod₀ (s:=ordinary E) (fun x _ => norm_nonneg _)
    (fun x _ => ordinary_damping hd hn hw a χ x)
  refine (mul_le_mul hr hc (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add]
  congr 1
  simp only [sum_neg_distrib,← mul_sum,ordGap,rareGap]
  ring

theorem weighted_law {U V : G → ℝ} (h : PerfectCovers.Rigidity.Weights U V)
    (ht : ∀ χ, ‖Local.term w a E χ‖ ≤ Real.exp (-penalty (PerfectCovers.Rigidity.weight U V) χ)) :
    law w a E ≤ 1/2 := by
  have hz : PerfectCovers.Rigidity.weight U V 0 = 0 := by
    simp [PerfectCovers.Rigidity.weight,h.uZero,h.vZero]
  unfold law
  rw [Complex.re_sum,div_le_iff₀ (by positivity : 0 < (Fintype.card G:ℝ)),mul_comm]
  refine le_trans ?_ ((PerfectCovers.Rigidity.sum_majorant _ hz).trans
    (mul_le_mul_of_nonneg_left h.integrated (by positivity)))
  refine sum_le_sum fun χ _ => (Complex.re_le_norm _).trans
    ((ht χ).trans (PerfectCovers.Rigidity.exp_bound _ ?_))
  exact sum_nonneg fun g _ => mul_nonneg (h.nonneg g) (gap_nonneg χ g)

theorem three_types (hd : 3 ≤ d) : ∃ I : Finset (Fin d), I.card = 3 := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨j,k,hij,hik,hjk⟩ := two_more hd i
  exact ⟨{i,j,k},by rw [card_insert_of_notMem (by simp [hij,hik]),card_pair hjk]⟩

theorem Shifts.missing_bound (hs : Shifts w a E μ α) (hd : 3 ≤ d) (hn : 100 ≤ n)
    (hw : Polystochastic w) (hα : 1/2 ≤ α) (ha : InjectiveLabels (corrected a μ))
    (hr : NearlyRegular (corrected a μ) 1 D) (hm : Missing (corrected a μ) b)
    (h : (1+D)*D/n + E.card*((E.card + 3 : ℝ)/n) ≤ 1/100)
    (ho : ∀ p ∉ E, rate w (corrected a μ) p ≤ 1/100)
    (hu : ∀ p, rate w (corrected a μ) p ≤ 1/2) : law w a E ≤ 1/2 := by
  obtain ⟨I,hi⟩ := three_types hd
  refine weighted_law (mark_weights hd (by omega) hw ha hr hm hi h ho hu) fun χ => ?_
  exact (hs.damped hd hn hw hα χ).trans
    (Real.exp_le_exp.mpr (neg_le_neg (hs.allocation hw b hi χ)))

end

end ArrayPermanents.Extrema
