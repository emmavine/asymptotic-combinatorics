module

public import LatinPlexes.Stationary.Deformation
public import LatinPlexes.Endpoint.Slice

@[expose] public section

/-! Exact class count and the two uniform full-size estimates. -/

namespace LatinPlexes.StationaryResults

open NearTransversals PerfectCovers Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

open LatinPlexes.Characters

open Filter

variable {G : Type} [Group G] {n r : ℕ} {e : G ≃ Fin n} {T : Array3 (r*n)}
    {A : Finset (Point (r*n))} {p : Parameters}

theorem count_classes (hr : 0 < r) (ht : Polystochastic T) (hs : Supported (table e) r T)
    (hA : Representatives T p.ε AllBlocks A) : A.card = Nat.card (Group.Abelianization G) := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  obtain ⟨ft,hft⟩ := character_count G
  have hn := order_pos e hr
  have hp := p.epsilon_pos
  have rep (χ : G →* Circle) :=
    hA.complete (axis e r χ) (peak_of_stationary hn (stationary hr ht hs χ) (by linarith)) trivial
  choose f hf he using rep
  have hi : Function.Injective f := by
    intro χ ψ heq
    have hu := he χ
    rw [heq] at hu
    exact distinct hr (hu.symm.trans (he ψ))
  have eq : A = univ.image f := by
    refine Subset.antisymm ?_ (image_subset_iff.mpr fun χ _ => hf χ)
    intro u hu
    obtain ⟨χ,hχ⟩ := classify (p := p) hr ht hs (hA.good u hu).1
    exact mem_image.mpr ⟨χ,mem_univ _,hA.distinct _ (hf χ) u hu ((he χ).trans hχ)⟩
  rw [eq,card_image_of_injective _ hi,card_univ,hft]

theorem total (hr : 0 < r) (he : Even r) (ht : Polystochastic T)
    (hs : Supported (table e) r T) (hA : Representatives T p.ε AllBlocks A) :
    stationarySum T A = (A.card : ℂ) := by
  have hn := order_pos e hr
  unfold stationarySum
  calc
    _ = ∑ _u ∈ A, (1:ℂ) := by
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨χ,hχ⟩ := classify (p := p) hr ht hs (hA.good u hu).1
      rw [← hχ.form_eq T,← hχ.Z_eq,Groups.value_one hn (stationary hr ht hs χ),
        phase_test e hr he χ,Complex.ofReal_one,one_pow,mul_one]
    _ = _ := by simp

theorem normalize {x m b δ : ℝ} {q : ℕ} (hq : 0 < q)
    (h : ‖((x/m : ℝ) : ℂ) - (b : ℂ) * (q : ℂ)‖ ≤ δ * q) :
    |x / ((q:ℝ) * m) - b| ≤ δ := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at h
  rw [div_mul_eq_div_div_swap,div_sub' hq'.ne',mul_comm (q:ℝ) b,
    abs_div,abs_of_pos hq',div_le_iff₀ hq']
  exact h

theorem group_input : GroupInput := by
  intro r hr he δ hd
  obtain ⟨s,p,hp⟩ := compatible_parameters
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Endpoint.estimate hp.fits hd)
  refine ⟨M,?_⟩
  intro n hn G _ e T ht hs
  have hn' : M ≤ r*n := hn.trans (Nat.le_mul_of_pos_left n hr)
  obtain ⟨A,_,hA,ha⟩ := hM _ hn' T ht
  have hq := count_classes (p := p) hr ht hs hA
  have hc : 0 < (allAxes A).card := card_pos.mpr ⟨center _,mem_axes.mpr (.inl rfl)⟩
  rw [total (p := p) hr he ht hs hA,hq] at ha
  exact normalize (hq ▸ hc) ha

theorem slice_input : SliceInput := Endpoint.slice_estimate

end

end LatinPlexes.StationaryResults
