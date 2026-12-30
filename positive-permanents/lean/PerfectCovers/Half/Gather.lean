module

public import PerfectCovers.Half.Truncation

@[expose] public section

/-! Applying the catalogue and label results at one common cutoff. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Rigidity

namespace Half

variable {n : ℕ} {L : Square n} {u : Point n}
  {G : Type} [AddCommGroup G] [Fintype G]

open Real

variable {A : Finset (Point n)} {d K ε : ℝ} {a : Coord n → G} {C : ℕ}
  {p : AddChar G ℂ → Point n}

theorem indexed (h : Heavy L d K ε A) (he : ε ≤ 1/4) (q : Labels L K A C a p) :
    Data L d C a p := by
  let S := univ.image p
  have hs : S ⊆ A := by
    intro u hu
    obtain ⟨ψ,_,rfl⟩ := mem_image.mp hu
    exact q.mem _
  have hb : Stability.keep L A K ⊆ S := by
    intro u hu
    obtain ⟨ψ,hψ⟩ := q.covers _ hu
    exact mem_image.mpr ⟨ψ,mem_univ _,hψ⟩
  have hm := h.kept S hs hb
  unfold S at hm
  rw [sum_image q.distinct.injOn] at hm
  refine ⟨q.size,?_,q.support,q.bad,?_,q.close,hm⟩
  · have hh := card_le_card hs
    rw [show S = univ.image p from rfl,card_image_of_injective _ q.distinct,
      card_univ,AddChar.card_eq] at hh
    exact (Nat.cast_le.mpr hh).trans h.small
  · intro ψ
    have hu := (h.reps.good _ (q.mem ψ)).1
    exact ⟨⟨hu.1.1,(sub_le_sub_left he 1).trans hu.1.2⟩,hu.2⟩

theorem exp_cutoff (hd : 0 < d) : exp (-(1/d)) ≤ d := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (1/d)) hd.le
  rw [mul_add,mul_one,mul_one_div_cancel hd.ne'] at he
  linarith

theorem gather (hf : FullFormula) (hs : FineSeparation) (hr : Rounding)
    (hx : Reconstruction) : Gather := by
  intro b hd hb
  let k := 1/b
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨α,hα,hf⟩ := hf
  obtain ⟨β,hβ,hs⟩ := hs
  obtain ⟨γ,M,hγ,hM,hR⟩ := hr b k hd hk
  obtain ⟨θ,hθ,J,N₁,hJ,hN₁,hX⟩ := hx b k M hd hk hM
  let e := min (min α β) (min (min γ θ) (b/100))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨⟨heα,heβ⟩,⟨heγ,heθ⟩,heb⟩ :
      (e ≤ α ∧ e ≤ β) ∧ (e ≤ γ ∧ e ≤ θ) ∧ e ≤ b/100 := by
    simpa only [le_min_iff] using
      (show e ≤ min (min α β) (min (min γ θ) (b/100)) from le_rfl)
  obtain ⟨N₂,hN₂,hT⟩ := hR e he heγ
  obtain ⟨N₃,hN₃,hF⟩ := hf e he heα (exp (-(1:ℝ)/2)*b) (by positivity)
  refine ⟨J,max N₁ (max N₂ N₃),hJ,by omega,?_⟩
  intro m hm S hS ht
  have hn : 0 < m := by omega
  obtain ⟨⟨T,ht'⟩,hE⟩ := hF m (by omega) S hS
  have hc := ((hs e he heβ m hn).1 _ (graph_polystochastic hS)).2.1 T ht'
  have hu : (T.card:ℝ) ≤ (1+b)*m := hc.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hv : Heavy S b k e T :=
    heavy ht' (exp_cutoff hd) hb hu (mass_re hn ht (hE T ht'))
  have hD := hv.dense hd
  obtain ⟨H,hH,hH',p,s,hp⟩ := hT m (by omega) S T hS hD
  obtain ⟨F,hF,hF',a,q,hq⟩ := hX m (by omega) e he heθ S T hS hD H p s hp
  exact ⟨F,hF,hF',a,q,indexed hv (by linarith) hq⟩

end Half

end

end PerfectCovers
