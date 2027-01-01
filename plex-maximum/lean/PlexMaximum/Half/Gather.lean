module

public import PlexMaximum.Half.Skeleton

@[expose] public section

/-! Adapting PerfectCovers.Half.Truncation and Gather to a sum of powers. -/

namespace PlexMaximum.Half

open NearTransversals Finset
open scoped Classical
open PerfectCovers PerfectCovers.Half PerfectCovers.Rigidity
open NearTransversals.Geometry
open PlexMaximum.Rigidity

noncomputable section

variable {n r : ℕ} {L : Square n} {u : Point n}
  {G : Type} [AddCommGroup G] [Fintype G]

open Real

variable {A : Finset (Point n)} {d K ε : ℝ}

theorem mass_re (hn : 0 < n) (hr : 1 ≤ r)
    (hb : (1/2+16*d)*top n r ≤ (LatinPlexes.full L r:ℝ))
    (hf : |(LatinPlexes.full L r:ℝ) / LatinPlexes.fullScale n r - (mass r L A).re| ≤ d*n) :
    (1/2+15*d)*n ≤ (mass r L A).re := by
  have ha : (1/2+16*d)*n ≤ (LatinPlexes.full L r:ℝ) / LatinPlexes.fullScale n r := by
    rw [le_div_iff₀ (scale_pos hn hr), mul_assoc]
    exact hb
  linarith only [ha,(abs_le.mp hf).2]

theorem weight_le (hu : Peak (graph L) ε u) : ‖weight L u‖ ≤ 1 :=
  (Stability.single_le hu).trans (pow_le_one₀ (norm_nonneg _) hu.2.2.2.1)

theorem power_le (hr : 1 ≤ r) (hu : Peak (graph L) ε u) :
    ‖(weight L u)^r‖ ≤ ‖form (graph L) u‖^n := by
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (weight_le hu) (by omega : r ≠ 0)).trans
    (Stability.single_le hu)

theorem discarded (hr : 1 ≤ r) (ha : Representatives (graph L) ε AllBlocks A)
    (hd : exp (-K) ≤ d) {u : Point n}
    (hu : u ∈ A) (hx : u ∉ Stability.keep L A K) : ((weight L u)^r).re ≤ d := by
  have hh : K ≤ (1-‖form (graph L) u‖)*n := by
    by_contra! h
    exact hx (mem_filter.mpr ⟨hu,h.le⟩)
  exact (Complex.re_le_norm _).trans ((power_le hr (ha.good _ hu).1).trans
    ((Stability.power_small (norm_nonneg _) hh).trans hd))

structure Heavy (r : ℕ) (L : Square n) (d K ε : ℝ) (A : Finset (Point n)) : Prop where
  reps : Representatives (graph L) ε AllBlocks A
  small : (A.card:ℝ) ≤ (1+d)*n
  kept : ∀ S : Finset (Point n), S ⊆ A → Stability.keep L A K ⊆ S →
    (1/2+13*d)*n ≤ (∑ u ∈ S, (weight L u)^r).re

theorem heavy (hr : 1 ≤ r) (ha : Representatives (graph L) ε AllBlocks A)
    (hd : exp (-K) ≤ d) (hs : d ≤ 1/100)
    (hc : (A.card:ℝ) ≤ (1+d)*n) (hm : (1/2+15*d)*n ≤ (∑ u ∈ A, (weight L u)^r).re) :
    Heavy r L d K ε A := by
  refine ⟨ha,hc,?_⟩
  intro S hS hk
  have hp := (exp_pos _).le.trans hd
  have ht : (A.card:ℝ) ≤ 2*n := by
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) n)]
  have he : (∑ u ∈ A \ S, (weight L u)^r).re ≤ 2*n*d := by
    rw [Complex.re_sum]
    refine (sum_le_sum (fun u hu => discarded hr ha hd (mem_sdiff.mp hu).1
      (fun h => (mem_sdiff.mp hu).2 (hk h)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans ht) hp
  rw [← sum_sdiff hS, Complex.add_re] at hm
  linarith

theorem Heavy.dense (h : Heavy r L d K ε A) (hd : 0 < d) : Dense L d K ε A := by
  let S := Stability.keep L A K
  have hs : S ⊆ A := filter_subset _ _
  have hh : (∑ u ∈ S, (weight L u)^r).re ≤ (S.card:ℝ) := by
    rw [Complex.re_sum]
    calc
      _ ≤ ∑ _ ∈ S, (1:ℝ) := by
        refine sum_le_sum fun u hu => ?_
        have hp := (h.reps.good u (hs hu)).1
        exact (Complex.re_le_norm _).trans (by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (weight_le hp))
      _ = _ := by simp
  refine ⟨h.reps,?_⟩
  exact le_trans (by linarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)])
    ((h.kept S hs (Subset.refl _)).trans hh)


variable {A : Finset (Point n)} {d K ε : ℝ} {a : Coord n → G} {C : ℕ}
  {p : AddChar G ℂ → Point n}

theorem indexed (h : Heavy r L d K ε A) (he : ε ≤ 1/4) (q : Labels L K A C a p) :
    Data r L d C a p := by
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

theorem gather (hi : 1 ≤ r) (hf : PowerFormula r) (hs : FineSeparation) (hr : Rounding)
    (hx : PerfectCovers.Half.Reconstruction) : Gather r := by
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
  obtain ⟨N₃,hN₃,hF⟩ := hf e he heα b hd
  refine ⟨J,max N₁ (max N₂ N₃),hJ,by omega,?_⟩
  intro m hm S hS ht
  have hn : 0 < m := by omega
  obtain ⟨⟨T,ht'⟩,hE⟩ := hF m (by omega) S hS
  have hc := ((hs e he heβ m hn).1 _ (graph_polystochastic hS)).2.1 T ht'
  have hu : (T.card:ℝ) ≤ (1+b)*m := hc.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hv : Heavy r S b k e T :=
    heavy hi ht' (exp_cutoff hd) hb hu (mass_re hn hi ht (hE T ht'))
  have hD := hv.dense hd
  obtain ⟨H,hH,hH',p,s,hp⟩ := hT m (by omega) S T hS hD
  obtain ⟨F,hF,hF',a,q,hq⟩ := hX m (by omega) e he heθ S T hS hD H p s hp
  exact ⟨F,hF,hF',a,q,indexed hv (by linarith) hq⟩

end

end PlexMaximum.Half
