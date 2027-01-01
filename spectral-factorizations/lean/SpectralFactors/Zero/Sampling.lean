module

public import SpectralFactors.Draw.Distance
public import SpectralFactors.Shares.Tail
public import SpectralFactors.Half.Graphs

@[expose] public section

/-! Picking edges for the designated row, with two interchangeable labels. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits

namespace Zero

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {b : V → Bool}
variable {d R r r₀ k a : ℕ} {c N X Y : ℝ} {C : Bool → Edges V}

def chance (c : ℝ) (i : Bool) : ℝ := if i then 2*c else 1-2*c

def device (p : Plan R d r r₀ c) (hg : G.Nonempty) : Table G Bool where
  nonempty := hg
  p _ := chance c
  pos _ _ i := by
    cases i
    · exact p.left
    · exact mul_nonneg (by norm_num) p.pos.le
  norm _ _ := by simp [Fintype.sum_bool,chance]

structure Chosen (G : Edges V) (C : Bool → Edges V)
    (R d : ℕ) (c N : ℝ) : Prop where
  valid : Valid G (fun _ => G) C
  count : |((C true).card:ℝ) - 2*c*G.card| ≤ Scale.error R*N
  degrees : ∀ x, |(deg (C true) x:ℝ) - 2*c*deg G x| ≤ Scale.error R*d

theorem choose (p : Plan R d r r₀ c) (hg : Simple G) (hp : G.Nonempty)
    (hd : ∀ x, deg G x ≤ d) (hn : small R ≤ N) (hs : (G.card:ℝ) ≤ N) :
    ∃ C, Chosen G C R d c N := by
  let T := device p hp
  have z := p.scale
  have h₁ := Draw.count T z (Subset.refl G) hn hs true
  have h₂ := Draw.degrees T z hg hd (Subset.refl G) true
  obtain ⟨ω,hω,hc,hx⟩ := (h₁.both h₂).exists_pos (by linarith only [pay z])
  have he : G ∩ T.part ω true = T.part ω true := by
    ext e
    exact mem_inter.trans ⟨And.right,fun h => ⟨T.part_sub ω true h,h⟩⟩
  have hh (S : Edges V) : (∑ e ∈ S, T.p e true) = 2*c*S.card := by
    change (∑ _e ∈ S, 2*c) = _
    rw [sum_const,nsmul_eq_mul,mul_comm]
  refine ⟨T.part ω,T.valid (fun _ h _ _ => h) hω,?_,?_⟩
  · rw [he,hh] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (small_noise z) (z.small_pos.le.trans hn))
  · intro x
    specialize hx x
    rw [he,hh] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (small_noise z) z.dpos.le)

lemma doubled (p : Plan R d r r₀ c)
    (hs : |X-2*c*Y| ≤ Scale.error R*N) {W : ℝ} (hm : |Y-W/2| ≤ Scale.error R*N) :
    |X-c*W| ≤ 2*Scale.error R*N := by
  have ht : |2*c*Y-c*W| ≤ Scale.error R*N := by
    rw [show 2*c*Y-c*W = 2*c*(Y-W/2) by ring,abs_mul,
      abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.pos.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [p.cap])).trans hm
  exact (merge hs ht).trans_eq (by ring)

end Zero

end

end SpectralFactors
