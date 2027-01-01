module

public import SpectralFactors.Core.Zero

@[expose] public section

/-! A large oriented pool of edges outside the first cut. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Budget Scale Bits

namespace Core

variable {V : Type} [Fintype V] {A S T : Finset V} {R d k a : ℕ}
variable {x y : V} {G H : Edges V} {e : Finset V} {b : V → Bool}

/-- The portion with positive first bit at the endpoint in A. -/
def bridge (G : Edges V) (A : Finset V) (b : V → Bool) :=
  cut (apart (cut G A) b) (A ∩ level b true)

lemma bridge_sub (G : Edges V) (A : Finset V) (b : V → Bool) :
    bridge G A b ⊆ apart (cut G A) b := cut_sub _ _

lemma bridge_in (G : Edges V) (A : Finset V) (b : V → Bool) : bridge G A b ⊆ G :=
  (bridge_sub G A b).trans ((apart_sub _ _).trans (cut_sub _ _))

lemma link_bridge (hg : Simple G) (he : link x y ∈ apart (cut G A) b)
    (hx : x ∈ A) : link x y ∈ bridge G A b ↔ b x = true := by
  have hc := apart_sub _ _ he
  have hn := hg.ne (mem_nbr.mpr (cut_sub _ _ hc))
  have hy := ((Bits.cut_link hn).mp hc).2.mp hx
  simp [bridge,Bits.cut_link hn,he,hx,hy]

lemma full_star (hg : Simple G) (hx : x ∈ A ∩ level b true) :
    starAt (bridge G A b) x = starAt (apart (cut G A) b) x := by
  ext e
  rw [mem_star,mem_star]
  refine ⟨fun h => ⟨bridge_sub _ _ _ h.1,h.2⟩,?_⟩
  rintro ⟨he,hx'⟩
  obtain ⟨y,_,rfl⟩ := hg.ends (cut_sub _ _ (apart_sub _ _ he)) hx'
  exact ⟨(link_bridge hg he (mem_inter.mp hx).1).mpr (mem_level.mp (mem_inter.mp hx).2),hx'⟩

lemma bridge_size (hg : Simple G) (A : Finset V) (b : V → Bool) :
    (bridge G A b).card = ∑ x ∈ A ∩ level b true, deg (apart (cut G A) b) x := by
  unfold bridge
  rw [← sum_cut_deg]
  exact sum_congr rfl fun _ hx => congrArg Finset.card (full_star hg hx)

lemma bridge_lower (f : Base G A R d k a) (h : Initial G A b R d k) :
    (Fintype.card V:ℝ)*d/25 ≤ (bridge G A b).card := by
  have hh := Half.Many.lower f.scale h.many f.major
  have hd := Half.Split.lower f.scale h.cross f.half
  have he := sum_le_sum (s:=A ∩ level b true) (fun x _ => hd x)
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,← bridge_size f.simple A b] at he
  linarith only [he,mul_le_mul_of_nonneg_right hh f.scale.dpos.le]

lemma bridge_upper (f : Base G A R d k a) (b : V → Bool) :
    ((bridge G A b).card : ℝ) ≤ (Fintype.card V:ℝ)*d := by
  apply (Nat.cast_le.mpr (card_le_card (bridge_in G A b))).trans
  rw [f.half_edges]
  exact div_le_self (by positivity) (by norm_num)

end Core

end

end SpectralFactors
