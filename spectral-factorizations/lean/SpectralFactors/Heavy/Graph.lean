module

public import SpectralFactors.Gap.Maximum

@[expose] public section

/-! High-degree vertices and the induced subgraph on all other vertices. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Heavy

variable {V : Type} [Fintype V] {G H : Edges V} {A S : Finset V} {x y : V} {e : Finset V}
variable {D M U l h ε : ℝ}

/-- High internal degree is tested separately inside each part. -/
def high (G : Edges V) (M : ℝ) :=
  univ.filter fun x => (G.card : ℝ)/M ≤ deg G x

def light (G : Edges V) (A : Finset V) := induced G (univ \ A)

@[simp] lemma mem_high : x ∈ high G M ↔ (G.card : ℝ)/M ≤ deg G x := by simp [high]

lemma light_sub (G : Edges V) (A : Finset V) : light G A ⊆ G := induced_sub _ _

lemma edge_light (he : link x y ∈ light G A) : link x y ∈ G ∧ x ∉ A ∧ y ∉ A := by
  obtain ⟨hg,hs⟩ := mem_induced.mp he
  simp only [link_subset,mem_sdiff,mem_univ,true_and] at hs
  exact ⟨hg,hs⟩

lemma high_size (hg : Simple G) (hp : 0 < G.card) (hm : 0 < M) :
    ((high G M).card : ℝ) ≤ 2*M := by
  have hh (x : V) (hx : x ∈ high G M) : (G.card : ℝ)/M ≤ deg G x := mem_high.mp hx
  have hu := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at hu
  have hv : ((∑ x ∈ high G M, deg G x : ℕ) : ℝ) ≤ 2*(G.card : ℝ) := by
    exact_mod_cast hg.sum_le (high G M)
  have he := hu.trans hv
  rw [← mul_div_assoc,div_le_iff₀ hm] at he
  exact le_of_mul_le_mul_right (by linarith only [he]) (by positivity : 0 < (G.card:ℝ))

lemma high_in (hu : Carried G S) (hp : 0 < G.card) (hm : 0 < M) : high G M ⊆ S := by
  intro x hx
  by_contra hn
  have hh := mem_high.mp hx
  rw [deg_zero hu hn,Nat.cast_zero] at hh
  exact (by positivity : 0 < (G.card:ℝ)/M).not_ge hh

lemma light_degree (hd : ∀ x, (deg G x : ℝ) ≤ D) (hm : 0 < M) (x : V) :
    (deg (light G (high G M)) x : ℝ) ≤ min D (G.card / M) := by
  have hh : (deg (light G (high G M)) x : ℝ) ≤ deg G x :=
    Nat.cast_le.mpr (deg_mono (light_sub _ _) _)
  refine le_min (hh.trans (hd x)) ?_
  by_cases hx : x ∈ high G M
  · have he := deg_zero (induced_carried G (univ \ high G M)) (x:=x) (by simp [hx])
    rw [light,he,Nat.cast_zero]
    positivity
  · exact hh.trans (lt_of_not_ge (fun ht => hx (mem_high.mpr ht))).le

lemma induced_size (hg : Simple G) (A : Finset V) :
    (induced G A).card ≤ A.card ^ 2 := by
  have hh (x : V) (hx : x ∈ A) : deg (induced G A) x ≤ A.card := by
    rw [deg_induced hg hx]
    exact card_le_card inter_subset_right
  have he := sum_le_sum hh
  rw [(hg.induced _).sum_eq (induced_carried G A),sum_const,smul_eq_mul] at he
  rw [sq]
  omega

end Heavy

end

end SpectralFactors
