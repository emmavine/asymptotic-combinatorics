module

public import SpectralFactors.Trees.Witness
public import SpectralFactors.Vertex.Sample
public import SpectralFactors.Seed.Region

@[expose] public section

/-! How many connected sets can read a given coordinate? -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Restrict

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G : Edges V} {U T S K : Finset V} {x y : V} {d j : ℕ}
variable {R : Sample P V}

/-- A bound for the union of neighborhoods of a finite set. -/
lemma union_size (S : Finset V) (N : V → Finset V) {b : ℕ}
    (hd : ∀ x, (N x).card ≤ b) :
    (S.biUnion N).card ≤ b * S.card := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (s:=S) (fun x _ => hd x)).trans_eq ?_
  simp [Nat.mul_comm]

lemma rank_count (hg : Simple G) (hd : ∀ x, deg G x ≤ d) (hd1 : 1 ≤ d)
    (hj : 1 ≤ j) (A : Finset (Finset V)) (Y : Finset V)
    (hy : Y.card ≤ (d+1)^3*j)
    (ha : ∀ S ∈ A, S.card = j ∧ Joined (Trees.ball G 3) S ∧ ∃ x ∈ Y, x ∈ S) :
    A.card ≤ ((d+1)^10)^j := by
  have hc := Trees.count (Trees.ball_size hg hd 3) (fun _ _ h => Trees.ball_symm h) Y A j ha
  have h₁ : j ≤ (d+1)^j := by
    exact (Nat.lt_two_pow_self (n:=j)).le.trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : (d+1)^3 ≤ (d+1)^(3*j) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  apply hc.trans
  rw [← pow_mul,← pow_mul]
  calc
    _ ≤ ((d+1)^(3*j) * (d+1)^j) * (d+1)^(3*(2*(j-1))) :=
      Nat.mul_le_mul_right _ (hy.trans (Nat.mul_le_mul h₂ h₁))
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

def area (G : Edges V) (U S : Finset V) (d : ℕ) :=
  if U.card ≤ 2*(d+1)*S.card then U else U ∩ S.biUnion (Trees.ball G 2)

def roots (G : Edges V) (U : Finset V) (d j : ℕ) (R : Sample P V) (i : P.ι) :=
  if U.card ≤ 2*(d+1)*j then U else (R.bag U i).biUnion (Trees.ball G 2)

lemma roots_size (hg : Simple G) (hd : ∀ x, deg G x ≤ d) (hd1 : 1 ≤ d)
    (hB : ∀ i, (R.bag U i).card ≤ d) (hj : 1 ≤ j) (i : P.ι) :
    (roots G U d j R i).card ≤ (d+1)^3*j := by
  unfold roots
  split
  · rename_i h
    exact h.trans (Nat.mul_le_mul_right _ (by rw [pow_succ]; exact Nat.mul_le_mul_right _ (by nlinarith)))
  · calc
      _ ≤ (d+1)^2 * (R.bag U i).card := union_size _ _ (Trees.ball_size hg hd _)
      _ ≤ (d+1)^2 * (d+1) := Nat.mul_le_mul_left _ ((hB i).trans (Nat.le_succ d))
      _ ≤ _ := by rw [← pow_succ]; exact Nat.le_mul_of_pos_right _ hj

lemma area_size (hg : Simple G) (hd : ∀ x, deg G x ≤ d) (hd1 : 1 ≤ d) (U S : Finset V) :
    (area G U S d).card ≤ (d+1)^2*S.card := by
  unfold area
  split
  · rename_i h
    exact h.trans (Nat.mul_le_mul_right _ (by nlinarith))
  · exact (card_le_card inter_subset_right).trans (union_size _ _ (Trees.ball_size hg hd _))

lemma root_hit {i : P.ι} (hs : S ⊆ U) (hne : S.Nonempty)
    (hi : i ∈ R.uses (area G U S d)) : ∃ x ∈ roots G U d S.card R i, x ∈ S := by
  unfold area at hi
  unfold roots
  split
  · obtain ⟨x,hx⟩ := hne
    exact ⟨x,hs hx,hx⟩
  · rename_i h
    rw [if_neg h] at hi
    obtain ⟨y,hy,hyi⟩ := mem_image.mp hi
    obtain ⟨hu,hy⟩ := mem_inter.mp hy
    obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hy
    exact ⟨x,mem_biUnion.mpr ⟨y,R.mem_bag.mpr ⟨hu,hyi⟩,Trees.ball_symm hxy⟩,hx⟩

lemma region_area (hu : Carried G U) (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    (hc : K ⊆ S.biUnion (nbr G)) (hk : K ⊆ U) :
    Seed.side U K ⊆ area G U S d ∧ ∀ x ∈ Seed.side U K, nbr G x ⊆ area G U S d := by
  unfold area
  split
  · exact ⟨Seed.side_sub hk,fun x _ => hu.nbr_sub x⟩
  · rename_i hn
    have hs : K.card ≤ d*S.card := (card_le_card hc).trans
      (union_size _ _ (fun x => (card_nbr hg x).le.trans (hd x)))
    have hh := card_sdiff_add_card_eq_card hk
    have ht : K.card ≤ (U \ K).card := by
      have hpos : 2*(d*S.card) ≤ 2*(d+1)*S.card := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    rw [Seed.side,if_pos ht]
    have hball (x : V) (hx : x ∈ K) : Trees.ball G 1 x ⊆ S.biUnion (Trees.ball G 2) := by
      obtain ⟨y,hy,hyx⟩ := mem_biUnion.mp (hc hx)
      exact fun _ ha => mem_biUnion.mpr
        ⟨y,hy,Trees.ball_cat (Trees.neighbor hyx) ha⟩
    exact ⟨fun x hx => mem_inter.mpr ⟨hk hx,hball x hx (Trees.center _ _)⟩,
      fun x hx y hy => mem_inter.mpr ⟨hu.nbr_sub x hy, hball x hx (Trees.neighbor hy)⟩⟩

end Restrict

end

end SpectralFactors
