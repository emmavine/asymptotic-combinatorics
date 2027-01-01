module

public import SpectralFactors.Repair.Append
public import SpectralFactors.Repair.Encoding

@[expose] public section

/-! Few reserved edges are used and the remaining graph stays expansive. -/

namespace SpectralFactors.Repair

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {G R H : Edges V} {d D s : ℕ}
    {b a p ε L t Q h δ η M r : ℝ} {P J F : Fin D → Edges V} {T : Fin D → Finset V}

lemma changed_subset (hg : Nibble.Good G (G \ R) b P)
    (hh : Reopen.Holes R P J T d s a ε p) (hf : Allocate.MatchingFamily R T F)
    (hq : Prefix G (full J F)) :
    differences (G \ R) (word P) (word (full J F)) ⊆ (G \ marked (full J F)) \ R := by
  intro e he
  simp only [differences,mem_filter] at he
  obtain ⟨he,hne⟩ := he
  obtain ⟨he,hR⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,?_⟩,hR⟩
  intro hc
  obtain ⟨i,hi⟩ := mem_marked.mp hc
  have hj : e ∈ J i := (mem_union.mp hi).resolve_right
    (fun h => hR (induced_sub _ _ (hf.inside i h)))
  exact hne ((word_some hg.2.1 (hh.keep i hj)).trans (word_some hq.disjoint hi).symm)

lemma exchange_size (hs : Simple G) (hr : R ⊆ G) (hH : H ⊆ G)
    (hsR : Regular R s) (hsH : Regular H s) :
    (H \ R).card = (R \ H).card := by
  have ha := (hs.sub hr).size hsR
  have hb := (hs.sub hH).size hsH
  have hc := card_sdiff_add_card_inter H R
  have hd := card_sdiff_add_card_inter R H
  rw [inter_comm R H] at hd
  omega

lemma used_count (hs : Simple G) (hr : R ⊆ G) (hH : H ⊆ G)
    (hsR : Regular R s) (hsH : Regular H s)
    (hm : ∀ x, (deg (R \ H) x : ℝ) ≤ 8*p*d) :
    ((H \ R).card : ℝ) ≤ 8*p*((Fintype.card V : ℝ)*d/2) := by
  rw [exchange_size hs hr hH hsR hsH]
  have h := sum_le_sum (s:=univ) (fun x _ => hm x)
  have he := (hs.sub (sdiff_subset.trans hr : R \ H ⊆ G)).sum_eq (carried_univ _)
  rw [← Nat.cast_sum,he,Nat.cast_mul,Nat.cast_ofNat,sum_const,nsmul_eq_mul,card_univ] at h
  linarith only [h]

theorem completion : CompletionStep := by
  intro V _ G R d D s b a p ε L t Q h δ η M r P c hs hr hR hsR hx hev hf hg
  obtain ⟨J,T,hh⟩ := Reopen.shorten c.reopen hs hR hsR hx hev hg
  obtain ⟨F,hF⟩ := Allocate.supply c.allocate (hs.sub hR) hsR hh
  have hq := full_prefix hR hg hh hF
  let H := G \ marked (full J F)
  have hH : H ⊆ G := sdiff_subset
  have hsH : Regular H s := hq.rest hr c.split
  have hm (x) : (deg (R \ H) x : ℝ) ≤ 8*p*d := by
    unfold H
    rw [used_edges hR hg hh hF]
    exact used_degree hh hF x
  have hx' : Expands R univ a :=
    Double.descend (hs.sub hR) (carried_univ _) (by rwa [Double.tube_univ])
  have he : Expands H univ r := Double.loss (hs.sub hH) (carried_univ _) hx'
    (fun x _ => (hm x).trans c.residual)
  obtain ⟨S,hS⟩ := hf H (hs.sub hH) hsH he
  obtain ⟨W,hW,hw⟩ := append c.split hq hS
  refine ⟨W,hW,?_⟩
  rw [hw]
  exact (Nat.cast_le.mpr (card_le_card (changed_subset hg hh hF hq))).trans
    (used_count hs hR hH hsR hsH hm)
end

end SpectralFactors.Repair
