module

public import SpectralFactors.Graph.Geometry
public import SpectralFactors.Gap.Rayleigh

@[expose] public section

/-! A largest cut retains at least half the edges of every boundary. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Gap

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}

def Maximum (G : Edges V) (S : Finset V) : Prop :=
  ∀ T, (cut G T).card ≤ (cut G S).card

lemma cut_meet (G : Edges V) (S T : Finset V) :
    cut (cut G S) T = cut G S ∩ cut G T := by
  ext
  simp
  tauto

lemma cut_flip (h : Simple G) (S T : Finset V) :
    cut G ((S \ T) ∪ (T \ S)) =
      (cut G S \ cut G T) ∪ (cut G T \ cut G S) := by
  ext e
  by_cases he : e ∈ G
  · obtain ⟨x,y,hxy,rfl⟩ := h.pair he
    simp only [mem_cut, mem_union, mem_sdiff, inter_link hxy, he, true_and]
    by_cases xs : x ∈ S <;> by_cases ys : y ∈ S <;>
      by_cases xt : x ∈ T <;> by_cases yt : y ∈ T <;> simp [xs,ys,xt,yt]
  · simp [he]

lemma Maximum.half (hm : Maximum G S) (h : Simple G) (T : Finset V) :
    (cut G T).card ≤ 2 * (cut (cut G S) T).card := by
  have hc := hm ((S \ T) ∪ (T \ S))
  have hd : Disjoint (cut G S \ cut G T) (cut G T \ cut G S) :=
    sdiff_disjoint.mono_right sdiff_subset
  rw [cut_flip h, card_union_of_disjoint hd] at hc
  rw [cut_meet]
  have hs := card_sdiff_add_card_inter (cut G S) (cut G T)
  have ht := card_sdiff_add_card_inter (cut G T) (cut G S)
  rw [inter_comm] at ht
  omega

lemma Maximum.degrees (hm : Maximum G S) (h : Simple G) (x : V) :
    deg G x ≤ 2 * deg (cut G S) x := by
  simpa only [cut_singleton, deg] using hm.half h {x}

lemma Maximum.expands (hm : Maximum G S) (h : Simple G) {b : ℝ} (hb : Expands G U b) :
    Expands (cut G S) U (b/2) := by
  intro T ht
  have hc : ((cut G T).card : ℝ) ≤ 2 * (cut (cut G S) T).card := by
    exact_mod_cast hm.half h T
  linarith only [hc,hb T ht]

variable [Fintype V]

lemma maximum_exists (h : Simple G) :
    ∃ S, Maximum G S ∧ (univ \ S).card ≤ S.card := by
  obtain ⟨S,_,hm⟩ := exists_max_image (univ : Finset (Finset V)) (fun S => (cut G S).card)
    univ_nonempty
  have hmax : Maximum G S := fun T => hm T (mem_univ _)
  rcases le_total (univ \ S).card S.card with hl | hr
  · exact ⟨S,hmax,hl⟩
  have hc : univ \ (univ \ S) = S := by ext; simp
  refine ⟨univ \ S,?_,by rwa [hc]⟩
  intro T
  rw [cut_sdiff h (carried_univ G)]
  exact hmax T

lemma size_split (h : Simple G) {d : ℕ} (hr : Regular G d) (S : Finset V) :
    S.card * d = (cut G S).card + 2 * (induced G S).card := by
  unfold Regular at hr
  simpa only [hr, sum_const, smul_eq_mul] using h.sum_deg_split S

lemma max_difference (h : Simple G) {d : ℕ} (hr : Regular G d)
    (hev : Even (Fintype.card V)) (hle : (univ \ S).card ≤ S.card) :
    ∃ t : ℕ, S.card = (univ \ S).card + 2*t ∧
      (induced G S).card = (induced G (univ \ S)).card + t*d := by
  obtain ⟨n, hn⟩ := hev
  have hp := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ,hn] at hp
  have he : S.card = (univ \ S).card + 2 * (S.card - n) := by omega
  refine ⟨S.card-n,he,?_⟩
  have ha := size_split h hr S
  have hb := size_split h hr (univ \ S)
  rw [cut_sdiff h (carried_univ G)] at hb
  have hi := congrArg (· * d) he
  rw [add_mul, mul_assoc] at hi
  omega

lemma internal_partition (h : Simple G) (S : Finset V) :
    G \ cut G S = induced G S ∪ induced G (univ \ S) := by
  ext e
  by_cases he : e ∈ G
  · obtain ⟨x,y,hxy,rfl⟩ := h.pair he
    by_cases xs : x ∈ S <;> by_cases ys : y ∈ S <;>
      simp [inter_link hxy, he, link_subset, xs, ys, h _ he]
  · simp [he]

lemma internal_disjoint (h : Simple G) (S : Finset V) :
    Disjoint (induced G S) (induced G (univ \ S)) := by
  rw [disjoint_left]
  intro e he hf
  obtain ⟨x,y,_,rfl⟩ := h.pair (mem_induced.mp he).1
  exact (mem_sdiff.mp (link_subset.mp (mem_induced.mp hf).2).1).2
    (link_subset.mp (mem_induced.mp he).2).1

lemma internal_count (h : Simple G) (S : Finset V) :
    (G \ cut G S).card = (induced G S).card + (induced G (univ \ S)).card := by
  rw [internal_partition h, card_union_of_disjoint (internal_disjoint h _)]

lemma Maximum.near (hm : Maximum G S) {b : ℝ} (hn : Near G b) :
    ((G \ cut G S).card : ℝ) ≤ b * G.card := by
  obtain ⟨T,ht⟩ := hn
  have hf : (G \ cut G S).card ≤ (G \ cut G T).card := by
    rw [card_sdiff_of_subset (cut_sub _ _), card_sdiff_of_subset (cut_sub _ _)]
    exact Nat.sub_le_sub_left (hm T) _
  exact le_trans (Nat.cast_le.mpr hf) ht

end Gap

end

end SpectralFactors
