module

public import SpectralFactors.Upper.Orientation
public import SpectralFactors.Graph.Incidences
public import Decomp.Count.Bregman

@[expose] public section

/-! Bounding perfect matchings via the permanent of the adjacency matrix. -/

namespace SpectralFactors.Upper

open Finset Real
open scoped Classical

noncomputable section

open Equiv
open Decomp.Count

variable {V : Type} [Fintype V] {G : Edges V} {d : ℕ}

def matchings (G : Edges V) : Finset (Edges V) :=
  univ.filter fun M => M ⊆ G ∧ Regular M 1

@[simp] lemma mem_matchings {M : Edges V} :
    M ∈ matchings G ↔ M ⊆ G ∧ Regular M 1 := by simp [matchings]

lemma matching_vertex (hs : Simple G) (M : ↥(matchings G)) (x : V) :
    ∃ y, nbr M.val x = {y} := by
  obtain ⟨hM,hr⟩ := mem_matchings.mp M.property
  exact card_eq_one.mp ((card_nbr (hs.sub hM) x).trans (hr x))

def mate (hs : Simple G) (M : ↥(matchings G)) (x : V) : V :=
  Classical.choose (matching_vertex hs M x)

lemma mate_eq (hs : Simple G) (M : ↥(matchings G)) (x : V) :
    nbr M.val x = {mate hs M x} :=
  Classical.choose_spec (matching_vertex hs M x)

lemma mate_link (hs : Simple G) (M : ↥(matchings G)) (x y : V) :
    link x y ∈ M.val ↔ y = mate hs M x := by
  rw [← mem_nbr,mate_eq hs,mem_singleton]

lemma mate_adj (hs : Simple G) (M : ↥(matchings G)) (x : V) :
    mate hs M x ∈ nbr G x :=
  mem_nbr.mpr ((mem_matchings.mp M.property).1 ((mate_link hs M x _).mpr rfl))

lemma mate_twice (hs : Simple G) (M : ↥(matchings G)) (x : V) :
    mate hs M (mate hs M x) = x := by
  symm
  rw [← mate_link, link_comm, mate_link]

def swap (hs : Simple G) (M : ↥(matchings G)) : Perm V :=
  ⟨mate hs M, mate hs M, mate_twice hs M, mate_twice hs M⟩

lemma swap_inj (hs : Simple G) : Function.Injective (swap hs) := by
  intro M N he
  have hm (x : V) : mate hs M x = mate hs N x := DFunLike.congr_fun he x
  apply Subtype.ext
  ext e
  by_cases hg : e ∈ G
  · obtain ⟨x,y,hxy,rfl⟩ := hs.pair hg
    rw [mate_link hs, mate_link hs, hm]
  · have hM := (mem_matchings.mp M.property).1
    have hN := (mem_matchings.mp N.property).1
    exact iff_of_false (fun h => hg (hM h)) (fun h => hg (hN h))

def pairUp (hs : Simple G) (T : ↥(matchings G) × ↥(matchings G)) : Duo V where
  f := swap hs T.1
  g := swap hs T.2
  ff := mate_twice hs T.1
  gg := mate_twice hs T.2
  nf x := (hs.ne (mate_adj hs T.1 x)).symm
  ng x := (hs.ne (mate_adj hs T.2 x)).symm

lemma pairUp_inj (hs : Simple G) : Function.Injective (pairUp hs) := by
  intro T T' h
  exact Prod.ext (swap_inj hs (congrArg Duo.f h)) (swap_inj hs (congrArg Duo.g h))

def adjacent (G : Edges V) (x y : V) : Prop := link x y ∈ G

lemma adjacent_degree (hs : Simple G) (hr : Regular G d) (x : V) :
    Bregman.deg (adjacent G) x = d := by
  have he : univ.filter (adjacent G x) = nbr G x := by ext y; simp [adjacent]
  rw [Bregman.deg, he, card_nbr hs, hr]

lemma pair_count (hs : Simple G) :
    (matchings G).card ^ 2 ≤ (Bregman.good (adjacent G)).card := by
  let T := ↥(matchings G) × ↥(matchings G)
  let f : T → Perm V := fun t => (pairUp hs t).orient
  have hi : Function.Injective f := Duo.orient_injective.comp (pairUp_inj hs)
  have he : (matchings G).card ^ 2 = (univ : Finset T).card := by
    simp only [T,sq,card_univ,Fintype.card_prod,Fintype.card_coe]
  rw [he]
  refine card_le_card_of_injOn f ?_ hi.injOn
  intro t _
  apply (Bregman.mem_good _ _).mpr
  intro x
  change link x ((pairUp hs t).orient x) ∈ G
  rcases (pairUp hs t).orient_choices x with h | h <;> rw [h]
  · exact mem_nbr.mp (mate_adj hs t.1 x)
  · exact mem_nbr.mp (mate_adj hs t.2 x)

theorem matching_bound (hs : Simple G) (hr : Regular G d) :
    ((matchings G).card : ℝ) ≤
      exp ((Fintype.card V : ℝ) / 2 * (log d.factorial / d)) := by
  rcases Nat.eq_zero_or_pos (matchings G).card with hzero | hp
  · rw [hzero,Nat.cast_zero]; exact (exp_pos _).le
  have hp' := (pow_pos hp 2).trans_le (pair_count hs)
  have hb := Bregman.log_card_perm_le (adjacent G) (adjacent_degree hs hr) hp'
  have ht := Real.log_le_log (show (0:ℝ) < ((matchings G).card : ℝ) ^ 2 by positivity)
    (show ((matchings G).card : ℝ) ^ 2 ≤ (Bregman.good (adjacent G)).card by
      exact_mod_cast pair_count hs)
  rw [Real.log_pow] at ht
  push_cast at ht
  apply (Real.log_le_iff_le_exp (by exact_mod_cast hp)).mp
  linarith

end

end SpectralFactors.Upper
