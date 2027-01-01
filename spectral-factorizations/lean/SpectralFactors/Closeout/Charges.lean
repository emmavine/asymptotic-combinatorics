module

public import SpectralFactors.Closeout.Closed
public import SpectralFactors.Closeout.Imbalance

@[expose] public section

/-! Incidence identities for crossing and internal graphs. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V : Type} [Fintype V] {G H : Edges V} {A S T : Finset V}
    {x y : V} {b : V → Bool} {v : Bool}

lemma valence_add (h : Disjoint G H) :
    valence (G ∪ H) = fun x => valence G x + valence H x := by
  funext x
  simp [valence,deg_add h]

lemma valence_cut (hc : cut G A = G) :
    (∑ x ∈ A, valence G x) = G.card := by
  have hh := sum_cut_deg G A
  rw [hc] at hh
  simp only [valence,← Nat.cast_sum,hh]

lemma valence_total (hg : Simple G) :
    (∑ x, valence G x) = 2*G.card := by
  simp only [valence,← Nat.cast_sum,hg.sum_eq (carried_univ _),Nat.cast_mul,Nat.cast_ofNat]

lemma valence_apart (hg : Simple G) (hh : G ⊆ apart H b) (v : Bool) :
    (∑ x ∈ level b v, valence G x) = G.card := by
  have hc := valence_cut (cut_inherit (cut_twice H (level b true)) hh)
  cases v
  · have he := split_sum univ b (valence G)
    rw [univ_inter,univ_inter,valence_total hg,hc] at he
    omega
  exact hc

lemma charge_restrict (hg : Simple G) (h : Stable G T) (A S : Finset V) :
    imbalance A S (valence (induced G T)) = imbalance A (S ∩ T) (valence G) := by
  rw [imbalance_twice,imbalance_twice,h.sum hg,h.sum hg,inter_right_comm S A]

lemma charge_cross (hg : Simple G) (hc : cut G A = G) (h : Stable G S) :
    imbalance A S (valence G) = 0 := by
  have he := charge_restrict hg h A univ
  rw [univ_inter] at he
  rw [← he,imbalance_twice,univ_inter,valence_cut (cut_inherit hc (induced_sub _ _)),
    valence_total (hg.induced _),sub_self]

lemma charge_left (hg : Simple G) (ha : Carried G A) (hh : G ⊆ apart H b) (v : Bool) :
    imbalance A (level b v) (valence G) = G.card := by
  have h : Stable G A := fun _ _ he _ => (link_subset.mp (ha _ he)).2
  rw [imbalance_twice,← h.sum hg,ha.induced_eq,valence_apart hg hh]
  ring

lemma charge_right (hg : Simple G) (ha : Carried G (univ \ A)) (hh : G ⊆ apart H b) (v : Bool) :
    imbalance A (level b v) (valence G) = -(G.card:ℤ) := by
  have hz : (∑ x ∈ level b v ∩ A, valence G x) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hn : x ∉ univ \ A := fun he => (mem_sdiff.mp he).2 (mem_inter.mp hx).2
    simp [valence,deg_zero ha hn]
  rw [imbalance_twice,hz,valence_apart hg hh]
  ring

lemma charge_bridge {R d : ℕ} (f : Zero.Frame G R d) (hs : H ⊆ Core.bridge G f.A f.b) :
    imbalance f.A (level f.b true) (valence H) = H.card := by
  have ha := cut_inherit (cut_twice f.D (f.A ∩ level f.b true)) hs
  have ht := cut_inherit (cut_twice f.H (level f.b true))
    (hs.trans (Core.bridge_sub G f.A f.b))
  rw [imbalance_twice,inter_comm,valence_cut ha,valence_cut ht]
  ring
end

end SpectralFactors.Closeout
