module

public import SpectralFactors.Reopen.Pairs

@[expose] public section

/-! A common draw for all restrictions and reserved-edge tests. -/

namespace SpectralFactors.Reopen

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double Budget Bisect

variable {V : Type} [Fintype V] {G R : Edges V}
    {d D s : ℕ} {P : Fin D → Edges V} {L a ε p b : ℝ} {B : Rates (Key V D)}

attribute [local instance] keyDecidable

lemma edge_support (hs : Simple G) (hr : R ⊆ G) (hreg : Regular R s)
    (hg : Nibble.Good G (G \ R) b P) (j : Key V D) :
    (R.filter (fun e => j ∈ support P e)).card ≤ 2*s := by
  let T := R.filter (fun e => j ∈ support P e)
  have aux (e) (he : e ∈ T) : e ∈ j.2.biUnion (starAt R) ∧ j.2.card ≤ 2 := by
    obtain ⟨hR,hj⟩ := mem_filter.mp he
    obtain ⟨i,_,hkey⟩ := mem_biUnion.mp hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hkey
    have h := hs.sub ((hg.1 i).1.trans sdiff_subset)
    exact ⟨mem_biUnion.mpr ⟨x,self_block _ _,mem_star.mpr ⟨hR,hx⟩⟩,block_card h _⟩
  change T.card ≤ 2*s
  rcases T.eq_empty_or_nonempty with ht | ⟨e,he⟩
  · simp [ht]
  have sub : T ⊆ j.2.biUnion (starAt R) := fun _ h => (aux _ h).1
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  change (∑ x ∈ j.2, deg R x) ≤ 2*s
  rw [sum_congr rfl (fun x _ => hreg x),sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (aux e he).2

lemma edge_guard (hB : ∀ j, B.p j = p) (r : Setup d D s L a ε p b)
    (hs : Simple G) (hr : R ⊆ G) (hreg : Regular R s) (hg : Nibble.Good G (G \ R) b P) :
    Guard B.law d 1 (fun ω => ∀ e ∈ R,
      ((univ.filter fun i => e ⊆ core B P ω i).card : ℝ) ≤ 2*p^2*d) := by
  let g (e) (ω : B.law.Outcome) :=
    ((univ.filter fun i => e ⊆ core B P ω i).card : ℝ) ≤ 2*p^2*d
  apply Guard.local_family r.restriction.hd R (support P) g le_rfl
    (fun _ he => local_count hB r hs hr hg he)
  intro j
  have hh : ((R.filter fun e => j ∈ support P e).card : ℝ) ≤ 2*(s:ℝ) :=
    by exact_mod_cast edge_support hs hr hreg hg j
  exact hh.trans (r.restriction.cap.trans ((le_base d).trans (le_self_pow₀ (base_one d)
    (by norm_num))))

lemma select_neighbors (hs : Simple R) (P : Fin D → Edges V) (B : Rates (Key V D))
    (i : Fin D) (x : V) (ω : B.law.Outcome) :
    ((twins B P i).sel (nbr (copies R) (x,false)) ω).card =
      (nbr R x ∩ core B P ω i).card := by
  rw [← restricted_neighbors hs (x,false) (core B P ω i)]
  congr 1
  ext v
  simp [twins]

theorem cores : CoreStep := by
  intro V _ G R d D s L a ε p b P r hs hr hreg hx hg
  let B : Rates (Key V D) :=
    ⟨fun _ => p, fun _ => r.restriction.probability.le,fun _ => r.restriction.probability_le⟩
  have hB (j) : B.p j = p := rfl
  have hc : Close R univ s ε := by
    intro x _
    rw [hreg x,sub_self,abs_zero]
    exact r.restriction.error.le
  rw [← tube_univ] at hx
  let f (i : Fin D) := Selection R univ a ε p (twins B P i)
  have h (i : Fin D) (_ : i ∈ (univ : Finset (Fin D))) : Guard B.law d 3 (f i) := by
    have hh := hs.sub ((hg.1 i).1.trans sdiff_subset)
    exact restriction r.restriction (hs.sub hr) (carried_univ _) hc hx
      (twin_blocks B hh) (fun x _ => B.prob_hit (key P i x.1))
  have g := (Guard.all univ f h).both (edge_guard hB r hs hr hreg hg)
  have hpay : ((univ : Finset (Fin D)).card : ℝ) * 3 + 1 ≤ base d ^ 30 := by
    rw [card_univ,Fintype.card_fin]
    have hD : (D:ℝ) ≤ d := by exact_mod_cast r.palette
    apply le_trans _ (pow_le_pow_right₀ (base_one d) (show 2 ≤ 30 by decide))
    unfold base
    have hd : (4:ℝ) ≤ d := by exact_mod_cast r.restriction.size
    nlinarith
  obtain ⟨ω,_,hh,hpair⟩ := g.exists_pos hpay
  refine ⟨core B P ω,core_closed B (fun i => (hg.1 i).2) ω,?_,?_,hpair⟩
  · intro i x
    have hm := (hh i (mem_univ i)).neighbors (x,false) (by simp)
    rw [select_neighbors (hs.sub hr),hreg] at hm
    exact hm
  intro i
  have he := (hh i (mem_univ i)).expansion
  rw [sel_twins,← copies_induced (hs.sub hr)] at he
  exact he
end

end SpectralFactors.Reopen
