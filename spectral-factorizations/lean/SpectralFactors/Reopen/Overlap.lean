module

public import SpectralFactors.Reopen.Extend

@[expose] public section

/-! Vertex overlap follows deterministically from the reserved-edge test. -/

namespace SpectralFactors.Reopen

open Finset Real
open scoped Classical

noncomputable section

open Double Bisect

variable {V : Type} [Fintype V] {G R : Edges V}
    {d D s : ℕ} {P : Fin D → Edges V} {Z T : Fin D → Finset V} {L a ε p b : ℝ}

lemma overlap_edge (r : Setup d D s L a ε p b) (hs : Simple G) (hr : R ⊆ G)
    (hg : Nibble.Good G (G \ R) b P) (hc : Core R P Z d s a ε p)
    (hT : ∀ i, T i = Z i ∪ missing (P i)) (e) (he : e ∈ R) :
    ((univ.filter fun i => e ⊆ T i).card : ℝ) ≤ 4*p^2*d := by
  obtain ⟨x,y,hxy,rfl⟩ := hs.pair (hr he)
  let A := univ.filter (fun i => link x y ⊆ Z i)
  let B (z : V) := univ.filter (fun i => deg (P i) z = 0)
  have hh : univ.filter (fun i => link x y ⊆ T i) ⊆ A ∪ (B x ∪ B y) := by
    intro i hi
    simp only [mem_filter,mem_univ,true_and,hT,link_subset,mem_union,mem_missing] at hi
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and,link_subset]
    tauto
  have hn := (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hm : ((univ.filter (fun i => link x y ⊆ T i)).card : ℝ) ≤
      A.card + ((B x).card + ((B y).card : ℝ)) := by exact_mod_cast hn
  have ha : (A.card : ℝ) ≤ 2*p^2*d := hc.edge _ he
  have hb (z) : ((B z).card : ℝ) ≤ p^2*d := (hg.2.2.1 z).trans r.ends
  linarith only [hm,ha,hb x,hb y]

lemma sum_incidence (R : Edges V) (x : V) (T : Fin D → Finset V) :
    (∑ i, deg (induced R (T i)) x) =
      ∑ e ∈ starAt R x, (univ.filter fun i => e ⊆ T i).card := by
  have he (i) : deg (induced R (T i)) x =
      ∑ e ∈ starAt R x, if e ⊆ T i then 1 else 0 := by
    have hh : starAt (induced R (T i)) x = (starAt R x).filter (· ⊆ T i) := by
      ext e
      simp only [mem_filter,mem_star,mem_induced]
      tauto
    rw [deg,hh,← sum_filter]
    simp
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [← sum_filter]; simp

lemma overlap_vertex (r : Setup d D s L a ε p b) (hreg : Regular R s)
    (hc : ∀ i, Close (induced R (T i)) (T i) (p*s) (2*ε))
    (he : ∀ e ∈ R, ((univ.filter fun i => e ⊆ T i).card : ℝ) ≤ 4*p^2*d) (x : V) :
    ((univ.filter fun i => x ∈ T i).card : ℝ) ≤ 8*p*d := by
  let I := univ.filter fun i => x ∈ T i
  have h₁ := (scale r).2.1
  have lo (i) (hi : i ∈ I) : p*s/2 ≤ (deg (induced R (T i)) x : ℝ) := by
    have hh := abs_le.mp (hc i x (mem_filter.mp hi).2)
    linarith
  have hlo := (sum_le_sum lo).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ I) (fun _ _ _ => Nat.cast_nonneg _))
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,sum_incidence,Nat.cast_sum] at hlo
  have hhi := sum_le_sum (s:=starAt R x) (fun e he' => he e (star_sub _ _ he'))
  rw [sum_const,nsmul_eq_mul,show (starAt R x).card = s from hreg x] at hhi
  have hp : 0 < p*s/2 := by linarith only [h₁,r.restriction.error]
  apply le_of_mul_le_mul_right _ hp
  change (I.card : ℝ) * (p*s/2) ≤ _
  linarith only [hlo,hhi]

theorem overlap : OverlapStep := by
  intro V _ G R d D s L a ε p b P Z r hs hr hreg hg hc T hT hdeg
  have he := overlap_edge r hs hr hg hc hT
  exact ⟨he,overlap_vertex r hreg hdeg he⟩
end

end SpectralFactors.Reopen
