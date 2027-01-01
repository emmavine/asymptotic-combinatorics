module

public import SpectralFactors.Reopen.Blocks

@[expose] public section

/-! A reserved edge only needs an overlap test on its two endpoints. -/

namespace SpectralFactors.Reopen

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double Budget

variable {V : Type} [Fintype V] {G R : Edges V} {e : Finset V}
    {d D s : ℕ} {P : Fin D → Edges V} {L a ε p b : ℝ} {B : Rates (Key V D)}

/-- Use the same equality instances as the generic product law. -/
local instance keyDecidable (V : Type) (D : ℕ) : DecidableEq (Key V D) :=
  fun _ _ => Classical.propDecidable _

def keys (P : Fin D → Edges V) (e : Finset V) (i : Fin D) : Finset (Key V D) :=
  e.image (key P i)

def support (P : Fin D → Edges V) (e : Finset V) : Finset (Key V D) :=
  univ.biUnion (keys P e)

lemma keys_card (he : e.card = 2) (P : Fin D → Edges V) (i) :
    (keys P e i).card ≤ 2 := card_image_le.trans_eq he

lemma support_card (he : e.card = 2) (P : Fin D → Edges V) :
    (support P e).card ≤ 2*D := by
  apply card_biUnion_le.trans
  simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ => keys_card he P i)

lemma freq (P : Fin D → Edges V) (e : Finset V) (j : Key V D) :
    Blocks.freq univ (keys P e) j ≤ 1 := by
  refine (Blocks.cover {j.1} ?_).trans (by simp)
  intro i _ h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact mem_singleton_self _

lemma edge_dep (B : Rates (Key V D)) (P : Fin D → Edges V) (e : Finset V) (i) :
    B.law.DependsOn (fun ω => e ⊆ core B P ω i) (keys P e i) := by
  intro ω η h
  apply propext
  constructor
  · intro hm x hx
    rw [mem_core,← h _ (mem_image.mpr ⟨x,hx,rfl⟩)]
    exact (mem_core B).mp (hm hx)
  intro hm x hx
  rw [mem_core,h _ (mem_image.mpr ⟨x,hx,rfl⟩)]
  exact (mem_core B).mp (hm hx)

lemma edge_prob (hB : ∀ j, B.p j = p) (hs : Simple G) (hr : R ⊆ G)
    (hg : Nibble.Good G (G \ R) b P) (he : e ∈ R) (i) :
    B.law.prob (fun ω => e ⊆ core B P ω i) = p^2 := by
  obtain ⟨x,y,hxy,rfl⟩ := hs.pair (hr he)
  have hh : Simple (P i) := hs.sub ((hg.1 i).1.trans sdiff_subset)
  have hk : (sample B P i).key x ≠ (sample B P i).key y :=
    fun h => distinct hh (hg.1 i).1 hxy he (congrArg Prod.snd h)
  have hu (z) : (sample B P i).density z = p :=
    (B.prob_hit (key P i z)).trans (hB _)
  have heq : (fun ω => link x y ⊆ core B P ω i) =
      fun ω => (sample B P i).hit x ω ∧ (sample B P i).hit y ω := by
    funext ω
    simp [core,link_subset]
  rw [heq,Sample.both _ hk,hu,hu,sq]

lemma local_count (hB : ∀ j, B.p j = p) (r : Setup d D s L a ε p b)
    (hs : Simple G) (hr : R ⊆ G) (hg : Nibble.Good G (G \ R) b P) (he : e ∈ R) :
    Cert B.law (Budget.rate d) (fun j => if j ∈ support P e then exp (-time d) else 0)
      (fun ω => ((univ.filter fun i => e ⊆ core B P ω i).card : ℝ) ≤ 2*p^2*d) := by
  let f (i : Fin D) (ω : B.law.Outcome) := e ⊆ core B P ω i
  have hd (i) (_ : i ∈ (univ : Finset (Fin D))) : B.law.DependsOn (f i) (keys P e i) :=
    edge_dep B P e i
  have h₀ := r.restriction.hd
  have ht := time_ge h₀
  have hp := r.restriction.probability
  have hu : 0 < p^2*d := by have : 0 < d := h₀; positivity
  have hh : ((support P e).card : ℝ) ≤ base d ^ 2 := by
    have hc : ((support P e).card : ℝ) ≤ 2*d :=
      by exact_mod_cast (support_card (hs _ (hr he)) P).trans (Nat.mul_le_mul_left 2 r.palette)
    unfold base
    nlinarith
  have hpay : 2*Budget.rate d * (support P e).card ≤ time d :=
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) (rate_pos d).le)).trans
      ((pay h₀).trans ht)
  have htot := Blocks.total_le (s:=univ) (keys P e) (m:=2)
    (fun i _ => by exact_mod_cast keys_card (hs _ (hr he)) P i)
  rw [card_univ,Fintype.card_fin] at htot
  have hv := Average.squares (Blocks.freq_nonneg _ _) (freq P e)
    (by norm_num) htot
  have hvar : 2*time d * (∑ j, Blocks.freq univ (keys P e) j ^ 2) ≤ (p^2*d)^2 := by
    have hD : (D:ℝ) ≤ d := by exact_mod_cast r.palette
    have ht' : 0 ≤ time d := by linarith
    linarith only [mul_le_mul_of_nonneg_left hv ht',
      mul_le_mul_of_nonneg_left hD ht',r.overlaps]
  apply (Cert.bounded (Blocks.count_dep _ _ _ hd)
    (Blocks.count _ _ _ hd) hu ht hpay hvar).imp
  intro ω hω
  have hm := Blocks.mean B.law univ f
  rw [sum_congr rfl (fun i _ => edge_prob hB hs hr hg he i),sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  rw [hm] at hω
  have hD : (D:ℝ) ≤ d := by exact_mod_cast r.palette
  have hu' := sub_le_iff_le_add.mp (abs_le.mp hω).2
  have hu'' : p^2*d + D*p^2 ≤ 2*p^2*d := by
    linarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg p)]
  have heq : univ.filter (fun i => e ⊆ core B P ω i) =
      @Finset.filter (Fin D) (fun i => f i ω) (fun _ => Classical.propDecidable _) univ := by
    ext i
    simp only [mem_filter,f]
  rw [heq]
  exact hu'.trans hu''
end

end SpectralFactors.Reopen
