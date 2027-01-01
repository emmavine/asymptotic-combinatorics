module

public import SpectralFactors.Allocate.Lottery

@[expose] public section

/-! The eligible pieces can be thinned simultaneously. -/

namespace SpectralFactors.Allocate

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double Bisect Reopen

variable {V : Type} [Fintype V] {R : Edges V} {d D s : ℕ} {T : Fin D → Finset V}
    {P J : Fin D → Edges V} {p a ε t Q h δ η L : ℝ}

lemma piece (r : Setup d D s p a ε t Q h δ η L) (hs : Simple R) (hr : Regular R s)
    (hh : Holes R P J T d s a ε p) (v : Valid t R T) (i : Fin D) :
    Guard v.law d 2 (fun ω => Close (v.allocated ω i) (T i) Q η ∧
      Expands (copies (v.allocated ω i)) (tube (T i)) h) := by
  have hd (x) : deg (induced R (T i)) x ≤ d :=
    (deg_mono (induced_sub _ _) x).trans ((hr x).le.trans r.degree)
  have hlo : t*(2*ε) ≤ Q := by
    linarith only [r.thin.error,r.budget,r.bisect.margin,r.bisect.error]
  have hm (x) (hx : x ∈ T i) : |t*deg (induced R (T i)) x - Q| ≤ t*(2*ε) := by
    rw [r.mean,← mul_sub,abs_mul,abs_of_pos r.thin.pos]
    exact mul_le_mul_of_nonneg_left (hh.degrees i x hx) r.thin.pos.le
  have g := Reserve.sampling r.thin (hs.induced (T i)) (induced_carried _ _)
    hd (hh.expansion i) (v.bag i) (fun _ he => v.density i he) hlo hm
  exact g.imp (fun _ hω => ⟨fun x hx => (hω.2 x hx).trans r.budget,hω.1.weaken r.expansion⟩)

theorem allocate : AllocationStep := by
  intro V _ R d D s p a ε t Q h δ η L P J T r hs hr hh
  let v := valid r hh
  let f (i : Fin D) (ω : v.law.Outcome) :=
    Close (v.allocated ω i) (T i) Q η ∧ Expands (copies (v.allocated ω i)) (tube (T i)) h
  have g := Guard.all univ f (fun i _ => piece r hs hr hh v i)
  have pay : ((univ : Finset (Fin D)).card : ℝ) * 2 ≤ Budget.base d ^ 30 := by
    rw [card_univ,Fintype.card_fin]
    have hD : (D:ℝ) ≤ d := by exact_mod_cast r.palette
    apply le_trans _ (pow_le_pow_right₀ (Budget.base_one d) (show 2 ≤ 30 by decide))
    unfold Budget.base
    nlinarith
  obtain ⟨ω,_,hg⟩ := g.exists_pos pay
  exact ⟨v.allocated ω,v.sub ω,v.exclusive ω,
    fun i => (hg i (mem_univ i)).1,fun i => (hg i (mem_univ i)).2⟩
end

end SpectralFactors.Allocate
