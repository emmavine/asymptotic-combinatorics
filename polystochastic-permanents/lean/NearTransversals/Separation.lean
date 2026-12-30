module

public import NearTransversals.StableEquation

@[expose] public section

/-! Existence of a separated cover for all polystochastic arrays. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Geometry

variable {n : ℕ} {w : Array3 n} {P : Point n → Prop} {ε : ℝ}

theorem DomainLaw.approximation (hp : DomainLaw P) (hw : Polystochastic w) (hn : 0 < n)
    (he : 0 ≤ ε) (hs : ε ≤ 1/10000)
    (hg : ∀ u, P u → UnitBlocks u → Stable w P u →
      ∀ i x, gradient w u i x = ((form w u).re:ℂ)*star (u (i,x))) :
    Approximation w ε P := by
  intro z hpz hz
  obtain ⟨u,hu,ht,hi,hd⟩ := cap_interior hp hz hpz hw hn he hs
  obtain ⟨hpu,hb,_⟩ := hu.1
  refine ⟨u,hpu,peak_of_stationary hn (lam := (form w u).re) ?_ ht,hd⟩
  exact ⟨hb,by linarith,(Complex.re_le_norm _).trans (hw.form_bound hn hb),
    hg u hpu hb (hu.stable hp hi)⟩

theorem all_law : DomainLaw (fun _ : Point n => True) where
  closed := by simp
  rotate := by simp
  normalize := by simp

theorem full_approximation (hw : Polystochastic w) (hn : 0 < n) (he : 0 ≤ ε)
    (hs : ε ≤ 1/10000) : Approximation w ε (fun _ => True) :=
  all_law.approximation hw hn he hs (fun _ _ hu h => h.gradient hu)

end Geometry

theorem Parameters.tiny (p : Parameters) : p.ε ≤ 1/10000 := by
  linarith [p.epsilon_small,p.alpha_small]

theorem separation (p : Parameters) : Separation p := by
  intro n hn w hw
  have hn' : 0 < n := p.first.trans hn
  have h := Geometry.full_approximation hw hn' p.epsilon_pos.le p.tiny
  exact Geometry.tripartite_cover h hw hn' p.epsilon_pos.le (p.tiny.trans (by norm_num))

end

end NearTransversals
