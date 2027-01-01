module

public import BlockLaws.Comparison.Lattice.Short
public import BlockLaws.Comparison.Lattice.Errors

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset Matrix BlockLaws.Covariance

noncomputable section

variable {n D i j k M : ℕ} {A : Array3 n D} {l : Mark D} {U : Frame D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k} {L δ e τ r : ℝ}

/-- The local estimates in physical coordinates. The denominator r depends on
    the frame, while the radius is computed in the common ambient coordinates. -/
structure Data (A : Array3 n D) (l : Mark D) (U : Frame D) (M : ℕ)
    (s : Sizes i) (t : Sizes j) (u : Sizes k) (r e τ : ℝ) : Prop where
  pos : 0 < r
  grid : ∀ x ∈ support A i j k, OnGrid U x
  central : ∀ x, OnGrid U x → radiusSq A l s t u x ≤ (scale n^7)^2 →
    0 < point A s t u x ∧
    |point A s t u x - Real.exp (-radiusSq A l s t u x / 2) / r| ≤
      e * (Real.exp (-radiusSq A l s t u x / 2) / r)
  tail : draw n s t u (fun X Y Z =>
    (1/3*scale n^7)^2 < radiusSq A l s t u (free A X Y Z)) ≤ τ
  shift : ∀ x, OnGrid U x → radiusSq A l s t u x ≤ (scale n^7)^2 →
    ∀ v, Short M v →
      |radiusSq A l s t u (x+U.embed v) - radiusSq A l s t u x| ≤ 1 / scale n^21

def Reduced (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (e τ : ℝ) : Prop :=
  0 < (V A s t u).det ∧
  (∀ x, radiusSq A l s t u x ≤ (scale n^7)^2 → 0 < point A s t u x ∧
    |point A s t u x - reference A l s t u x| ≤ e * reference A l s t u x) ∧
  draw n s t u (fun X Y Z =>
    (1/3*scale n^7)^2 < radiusSq A l s t u (free A X Y Z)) ≤ τ

theorem data_of_reduced (hD : 0 < D) (hn : 0 < n) (hs : Valid n s)
    (ht : Valid n t) (hu : Valid n u) (hL : 1 ≤ L) (hδ : 0 < δ)
    (hscale : 3 ≤ scale n) (hJ : markLoss D L δ * D * (M:ℝ)^2 ≤ scale n)
    (U : Frame D) (hg : Generates A L δ) (h : Reduced A l s t u e τ) :
    ∃ r : ℝ, Data (U.array A) (U.map l) U M s t u r e τ := by
  obtain ⟨hdet,hlocal,htail⟩ := h
  have hV := isUnit_iff_ne_zero.mpr hdet.ne'
  let r := ((n : ℝ) * Real.sqrt (2 * Real.pi)) ^ Fintype.card (Block D i j k) *
    Real.sqrt (V A s t u).det
  refine ⟨r,by unfold r; positivity,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact ⟨observe A w,(U.read A w.1 w.2.1 w.2.2).symm⟩
  · rintro x ⟨y,rfl⟩ hx
    rw [U.radius hV] at hx
    rw [U.point,U.radius hV]
    exact hlocal y hx
  · simp only [U.read,U.radius hV]
    exact htail
  · rintro x ⟨y,rfl⟩ hx v hv
    rw [U.radius hV,← pow_mul] at hx
    rw [← map_add,U.radius hV,U.radius hV]
    exact radius_shift hD hn hs ht hu hL hδ hg hV hscale hJ l y v hv hx

theorem Data.translate (h : Data A l U M s t u r e τ)
    (hscale : 3 ≤ scale n) (he : 1 / scale n^21 ≤ e) (heu : e ≤ 1/32)
    (x : Output D i j k) (hx : OnGrid U x) (hb : radiusSq A l s t u x ≤ (scale n^7)^2/4)
    (v : Output D i j k) (hv : Short M v) :
    |point A s t u (x+U.embed v) - point A s t u x| ≤ 8*e*point A s t u x := by
  have hs : 0 < scale n := by linarith
  have he0 : 0 ≤ e := le_trans (by positivity) he
  have hb' : radiusSq A l s t u x ≤ (scale n^7)^2 := by nlinarith [sq_nonneg (scale n^7)]
  have hd := h.shift x hx hb' v hv
  have hy : OnGrid U (x+U.embed v) := by
    obtain ⟨z,rfl⟩ := hx
    exact ⟨z+v,map_add _ _ _⟩
  have hr := h.pos
  exact translate_point he0 (by linarith) (by positivity)
    (h.central x hx hb').2 (h.central _ hy (outer_radius hscale hb hd)).2
    (translate_exp he0 (hd.trans he) (by linarith) r hr.le)

end
end BlockLaws.Comparison.Lattice
