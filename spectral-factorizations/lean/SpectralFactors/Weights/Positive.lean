module

public import SpectralFactors.Weights.Means

@[expose] public section

/-! Support and bounds adapted to counting the most probable assignments. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}

lemma valH_eligible (he : e ∈ f.H) (b : V → Bool) :
    (e ∈ same f.H b → Scale.unit R/2 ≤ f.valH b e ∧ f.valH b e ≤ 16*(R:ℝ)^2) ∧
    (e ∉ same f.H b → f.valH b e = 0) := by
  obtain ⟨x,y,hxy,rfl⟩ := f.simpleH.pair he
  rw [same_link hxy,f.valH_link he,wH,coeff,mate,if_pos rfl]
  constructor
  · intro h
    rw [if_pos h.2.symm]
    exact f.gain_range (strength_abs f.scale) x y _ _
  · intro h
    exact if_neg (fun hh => h ⟨he,hh.symm⟩)

lemma valF_eligible (he : e ∈ f.F) (b : V → Bool) :
    (e ∈ apart f.F b → Scale.unit R/2 ≤ f.valF b e ∧ f.valF b e ≤ 16*(R:ℝ)^2) ∧
    (e ∉ apart f.F b → f.valF b e = 0) := by
  obtain ⟨x,y,hxy,rfl⟩ := f.simpleF.pair he
  have hh : b y = (!b x) ↔ b x ≠ b y := by cases b x <;> cases b y <;> decide
  rw [apart_link hxy,f.valF_link he,wF,coeff,mate,if_neg (by decide : false ≠ true)]
  constructor
  · intro h
    rw [if_pos (hh.mpr h.2)]
    exact f.gain_range (f.tilt_abs x y) x y _ _
  · intro h
    exact if_neg (fun h' => h ⟨he,hh.mp h'⟩)

def black (e : Finset V) (b : V → Bool) := e ⊆ level b false

lemma black_link : black (link x y) b ↔ b x = false ∧ b y = false := by
  simp only [black,link_subset,mem_level]

lemma black_eq (he : e ∈ f.H) (b : V → Bool) :
    f.valNeg b e = if black e b then f.valH b e else 0 := by
  obtain ⟨x,y,_,rfl⟩ := f.simpleH.pair he
  rw [f.valNeg_link he,f.valH_link he,wNeg]
  simp only [black_link]
  cases b x <;> cases b y <;> simp [wH,coeff,mate]

lemma plus_bound (he : link x y ∈ f.H) (hs : link x y ∈ same f.H b)
    (hn : ¬ black (link x y) b) :
    f.valH b (link x y) ≤ 1/(f.p x*f.p y) := by
  have hh := ((same_link (f.simpleH.ne (mem_nbr.mpr he))).mp hs).2
  have ht : b y = true := by
    cases hy : b y
    · exact (hn (black_link.mpr ⟨hh.trans hy,hy⟩)).elim
    · rfl
  rw [f.valH_link he,hh,ht,wH,coeff,mate,if_pos rfl,if_pos rfl,gain,yes,yes]
  exact div_le_div_of_nonneg_right (num_range f.scale (strength_abs f.scale) true).2
    (mul_nonneg (f.side_pos x true).le (f.side_pos y true).le)

end Zero.Frame

end

end SpectralFactors
