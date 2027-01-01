module

/- Adapted from ProperPlex/Classes/Build.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.Distances
public import Splitting.Port.Classes.Packing
public import Splitting.Port.Classes.GaugeApprox

/-! # Construct the decomposition of a finite low-action level -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Probabilities OnLevel

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r M ρ q w : ℕ} [NeZero M] {α K : ℝ} {k : Fin m → ℕ} {b : Fin m}
    {A : E → Finset V} {p : E → Fin m → ℝ} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {X : Finset V} {G D : Finset E}

def Controlled.build (h : Controlled A Γ n r (level A D p n r b M K) α K)
    (hp : ∀ e i, 0 ≤ p e i) (hv : Fintype.card V ≤ 3 * n) (hm : n ≤ M)
    (hg : GridGauges Γ b M) : Classes A D p Γ n r b M K (classC α m K) := by
  let S := level A D p n r b M K
  let R := together (M := M) (b := b) n A Γ
  let f := fun a : Domain b V M => action A D p (angles a)
  have he : OnLevel S R := h.all_coordinates
  have hf : ∀ x, f 0 ≤ f x := by
    intro x
    simp only [f, angles_zero, action_zero]
    exact action_nonneg hp A D _
  have h0 : 0 ∈ S := by
    have hk := zero_le_one.trans h.large
    unfold S
    rw [mem_level, angles_zero, action_zero]
    positivity
  refine ⟨representatives S R f, block S R, he.zero_mem f hf h0, ?_,
    he.cover f hf, he.disjoint f hf, ?_, ?_, ?_, h.count f hf, ?_⟩
  · intro u hu
    have hs := (he.representative f hf hu).1
    exact mem_block.mpr ⟨hs, he.refl u hs⟩
  · intro u _ a ha
    exact mem_level.mp (mem_block.mp ha).1
  · intro u hu a ha
    exact he.least f hf hu ha
  · intro u hu a ha
    obtain ⟨ha', ht⟩ := mem_block.mp ha
    exact h.near_grid hv hm hg ha' (he.representative f hf hu).1 ht
  · intro u hu z g hgr hd
    have hs := (he.representative f hf hu).1
    by_cases hlow : action A D p (angles (u + z)) ≤ K * n * r
    · have ha : u + z ∈ S := mem_level.mpr hlow
      have hb : u + z ∈ block S R u := mem_block.mpr ⟨ha, h.short_shift hs ha hgr hd⟩
      exact ⟨he.least f hf hu hb, fun _ => hb⟩
    · exact ⟨(mem_level.mp hs).trans (lt_of_not_ge hlow).le, fun h' => (hlow h').elim⟩

/-- Build classes on every grid meeting the size and gauge requirements. -/
def buildClasses (hs : Scale n r) (ha : 0 < α) (hK : 1 ≤ K)
    (hr : classOrder α m K ≤ r) (h₁ : Real.log n ≤ (r : ℝ)) (h₂ : (r : ℝ) ≤ 5 * Real.log n)
    (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hp : Law A n r ρ α k b (active A X) G p)
    (hb : PhaseBounds phaseC phasec phaseLogC phaseLogOrder n A Γ)
    (hv : Fintype.card V ≤ 3 * n) (hm : n ≤ M) (hgrid : GridGauges Γ b M) :
    Classes A (active A X) p Γ n r b M K (classC α m K) :=
  have h : Controlled A Γ n r (level A (active A X) p n r b M K) α K :=
    ⟨hs, hr, hK, h₁, h₂, hb, fun _ he i => level_energy hs ha hg hc hp he i⟩
  h.build hp.nonneg hv hm hgrid

/-- The particular logarithmic scale and modulus used for Fourier inversion. -/
def logClasses [NeZero n] (hs : Scale n (logLevel n)) (ha : 0 < α) (hK : 1 ≤ K)
    (hr : classOrder α m K ≤ logLevel n)
    (hg : Geometry A n ρ q w) (hc : Common A n (logLevel n) X G)
    (hp : Law A n (logLevel n) ρ α k b (active A X) G p)
    (hb : PhaseBounds phaseC phasec phaseLogC phaseLogOrder n A Γ)
    (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n)) :
    Classes A (active A X) p Γ n (logLevel n) b (modulus n) K (classC α m K) :=
  have hl := Phases.log_lower (phase_parameters hs).1
  have hr' := logLevel_between hl
  buildClasses hs ha hK hr (by linarith only [hl, hr'.1]) hr'.2 hg hc hp hb hv
    (modulus_gt hs.n_pos le_rfl).le hgrid

end ProperPlex.Fourier

end
