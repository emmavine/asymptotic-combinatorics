module

public import SteinerMaxima.Rigid.Pool

@[expose] public section

/-! Translating the original columns and rounding products on a maximal family. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ K M : ℝ} {E : System n} {S T : Finset (Column n)}
  {f g w : Column n}

theorem meeting (split : Dichotomy) (h : Scale d n δ) (he : IsDesign d E)
    (hs : Phases d E δ S) (hw : Sound d E (16*δ) w) :
    ∃ f ∈ S, ∃ g ∈ S, Near δ f (g*w) := by
  by_contra! hh
  have hc (f g : S) : Away f.val (g.val*w) := by
    refine (split_sound split h he (original_sound h hs f.property)
      ((original_sound h hs g.property).mul h he hw) (by linarith only [h.pos])).resolve_right ?_
    exact hh f f.property g g.property
  let U : (↥S ⊕ ↥S) → Column n := Sum.elim Subtype.val (fun g => g.val*w)
  have hu : ∀ i, UnitCol (U i) := by
    rintro (f|g)
    · exact hs.unit _ f.property
    · exact (original_sound h hs g.property).1.mul hw.1
  have ha (f g : S) (hne : f ≠ g) : Away f.val g.val :=
    original_sep split h he hs f.property g.property (fun e => hne (Subtype.ext e))
  have hap : ∀ i j, i ≠ j → Away (U i) (U j) := by
    rintro (f|f) (g|g) hne
    · exact ha f g (fun e => hne (congrArg Sum.inl e))
    · exact hc f g
    · exact (hc g f).symm
    · exact (ha f g (fun e => hne (congrArg Sum.inr e))).mul_right hw.1
  have hh' := pack h.npos hu hap
  rw [Fintype.card_sum,Fintype.card_coe,Nat.cast_add] at hh'
  linarith only [hh',original_many h hs,h.npos]

theorem near_rays (hn : Near δ f g) : Rays (10000*δ) (copies f) (copies g) :=
  fun _ => hn

theorem Net.round (ht : Net S T) (split : Dichotomy) (h : Scale d n δ)
    (he : IsDesign d E) (hs : Phases d E δ S) (hw : Sound d E (16*δ) w) :
    ∃ t : T, Rays (40000*δ) (copies t.val) (copies w) := by
  obtain ⟨f,hf,g,hg,hc⟩ := meeting split h he hs hw
  obtain ⟨t,ht',hn⟩ := ht.cover split h he hs (mem_pool.mpr ⟨f,hf,g,hg,rfl⟩)
  have hu : UnitCol g := hs.unit _ hg
  have hh := (near_rays hc).mul_right hu.dual.flat
  have hmul : copies (g*w)*copies (dual g) = copies w := by
    change copies ((g*w)*dual g) = copies w
    rw [mul_comm g w,mul_assoc,hu.cancel,mul_one]
  rw [hmul] at hh
  exact ⟨⟨t,ht'⟩,((near_rays hn).trans hh).mono (by linarith)⟩

set_option maxHeartbeats 600000 in
theorem assemble (split : Dichotomy) : Assemble := by
  intro b m ε h F he A hs
  obtain ⟨B,hB⟩ := net_exists A
  let s : B → Column m := Subtype.val
  let t (i : B) := copies (s i)
  have hu (i : B) : Sound b F (4*ε) (s i) :=
    pool_sound h he hs (hB.subset i.property)
  have ha (i j : B) (hne : i ≠ j) : Away (s i) (s j) :=
    hB.sep _ i.property _ j.property (fun e => hne (Subtype.ext e))
  have hd (i j : B) (hr : Rays (16*(40000*ε)) (t i) (t j)) : i = j := by
    by_contra hne
    exact (ha i j hne).not_block (M := 16*(40000*ε)) h (hu i).1 (hu j).1 (by linarith only) (hr 0)
  have hc : Sound b F (16*ε) 1 := by
    refine ⟨fun i => by simp,?_⟩
    simp [phaseError]
    linarith only [h.pos]
  obtain ⟨e,he'⟩ := hB.round split h he hs hc
  have hn (i : B) : ∃ j : B, Rays (40000*ε) (t j) (conjugate (t i)) :=
    hB.round (w := dual (s i)) split h he hs ((hu i).dual.mono (by linarith only [h.pos]))
  have hp (i j : B) : ∃ k : B, Rays (40000*ε) (t k) (t i*t j) :=
    hB.round (w := s i * s j) split h he hs (((hu i).mul h he (hu j)).mono (by linarith only))
  choose neg hneg using hn
  choose op hop using hp
  have hO : Round.Operations t (40000*ε) e neg op :=
    ⟨fun i => (hu i).1.flat,by linarith only [h.pos],hd,he',hneg,hop⟩
  obtain ⟨hAdd,hm⟩ := hO.group
  refine ⟨↥B,inferInstance,hAdd,s,?_,pack (s := s) h.npos (fun i => (hu i).1) ha,hu,ha,
    fun i j => hm i j 0⟩
  rw [Fintype.card_coe]
  exact hB.many split h he hs

end

end SteinerMaxima.Rigid
