module

public import SteinerMaxima.Rigid.Dichotomy
public import PerfectCovers.Rounding.Operations
public import PerfectCovers.LocalLaw.Projection

@[expose] public section

/-! Multiplication of phases and separation of the initial columns. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ K M : ℝ} {E : System n} {S T : Finset (Column n)}
  {f g w : Column n}

def dual (f : Column n) : Column n := fun i => conj (f i)

def copies (f : Column n) : Point n := fun p => f p.2

theorem UnitCol.flat (hf : UnitCol f) : PerfectCovers.Half.flat (copies f) :=
  fun p => hf p.2

theorem UnitCol.dual (hf : UnitCol f) : UnitCol (Rigid.dual f) :=
  fun i => (Complex.norm_conj _).trans (hf i)

theorem UnitCol.mul (hf : UnitCol f) (hg : UnitCol g) : UnitCol (f*g) := by
  intro i
  rw [Pi.mul_apply,norm_mul,hf i,hg i,one_mul]

theorem UnitCol.cancel (hf : UnitCol f) : f * Rigid.dual f = 1 := funext fun i => unit_star (hf i)

theorem Sound.mono (hf : Sound d E K f) (h : K ≤ M) : Sound d E M f := ⟨hf.1,hf.2.trans h⟩

theorem Sound.dual (hf : Sound d E K f) : Sound d E K (Rigid.dual f) := by
  refine ⟨hf.1.dual,?_⟩
  have he (z : ℂ) : ‖conj z-1‖ = ‖z-1‖ := by
    simpa only [map_sub,map_one] using Complex.norm_conj (z-1)
  simpa only [phaseError,Rigid.dual,← map_prod,he] using hf.2

theorem Sound.mul (h : Scale d n δ) (hE : IsDesign d E)
    (hf : Sound d E K f) (hg : Sound d E M g) : Sound d E (2*(K+M)) (f*g) := by
  refine ⟨hf.1.mul hg.1,?_⟩
  let q := Laws.genuine d E
  let F (u : Column n) (x : Word d n) := ∏ i, u (x i)
  have he (x : Word d n) : ‖F (f*g) x-1‖^2 ≤
      2*(‖F f x-1‖^2+‖F g x-1‖^2) := by
    have hu : ‖F f x‖ = 1 := Signs.phaseProd_unit hf.1 univ x
    have heq : F (f*g) x = F f x * F g x := by simp [F,prod_mul_distrib]
    rw [heq]
    have hh := square_split (F f x*F g x) (F f x) 1
    rw [show F f x*F g x-F f x = F f x*(F g x-1) by ring,norm_mul,hu,one_mul,add_comm]
      at hh
    exact hh
  have hv := Signs.av_mono (h.law hE) he
  rw [Signs.av_mul,Signs.av_add] at hv
  change phaseError d E (f*g) ≤ 2*(phaseError d E f + phaseError d E g) at hv
  linarith only [mul_le_mul_of_nonneg_left hv h.npos.le,hf.2,hg.2]

theorem split_sound (hs : Dichotomy) (h : Scale d n δ) (he : IsDesign d E)
    (hf : Sound d E K f) (hg : Sound d E M g) (ht : 2*(K+M) ≤ 100*δ) :
    Away f g ∨ Near δ f g :=
  hs h he f g hf.1 hg.1 ((hf.mul h he hg.dual).2.trans ht)

theorem block_corr (hf : UnitCol f) (hg : UnitCol g) (hb : Block f g M) :
    2*(n:ℝ)-M ≤ 2*‖dotSum f g‖ := by
  obtain ⟨z,hz,hb⟩ := hb
  have hh : ∑ i, (conj (z*g i)*f i).re = (conj z * dotSum f g).re := by
    rw [← Complex.re_sum,dotSum,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [map_mul]; ring
  have hr : ∑ i, ‖z*g i - f i‖^2 ≤ M := by
    simpa only [norm_sub_rev (z*g _) (f _)] using hb
  have hu (i) := hf i
  have hv (i) := hg i
  simp only [PerfectCovers.Local.projection_identity,norm_mul,hu,hv,hz,one_mul,one_pow,
    sum_sub_distrib,← mul_sum,hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hr
  have h₁ := Complex.re_le_norm (conj z * dotSum f g)
  rw [norm_mul,Complex.norm_conj,hz,one_mul] at h₁
  linarith

theorem Away.symm (ha : Away f g) : Away g f := by
  have hh : dotSum g f = conj (dotSum f g) := by
    simp only [dotSum,map_sum,map_mul,starRingEnd_self_apply,mul_comm (conj _) _]
  rwa [Away,hh,Complex.norm_conj]

theorem Away.mul_right (ha : Away f g) (hw : UnitCol w) : Away (f*w) (g*w) := by
  have he : dotSum (f*w) (g*w) = dotSum f g := by
    exact sum_congr rfl fun i _ => by
      rw [Pi.mul_apply,Pi.mul_apply,map_mul,mul_mul_mul_comm,unit_star (hw i),mul_one]
  rw [Away,he]
  exact ha

theorem Away.not_block (h : Scale d n δ) (hf : UnitCol f) (hg : UnitCol g)
    (ha : Away f g) (hm : M ≤ 640000*δ) : ¬Block f g M := by
  intro hb
  have h₁ : ‖dotSum f g‖ ≥ (n:ℝ)/2 := by
    linarith only [h.big,h.small,hm,block_corr hf hg hb]
  unfold Away at ha
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  nlinarith only [h₂,ha,h.big]

theorem original_sound (h : Scale d n δ) (hs : Phases d E δ S)
    (hf : f ∈ S) : Sound d E δ f := by
  refine ⟨hs.unit _ hf,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ h.npos).mp (hs.small f hf)

theorem original_sep (split : Dichotomy) (h : Scale d n δ) (he : IsDesign d E)
    (hs : Phases d E δ S) (hf : f ∈ S) (hg : g ∈ S) (hne : f ≠ g) : Away f g := by
  rcases split_sound split h he (original_sound h hs hf) (original_sound h hs hg)
    (by linarith only [h.pos]) with ha|hb
  · exact ha
  have hh := block_corr (hs.unit _ hf) (hs.unit _ hg) hb
  have hv : ‖dotSum f g‖ ≤ 3*(n:ℝ)/4 := hs.separate f hf g hg hne
  exfalso
  linarith only [hh,hv,h.big,h.small]

theorem original_many (h : Scale d n δ) (hs : Phases d E δ S) :
    99*(n:ℝ) ≤ 100*(S.card:ℝ) := by
  linarith only [hs.many,mul_le_mul_of_nonneg_right h.small h.npos.le,h.npos]

end

end SteinerMaxima.Rigid
