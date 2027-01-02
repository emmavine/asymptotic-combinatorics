module

public import Duplex.Points.Existence

@[expose] public section

/-!
# One stationary point for each class

Two stationary points of value close to one which are neighbours modulo phases are in the same class. Distinct classes have
separated phases of small energy, so there are at most `m ^ 3` classes. Every point of large value is near one of them.
-/

namespace Duplex.Points
open Finset Function Duplex.Signs Duplex.Gains Duplex.Words
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d lam L ζ c θ : ℝ} {u v : Vect m}

/-- The conditions on the threshold `ζ` of the values. -/
structure Fine (g d ζ : ℝ) : Prop where
  pos : 0 < ζ
  half : ζ ≤ 1 / 2
  tight : d * (816 / g * ζ) ≤ (g / 32) ^ 2
  apart : 144 / g * ζ ≤ (g / 64) ^ 2 / 2
  tiny : ζ ≤ (g ^ 2 / 10000) ^ 2

/-- The separation of the classes. -/
def gapConst (g : ℝ) : ℝ := (g / 64) ^ 2 / 20

lemma near_mean (hm : 0 < m) {t : ℝ} (i : Fin 3) :
    (1 - t ^ 2) * (m : ℝ) ^ 2 ≤ (∑ a, ‖u i a‖) ^ 2 ↔ 1 - mean u i ^ 2 ≤ t ^ 2 := by
  have hm' : (0 : ℝ) < (m : ℝ) ^ 2 := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  rw [sum_norm hm, mul_pow, mul_comm ((m : ℝ) ^ 2), mul_le_mul_iff_left₀ hm']
  constructor <;> intro h <;> linarith

lemma high_of_near (hm : 0 < m) (hn : Near (g / 100) ζ μ u lam) : High g μ u lam := by
  refine ⟨hn.1.1, stationary_value hm hn.1, ?_⟩
  have h1 := sum_le_sum fun i (_ : i ∈ univ) => (near_mean hm i).mp (hn.2.2 i)
  rw [← deficit_eq] at h1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  nlinarith [sq_nonneg g]

section
variable (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 1 ≤ d) (hζ : Fine g d ζ)
include hm h hg hg1 hd hζ

lemma tight_of_le (hl : 1 - ζ ≤ lam) : Tight g d lam := by
  refine le_trans ?_ hζ.tight
  have : 1 - lam ≤ ζ := by linarith
  gcongr

/-- **Neighbours modulo phases are in the same class.** -/
theorem alike_of_near (hu : Near (g / 100) ζ μ u lam) (hv : Near (g / 100) ζ μ v L) {t : Fin 3 → ℂ} (ht : Phases t)
    (hn : gapSq t u v ≤ (g / 64) ^ 2) : Alike u v := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have Hu := high_of_near hm hu
  have Hv := high_of_near hm hv
  have lu := hu.1.2.1
  have lv := hv.1.2.1
  obtain ⟨z, D, hz, hD, hzD, h1⟩ := rigid hm h hg hg1 hd Hv lv.le (tight_of_le hm h hg hg1 hd hζ hv.2.1) le_rfl
    (stationary_flat hm hv.1) Hu.unit ht hn
  obtain ⟨z', D', hz', hD', hzD', h2⟩ := rigid hm h hg hg1 hd Hu lu.le (tight_of_le hm h hg hg1 hd hζ hu.2.1) le_rfl
    (stationary_flat hm hu.1) Hv.unit (phases_conj ht) (by rwa [← gapSq_swap ht])
  rw [Hu.value, Complex.norm_real, Real.norm_eq_abs, abs_of_pos lu] at h1
  rw [Hv.value, Complex.norm_real, Real.norm_eq_abs, abs_of_pos lv] at h2
  have e0 : g / 4 * D ^ 2 ≤ 0 := by
    have : 0 ≤ g / 4 * D' ^ 2 := by positivity
    linarith
  have e1 : lam = L := by
    have : 0 ≤ g / 4 * D' ^ 2 := by positivity
    have : 0 ≤ g / 4 * D ^ 2 := by positivity
    linarith
  have D0 : D ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < g / 4 * D ^ 2 := by positivity
    linarith
  have g0 : gapSq z u v = 0 := le_antisymm (hzD.trans (by linarith)) (gapSq_nonneg _ _ _)
  have all : ∀ i a, u i a = z i * v i a := by
    intro i a
    rw [gapSq_eq, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at g0
    have := (size_zero_iff hm _).mp (pow_eq_zero_iff two_ne_zero |>.mp (g0 i (mem_univ i))) a
    exact sub_eq_zero.mp this
  refine ⟨z, hz, ?_, all⟩
  have e2 : cubic μ u = (∏ i, z i) * cubic μ v := by
    rw [← cubic_rotate]; congr 1; funext i a; exact all i a
  rw [Hu.value, Hv.value, e1] at e2
  have lc : (L : ℂ) ≠ 0 := by exact_mod_cast lv.ne'
  exact mul_right_cancel₀ lc (by rw [← e2, one_mul])

lemma deficit_small (hu : High g μ u lam) (hl : 1 - ζ ≤ lam) : deficit u ≤ 4 / g * ζ := by
  refine (hu.deficit_le hm h hg hg1).trans ?_
  have : 1 - lam ≤ ζ := by linarith
  gcongr

/-- Separated points have separated phases. -/
theorem spin_apart (hu : Near (g / 100) ζ μ u lam) (hv : Near (g / 100) ζ μ v L) {z : Fin 3 → ℂ} (hz : Phases z)
    (hn : (g / 64) ^ 2 < gapSq z u v) : ∃ i, gapConst g * m ≤ ∑ a, ‖spin u i a - z i * spin v i a‖ ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_contra hc
  push Not at hc
  have au := deficit_small hm h hg hg1 hd hζ (high_of_near hm hu) hu.2.1
  have av := deficit_small hm h hg hg1 hd hζ (high_of_near hm hv) hv.2.1
  have err : ∀ (w : Vect m) i a, ‖w i a - spin w i a‖ ^ 2 = (‖w i a‖ - 1) ^ 2 := fun w i a => by
    have : w i a - spin w i a = spin w i a * ((‖w i a‖ - 1 : ℝ) : ℂ) := by
      push_cast; rw [mul_sub, spin_mul, mul_one]
    rw [this, norm_mul, spin, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have b : ∀ i, (∑ a, ‖u i a - z i * v i a‖ ^ 2) / m ≤ 3 * gapConst g + 6 * deficit u + 6 * deficit v := by
    intro i
    have h1 : ∑ a, ‖u i a - z i * v i a‖ ^ 2 ≤ 3 * ∑ a, ‖spin u i a - z i * spin v i a‖ ^ 2 +
        3 * ∑ a, (‖u i a‖ - 1) ^ 2 + 3 * ∑ a, (‖v i a‖ - 1) ^ 2 := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      have e1 : u i a - z i * v i a = (spin u i a - z i * spin v i a) + (u i a - spin u i a) + -(z i * (v i a - spin v i a)) := by ring
      have e2 := norm_add₃_le (a := spin u i a - z i * spin v i a) (b := u i a - spin u i a) (c := -(z i * (v i a - spin v i a)))
      rw [← e1, norm_neg, norm_mul, hz i, one_mul] at e2
      rw [← err u, ← err v]
      have e3 := pow_le_pow_left₀ (norm_nonneg _) e2 2
      nlinarith [sq_nonneg (‖spin u i a - z i * spin v i a‖ - ‖u i a - spin u i a‖),
        sq_nonneg (‖spin u i a - z i * spin v i a‖ - ‖v i a - spin v i a‖), sq_nonneg (‖u i a - spin u i a‖ - ‖v i a - spin v i a‖)]
    have h2 := amplitude_error hm hu.1.1 i
    have h3 := amplitude_error hm hv.1.1 i
    have h4 := (hc i).le
    rw [div_le_iff₀ hm'] at h2 h3 ⊢
    linarith
  have h5 : gapSq z u v ≤ 3 * (3 * gapConst g + 6 * deficit u + 6 * deficit v) := by
    rw [gapSq, sum_div]
    refine (sum_le_sum fun i _ => b i).trans_eq ?_
    simp; ring
  have h6 := hζ.apart
  have h7 : 3 * (6 * (4 / g * ζ) + 6 * (4 / g * ζ)) = 144 / g * ζ := by ring
  rw [gapConst] at h5
  linarith [sq_nonneg (g / 64)]

/-- The phases have a small energy. -/
lemma spin_energy (hu : Near (g / 100) ζ μ u lam) : ∑ e, μ e * ‖1 - ∏ i, spin u i (e i)‖ ^ 2 ≤ 400 / g * ζ := by
  have h1 := (high_of_near hm hu).turn_le hm h hg hg1
  have h2 : ∑ e, μ e * ‖1 - ∏ i, spin u i (e i)‖ ^ 2 = 2 * ∑ e, μ e * (1 - (turn u e).re) := by
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [norm_sub_rev, show ∏ i, spin u i (e i) = turn u e from rfl, one_sub_re _ (norm_turn u e)]; ring
  rw [h2]
  have : 200 / g * (1 - lam) ≤ 200 / g * ζ := by
    have : 1 - lam ≤ ζ := by linarith [hu.2.1]
    gcongr
  have e : 400 / g * ζ = 2 * (200 / g * ζ) := by ring
  linarith

lemma far_of_not_alike (hu : Near (g / 100) ζ μ u lam) (hv : Near (g / 100) ζ μ v L) (hn : ¬ Alike u v) {z : Fin 3 → ℂ}
    (hz : Phases z) : (g / 64) ^ 2 < gapSq z u v := by
  by_contra hc
  exact hn (alike_of_near hm h hg hg1 hd hζ hu hv hz (not_lt.mp hc))

/-- A set of representatives of distinct classes. -/
def Distinct (g ζ : ℝ) (μ : Triple m → ℝ) (S : Finset (Vect m)) : Prop :=
  (∀ u ∈ S, ∃ lam, Near (g / 100) ζ μ u lam) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Alike u v

/-- **At most `m ^ 3` classes.** -/
theorem card_distinct (hF : FewPhases (gapConst g) θ μ) (hθ : 400 / g * ζ ≤ θ) {S : Finset (Vect m)} (hS : Distinct g ζ μ S) :
    #S ≤ m ^ 3 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have c0 : 0 < gapConst g := by unfold gapConst; positivity
  have key : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ z, Phases z → ∃ i, gapConst g * m ≤ ∑ a, ‖spin u i a - z i * spin v i a‖ ^ 2 := by
    intro u hu v hv huv z hz
    obtain ⟨l, hl⟩ := hS.1 u hu
    obtain ⟨l', hl'⟩ := hS.1 v hv
    exact spin_apart hm h hg hg1 hd hζ hl hl' hz (far_of_not_alike hm h hg hg1 hd hζ hl hl' (hS.2 u hu v hv huv) hz)
  have inj : Set.InjOn spin (S : Set (Vect m)) := by
    intro u hu v hv e
    by_contra huv
    obtain ⟨i, hi⟩ := key u hu v hv huv 1 phases_one
    rw [e] at hi
    have : 0 < gapConst g * m := by positivity
    simp at hi; linarith
  rw [← card_image_of_injOn inj]
  refine hF _ ?_ ?_
  · intro φ hφ
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hφ
    obtain ⟨l, hl⟩ := hS.1 u hu
    exact ⟨fun i a => norm_phase _, (spin_energy hm h hg hg1 hd hζ hl).trans hθ⟩
  · intro φ hφ ψ hψ hne z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hφ
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hψ
    exact key u hu v hv (fun e => hne (by rw [e])) z hz

lemma alike_symm (ha : Alike u v) : Alike v u := by
  obtain ⟨z, hz, h1, h2⟩ := ha
  refine ⟨fun i => conj (z i), phases_conj hz, by rw [← map_prod, h1, map_one], fun i a => ?_⟩
  rw [h2 i a]; linear_combination (-(v i a)) * unit_mul_conj (hz i)

/-- **The net of the classes.** -/
theorem exists_net (hF : FewPhases (gapConst g) θ μ) (hθ : 400 / g * ζ ≤ θ) :
    ∃ S val, Net (g / 100) ζ (gapConst g) μ S val := by
  set K : Set ℕ := {k | ∃ S, Distinct g ζ μ S ∧ #S = k}
  have hK : BddAbove K := ⟨m ^ 3, by rintro k ⟨S, hS, rfl⟩; exact card_distinct hm h hg hg1 hd hζ hF hθ hS⟩
  have hne : K.Nonempty := ⟨0, ∅, by simp [Distinct], by simp⟩
  obtain ⟨S, hS, hc⟩ := Nat.sSup_mem hne hK
  have value : ∀ {u lam}, Near (g / 100) ζ μ u lam → (cubic μ u).re = lam := fun hn => by
    rw [stationary_value hm hn.1, Complex.ofReal_re]
  refine ⟨S, fun u => (cubic μ u).re, ?_, card_distinct hm h hg hg1 hd hζ hF hθ hS, ?_, ?_⟩
  · intro u hu
    obtain ⟨l, hl⟩ := hS.1 u hu
    rw [value hl]; exact hl
  · intro u lam hu
    have : ∃ v ∈ S, Alike u v := by
      by_contra hno
      push Not at hno
      have hnot : u ∉ S := fun hu' => hno u hu' ⟨1, phases_one, by simp, fun i a => by simp⟩
      have h1 : Distinct g ζ μ (insert u S) := by
        refine ⟨fun v hv => ?_, fun v hv w hw hvw => ?_⟩
        · rcases mem_insert.mp hv with rfl | hv
          · exact ⟨lam, hu⟩
          · exact hS.1 v hv
        · rcases mem_insert.mp hv with hv1 | hv1 <;> rcases mem_insert.mp hw with hw1 | hw1
          · exact (hvw (hv1.trans hw1.symm)).elim
          · rw [hv1]; exact hno w hw1
          · rw [hw1]; exact fun ha => hno v hv1 (alike_symm hm h hg hg1 hd hζ ha)
          · exact hS.2 v hv1 w hw1 hvw
      have h2 := le_csSup hK ⟨insert u S, h1, rfl⟩
      rw [card_insert_of_notMem hnot, ← hc] at h2
      omega
    obtain ⟨v, hv, z, hz, hp, ha⟩ := this
    refine ⟨v, hv, ⟨z, hz, hp, ha⟩, ?_⟩
    have e : u = fun i a => z i * v i a := by funext i a; exact ha i a
    rw [← value hu, e, cubic_rotate, hp, one_mul]
  · intro u hu v hv huv z hz
    obtain ⟨l, hl⟩ := hS.1 u hu
    obtain ⟨l', hl'⟩ := hS.1 v hv
    have h1 := far_of_not_alike hm h hg hg1 hd hζ hl hl' (hS.2 u hu v hv huv) hz
    have h2 : gapConst g ≤ (g / 64) ^ 2 := by unfold gapConst; linarith [sq_nonneg (g / 64)]
    linarith

omit hd hζ hg hg1 h in
lemma positive_value (μ : Triple m → ℝ) (u : Vect m) : ∃ z, Phases z ∧ cubic μ (fun i a => z i * u i a) = (‖cubic μ u‖ : ℂ) := by
  refine ⟨fun i => if i = 0 then conj (phase (cubic μ u)) else 1, fun i => ?_, ?_⟩
  · dsimp only; split_ifs
    · rw [Complex.norm_conj, norm_phase]
    · simp
  · rw [cubic_rotate]; simp [conj_phase_mul]

/-- **Every point of large value is near the net**, whatever the separation `c` of the net. -/
theorem near_net {S : Finset (Vect m)} {val : Vect m → ℝ} (hS : Net (g / 100) ζ c μ S val) (hu : Unit u)
    (hdu : deficit u ≤ (g / 50) ^ 2) (hl : 1 - ζ ≤ ‖cubic μ u‖) : ∃ v ∈ S, ∃ z, Phases z ∧ gapSq z u v ≤ 8 / g * ζ := by
  have ζ0 := hζ.pos
  obtain ⟨z, hz, hv⟩ := positive_value hm μ u
  set w : Vect m := fun i a => z i * u i a with hw
  set lam := ‖cubic μ u‖
  have l0 : 0 < lam := by linarith [hζ.half]
  have Hw : High g μ w lam := ⟨unit_rotate hz hu, hv, by
    have : deficit w = deficit u := by simp only [hw, deficit, norm_mul, hz _, one_mul]
    rw [this]; exact hdu⟩
  have sq : √ζ ^ 2 = ζ := Real.sq_sqrt ζ0.le
  have s0 : 0 < √ζ := Real.sqrt_pos.mpr ζ0
  obtain ⟨v, L, hs, hL, hdv, z₁, hz₁, hn⟩ := exists_stationary hm h hg hg1 hd Hw l0 (tight_of_le hm h hg hg1 hd hζ hl) s0
    (by rw [sq]; linarith) (Real.sqrt_le_iff.mpr ⟨by positivity, hζ.tiny⟩)
  rw [sq] at hn
  have Hv : High g μ v L := ⟨hs.1, stationary_value hm hs, hdv⟩
  have hL1 : L ≤ 1 := by linarith [Hv.tau_nonneg hm h hg hg1]
  have g4 : (g ^ 2 / 10000) ^ 2 = g ^ 4 / 10 ^ 8 := by ring
  have hζ4 := hζ.tiny
  rw [g4] at hζ4
  obtain ⟨z₂, D, hz₂, hD, hzD, hval⟩ := rigid hm h hg hg1 hd Hv hs.2.1.le (tight_of_le hm h hg hg1 hd hζ (hl.trans hL)) le_rfl
    (stationary_flat hm hs) Hw.unit hz₁ (hn.trans (by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [pow_pos hg 4]))
  rw [Hw.value, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l0] at hval
  have hD2 : 2 * D ^ 2 ≤ 8 / g * ζ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]; nlinarith
  have nv : Near (g / 100) ζ μ v L := by
    refine ⟨hs, hl.trans hL, fun i => (near_mean hm i).mpr ?_⟩
    have a1 := deficit_small hm h hg hg1 hd hζ Hv (hl.trans hL)
    have a2 : 1 - mean v i ^ 2 ≤ deficit v := by
      rw [deficit_eq]
      exact single_le_sum (f := fun i => 1 - mean v i ^ 2)
        (fun j _ => by nlinarith [centred_size hm hs.1 j, sq_nonneg (size (centred v j))]) (mem_univ i)
    refine a2.trans (a1.trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ hg]
    have : g ^ 4 ≤ g ^ 3 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
    nlinarith [pow_pos hg 3]
  obtain ⟨v', hv', ⟨y, hy, -, hvy⟩, -⟩ := hS.cover v L nv
  have e : v = fun i a => y i * v' i a := by funext i a; exact hvy i a
  refine ⟨v', hv', fun i => conj (z i) * (z₂ i * y i), phases_mul (phases_conj hz) (phases_mul hz₂ hy), ?_⟩
  rw [← gapSq_left hz fun i => z₂ i * y i, ← gapSq_right, ← e]
  exact hzD.trans hD2

end

end

end Duplex.Points
