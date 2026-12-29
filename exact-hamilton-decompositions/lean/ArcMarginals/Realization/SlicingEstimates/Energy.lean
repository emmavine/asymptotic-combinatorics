module

public import ArcMarginals.Realization.SlicingEstimates.Spectral
public import ArcMarginals.Realization.SlicingEstimates.Sampling
public import ArcMarginals.Realization.SlicingEstimates.Tests

@[expose] public section

/-!
# The global event: sampling of the slow energies and repaired places
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Matrix ArcMarginals Realization.Witness

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {W : α → β → ℝ}
  {P : FinProd} {k : ℕ}

/-- The sampled energies of one copy. -/
def Sample (W : α → β → ℝ) (p : ℝ) (ξ : α ⊕ β → ℝ) : Prop :=
  ∀ g ∈ slowSpace (placeWalk W) (p / 4),
    3 / 4 * p ^ 2 * Q1 W g ≤ Qf (placeWalk W) ξ g ∧
    ∑ u, Rf (placeWalk W) ξ p g u ^ 2 ≤ p ^ 3 / 128 * Q1 W g

/-- Mass of a centred slow function. -/
lemma small_mass (hW : Bistochastic₂ W) {β' l : ℝ} (hβ : 0 < β') (hβ1 : β' ≤ 1) (l0 : 0 < l)
    (hgap : ∀ h : α ⊕ β → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h) (J : ℕ)
    {g : α ⊕ β → ℝ} (hg : g ∈ slowSpace (placeWalk W) β') :
    ∃ m : ℝ, ∀ (h : α ⊕ β → ℝ) (mx : ℝ), (∀ x, 0 ≤ h x) → 0 ≤ mx → (∀ y, ((Mw W ^ J) *ᵥ h) y ≤ mx) →
      ∑ x, h x * (g x - m) ^ 2 ≤ mx * ((β'⁻¹ ^ J) ^ 2 * (Q1 W g / l)) := by
  obtain ⟨E⟩ := exists_basis W
  obtain ⟨m, hm⟩ := hgap g
  refine ⟨m, fun h mx h0 mx0 hmx => ?_⟩
  have hg' : (fun x => g x - m) ∈ slowSpace (placeWalk W) β' :=
    Submodule.sub_mem _ hg (E.const_mem hW hβ1 m)
  obtain ⟨v, hv, hn⟩ := E.invert hβ J hg'
  have h1 := mass_le hW J h v h0 hmx
  rw [hv] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (hn.trans ?_) mx0)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [le_div_iff₀ l0, mul_comm]
  exact hm

/-- Differences of a slow function at two places. -/
lemma small_point (hW : Bistochastic₂ W) {β' l e : ℝ} (hβ : 0 < β') (hβ1 : β' ≤ 1) (l0 : 0 < l)
    (hgap : ∀ h : α ⊕ β → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h) {J : ℕ} (e0 : 0 ≤ e)
    (he : ∀ u w, (Mw W ^ J) u w ≤ e) {g : α ⊕ β → ℝ} (hg : g ∈ slowSpace (placeWalk W) β')
    (x y : α ⊕ β) : (g x - g y) ^ 2 ≤ 4 * e * (β'⁻¹ ^ J) ^ 2 / l * Q1 W g := by
  obtain ⟨m, hm⟩ := small_mass hW hβ hβ1 l0 hgap J hg
  have one : ∀ z, (g z - m) ^ 2 ≤ e * ((β'⁻¹ ^ J) ^ 2 * (Q1 W g / l)) := by
    intro z
    have h := hm (Pi.single z 1) e (fun u => ?_) e0 (fun u => ?_)
    · simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h
      exact h
    · rw [Pi.single_apply]; split_ifs <;> norm_num
    · rw [mulVec_single_one]; exact he u z
  have hx := one x
  have hy := one y
  have r : 4 * e * (β'⁻¹ ^ J) ^ 2 / l * Q1 W g = 4 * (e * ((β'⁻¹ ^ J) ^ 2 * (Q1 W g / l))) := by ring
  rw [r]
  nlinarith [sq_nonneg (g x - m + (g y - m))]

/-- **After the repairs**: retouched places of small walk mass do not spoil the energies. -/
lemma repair_energy (hW : Bistochastic₂ W) {p l δ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (l0 : 0 < l)
    (hgap : ∀ h : α ⊕ β → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h) {J : ℕ} (δ0 : 0 ≤ δ)
    (hsmall : 4 * δ * ((p / 4)⁻¹ ^ J) ^ 2 / l ≤ p ^ 3 / 1024)
    (ξ ξ' τ : α ⊕ β → ℝ) (hξ : ∀ u, ξ u = 0 ∨ ξ u = 1) (hξ' : ∀ u, ξ' u = 0 ∨ ξ' u = 1)
    (hτ : ∀ u, τ u = 0 ∨ τ u = 1) (agree : ∀ u, τ u = 0 → ξ' u = ξ u)
    (mass : ∀ y, ((Mw W ^ J) *ᵥ τ) y ≤ δ) (hs : Sample W p ξ)
    (g : α ⊕ β → ℝ) (hg : g ∈ slowSpace (placeWalk W) (p / 4)) :
    p ^ 2 / 2 * Qf (placeWalk W) 1 g ≤ Qf (placeWalk W) ξ' g ∧
      ∑ u, Rf (placeWalk W) ξ' p g u ^ 2 ≤ p ^ 3 / 32 * Qf (placeWalk W) 1 g := by
  change p ^ 2 / 2 * Q1 W g ≤ _ ∧ _ ≤ p ^ 3 / 32 * Q1 W g
  have Q0 := Q1_nonneg hW g
  obtain ⟨hQ, hR⟩ := hs g hg
  have τ0 : ∀ u, 0 ≤ τ u := fun u => by rcases hτ u with h | h <;> rw [h]; norm_num
  have diff : ∀ u, |ξ' u - ξ u| ≤ τ u := by
    intro u
    rcases hτ u with h | h
    · rw [agree u h, sub_self, abs_zero, h]
    · rw [h, abs_le]
      rcases hξ u with a | a <;> rcases hξ' u with b | b <;> rw [a, b] <;> norm_num
  set err : ℝ := ∑ u, ∑ v, placeWalk W u v * τ v * (g u - g v) ^ 2 with herr
  have err_le : err ≤ p ^ 3 / 1024 * Q1 W g := by
    obtain ⟨m, hm⟩ := small_mass hW (β' := p / 4) (by positivity) (by linarith) l0 hgap J hg
    set h : α ⊕ β → ℝ := τ + Mw W *ᵥ τ with hh
    have h0 : ∀ x, 0 ≤ h x := fun x =>
      add_nonneg (τ0 x) (sum_nonneg fun v _ => mul_nonneg (pw_nonneg hW _ _) (τ0 v))
    have hmx : ∀ y, ((Mw W ^ J) *ᵥ h) y ≤ 2 * δ := by
      intro y
      have c : (Mw W ^ J) *ᵥ (Mw W *ᵥ τ) = Mw W *ᵥ ((Mw W ^ J) *ᵥ τ) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← pow_succ, pow_succ']
      rw [hh, mulVec_add, c, Pi.add_apply]
      have : (Mw W *ᵥ ((Mw W ^ J) *ᵥ τ)) y ≤ δ := by
        refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (mass v)
          (pw_nonneg hW y v)).trans_eq ?_
        rw [← sum_mul]
        change (∑ v, placeWalk W y v) * δ = δ
        rw [pw_sum hW, one_mul]
      linarith [mass y]
    have h1 := hm h (2 * δ) h0 (by linarith) hmx
    set g' : α ⊕ β → ℝ := fun x => g x - m with hg'
    have h2 : err ≤ 2 * ∑ x, h x * g' x ^ 2 := by
      have a : err ≤ ∑ u, ∑ v, (2 * (placeWalk W u v * τ v * g' u ^ 2)
          + 2 * (placeWalk W u v * τ v * g' v ^ 2)) := by
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
        have e : g u - g v = g' u - g' v := by simp only [hg']; ring
        have c0 := mul_nonneg (pw_nonneg hW u v) (τ0 v)
        have s : (g' u - g' v) ^ 2 ≤ 2 * g' u ^ 2 + 2 * g' v ^ 2 := by
          nlinarith [sq_nonneg (g' u + g' v)]
        rw [e]
        have := mul_le_mul_of_nonneg_left s c0
        linarith
      have b1 : ∑ u, ∑ v, placeWalk W u v * τ v * g' u ^ 2 = ∑ u, (Mw W *ᵥ τ) u * g' u ^ 2 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_mul]; rfl
      have b2 : ∑ u, ∑ v, placeWalk W u v * τ v * g' v ^ 2 = ∑ v, τ v * g' v ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_mul, ← sum_mul, pw_sum' hW, one_mul]
      refine a.trans_eq ?_
      simp only [sum_add_distrib, ← mul_sum]
      rw [b1, b2, hh]
      simp only [Pi.add_apply, add_mul, sum_add_distrib]
      ring
    have h3 : 2 * δ * (((p / 4)⁻¹ ^ J) ^ 2 * (Q1 W g / l)) * 2
        = 4 * δ * ((p / 4)⁻¹ ^ J) ^ 2 / l * Q1 W g := by ring
    have h4 := mul_le_mul_of_nonneg_right hsmall Q0
    linarith
  have sym : ∑ u, ∑ v, placeWalk W u v * τ u * (g u - g v) ^ 2 = err := by
    rw [herr, sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [pw_symm v u]; ring
  have p3 : p ^ 3 ≤ p ^ 2 := pow_le_pow_of_le_one hp.le hp1 (by norm_num)
  have p30 : 0 ≤ p ^ 3 * Q1 W g := mul_nonneg (pow_nonneg hp.le _) Q0
  constructor
  · have d : Qf (placeWalk W) ξ g - Qf (placeWalk W) ξ' g ≤ err := by
      have a : ∑ u, ∑ v, placeWalk W u v * ξ u * ξ v * (g u - g v) ^ 2
          - ∑ u, ∑ v, placeWalk W u v * ξ' u * ξ' v * (g u - g v) ^ 2
          ≤ ∑ u, ∑ v, (placeWalk W u v * τ u * (g u - g v) ^ 2
            + placeWalk W u v * τ v * (g u - g v) ^ 2) := by
        simp only [← sum_sub_distrib]
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
        have c0 := mul_nonneg (pw_nonneg hW u v) (sq_nonneg (g u - g v))
        have key : ξ u * ξ v - ξ' u * ξ' v ≤ τ u + τ v := by
          have du := (abs_le.1 (diff u)).1
          have dv := (abs_le.1 (diff v)).1
          rcases hξ u with a | a <;> rcases hξ v with b | b <;> rcases hξ' u with c | c <;>
            rcases hξ' v with d | d <;> rw [a] at du ⊢ <;> rw [b] at dv ⊢ <;> rw [c] at du ⊢ <;>
            rw [d] at dv ⊢ <;> linarith [τ0 u, τ0 v]
        have := mul_le_mul_of_nonneg_left key c0
        linarith
      simp only [sum_add_distrib] at a
      rw [sym, ← herr] at a
      unfold Qf
      linarith
    have s1 := mul_le_mul_of_nonneg_right p3 Q0
    have s2 : 0 ≤ p ^ 2 * Q1 W g := mul_nonneg (sq_nonneg _) Q0
    linarith
  · have d : ∀ u, (Rf (placeWalk W) ξ' p g u - Rf (placeWalk W) ξ p g u) ^ 2
        ≤ ∑ v, placeWalk W u v * τ v * (g u - g v) ^ 2 := by
      intro u
      have e : Rf (placeWalk W) ξ' p g u - Rf (placeWalk W) ξ p g u
          = ∑ v, placeWalk W u v * (ξ' v - ξ v) * (g u - g v) := by
        unfold Rf
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun v _ => by ring
      rw [e]
      have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
        (r := fun v => placeWalk W u v * (ξ' v - ξ v) * (g u - g v))
        (f := fun v => placeWalk W u v)
        (g := fun v => placeWalk W u v * (ξ' v - ξ v) ^ 2 * (g u - g v) ^ 2)
        (fun v _ => pw_nonneg hW _ _)
        (fun v _ => mul_nonneg (mul_nonneg (pw_nonneg hW _ _) (sq_nonneg _)) (sq_nonneg _))
        (fun v _ => by ring)
      rw [pw_sum hW, one_mul] at cs
      refine cs.trans (sum_le_sum fun v _ => ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pw_nonneg hW _ _)) (sq_nonneg _)
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (diff v) 2
      rw [sq_abs] at h1
      refine h1.trans ?_
      rcases hτ v with h | h <;> rw [h] <;> norm_num
    have s : ∑ u, Rf (placeWalk W) ξ' p g u ^ 2
        ≤ 2 * ∑ u, Rf (placeWalk W) ξ p g u ^ 2 + 2 * err := by
      rw [herr, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      have h1 := d u
      nlinarith [sq_nonneg (Rf (placeWalk W) ξ' p g u - 2 * Rf (placeWalk W) ξ p g u)]
    linarith

/-- **Retouched places** have a small walk mass, with high probability. -/
lemma retouch_fail (hW : Bistochastic₂ W) (grp : α ⊕ β → P.ι) {Te : Tests P} {s : ℕ} {G : ℝ}
    {Jt : P.Outcome × P.Outcome × Finset P.ι → ℝ} (R : ResampleLaw P Te s G Jt) (s0 : 0 < s)
    (G0 : 0 ≤ G) {J : ℕ} {g e δ : ℝ} (g0 : 0 < g) (e0 : 0 < e) (he : ∀ u w, (Mw W ^ J) u w ≤ e)
    (hg : ∀ i, ((univ.filter fun z => grp z = i).card : ℝ) ≤ g) (hδ : 16 * G ≤ δ) :
    ∑ o, (if ∀ v, ((Mw W ^ J) *ᵥ fun z => if grp z ∈ o.2.2 then 1 else 0) v ≤ δ then 0 else Jt o)
      ≤ Fintype.card (α ⊕ β) * Real.exp (-δ / (8 * s * (g * e))) := by
  classical
  set u : α ⊕ β → P.ι → ℝ := fun v i => ∑ z ∈ univ.filter (fun z => grp z = i), (Mw W ^ J) v z with hu
  have mass : ∀ (v : α ⊕ β) (T : Finset P.ι),
      ((Mw W ^ J) *ᵥ fun z => if grp z ∈ T then 1 else 0) v = ∑ i ∈ T, u v i := by
    intro v T
    change ∑ z, (Mw W ^ J) v z * (if grp z ∈ T then 1 else 0) = _
    simp only [hu, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_ite_eq T (grp z) (fun _ => (Mw W ^ J) v z)]
    split_ifs <;> simp
  have tail : ∀ v, ∑ o, (if δ ≤ ∑ i ∈ o.2.2, u v i then Jt o else 0)
      ≤ Real.exp (-δ / (8 * s * (g * e))) := by
    intro v
    refine touched_tail R.nonneg R.touched s0 G0 (u v)
      (fun i => sum_nonneg fun z _ => Mpow_nonneg hW _ _ _) ?_ (g * e) (mul_pos g0 e0) (fun i => ?_) δ hδ
    · rw [show ∑ i, u v i = ∑ z, (Mw W ^ J) v z from
        sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _, Mpow_row hW]
    · refine (sum_le_card_nsmul _ _ e fun z _ => he v z).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hg i) e0.le
  refine le_trans (b := ∑ o, ∑ v, if δ ≤ ∑ i ∈ o.2.2, u v i then Jt o else 0) ?_ ?_
  · refine sum_le_sum fun o _ => ?_
    have nn : ∀ v ∈ (univ : Finset (α ⊕ β)), 0 ≤ if δ ≤ ∑ i ∈ o.2.2, u v i then Jt o else 0 :=
      fun v _ => by split_ifs; exacts [R.nonneg o, le_rfl]
    by_cases c : ∀ v, ((Mw W ^ J) *ᵥ fun z => if grp z ∈ o.2.2 then 1 else 0) v ≤ δ
    · rw [if_pos c]; exact sum_nonneg nn
    · rw [if_neg c]
      push Not at c
      obtain ⟨v, hv⟩ := c
      rw [mass] at hv
      refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_univ v))
      rw [if_pos hv.le]
  · rw [sum_comm]
    refine (sum_le_sum fun v _ => tail v).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]

/-! ## Sampling -/

/-- Coordinates on the slow space modulo constants, orthonormal for the energy. -/
lemma slow_coords (hW : Bistochastic₂ W) {β' l : ℝ} (hβ : β' ≤ 1) (l0 : 0 < l)
    (hgap : ∀ h : α ⊕ β → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (w : m → α ⊕ β → ℝ),
      Fintype.card m ≤ Fintype.card (α ⊕ β) ∧
      (∀ d : m → ℝ, (fun x => ∑ i, d i * w i x) ∈ slowSpace (placeWalk W) β') ∧
      (∀ d : m → ℝ, Q1 W (fun x => ∑ i, d i * w i x) ≤ ∑ i, d i ^ 2) ∧
      ∀ g ∈ slowSpace (placeWalk W) β', ∃ d : m → ℝ, ∑ i, d i ^ 2 = Q1 W g ∧
        ∀ x y, g x - g y = (∑ i, d i * w i x) - ∑ i, d i * w i y := by
  obtain ⟨E⟩ := exists_basis W
  obtain ⟨w, h1, h2, h3⟩ := E.basis_Q hW hβ l0 hgap
  exact ⟨_, inferInstance, inferInstance, w, Fintype.card_subtype_le _, h1, h2, h3⟩

section Fail

variable (hW : Bistochastic₂ W) (grp : α ⊕ β → P.ι) (act : P.Outcome → Fin k → α ⊕ β → Bool)
  (hdet : ∀ ω ω' j z, ω (grp z) = ω' (grp z) → act ω j z = act ω' j z) {p : ℝ}
  (hp : 0 < p) (hp1 : p ≤ 1) (hprob : ∀ j z, P.prob (fun ω => act ω j z = true) = p)
  (hedge : ∀ u v, placeWalk W u v ≠ 0 → grp u ≠ grp v)
include hW hdet hp hp1 hprob hedge

set_option maxHeartbeats 3000000 in
lemma sample_fail {l κ t b : ℝ} {q gg d0 J : ℕ} (l0 : 0 < l)
    (hgap : ∀ h : α ⊕ β → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h)
    (gg0 : 0 < gg) (hg : ∀ i, (univ.filter fun z => grp z = i).card ≤ gg)
    (hdeg : ∀ u, (univ.filter fun v => placeWalk W u v ≠ 0).card ≤ d0)
    (hb : ∀ u v, placeWalk W u v ≤ b) (b0 : 0 ≤ b)
    {e : ℝ} (e0 : 0 ≤ e) (he : ∀ u w, (Mw W ^ J) u w ≤ e)
    (hκ : 4 * e * ((p / 4)⁻¹ ^ J) ^ 2 / l = κ) (ht : 0 ≤ t) (hq : 2 ≤ q)
    (hχt : (2 * gg * (d0 + 1) ^ 2 + 1 : ℕ) * t ≤ p ^ 3 / 1024) (hgb : gg * b ≤ p ^ 3 / 1024)
    (j : Fin k) :
    P.prob (fun x => ¬ Sample W p (xi act j x))
      ≤ 4 * (2 * gg * (d0 + 1) ^ 2 + 1 : ℕ) * Fintype.card (α ⊕ β)
        * ((1 + 4 * q * κ) / (1 + t)) ^ q := by
  classical
  set d : ℕ := 2 * gg * (d0 + 1) ^ 2 with hd
  set χ : ℕ := d + 1 with hχ
  have β1 : p / 4 ≤ 1 := by linarith
  obtain ⟨m, _, _, w, mcard, wV, wQ, wsur⟩ := slow_coords hW β1 l0 hgap
  set G : (m → ℝ) → α ⊕ β → ℝ := fun c x => ∑ i, c i * w i x with hG
  set a : α ⊕ β → α ⊕ β → m → ℝ := fun u v i => w i u - w i v with ha
  have ad : ∀ u v c, a u v ⬝ᵥ c = G c u - G c v := by
    intro u v c
    simp only [ha, hG, dotProduct, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have κ0 : 0 ≤ κ := hκ ▸ div_nonneg (mul_nonneg (mul_nonneg (by norm_num) e0) (sq_nonneg _)) l0.le
  have S0 : ∀ c : m → ℝ, 0 ≤ ∑ i, c i ^ 2 := fun c => sum_nonneg fun _ _ => sq_nonneg _
  have point : ∀ c u v, (G c u - G c v) ^ 2 ≤ κ * ∑ i, c i ^ 2 := by
    intro c u v
    have h := small_point hW (β' := p / 4) (by positivity) β1 l0 hgap e0 he (wV c) u v
    rw [hκ] at h
    exact h.trans (mul_le_mul_of_nonneg_left (wQ c) κ0)
  have xi0 : ∀ x u, 0 ≤ xi act j x u := fun x u => by rcases xi01 act j x u with h | h <;> rw [h]; norm_num
  have xi1 : ∀ x u, xi act j x u ≤ 1 := fun x u => by rcases xi01 act j x u with h | h <;> rw [h]; norm_num
  have xiE : ∀ u, P.expect (fun x => xi act j x u) = p := by
    intro u
    rw [← hprob j u]
    unfold FinProd.expect FinProd.prob xi
    refine sum_congr rfl fun x _ => ?_
    by_cases c : act x j u = true <;> simp [c]
  have dep : ∀ u (x y : P.Outcome), x (grp u) = y (grp u) → xi act j x u = xi act j y u := by
    intro u x y h
    unfold xi; rw [hdet x y j u h]
  -- neighbourhoods
  set N : α ⊕ β → Finset (α ⊕ β) := fun u => univ.filter fun v => placeWalk W u v ≠ 0 with hN
  set fib : P.ι → Finset (α ⊕ β) := fun i => univ.filter fun z => grp z = i with hfib
  -- edge forms
  set S1 : α × β → P.ι → Prop := fun f i =>
    W f.1 f.2 ≠ 0 ∧ (i = grp (Sum.inl f.1) ∨ i = grp (Sum.inr f.2)) with hS1
  set c1 : α × β → P.Outcome → ℝ := fun f x =>
    xi act j x (Sum.inl f.1) * xi act j x (Sum.inr f.2) * W f.1 f.2 with hc1
  set Y1 : α × β → P.Outcome → Matrix m m ℝ := fun f x =>
    c1 f x • vecMulVec (a (Sum.inl f.1) (Sum.inr f.2)) (a (Sum.inl f.1) (Sum.inr f.2)) with hY1
  set A1 : α × β → Matrix m m ℝ := fun f =>
    W f.1 f.2 • vecMulVec (a (Sum.inl f.1) (Sum.inr f.2)) (a (Sum.inl f.1) (Sum.inr f.2)) with hA1
  have W0 := hW.nonneg
  have W1 : ∀ x y, W x y ≤ 1 := fun x y =>
    (single_le_sum (fun y' _ => W0 x y') (mem_univ y)).trans_eq (hW.row x)
  have qY1 : ∀ f x c, c ⬝ᵥ (Y1 f x *ᵥ c) = c1 f x * (G c (Sum.inl f.1) - G c (Sum.inr f.2)) ^ 2 := by
    intro f x c; rw [hY1]; simp only; rw [quad_smul_vec, ad]
  have qA1 : ∀ f c, c ⬝ᵥ (A1 f *ᵥ c) = W f.1 f.2 * (G c (Sum.inl f.1) - G c (Sum.inr f.2)) ^ 2 := by
    intro f c; rw [hA1]; simp only; rw [quad_smul_vec, ad]
  have c10 : ∀ f x, 0 ≤ c1 f x := fun f x => mul_nonneg (mul_nonneg (xi0 _ _) (xi0 _ _)) (W0 _ _)
  have c1W : ∀ f x, c1 f x ≤ W f.1 f.2 := fun f x =>
    mul_le_of_le_one_left (W0 _ _) (mul_le_one₀ (xi1 _ _) (xi0 _ _) (xi1 _ _))
  have hermY1 : ∀ f x, (Y1 f x).IsHermitian := fun f x => herm_smul_vec _ _
  have hermA1 : ∀ f, (A1 f).IsHermitian := fun f => herm_smul_vec _ _
  have hermone : ∀ r : ℝ, (r • (1 : Matrix m m ℝ)).IsHermitian := fun r =>
    Matrix.IsHermitian.ext fun i k => by
      rcases eq_or_ne i k with h | h
      · subst h; simp
      · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne h.symm]
  have Qc : ∀ c, Q1 W (G c) = ∑ x, ∑ y, W x y * (G c (Sum.inl x) - G c (Sum.inr y)) ^ 2 := by
    intro c
    unfold Q1
    rw [Qf_placeWalk]
    simp only [Pi.one_apply, mul_one]
  have nbr : ∀ (x : α) (y : β), W x y ≠ 0 →
      Sum.inr y ∈ N (Sum.inl x) ∧ Sum.inl x ∈ N (Sum.inr y) := fun x y h =>
    ⟨mem_filter.2 ⟨mem_univ _, h⟩, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have deg1 : ∀ f : α × β, (univ.filter fun f' => ∃ i, S1 f i ∧ S1 f' i).card ≤ d := by
    intro f
    set Z := fib (grp (Sum.inl f.1)) ∪ fib (grp (Sum.inr f.2)) with hZ
    set key : α × β → (α ⊕ β) × (α ⊕ β) := fun f' => (Sum.inl f'.1, Sum.inr f'.2) with hkey
    set T := (Z.biUnion fun z => (N z).image fun v => (z, v))
      ∪ (Z.biUnion fun z => (N z).image fun v => (v, z)) with hT
    have maps : ∀ f' ∈ univ.filter (fun f' => ∃ i, S1 f i ∧ S1 f' i), key f' ∈ T := by
      intro f' hf'
      obtain ⟨i, ⟨_, h1⟩, hW', h2⟩ := (mem_filter.1 hf').2
      have inZ : ∀ z, grp z = i → z ∈ Z := by
        intro z hz
        rcases h1 with h1 | h1
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hz.trans h1⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hz.trans h1⟩)
      rcases h2 with h2 | h2
      · exact mem_union_left _ (mem_biUnion.2 ⟨_, inZ _ h2.symm,
          mem_image.2 ⟨_, (nbr _ _ hW').1, rfl⟩⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨_, inZ _ h2.symm,
          mem_image.2 ⟨_, (nbr _ _ hW').2, rfl⟩⟩)
    refine (card_le_card_of_injOn key maps fun u _ v _ h => ?_).trans ?_
    · simp only [hkey, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.1 h.2
    have Zc : Z.card ≤ 2 * gg := by
      refine (card_union_le _ _).trans ?_
      have := hg (grp (Sum.inl f.1)); have := hg (grp (Sum.inr f.2))
      simp only [hfib]; omega
    have half : ∀ F : α ⊕ β → α ⊕ β → (α ⊕ β) × (α ⊕ β),
        (Z.biUnion fun z => (N z).image (F z)).card ≤ 2 * gg * d0 := by
      intro F
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ d0 fun z _ =>
        card_image_le.trans (hdeg z)).trans ?_)
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ Zc
    refine (card_union_le _ _).trans ((add_le_add (half _) (half _)).trans ?_)
    rw [hd]
    have : d0 + d0 ≤ (d0 + 1) ^ 2 := by nlinarith
    calc 2 * gg * d0 + 2 * gg * d0 = 2 * gg * (d0 + d0) := by ring
      _ ≤ 2 * gg * (d0 + 1) ^ 2 := Nat.mul_le_mul_left _ this
  obtain ⟨col1, hcol1⟩ := greedy (fun f f' : α × β => ∃ i, S1 f i ∧ S1 f' i)
    (fun _ _ ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩) d univ (fun f _ => deg1 f)
  have fail1 := forms_sampling P S1 Y1 A1 (η := κ) (t := t) (q := q) (χ := χ)
    (fun f x y h => by
      by_cases hw : W f.1 f.2 = 0
      · simp [hY1, hc1, hw]
      · have e1 := dep (Sum.inl f.1) x y (h _ ⟨hw, Or.inl rfl⟩)
        have e2 := dep (Sum.inr f.2) x y (h _ ⟨hw, Or.inr rfl⟩)
        simp only [hY1, hc1, e1, e2])
    (fun f x => (posSemidef_vecMulVec_self_star _).smul (c10 f x))
    (fun f x => psd_of_quad (hermA1 f) (hermY1 f x) fun c => by
      rw [qY1, qA1]
      exact mul_le_mul_of_nonneg_right (c1W f x) (sq_nonneg _))
    (fun f => psd_of_quad (hermone κ) (hermA1 f) fun c => by
      rw [qA1, quad_one]
      exact (mul_le_of_le_one_left (sq_nonneg _) (W1 _ _)).trans (point c _ _))
    (by
      refine psd_of_quad (Matrix.isHermitian_one) (herm_sum _ _ fun f _ => hermA1 f) fun c => ?_
      rw [quad_sum, one_mulVec]
      refine le_trans ?_ (le_of_le_of_eq (wQ c)
        (sum_congr rfl fun i _ => sq (c i)))
      change _ ≤ Q1 W (G c)
      rw [Qc, sum_congr rfl fun f _ => qA1 f c, Fintype.sum_prod_type])
    κ0 ht hq col1 (fun f f' ne hc i h1 h2 => hcol1 f (mem_univ _) f' (mem_univ _) ne ⟨i, h1, h2⟩ hc)
  -- row forms
  set S2 : α ⊕ β → P.ι → Prop := fun u i => ∃ v, placeWalk W u v ≠ 0 ∧ grp v = i with hS2
  set bv : α ⊕ β → P.Outcome → m → ℝ := fun u x =>
    ∑ v, (placeWalk W u v * (xi act j x v - p)) • a u v with hbv
  set Y2 : α ⊕ β → P.Outcome → Matrix m m ℝ := fun u x => (1 / 2 : ℝ) • vecMulVec (bv u x) (bv u x)
    with hY2
  set A2 : α ⊕ β → Matrix m m ℝ := fun u =>
    ∑ v, (placeWalk W u v / 2) • vecMulVec (a u v) (a u v) with hA2
  have bvd : ∀ u x c, bv u x ⬝ᵥ c = ∑ v, placeWalk W u v * (xi act j x v - p) * (G c u - G c v) := by
    intro u x c
    simp only [hbv, sum_dotProduct, smul_dotProduct, smul_eq_mul, ad]
  have qY2 : ∀ u x c, c ⬝ᵥ (Y2 u x *ᵥ c) = 1 / 2 * Rf (placeWalk W) (xi act j x) p (G c) u ^ 2 := by
    intro u x c
    rw [hY2]; simp only; rw [quad_smul_vec, bvd]; rfl
  have qA2 : ∀ u c, c ⬝ᵥ (A2 u *ᵥ c) = (∑ v, placeWalk W u v * (G c u - G c v) ^ 2) / 2 := by
    intro u c
    rw [hA2]; simp only; rw [quad_sum, sum_div]
    exact sum_congr rfl fun v _ => by rw [quad_smul_vec, ad]; ring
  have hermY2 : ∀ u x, (Y2 u x).IsHermitian := fun u x => herm_smul_vec _ _
  have hermA2 : ∀ u, (A2 u).IsHermitian := fun u => herm_sum _ _ fun v _ => herm_smul_vec _ _
  have absxi : ∀ x v, (xi act j x v - p) ^ 2 ≤ 1 := by
    intro x v
    have h1 := xi0 x v; have h2 := xi1 x v
    nlinarith
  have YA2 : ∀ u x c, c ⬝ᵥ (Y2 u x *ᵥ c) ≤ c ⬝ᵥ (A2 u *ᵥ c) := by
    intro u x c
    rw [qY2, qA2]
    have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (r := fun v => placeWalk W u v * (xi act j x v - p) * (G c u - G c v))
      (f := fun v => placeWalk W u v)
      (g := fun v => placeWalk W u v * (xi act j x v - p) ^ 2 * (G c u - G c v) ^ 2)
      (fun v _ => pw_nonneg hW _ _)
      (fun v _ => mul_nonneg (mul_nonneg (pw_nonneg hW _ _) (sq_nonneg _)) (sq_nonneg _))
      (fun v _ => by ring)
    rw [pw_sum hW, one_mul] at cs
    have le : ∑ v, placeWalk W u v * (xi act j x v - p) ^ 2 * (G c u - G c v) ^ 2
        ≤ ∑ v, placeWalk W u v * (G c u - G c v) ^ 2 := sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pw_nonneg hW _ _) (absxi x v)) (sq_nonneg _)
    have := cs.trans le
    unfold Rf
    linarith
  have deg2 : ∀ u : α ⊕ β, (univ.filter fun u' => ∃ i, S2 u i ∧ S2 u' i).card ≤ d := by
    intro u
    have sub : (univ.filter fun u' => ∃ i, S2 u i ∧ S2 u' i)
        ⊆ (N u).biUnion fun v => (fib (grp v)).biUnion fun v' => N v' := by
      intro u' hu'
      obtain ⟨i, ⟨v, hv, e1⟩, v', hv', e2⟩ := (mem_filter.1 hu').2
      refine mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩,
        mem_biUnion.2 ⟨v', mem_filter.2 ⟨mem_univ _, e2.trans e1.symm⟩,
          mem_filter.2 ⟨mem_univ _, by rwa [pw_symm]⟩⟩⟩
    refine (card_le_card sub).trans ?_
    have inner : ∀ v, ((fib (grp v)).biUnion fun v' => N v').card ≤ gg * d0 := by
      intro v
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ d0 fun z _ => hdeg z).trans ?_)
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hg _)
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (gg * d0) fun v _ => inner v).trans ?_)
    rw [smul_eq_mul, hd]
    refine (Nat.mul_le_mul_right _ (hdeg u)).trans ?_
    have h1 : d0 * d0 ≤ 2 * (d0 + 1) ^ 2 := by nlinarith
    calc d0 * (gg * d0) = gg * (d0 * d0) := by ring
      _ ≤ gg * (2 * (d0 + 1) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 * gg * (d0 + 1) ^ 2 := by ring
  obtain ⟨col2, hcol2⟩ := greedy (fun u u' : α ⊕ β => ∃ i, S2 u i ∧ S2 u' i)
    (fun _ _ ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩) d univ (fun u _ => deg2 u)
  have sumP : ∀ c, ∑ u, ∑ v, placeWalk W u v * (G c u - G c v) ^ 2 = 2 * Q1 W (G c) := by
    intro c; rw [Q1_eq]; ring
  have fail2 := forms_sampling P S2 Y2 A2 (η := κ) (t := t) (q := q) (χ := χ)
    (fun u x y h => by
      have : bv u x = bv u y := by
        simp only [hbv]
        refine sum_congr rfl fun v _ => ?_
        by_cases c : placeWalk W u v = 0
        · simp [c]
        · rw [dep v x y (h _ ⟨v, c, rfl⟩)]
      simp only [hY2, this])
    (fun u x => (posSemidef_vecMulVec_self_star _).smul (by norm_num))
    (fun u x => psd_of_quad (hermA2 u) (hermY2 u x) (YA2 u x))
    (fun u => psd_of_quad (hermone κ) (hermA2 u) fun c => by
      rw [qA2, quad_one]
      have h1 : ∑ v, placeWalk W u v * (G c u - G c v) ^ 2 ≤ κ * ∑ i, c i ^ 2 := by
        refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (point c u v)
          (pw_nonneg hW u v)).trans_eq ?_
        rw [← sum_mul, pw_sum hW, one_mul]
      have := mul_nonneg κ0 (S0 c)
      linarith)
    (by
      refine psd_of_quad (Matrix.isHermitian_one) (herm_sum _ _ fun u _ => hermA2 u) fun c => ?_
      rw [quad_sum, one_mulVec, sum_congr rfl fun u _ => qA2 u c, ← sum_div, sumP]
      have e : c ⬝ᵥ c = ∑ i, c i ^ 2 := sum_congr rfl fun i _ => (sq (c i)).symm
      have := wQ c
      change Q1 W (G c) ≤ _ at this
      linarith)
    κ0 ht hq col2 (fun u u' ne hc i h1 h2 => hcol2 u (mem_univ _) u' (mem_univ _) ne ⟨i, h1, h2⟩ hc)
  -- expectations
  have E1 : ∀ f c, P.expect (fun x => c ⬝ᵥ (Y1 f x *ᵥ c))
      = p ^ 2 * (W f.1 f.2 * (G c (Sum.inl f.1) - G c (Sum.inr f.2)) ^ 2) := by
    intro f c
    set K := W f.1 f.2 * (G c (Sum.inl f.1) - G c (Sum.inr f.2)) ^ 2 with hK
    have e : (fun x => c ⬝ᵥ (Y1 f x *ᵥ c))
        = fun x => K * (xi act j x (Sum.inl f.1) * xi act j x (Sum.inr f.2)) := by
      funext x; rw [qY1]; simp only [hc1, hK]; ring
    rw [e, expect_cmul]
    by_cases hw : W f.1 f.2 = 0
    · simp [hK, hw]
    have ne : grp (Sum.inl f.1) ≠ grp (Sum.inr f.2) := hedge _ _ hw
    rw [expect_indep P (fun i => i = grp (Sum.inl f.1)) _ _ (fun x y h => dep _ _ _ (h _ rfl))
      (fun x y h => dep _ _ _ (h _ ne.symm)), xiE, xiE]
    ring
  have E2 : ∀ u c, P.expect (fun x => c ⬝ᵥ (Y2 u x *ᵥ c))
      ≤ 1 / 2 * (gg * b * ∑ v, placeWalk W u v * (G c u - G c v) ^ 2) := by
    intro u c
    set z : α ⊕ β → ℝ := fun v => placeWalk W u v * (G c u - G c v) with hz
    have e : (fun x => c ⬝ᵥ (Y2 u x *ᵥ c)) = fun x => 1 / 2 *
        ∑ v, ∑ v', (z v * z v') * ((xi act j x v - p) * (xi act j x v' - p)) := by
      funext x
      rw [qY2]
      congr 1
      unfold Rf
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => by simp only [hz]; ring
    rw [e, expect_cmul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [expect_sum]
    have term : ∀ v v', P.expect (fun x => (z v * z v') * ((xi act j x v - p) * (xi act j x v' - p)))
        ≤ if grp v' = grp v then |z v| * |z v'| else 0 := by
      intro v v'
      rw [expect_cmul]
      split_ifs with c0
      · refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        refine mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
        have one : ∀ x, |(xi act j x v - p) * (xi act j x v' - p)| ≤ 1 := by
          intro x
          rw [abs_mul]
          refine mul_le_one₀ ?_ (abs_nonneg _) ?_
          · exact abs_le.2 ⟨by linarith [xi0 x v], by linarith [xi1 x v]⟩
          · exact abs_le.2 ⟨by linarith [xi0 x v'], by linarith [xi1 x v']⟩
        rw [abs_le]
        constructor
        · refine le_of_eq_of_le (expect_const' P (-1)).symm (expect_mono' P fun x => ?_)
          exact (abs_le.1 (one x)).1
        · refine le_of_le_of_eq (expect_mono' P fun x => ?_) (expect_const' P 1)
          exact (abs_le.1 (one x)).2
      · have mean : ∀ w, P.expect (fun x => xi act j x w - p) = 0 := by
          intro w; rw [expect_sub', xiE, expect_const', sub_self]
        rw [expect_indep P (fun i => i = grp v) _ _
          (fun x y h => by rw [dep v x y (h _ rfl)])
          (fun x y h => by rw [dep v' x y (h _ c0)]), mean, zero_mul, mul_zero]
    have inner : ∀ v, P.expect (fun x => ∑ v', (z v * z v') * ((xi act j x v - p) * (xi act j x v' - p)))
        ≤ ∑ v', if grp v' = grp v then |z v| * |z v'| else 0 := by
      intro v
      rw [expect_sum]
      exact sum_le_sum fun v' _ => term v v'
    refine (sum_le_sum fun v _ => inner v).trans ?_
    set sq2 : α ⊕ β → ℝ := fun v => placeWalk W u v * (G c u - G c v) ^ 2 with hsq
    have am : ∀ v v', (if grp v' = grp v then |z v| * |z v'| else 0)
        ≤ (if grp v' = grp v then sq2 v * placeWalk W u v' else 0) / 2
          + (if grp v' = grp v then sq2 v' * placeWalk W u v else 0) / 2 := by
      intro v v'
      split_ifs
      swap
      · simp
      have P0 := pw_nonneg hW u v
      have P0' := pw_nonneg hW u v'
      have h : |z v| * |z v'| ≤ placeWalk W u v * placeWalk W u v'
          * (((G c u - G c v) ^ 2 + (G c u - G c v') ^ 2) / 2) := by
        simp only [hz, abs_mul, abs_of_nonneg P0, abs_of_nonneg P0']
        rw [mul_mul_mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg P0 P0')
        have := two_mul_le_add_sq (|G c u - G c v|) (|G c u - G c v'|)
        rw [sq_abs, sq_abs] at this
        linarith
      refine h.trans_eq ?_
      simp only [hsq]; ring
    refine (sum_le_sum fun v _ => sum_le_sum fun v' _ => am v v').trans ?_
    have grpP : ∀ v, ∑ v', (if grp v' = grp v then placeWalk W u v' else 0) ≤ gg * b := by
      intro v
      rw [← sum_filter]
      refine (sum_le_card_nsmul _ _ b fun v' _ => hb u v').trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg (grp v)) b0
    have first : ∑ v, ∑ v', (if grp v' = grp v then sq2 v * placeWalk W u v' else 0)
        ≤ gg * b * ∑ v, sq2 v := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      have : ∑ v', (if grp v' = grp v then sq2 v * placeWalk W u v' else 0)
          = sq2 v * ∑ v', (if grp v' = grp v then placeWalk W u v' else 0) := by
        rw [mul_sum]
        exact sum_congr rfl fun v' _ => by split_ifs <;> simp
      rw [this, mul_comm (gg * b : ℝ)]
      exact mul_le_mul_of_nonneg_left (grpP v) (mul_nonneg (pw_nonneg hW _ _) (sq_nonneg _))
    have second : ∑ v, ∑ v', (if grp v' = grp v then sq2 v' * placeWalk W u v else 0)
        = ∑ v, ∑ v', (if grp v' = grp v then sq2 v * placeWalk W u v' else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => if_congr eq_comm rfl rfl
    simp only [sum_add_distrib, ← sum_div]
    rw [second]
    linarith
  -- conclusion
  have incl : P.prob (fun x => ¬ Sample W p (xi act j x))
      ≤ P.prob (fun x => (¬ ∀ c : m → ℝ,
          |∑ f, (c ⬝ᵥ (Y1 f x *ᵥ c) - P.expect (fun y => c ⬝ᵥ (Y1 f y *ᵥ c)))|
            ≤ χ * t * ∑ i, c i ^ 2) ∨ ¬ ∀ c : m → ℝ,
          |∑ f, (c ⬝ᵥ (Y2 f x *ᵥ c) - P.expect (fun y => c ⬝ᵥ (Y2 f y *ᵥ c)))|
            ≤ χ * t * ∑ i, c i ^ 2) := by
    refine prob_mono' P fun x h => ?_
    refine Classical.byContradiction fun c0 => h fun g hg' => ?_
    push Not at c0
    obtain ⟨g1, g2⟩ := c0
    obtain ⟨c, cQ, cdiff⟩ := wsur g hg'
    have Q0 := Q1_nonneg hW g
    have QG : Q1 W (G c) = Q1 W g := by
      simp only [Q1_eq]
      congr 1
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [cdiff u v]
    have χt : χ * t * ∑ i, c i ^ 2 ≤ p ^ 3 / 1024 * Q1 W g := by
      rw [cQ]; exact mul_le_mul_of_nonneg_right hχt Q0
    have p3 : p ^ 3 ≤ p ^ 2 := pow_le_pow_of_le_one hp.le hp1 (by norm_num)
    have p30 : 0 ≤ p ^ 3 * Q1 W g := mul_nonneg (pow_nonneg hp.le _) Q0
    constructor
    · have h1 := (abs_le.1 ((g1 c).trans χt)).1
      rw [sum_sub_distrib] at h1
      have s1 : ∑ f, c ⬝ᵥ (Y1 f x *ᵥ c) = Qf (placeWalk W) (xi act j x) g := by
        rw [Qf_placeWalk, Fintype.sum_prod_type]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        rw [qY1]
        simp only [hc1]
        rw [cdiff (Sum.inl u) (Sum.inr v)]
        simp only [hG]; ring
      have s2 : ∑ f, P.expect (fun y => c ⬝ᵥ (Y1 f y *ᵥ c)) = p ^ 2 * Q1 W g := by
        rw [sum_congr rfl fun f _ => E1 f c, ← mul_sum, ← QG, Qc, Fintype.sum_prod_type]
      rw [s1, s2] at h1
      have m1 := mul_le_mul_of_nonneg_right p3 Q0
      have m2 : 0 ≤ p ^ 2 * Q1 W g := mul_nonneg (sq_nonneg _) Q0
      linarith
    · have h1 := (abs_le.1 ((g2 c).trans χt)).2
      rw [sum_sub_distrib] at h1
      have s1 : ∑ u, c ⬝ᵥ (Y2 u x *ᵥ c) = 1 / 2 * ∑ u, Rf (placeWalk W) (xi act j x) p g u ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [qY2]
        have : Rf (placeWalk W) (xi act j x) p (G c) u = Rf (placeWalk W) (xi act j x) p g u :=
          sum_congr rfl fun v _ => by rw [cdiff u v]
        rw [this]
      have s2 : ∑ u, P.expect (fun y => c ⬝ᵥ (Y2 u y *ᵥ c)) ≤ gg * b * Q1 W g := by
        refine (sum_le_sum fun u _ => E2 u c).trans_eq ?_
        rw [← mul_sum, ← mul_sum, sumP, QG]; ring
      rw [s1] at h1
      have m1 := mul_le_mul_of_nonneg_right hgb Q0
      linarith
  refine incl.trans ((prob_or_le P _ _).trans ((add_le_add fail1 fail2).trans ?_))
  have mc : (Fintype.card m : ℝ) ≤ Fintype.card (α ⊕ β) := by exact_mod_cast mcard
  have r0 : 0 ≤ ((1 + 4 * q * κ) / (1 + t)) ^ q :=
    pow_nonneg (div_nonneg (add_nonneg zero_le_one (mul_nonneg (by positivity) κ0)) (by linarith)) _
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mc r0) (show (0 : ℝ) ≤ 4 * χ by positivity)
  refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
  · ring
  · ring

end Fail

end Realization.Slicing
