module

public import DesignCount.Stability
public import DesignCount.Frame

@[expose] public section

/-!
# The peaks of the integrand

The points of the torus where all block sums are multiples of `2 π` are given by `peakPoint`.
The integrand is invariant under translation by them, because of the divisibility conditions
(`integrand_peak`). A point of the torus whose set of large coordinates cannot be reduced by such
a translation has a large energy (`energy_lower`).
-/

namespace DesignCount

open Finset

noncomputable section

variable {t q n h lam : ℕ}

/-- The sum of a real function over the `t`-sets in a block. -/
def realSum (x : Blocks t n → ℝ) (B : Blocks q n) : ℝ := ∑ a, if a.1 ⊆ B.1 then x a else 0

theorem realSum_coe (x : Blocks t n → ℝ) (B : Blocks q n) :
    lineSum (fun a => (x a : ℂ)) B = realSum x B := by
  rw [lineSum, realSum]
  push_cast
  exact sum_congr rfl fun a _ => by split_ifs <;> simp

theorem realSum_sub (x y : Blocks t n → ℝ) (B : Blocks q n) :
    realSum (fun a => x a - y a) B = realSum x B - realSum y B := by
  simp only [realSum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by split_ifs <;> simp

theorem realSum_add (x y : Blocks t n → ℝ) (B : Blocks q n) :
    realSum (fun a => x a + y a) B = realSum x B + realSum y B := by
  simp only [realSum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by split_ifs <;> simp

theorem sum_realSum (htq : t ≤ q) (x : Blocks t n → ℝ) :
    ∑ B : Blocks q n, realSum x B = topIndex t q n * ∑ a, x a := by
  simp only [realSum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, sum_const, card_star htq, nsmul_eq_mul]

/-! ## Invariance -/

theorem phi_shift (p : ℝ) (u : ℂ) (k : ℤ) : phi p (u + k * (2 * Real.pi)) =
    Complex.exp (-(Complex.I * p * (k * (2 * Real.pi)))) * phi p u := by
  have h₁ : Complex.exp (Complex.I * (k * (2 * Real.pi))) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨k, by ring⟩
  have e₁ : Complex.exp (Complex.I * ((1 - p) * (u + k * (2 * Real.pi)))) =
      Complex.exp (-(Complex.I * p * (k * (2 * Real.pi)))) *
        Complex.exp (Complex.I * ((1 - p) * u)) := by
    have e : Complex.I * ((1 - p) * (u + k * (2 * Real.pi))) =
        -(Complex.I * p * (k * (2 * Real.pi))) + Complex.I * ((1 - p) * u) +
          Complex.I * (k * (2 * Real.pi)) := by ring
    rw [e, Complex.exp_add, h₁, mul_one, Complex.exp_add]
  have e₂ : Complex.exp (Complex.I * (-p * (u + k * (2 * Real.pi)))) =
      Complex.exp (-(Complex.I * p * (k * (2 * Real.pi)))) *
        Complex.exp (Complex.I * (-p * u)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [phi, phi, e₁, e₂]; ring

/-- Translations which change every block sum by a multiple of `2 π`. -/
theorem integrand_shift (htq : t ≤ q) (hd : 0 < topIndex t q n) {w : Blocks t n → ℝ}
    (hw : ∀ B : Blocks q n, ∃ k : ℤ, realSum w B = k * (2 * Real.pi))
    (hs : ∃ m : ℤ, lam * ∑ a, w a = m * (2 * Real.pi)) (z : Blocks t n → ℂ) :
    integrand t q n (density t q n lam) (fun a => z a + w a) =
      integrand t q n (density t q n lam) z := by
  choose k hk using hw
  obtain ⟨m, hm⟩ := hs
  have hd' : (topIndex t q n : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hl : ∀ B : Blocks q n, lineSum (fun a => z a + w a) B =
      lineSum z B + k B * (2 * Real.pi) := fun B => by
    have h₁ : lineSum (fun a => z a + (w a : ℂ)) B = lineSum z B + lineSum (fun a => (w a : ℂ)) B := by
      simp only [lineSum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [h₁, realSum_coe, hk B]
    push_cast; ring
  rw [integrand, integrand]
  simp only [hl, phi_shift]
  rw [prod_mul_distrib, ← Complex.exp_sum]
  have hsum : ∑ B : Blocks q n, (k B : ℝ) * (2 * Real.pi) = topIndex t q n * ∑ a, w a := by
    rw [← sum_realSum htq w]; exact sum_congr rfl fun B _ => (hk B).symm
  have hone : ∑ B : Blocks q n, -(Complex.I * density t q n lam * (k B * (2 * Real.pi))) =
      (-m : ℤ) * (2 * Real.pi * Complex.I) := by
    have h₁ : (density t q n lam : ℝ) * (∑ B : Blocks q n, (k B : ℝ) * (2 * Real.pi)) =
        m * (2 * Real.pi) := by
      rw [hsum, ← hm, density]; field_simp
    have h₂ := congrArg (fun x : ℝ => (x : ℂ)) h₁
    push_cast at h₂
    rw [sum_neg_distrib]
    have h₃ : ∑ B : Blocks q n, Complex.I * (density t q n lam : ℂ) * (k B * (2 * Real.pi)) =
        Complex.I * ((density t q n lam : ℂ) * ∑ B : Blocks q n, (k B : ℂ) * (2 * Real.pi)) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun B _ => by ring
    rw [h₃, h₂]
    push_cast; ring
  rw [hone, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- The real representative of a peak. -/
def peakPoint (P : Peaks t q n h) (a : Blocks t n) : ℝ := 2 * Real.pi * (P.1 a).val / h

theorem peakPoint_range [NeZero h] (P : Peaks t q n h) (a : Blocks t n) :
    0 ≤ peakPoint P a ∧ peakPoint P a < 2 * Real.pi := by
  have hh : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h)
  have h₁ : ((P.1 a).val : ℝ) < h := by exact_mod_cast ZMod.val_lt (P.1 a)
  have h₂ := Real.two_pi_pos
  refine ⟨by unfold peakPoint; positivity, ?_⟩
  rw [peakPoint, div_lt_iff₀ hh]
  exact mul_lt_mul_of_pos_left h₁ h₂

theorem val_multiple [NeZero h] {ι : Type*} (s : Finset ι) (f : ι → ZMod h)
    (hf : ∑ i ∈ s, f i = 0) : ∃ k : ℤ, ∑ i ∈ s, (2 * Real.pi * ((f i).val : ℝ) / h) =
      k * (2 * Real.pi) := by
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  have h₁ : ((∑ i ∈ s, (f i).val : ℕ) : ZMod h) = 0 := by
    push_cast
    simpa using hf
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h₁
  refine ⟨k, ?_⟩
  have h₂ : (∑ i ∈ s, ((f i).val : ℝ)) = h * k := by exact_mod_cast hk
  rw [← sum_div, ← mul_sum, h₂]
  push_cast
  field_simp

theorem peak_block [NeZero h] (P : Peaks t q n h) (B : Blocks q n) :
    ∃ k : ℤ, realSum (peakPoint P) B = k * (2 * Real.pi) := by
  have h₁ := P.2 B
  rw [← sum_filter] at h₁
  obtain ⟨k, hk⟩ := val_multiple _ _ h₁
  refine ⟨k, ?_⟩
  rw [realSum, ← sum_filter]
  exact hk

/-- The divisibility conditions enter here. -/
theorem peak_total (htq : t < q) (hn : 2 * q ≤ n) (hdiv : Divisible t q n lam)
    (P : Peaks t q n h) : ∑ a, lam • P.1 a = 0 := by
  classical
  let u : Finset (Fin n) → ZMod h := fun S => if hS : S.card = t then P.1 ⟨S, hS⟩ else 0
  have hu₀ : ∀ a : Blocks t n, u a.1 = P.1 a := fun a => dif_pos a.2
  have hc : (univ : Finset (Fin n)).card = n := by simp
  have hmin : min t ((univ : Finset (Fin n)).card - t) = t := by rw [hc]; omega
  obtain ⟨θ, hθ, hu⟩ := (basis (G := ZMod h) (univ : Finset (Fin n)) t (by omega)).1 u
  rw [hmin] at hθ
  have hz : weigh t q θ = 0 := by
    refine (zero_sums_iff htq (by omega) hθ hu).mp fun B hB => ?_
    rw [blockSum_blocks u ⟨B, (mem_powersetCard.mp hB).2⟩]
    simp only [hu₀]
    exact P.2 ⟨B, (mem_powersetCard.mp hB).2⟩
  have hbig : ∀ S, t < S.card → θ S = 0 := fun S hS => hθ S fun h => by
    have := (mem_standards.mp h).2.1; omega
  have h₁ : ∑ a : Blocks t n, P.1 a = blockSum t (spread θ) univ := by
    rw [blockSum, sum_congr rfl hu,
      sum_subtype (univ.powersetCard t) (p := fun a => a.card = t) (fun a => by simp [mem_powersetCard])]
    exact sum_congr rfl fun a _ => (hu₀ a).symm
  rw [← smul_sum, h₁, blockSum_spread hbig hc, spread, smul_sum]
  refine sum_eq_zero fun S _ => ?_
  rcases le_or_gt S.card t with hS | hS
  · obtain ⟨k, hk⟩ := hdiv S.card hS
    have h₂ := congrFun hz S
    rw [weigh, Pi.zero_apply] at h₂
    rw [weigh, smul_smul, hk, mul_comm, mul_smul, h₂, smul_zero]
  · rw [weigh, hbig S hS, smul_zero, smul_zero]

theorem peak_sum [NeZero h] (htq : t < q) (hn : 2 * q ≤ n) (hdiv : Divisible t q n lam)
    (P : Peaks t q n h) : ∃ m : ℤ, lam * ∑ a, peakPoint P a = m * (2 * Real.pi) := by
  have h₁ := peak_total htq hn hdiv P
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  have h₂ : ((lam * ∑ a, (P.1 a).val : ℕ) : ZMod h) = 0 := by
    refine Eq.trans ?_ h₁
    rw [← smul_sum]
    push_cast
    simp [nsmul_eq_mul]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h₂
  refine ⟨k, ?_⟩
  have h₃ : (lam : ℝ) * (∑ a, ((P.1 a).val : ℝ)) = h * k := by exact_mod_cast hk
  simp only [peakPoint]
  rw [← sum_div, ← mul_sum]
  push_cast
  field_simp
  linear_combination h₃

/-- **The integrand is invariant under the peaks.** -/
theorem integrand_peak [NeZero h] (htq : t < q) (hn : 2 * q ≤ n) (hdiv : Divisible t q n lam)
    (P : Peaks t q n h) (z : Blocks t n → ℂ) :
    integrand t q n (density t q n lam) (fun a => z a + peakPoint P a) =
      integrand t q n (density t q n lam) z :=
  integrand_shift htq.le (topIndex_pos htq (by omega)) (peak_block P) (peak_sum htq hn hdiv P) z

/-- The integrand is periodic. -/
theorem integrand_periodic (htq : t < q) (hn : 2 * q ≤ n) (k : Blocks t n → ℤ)
    (z : Blocks t n → ℂ) :
    integrand t q n (density t q n lam) (fun a => z a + (k a * (2 * Real.pi) : ℝ)) =
      integrand t q n (density t q n lam) z := by
  refine integrand_shift htq.le (topIndex_pos htq (by omega)) (fun B => ?_) ?_ z
  · refine ⟨∑ a, if a.1 ⊆ B.1 then k a else 0, ?_⟩
    rw [realSum]
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by split_ifs <;> simp
  · refine ⟨lam * ∑ a, k a, ?_⟩
    push_cast
    rw [← sum_mul]; ring

/-! ## Stability at real points -/

theorem peak_torsion [NeZero h] (P : Peaks t q n h) (a : Blocks t n) :
    h • ((peakPoint P a : ℝ) : Circ) = 0 := by
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
  refine ⟨(P.1 a).val, ?_⟩
  rw [zsmul_eq_mul, nsmul_eq_mul, peakPoint]
  push_cast
  field_simp

/-- A peak is either `0` at a coordinate, or far from `0`. -/
theorem peak_gap [NeZero h] (P : Peaks t q n h) (a : Blocks t n)
    (hr : h * turn (peakPoint P a) < 1) : ((peakPoint P a : ℝ) : Circ) = 0 := by
  by_contra h₀
  have := torsion_large (Nat.pos_of_ne_zero (NeZero.ne h)) (peak_torsion P a) h₀
  exact absurd this (not_le.mpr hr)

/-- Stability, for real functions and peaks. -/
theorem stability_peaks [NeZero h] (htq : t < q)
    (hd : ∀ i ≤ t, (q - i).choose (t - i) ∣ h) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≥ 2 * q, ∀ x : Blocks t n → ℝ, ∃ P : Peaks t q n h,
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        topIndex t q n * (r ^ 2 * (univ.filter fun a : Blocks t n =>
          r < turn (x a - peakPoint P a)).card) ≤
            K * ∑ B : Blocks q n, turn (realSum x B) ^ 2 := by
  classical
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  obtain ⟨K, hK, H⟩ := stability htq hh hd
  refine ⟨K, hK, fun n hn x => ?_⟩
  let θ : Finset (Fin n) → Circ := fun S => if hS : S.card = t then ((x ⟨S, hS⟩ : ℝ) : Circ) else 0
  have hθ : ∀ a : Blocks t n, θ a.1 = ((x a : ℝ) : Circ) := fun a => dif_pos a.2
  obtain ⟨ζ, hζ, hc⟩ := H n (by omega) θ
  -- the values of `ζ` are torsion points
  have htor : ∀ a : Blocks t n, h • ζ a.1 = 0 := by
    intro a
    obtain ⟨c, hc⟩ := integer_identity (m := n) htq (by omega) hd a.1 a.2
    rw [hc Circ ζ]
    exact sum_eq_zero fun B hB => by rw [hζ B hB, smul_zero]
  have hrep : ∀ a : Blocks t n, ∃ m : ZMod h, ((2 * Real.pi * (m.val : ℝ) / h : ℝ) : Circ) = ζ a.1 := by
    intro a
    obtain ⟨m, -, hm⟩ := exists_torsion hh (ζ a.1)
    rw [htor a, norm_zero] at hm
    have hm' := (sub_eq_zero.mp (norm_le_zero_iff.mp hm)).symm
    refine ⟨(m : ZMod h), ?_⟩
    rw [← hm']
    obtain ⟨k, hk⟩ : ∃ k : ℤ, m - ((m : ZMod h).val : ℤ) = h * k := by
      have : ((m - ((m : ZMod h).val : ℤ) : ℤ) : ZMod h) = 0 := by
        push_cast
        simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
    have hk' : (m : ℝ) - ((m : ZMod h).val : ℝ) = h * k := by exact_mod_cast hk
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    field_simp
    linear_combination hk'
  choose m hm using hrep
  have hP : ∀ B : Blocks q n, (∑ a, if a.1 ⊆ B.1 then m a else 0) = 0 := by
    intro B
    have h₁ := hζ B.1 (mem_powersetCard.mpr ⟨subset_univ _, B.2⟩)
    rw [blockSum_blocks] at h₁
    simp only [← hm] at h₁
    rw [← sum_filter] at h₁ ⊢
    have h₂ : ((∑ a ∈ univ.filter (fun a : Blocks t n => a.1 ⊆ B.1),
        2 * Real.pi * ((m a).val : ℝ) / h : ℝ) : Circ) = 0 := by
      rw [← h₁]
      exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) _ _
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h₂
    rw [← sum_div, ← mul_sum, zsmul_eq_mul] at hk
    have h₃ : (∑ a ∈ univ.filter (fun a : Blocks t n => a.1 ⊆ B.1), ((m a).val : ℝ)) = h * k := by
      have := Real.two_pi_pos
      field_simp at hk
      linarith
    have h₄ : ((∑ a ∈ univ.filter (fun a : Blocks t n => a.1 ⊆ B.1), (m a).val : ℕ) : ℤ) = h * k := by
      exact_mod_cast h₃
    have h₅ := congrArg (fun z : ℤ => (z : ZMod h)) h₄
    push_cast at h₅
    simpa using h₅
  refine ⟨⟨m, hP⟩, fun r hr₀ hr₁ => ?_⟩
  have key := hc r hr₀ hr₁
  have e₁ : ((univ.powersetCard t).filter fun a => r < ‖θ a - ζ a‖).card =
      (univ.filter fun a : Blocks t n => r < turn (x a - peakPoint (⟨m, hP⟩ : Peaks t q n h) a)).card := by
    rw [← card_subtype_filter (fun a => r < ‖θ a - ζ a‖)]
    congr 1
    refine filter_congr fun a _ => ?_
    rw [hθ, ← hm a, turn, AddCircle.coe_sub]
    rfl
  have e₂ : ∑ B ∈ univ.powersetCard q, ‖blockSum t θ B‖ ^ 2 =
      ∑ B : Blocks q n, turn (realSum x B) ^ 2 := by
    rw [← sum_blocks fun B => ‖blockSum t θ B‖ ^ 2]
    refine sum_congr rfl fun B _ => ?_
    rw [blockSum_blocks, turn, realSum]
    congr 2
    simp only [hθ]
    rw [← sum_filter, ← sum_filter]
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) _ _).symm
  rw [e₁, e₂] at key
  exact key

/-- The coordinates which are not close to a multiple of `2 π`. -/
def large (r : ℝ) (x : Blocks t n → ℝ) : Finset (Blocks t n) := univ.filter fun a => r < turn (x a)

theorem mem_large {r : ℝ} {x : Blocks t n → ℝ} {a : Blocks t n} :
    a ∈ large r x ↔ r < turn (x a) := by simp [large]

/-- No peak has fewer large coordinates than `0`. -/
def Minimal (h q : ℕ) (r : ℝ) (x : Blocks t n → ℝ) : Prop :=
  ∀ P : Peaks t q n h, (large r x).card ≤ (large r fun a => x a - peakPoint P a).card

/-- The part of a function on a set of coordinates. -/
def part (S : Finset (Blocks t n)) (x : Blocks t n → ℝ) (a : Blocks t n) : ℝ :=
  if a ∈ S then x a else 0

/-- **Energy of the large coordinates.** -/
theorem energy_lower [NeZero h] (htq : t < q)
    (hd : ∀ i ≤ t, (q - i).choose (t - i) ∣ h) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≥ 2 * q, ∀ (x : Blocks t n → ℝ) (r : ℝ), 0 ≤ r → h * r < 1 →
      Minimal h q r x → ∀ S, large r x ⊆ S →
        topIndex t q n * (r ^ 2 * (large r x).card) ≤
          K * ∑ B : Blocks q n, turn (realSum (part S x) B) ^ 2 := by
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨K, hK, H⟩ := stability_peaks htq hd
  refine ⟨K, hK, fun n hn x r hr₀ hr hmin S hS => ?_⟩
  obtain ⟨P, hP⟩ := H n hn (part S x)
  refine le_trans ?_ (hP r hr₀ (by nlinarith))
  have hsub : large r (fun a => x a - peakPoint P a) ⊆
      univ.filter fun a : Blocks t n => r < turn (part S x a - peakPoint P a) := by
    intro a ha
    rw [mem_large] at ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases haS : a ∈ S
    · rwa [part, if_pos haS]
    · rw [part, if_neg haS, zero_sub]
      by_contra hle
      have hneg : turn (-peakPoint P a) = turn (peakPoint P a) := by
        rw [turn, turn, AddCircle.coe_neg, norm_neg]
      rw [not_lt, hneg] at hle
      have h₀ := peak_gap P a (by nlinarith)
      have h₁ : turn (x a - peakPoint P a) = turn (x a) := by
        rw [turn, turn, AddCircle.coe_sub, h₀, sub_zero]
      rw [h₁] at ha
      exact haS (hS (mem_large.mpr ha))
  have := (hmin P).trans (card_le_card hsub)
  gcongr

end

end DesignCount
