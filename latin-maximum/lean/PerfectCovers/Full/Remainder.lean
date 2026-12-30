module

public import PerfectCovers.Full.Gain

@[expose] public section

/-! A uniform bound for all configurations except isolated duplicate triples. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

variable {n : ℕ} {β R : ℝ} {D : L → ℝ} {k : I → ℕ} {μ : I → Finset L → ℝ}

def leftover (β : ℝ) (D : L → ℝ) (A : I → Finset L) : ℝ :=
  if Wide A ∧ ¬∀ i, Twin A i then soloProduct β D A else 0

theorem leftover_sum (h : ∀ i, Law n R (k i) (μ i))
    (b : SmallBudget n (Fintype.card I) β R D) :
    ∑ A, mass μ A * leftover β D A ≤
      (2^20:ℝ)^Fintype.card I * β^(2*Fintype.card I) / exp (log R/6) := by
  have ht := mul_le_mul_of_nonneg_left (average_scan_bound h b)
    (show (0:ℝ) ≤ 16^Fintype.card I by positivity)
  rw [← mul_pow, show (16:ℝ) * 65536 = 2^20 by norm_num] at ht
  have he : ((β⁻¹)^(2*Fintype.card I) * exp (log R/6)) *
      (∑ A, mass μ A * leftover β D A) ≤ (2^20:ℝ)^Fintype.card I := by
    refine le_trans ?_ ht
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun A _ => ?_
    rw [mul_left_comm _ (mass μ A), mul_left_comm (16^_) (mass μ A)]
    refine mul_le_mul_of_nonneg_left ?_ (mass_pos h _)
    rw [leftover]
    split
    · rename_i ha
      exact remainder_payment b.toCharge ha.1 ha.2
    · rw [mul_zero]
      exact mul_nonneg (by positivity) (expect_nonneg fun σ _ =>
        prod_nonneg fun i _ => unitCost_nonneg b.toCharge _ _)
  have hp := b.pos
  rw [inv_pow, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at he
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact he

def remBlock (n : ℕ) (a : Point n) (k : I → ℕ) (A : I → Finset (Coord n)) :=
  if Wide A ∧ ¬∀ i, Twin A i then ‖blockWord n a (multiplicity k A)‖ else 0

theorem remBlock_cost {a : Point n} (b : SmallBudget n (Fintype.card I) β R (defects a))
    (ha : ∀ i, Amplitude (slice a i)) {A : I → Finset (Coord n)} (hs : Ordinary k A) :
    remBlock n a k A ≤ (32^3:ℝ)^Fintype.card I * leftover β (defects a) A := by
  rw [remBlock,leftover]
  split
  · rename_i hwide
    have hc : chargeProduct β (defects a) k A = soloProduct β (defects a) A := by
      refine prod_congr rfl fun i _ => ?_
      have hn : ¬Repeated (k i) (A i) := by
        intro h
        have := h.2
        rcases hwide.1 i with hi|hi <;> omega
      rw [isolated,if_neg hn]
    refine (proxy_blocks b.scale ha hs.total).trans ?_
    rw [← charge_eq,hc,← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs.total)
      (prod_nonneg fun _ _ => b.toCharge.weight_nonneg _)
  · rw [mul_zero]

theorem remBlock_sum {a : Point n} {ν : I → Finset (Coord n) → ℝ}
    (b : SmallBudget n (Fintype.card I) β R (defects a))
    (ha : ∀ i, Amplitude (slice a i)) (hl : ∀ i, Law n R (k i) (ν i)) :
    ∑ A, mass ν A * remBlock n a k A ≤
      (2^35:ℝ)^Fintype.card I * β^(2*Fintype.card I) / exp (log R/6) := by
  have ht := mul_le_mul_of_nonneg_left (leftover_sum hl b)
    (show (0:ℝ) ≤ (32^3:ℝ)^Fintype.card I by positivity)
  refine le_trans ?_ (ht.trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun A _ => ?_
    rw [mul_left_comm _ (mass ν A)]
    by_cases hm : mass ν A = 0
    · simp [hm]
    exact mul_le_mul_of_nonneg_left (remBlock_cost b ha (ordinary_of_mass hl hm)) (mass_pos hl _)
  · rw [show (2:ℝ)^35 = 32^3 * 2^20 by norm_num, mul_pow]
    ring

variable {w : Array3 n} {a : Point n} {lam : ℝ}

structure AtDegree (n j : ℕ) (β R τ : ℝ) : Prop where
  scale : SmallScale n j β
  one : 1 ≤ R
  small : R*β ≤ 1
  mass : R*τ ≤ β
  pair : R^2*(2*τ) ≤ 1

variable {j : ℕ}

theorem AtDegree.budget {τ : ℝ} (h : AtDegree n j β R τ) (hd : Defect n τ D) :
    SmallBudget n j β R D where
  pos := h.scale.pos
  one := h.one
  small := h.small
  nonneg := hd.nonneg
  bound := hd.bounded
  scale := h.scale
  alphabet := hd.alphabet
  mean := by
    refine (mul_le_mul_of_nonneg_left hd.total (zero_le_one.trans h.one)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.mass (by positivity)

theorem row_law (h : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hr : AtDegree n j β R (1-lam)) (t : Kind) :
    Law n R t.places.card (push (fun v => ‖Kind.weight w a lam t v‖) (tagged t.places)) := by
  have hp := zero_lt_one.trans_le hr.one
  refine (Kind.lines h hw hl t).tagged_law t.nonempty hp ?_
  cases t with
  | triple => simp
  | free i => simp
  | pair i =>
    intro _
    simp only [Kind.weight]
    rw [le_div_iff₀ hp, mul_comm, ← sq_le_sq₀
      (mul_nonneg hp.le (sum_nonneg (fun _ _ => norm_nonneg _))) zero_le_one,
      mul_pow, one_pow]
    exact (mul_le_mul_of_nonneg_left (h.pair_sum_sq hw i) (sq_nonneg _)).trans hr.pair

def labels (K : I → Kind) (v : I → Box n) (i : I) := tagged (K i).places (v i)

def chief (w : Array3 n) (a : Point n) (lam : ℝ) (K : I → Kind) : ℂ :=
  ∑ v : I → Box n, (∏ i, Kind.weight w a lam (K i) (v i)) *
    (if ∀ i, Twin (labels K v) i then rowWord a K v else 0)

theorem remainder (h : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hr : AtDegree n (Fintype.card I) β R (1-lam))
    (K : I → Kind) (hk : ∀ i, (K i).places.card = 2 ∨ (K i).places.card = 3) :
    ‖rowMean w a lam K - chief w a lam K‖ ≤
      (2^35:ℝ)^Fintype.card I * β^(2*Fintype.card I) / exp (log R/6) := by
  have he := remBlock_sum (hr.budget (h.defect hw hl)) (h.amplitude hw hl)
    (fun i => row_law h hw hl hr (K i))
  rw [prod_push (fun j v => ‖Kind.weight w a lam (K j) v‖) (fun j => tagged (K j).places)] at he
  rw [rowMean,chief,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) he)
  refine sum_congr rfl fun v _ => ?_
  have hwide : Wide (labels K v) := by
    intro i
    rw [labels,tagged_card]
    exact hk i
  rw [remBlock]
  change _ = _ * (if Wide (labels K v) ∧ ¬∀ i, Twin (labels K v) i then _ else _)
  by_cases hh : ∀ i, Twin (labels K v) i
  · rw [if_pos hh,sub_self,norm_zero,if_neg (fun H => H.2 hh),mul_zero]
  · rw [if_neg hh,mul_zero,sub_zero,norm_mul,norm_prod,if_pos ⟨hwide,hh⟩,rowWord_eq]

end Full

end

end PerfectCovers
