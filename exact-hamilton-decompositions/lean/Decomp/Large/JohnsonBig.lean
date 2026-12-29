module

public import Decomp.Large.Statement
public import Decomp.Large.FarCopies

@[expose] public section

/-!
# The Johnson graphs of large degree satisfy the hypotheses

`johnsonBig : JohnsonBig`. The dispersion has thresholds which do not depend on the degree; the law is a uniform permutation of a copy with large
mutual distances.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Graphs Decomp.Commutator

variable {v k s w : ℕ}

/-- Small sets in a graph of larger degree. -/
lemma crude_local {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d w E : ℕ} (hw : 2 ≤ w) (hd : w ^ (E + 1) ≤ d) {S T : Finset V}
    (hS : (#S : ℝ) ≤ (w : ℝ) ^ E) (hT : (#T : ℝ) ≤ (w : ℝ) ^ E) : LocalNormLE (walkMatrix G d) S T ((w : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have w2 : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have w0 : (0 : ℝ) < w := by linarith
  have hd' : (w : ℝ) ^ (E + 1) ≤ d := by exact_mod_cast hd
  have dr : (0 : ℝ) < d := (pow_pos w0 _).trans_le hd'
  intro f g
  have h1 : |∑ x ∈ S, ∑ y ∈ T, walkMatrix G d x y * f x * g y| ≤ (d : ℝ)⁻¹ * ((∑ x ∈ S, |f x|) * ∑ y ∈ T, |g y|) := by
    rw [sum_mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold walkMatrix
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  refine h2.trans ?_
  have c1 : (∑ x ∈ S, |f x|) ^ 2 ≤ #S * ∑ x ∈ S, f x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun x => |f x|); simpa [sq_abs] using this
  have c2 : (∑ x ∈ T, |g x|) ^ 2 ≤ #T * ∑ x ∈ T, g x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := T) (f := fun x => |g x|); simpa [sq_abs] using this
  have f0 : 0 ≤ ∑ x ∈ S, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have g0 : 0 ≤ ∑ x ∈ T, g x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ((d : ℝ)⁻¹ * ((∑ x ∈ S, |f x|) * ∑ y ∈ T, |g y|)) ^ 2 ≤ ((d : ℝ)⁻¹) ^ 2 * (((w : ℝ) ^ E * ∑ x ∈ S, f x ^ 2) * ((w : ℝ) ^ E * ∑ x ∈ T, g x ^ 2)) := by
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (c1.trans (mul_le_mul_of_nonneg_right hS f0)) (c2.trans (mul_le_mul_of_nonneg_right hT g0)) (sq_nonneg _) (by positivity)) (by positivity)
  refine h3.trans ?_
  have h4 : (d : ℝ)⁻¹ * (w : ℝ) ^ E ≤ (w : ℝ)⁻¹ := by
    rw [inv_mul_le_iff₀ dr, ← div_eq_mul_inv, le_div_iff₀ w0, ← pow_succ]; exact hd'
  have h5 : (w : ℝ)⁻¹ ≤ (w : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h6 : ((d : ℝ)⁻¹ * (w : ℝ) ^ E) ^ 2 ≤ ((w : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) (h4.trans h5) 2
  calc _ = ((d : ℝ)⁻¹ * (w : ℝ) ^ E) ^ 2 * ((∑ x ∈ S, f x ^ 2) * ∑ x ∈ T, g x ^ 2) := by ring
    _ ≤ ((w : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * ((∑ x ∈ S, f x ^ 2) * ∑ x ∈ T, g x ^ 2) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by ring

/-- **Dispersion without a bound on the degree.** -/
lemma johnson_local_all : ∃ nn : ℕ → ℕ, ∀ w v k s : ℕ, Params v k s → IsScale w v k → ∀ E : ℕ, nn E ≤ w → ∀ S T : Finset (Subsets v k),
    (#S : ℝ) ≤ (w : ℝ) ^ E → (#T : ℝ) ≤ (w : ℝ) ^ E → LocalNormLE (walkMatrix (johnson v k s) (johnsonDegree v k s)) S T ((w : ℝ) ^ (-(1 / 4 : ℝ))) := by
  choose NN W0 h using fun E : ℕ => johnson_local (A := ((E + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.le_add_left 1 E)
  refine ⟨fun E => max (NN E E) (max (W0 E) 2), fun w v k s hP hs E hE S T hS hT => ?_⟩
  have a1 : NN E E ≤ w := (le_max_left _ _).trans hE
  have a2 : W0 E ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans hE)
  have a3 : 2 ≤ w := (le_max_right _ _).trans ((le_max_right _ _).trans hE)
  rcases le_total (johnsonDegree v k s) (w ^ (E + 1)) with c | c
  · exact h E w a2 v k s hP hs (by rw [Real.rpow_natCast]; exact_mod_cast c) E a1 S T hS hT
  · exact crude_local a3 c hS hT

/-! ## The law -/

lemma law_dummy {m : ℕ} (hm : 0 < m) : ((m : ℕ) : ℝ)⁻¹ ≤ ((1 : ℕ) : ℝ) ^ (-(0 : ℝ)) := by
  rw [Nat.cast_one, Real.one_rpow]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hm)

theorem exact_one {φ : Vertex → Subsets v k} (hφ : Function.Injective φ) (hs : 1 ≤ s) (harc : ∀ p q, commutator.Arc p q → dis (φ p) (φ q) = s)
    (hdis : ∀ p q, dis (φ p) (φ q) < v - k) {τ : ℝ} (hτ : ∀ p q, p ≠ q → ((k.choose (dis (φ p) (φ q)) * (v - k).choose (dis (φ p) (φ q)) : ℕ) : ℝ)⁻¹ ≤ τ)
    (hvk : 0 < v - k) : ∃ ν, ExactLaw τ (johnson v k s) (johnsonDegree v k s) univ univ ν := by
  classical
  have P := johnson_law (a := 0) (A := 1) (ρ := 1) (w := 1) hφ hs harc hdis le_rfl (law_dummy hvk)
  have hcard : ((univ : Finset (Subsets v k)).card : ℝ) = v.choose k := by rw [card_univ, card_subsets]
  have hone : ∀ p x, prob (push fun (σ : Equiv.Perm (Fin v)) p => act σ (φ p)) (fun ψ => ψ p = x) = (v.choose k : ℝ)⁻¹ := fun p x => by
    rw [prob_push]; convert prob_one (φ p) x
  refine ⟨_, P.nonneg, P.sum_one, P.injective, P.edge, P.even, P.odd, fun p _ x _ => by rw [hone, hcard], fun p _ x _ => by rw [hone, hcard],
    fun p q h x y => (P.arcs p q h x y).trans (le_of_eq (one_div _)), fun p q h x y => ?_⟩
  rw [hcard, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hτ p q h) (by positivity))
  rw [prob_push]; convert prob_two (φ p) (φ q) x y

theorem exact_two {φ : Vertex → Subsets v k} (hφ : Function.Injective φ) (hs : 1 ≤ s) (harc : ∀ p q, commutator.Arc p q → dis (φ p) (φ q) = s)
    (hdis : ∀ p q, dis (φ p) (φ q) < v - k) {τ : ℝ} (hτ : ∀ p q, p ≠ q → ((k.choose (dis (φ p) (φ q)) * (v - k).choose (dis (φ p) (φ q)) : ℕ) : ℝ)⁻¹ ≤ τ)
    (hvk : 0 < v - k) : ∃ ν, ExactLaw τ (doubleCover (johnson v k s)) (johnsonDegree v k s) (side v k false) (side v k true) ν := by
  classical
  have P := cover_law (a := 0) (A := 1) (ρ := 1) (w := 1) hφ hs harc hdis le_rfl (law_dummy hvk)
  have hone : ∀ p x, prob (push fun (σ : Equiv.Perm (Fin v)) p => (act σ (φ p), par p)) (fun ψ => ψ p = (x, par p)) = (v.choose k : ℝ)⁻¹ := fun p x => by
    rw [prob_push]
    simp only [Prod.mk.injEq, and_true]
    exact prob_one (φ p) x
  refine ⟨_, P.nonneg, P.sum_one, P.injective, P.edge, P.even, P.odd, fun p hp x hx => ?_, fun p hp x hx => ?_,
    fun p q h x y => (P.arcs p q h x y).trans (le_of_eq (one_div _)), fun p q h x y => ?_⟩
  · have e : x = (x.1, par p) := Prod.ext rfl ((mem_side.1 hx).trans (decide_eq_false (Nat.not_odd_iff_even.2 hp)).symm)
    rw [e, hone, card_side]
  · have e : x = (x.1, par p) := Prod.ext rfl ((mem_side.1 hx).trans (decide_eq_true hp).symm)
    rw [e, hone, card_side]
  · rw [card_side, mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hτ p q h) (by positivity))
    rw [prob_push]
    refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)) (prob_two (φ p) (φ q) x.1 y.1)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨congrArg Prod.fst h1.1, congrArg Prod.fst h1.2⟩ h2
    · exact zero_le_one
    · exact le_rfl

/-! ## The numbers -/

/-- A bound for the number of vertices needed by the copies in bounded `k`. -/
lemma exists_bound (P : Type) [Fintype P] : ∃ Q : ℕ, ∀ k s, k < 1702 → s ≤ k → k + Fintype.card P * s + s < Q := by
  refine ⟨1702 + Fintype.card P * 1702 + 1702, fun k s h1 h2 => ?_⟩
  have := Nat.mul_le_mul_left (Fintype.card P) (h2.trans h1.le)
  omega

/-- **Copies whose pairs are spread.** -/
theorem exists_spread (T : ℕ) : ∃ W K Q : ℕ, 1 ≤ K ∧ ∀ v k s w : ℕ, Q ≤ v → Params v k s → IsScale w v k → W ≤ w → (min s (v - k - s) ≤ K → 2 * w ^ T ≤ v) →
    ∃ φ : Vertex → Subsets v k, Function.Injective φ ∧ (∀ p q, commutator.Arc p q → dis (φ p) (φ q) = s) ∧ (∀ p q, dis (φ p) (φ q) < v - k) ∧
      ∀ p q, p ≠ q → w ^ T ≤ k.choose (dis (φ p) (φ q)) * (v - k).choose (dis (φ p) (φ q)) := by
  obtain ⟨Q, hQ⟩ := exists_bound Vertex
  obtain ⟨e, ev, hrep⟩ := commutator_rep
  set r := 2 * (T + 1) with hr
  refine ⟨16 * r ^ 2, 2553 * r, Q, by omega, fun v k s w hv hP hs hw hsmall => ?_⟩
  have p1 := hP.s_pos
  have p2 := hP.s_le
  have p3 := hP.two_k
  have p4 := hP.lt
  rcases le_or_gt (min s (v - k - s)) (2553 * r) with c | c
  · have big := hsmall c
    have half : w ^ T ≤ v - k := by omega
    have vals : ∀ φ : Vertex → Subsets v k, Function.Injective φ → (∀ p q, dis (φ p) (φ q) < v - k) → ∀ p q, p ≠ q →
        w ^ T ≤ k.choose (dis (φ p) (φ q)) * (v - k).choose (dis (φ p) (φ q)) := fun φ h1 h2 p q hpq =>
      half.trans (le_values (fun h => hpq (h1 h)) (h2 p q))
    rcases le_or_gt 1702 k with h | h
    · obtain ⟨φ, h1, h2, h3⟩ := exists_copy h p1 p2 p3 p4
      exact ⟨φ, h1, h2, h3, vals φ h1 h3⟩
    · obtain ⟨p₀, q₀, h₀⟩ : ∃ p q, commutator.Arc p q := ⟨_, _, ⟨0, by norm_num, 0, 0, rfl, rfl⟩⟩
      obtain ⟨φ, hφ⟩ := exists_small (P := Vertex) ⟨p₀⟩ p1 p2 ((hQ k s h p2).trans_le hv)
      have h1 : Function.Injective φ := fun p q h => by
        by_contra c'
        have := hφ p q c'
        rw [h, dis_eq_zero.2 rfl] at this; omega
      have h3 : ∀ p q, dis (φ p) (φ q) < v - k := fun p q => by
        by_cases c' : p = q
        · rw [c', dis_eq_zero.2 rfl]; omega
        · rw [hφ p q c']; omega
      refine ⟨φ, h1, fun p q hpq => hφ p q fun c' => ?_, h3, vals φ h1 h3⟩
      have := hpq.stage_succ
      rw [c'] at this; exact absurd this (Nat.succ_ne_self _).symm
  · have c1 := lt_min_iff.1 c
    obtain ⟨φ, h2, h3⟩ := exists_far hrep (r := r) (by omega) c1.1.le (by omega) p2 p3 p4
    have r0 : 0 < r := by omega
    refine ⟨φ, fun p q h => ?_, h2, fun p q => ?_, fun p q hpq => ?_⟩
    · by_contra c'
      have := (h3 p q c').1
      rw [h, dis_eq_zero.2 rfl] at this; omega
    · by_cases c' : p = q
      · rw [c', dis_eq_zero.2 rfl]; omega
      · have := (h3 p q c').2; omega
    · obtain ⟨a1, a2⟩ := h3 p q hpq
      have b1 : (v - k).choose r ≤ (v - k).choose (dis (φ p) (φ q)) := choose_mono' a1 (by omega) (by omega)
      have b2 : 0 < k.choose (dis (φ p) (φ q)) := Nat.choose_pos (dis_le _ _)
      refine le_trans ?_ (b1.trans (Nat.le_mul_of_pos_left _ b2))
      have b3 := pow_le_pow_mul_choose r (v - k) (by omega)
      have b4 : w ≤ 4 * (v - k) := by have := hs.le_v hP; omega
      have b5 : r ^ 2 * w ≤ (v - k) ^ 2 := by
        have h4 : 16 * r ^ 2 * w ≤ w * w := Nat.mul_le_mul_right _ hw
        have h5 : w * w ≤ (4 * (v - k)) * (4 * (v - k)) := Nat.mul_le_mul b4 b4
        nlinarith
      have b6 : r ^ r * w ^ (T + 1) ≤ (v - k) ^ r := by
        have h4 := Nat.pow_le_pow_left b5 (T + 1)
        rw [mul_pow, ← pow_mul, ← pow_mul, ← hr] at h4
        exact h4
      have b7 : w ^ (T + 1) ≤ (v - k).choose r := Nat.le_of_mul_le_mul_left (b6.trans b3) (Nat.pow_pos r0)
      refine le_trans ?_ b7
      have : 0 < w := by have : 0 < 16 * r ^ 2 := by positivity
                         omega
      exact Nat.pow_le_pow_right this (by omega)

/-- The scale of the double cover. -/
lemma scale_two_le {w w' : ℕ} (h : Params v k s) (h1 : IsScale w v k) (h2 : IsScale w' v k) (hw : 2 ≤ w) : w' ≤ 2 * w := by
  have a := h1.lower
  have b := h2.upper
  have N0 := h.choose_pos
  have e : Real.log (4 * v.choose k) = Real.log 2 + Real.log (2 * v.choose k) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have l2 := Real.log_two_lt_d9
  have : (w' : ℝ) ≤ w + 2 := by rw [e] at b; linarith
  have h3 : w' ≤ w + 2 := by exact_mod_cast this
  omega

/-- **The data for the Johnson graphs of large degree.** -/
theorem johnsonBig : JohnsonBig := by
  obtain ⟨nn, hloc⟩ := johnson_local_all
  refine ⟨nn, fun T A => ?_⟩
  obtain ⟨W, K, Q, hK, hsp⟩ := exists_spread T
  set A₀ := 2 * K * (T + 3) + 2 * A with hA₀
  set W' := max W (max 32 (2 ^ (T + 1))) with hW'
  refine ⟨((A₀ : ℕ) : ℝ), max Q ⌈Real.exp W'⌉₊, fun v hv k s hP hd => ?_⟩
  have hQ : Q ≤ v := (le_max_left _ _).trans hv
  have hv' := (le_max_right _ _).trans hv
  have hsc := isScale_one hP
  have hsc' := isScale_two hP
  have hw := hsc.large hP hv'
  have hw' := hsc'.large hP hv'
  set w := scale (Subsets v k) with hwd
  set w' := scale (Subsets v k × Bool) with hwd'
  have x1 : ∀ {z : ℕ}, W' ≤ z → W ≤ z ∧ 32 ≤ z ∧ 2 ^ (T + 1) ≤ z := fun h =>
    ⟨(le_max_left _ _).trans h, (le_max_left _ _).trans ((le_max_right _ _).trans h), (le_max_right _ _).trans ((le_max_right _ _).trans h)⟩
  obtain ⟨w1, w2, w3⟩ := x1 hw
  obtain ⟨w1', w2', -⟩ := x1 hw'
  have ww := scale_two_le hP hsc hsc' (by omega)
  have ww0 : w ≤ w' := scale_le hP
  rw [Real.rpow_natCast] at hd
  have hdN : w ^ A₀ < johnsonDegree v k s := by exact_mod_cast hd
  have w0 : 0 < w := by omega
  -- small parameters: `v` is large
  have hsmall : min s (v - k - s) ≤ K → 2 * w' ^ T ≤ v := by
    intro hm
    have h1 := hP.degree_le hm
    have h2 : (w ^ (T + 3)) ^ (2 * K) < v ^ (2 * K) := by
      refine lt_of_le_of_lt ?_ (hdN.trans_le h1)
      rw [← pow_mul]; exact Nat.pow_le_pow_right w0 (by rw [hA₀]; nlinarith)
    have h3 : w ^ (T + 3) < v := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) h2
    calc 2 * w' ^ T ≤ 2 * (2 * w) ^ T := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ww T)
      _ = 2 ^ (T + 1) * w ^ T := by rw [mul_pow, pow_succ]; ring
      _ ≤ w * w ^ T := Nat.mul_le_mul_right _ w3
      _ = w ^ (T + 1) := by rw [pow_succ]; ring
      _ ≤ w ^ (T + 3) := Nat.pow_le_pow_right w0 (by omega)
      _ ≤ v := h3.le
  have hdeg : ∀ z, z ≤ 2 * w → z ^ A ≤ johnsonDegree v k s := by
    intro z hz
    calc z ^ A ≤ (w * w) ^ A := Nat.pow_le_pow_left (hz.trans (Nat.mul_le_mul_right _ (by omega))) A
      _ = w ^ (2 * A) := by rw [← pow_two, ← pow_mul]
      _ ≤ w ^ A₀ := Nat.pow_le_pow_right w0 (by omega)
      _ ≤ _ := hdN.le
  have hvk : 0 < v - k := by have := hP.lt; omega
  have inv3 : ∀ z : ℕ, ((z : ℝ) ^ 3)⁻¹ = (z : ℝ) ^ (-(3 : ℝ)) := fun z => by
    rw [Real.rpow_neg (Nat.cast_nonneg _)]; congr 1; exact_mod_cast (Real.rpow_natCast (z : ℝ) 3).symm
  have invT : ∀ z : ℕ, 0 < z → ∀ m : ℕ, z ^ T ≤ m → ((m : ℕ) : ℝ)⁻¹ ≤ ((z : ℝ) ^ T)⁻¹ := fun z hz m hm => by
    have : (0 : ℝ) < z := by exact_mod_cast hz
    exact inv_anti₀ (by positivity) (by exact_mod_cast hm)
  refine ⟨⟨⟨johnson_regular hP.s_pos, .inl ⟨rfl, rfl⟩, ?_, fun E hE S _ S' _ hS hS' => hloc w v k s hP hsc E hE S S' hS hS'⟩, hdeg w (by omega), ?_⟩,
    ⟨cover_regular (johnson_regular hP.s_pos), .inr ⟨?_, ?_⟩, ?_, fun E hE S hS S' hS' hc hc' => cover_local hS hS' (hloc w' v k s hP hsc' E hE _ _ ?_ ?_)⟩, hdeg w' ww, ?_⟩
  · rw [inv3]; exact gap_scale hP hsc w2
  · obtain ⟨φ, h1, h2, h3, h4⟩ := hsp v k s w hQ hP hsc w1 fun hm => (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ww0 T)).trans (hsmall hm)
    exact exact_one h1 hP.s_pos h2 h3 (fun p q hpq => invT w w0 _ (h4 p q hpq)) hvk
  · ext p
    rw [mem_side, mem_compl, mem_side, Bool.not_eq_false]
  · rintro ⟨x, a⟩ ⟨y, b⟩ hxy
    have : a ≠ b := hxy.2
    rw [mem_side, mem_side]
    revert this
    cases a <;> cases b <;> simp
  · rw [inv3]; exact cover_gap (gap_scale hP hsc' w2')
  · exact le_trans (by exact_mod_cast card_image_le) hc
  · exact le_trans (by exact_mod_cast card_image_le) hc'
  · obtain ⟨φ, h1, h2, h3, h4⟩ := hsp v k s w' hQ hP hsc' w1' hsmall
    exact exact_two h1 hP.s_pos h2 h3 (fun p q hpq => invT w' (by omega) _ (h4 p q hpq)) hvk

end Decomp.Large
