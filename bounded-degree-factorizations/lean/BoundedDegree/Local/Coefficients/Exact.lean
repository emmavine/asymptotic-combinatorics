module

public import BoundedDegree.Local.Coefficients.Measure
public import BoundedDegree.Local.Crude

@[expose] public section

/-!
# `c Z_a(G) / B(j,a)` as a moment of the local measure (Lemma XIV.1 (a)), and the moments (Lemma XIV.2)
-/

namespace BoundedDegree.Local

open Finset Complex MeasureTheory
open scoped Real Classical

noncomputable section

variable {n : ℕ}

lemma theta_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {d h : ℕ} (hh : h ≤ d) : 0 < theta p d h := by
  unfold theta
  have : (0 : ℝ) < d.choose h := by exact_mod_cast Nat.choose_pos hh
  have : 0 < 1 - p := by linarith
  positivity

lemma ncard_nbr (K : SimpleGraph (Fin n)) (v : Fin n) : (K.neighborSet v).ncard = K.degree v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- The complex number `Λ^{⊗n}[∏ (1 + ξ_u ξ_v / j)]` for a `j`-regular graph. -/
def localMoment (G : SimpleGraph (Fin n)) (j a : ℕ) : ℂ :=
  ∫ φ : Fin n → ℝ, (∏ v, dens (a / j) j a (φ v))
      * ∏ e ∈ G.edgeFinset, (1 + edgeW (fun v => xi (a / j) j (circ (φ v))) e / j)
      ∂(Measure.pi fun _ => arc)

/-- **Lemma XIV.1 (a)**, before the normalisation of `B(j,a)`. -/
theorem localMoment_eq (G : SimpleGraph (Fin n)) {j a : ℕ} (hG : IsRegular G j) (ha : 1 ≤ a)
    (haj : 2 * a < j) (hna : Even (n * a)) :
    localMoment G j a = (Zf G a : ℂ) *
      ((((a : ℝ) / j : ℝ) : ℂ) ^ (n * a / 2) * ((1 - (a : ℝ) / j : ℝ) : ℂ) ^ (n * (j - a) / 2))
        / (theta (a / j) j a : ℂ) ^ n := by
  have hj0 : (0 : ℝ) < j := by
    have : 0 < j := by omega
    exact_mod_cast this
  have hp : (0 : ℝ) ≤ a / j := by positivity
  have hp2 : (a : ℝ) / j < 1 / 2 := by
    rw [div_lt_iff₀ hj0]
    have : (2 : ℝ) * a < j := by exact_mod_cast haj
    linarith
  have hdeg : ∀ v, G.degree v = j := by
    intro v
    rw [← hG v, ncard_nbr]
  have h := integral_local G hp hp2 (j := j) (by omega) (fun _ => a)
  simp only [hdeg] at h
  rw [localMoment, h, prod_const, card_univ, Fintype.card_fin]
  congr 1
  have hsub : sub G (fun _ => a) = factorsOf G a := by
    ext K
    simp only [sub, factorsOf, mem_filter, mem_univ, true_and]
    refine and_congr_right fun _ => forall_congr' fun v => ?_
    rw [ncard_nbr]
  have hE : ∀ (K : SimpleGraph (Fin n)) (d : ℕ), (∀ v, K.degree v = d) →
      K.edgeFinset.card = n * d / 2 := by
    intro K d hK
    have := K.sum_degrees_eq_twice_card_edges
    simp only [hK, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hGc := hE G j hdeg
  have hterm : ∀ K ∈ sub G (fun _ => a),
      ((((a : ℝ) / j : ℝ)) : ℂ) ^ K.edgeFinset.card
        * ((1 - (a : ℝ) / j : ℝ) : ℂ) ^ (G.edgeFinset.card - K.edgeFinset.card)
      = ((((a : ℝ) / j : ℝ)) : ℂ) ^ (n * a / 2)
        * ((1 - (a : ℝ) / j : ℝ) : ℂ) ^ (n * (j - a) / 2) := by
    intro K hK
    simp only [sub, mem_filter] at hK
    have h1 := hE K a hK.2.2
    have h2 : G.edgeFinset.card - K.edgeFinset.card = n * (j - a) / 2 := by
      have hle : K.edgeFinset.card ≤ G.edgeFinset.card :=
        card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hK.2.1)
      have e1 := K.sum_degrees_eq_twice_card_edges
      have e2 := G.sum_degrees_eq_twice_card_edges
      simp only [hK.2.2, hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e1 e2
      have : n * (j - a) = n * j - n * a := Nat.mul_sub n j a
      omega
    rw [h1] at h2 ⊢
    rw [h2]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, hsub]
  rfl

/-- The one-variable moment `Λ[ξ^m]`. -/
def mom (j a m : ℕ) : ℂ := ∫ φ, dens (a / j) j a φ * xi (a / j) j (circ φ) ^ m ∂arc

/-- `Λ[ξ^m]` as a finite sum. -/
theorem mom_eq {j a m : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < j) (hm : m ≤ j) :
    mom j a m = (Real.sqrt (j * (a / j) * (1 - a / j)) : ℂ) ^ m
      * (∑ i ∈ range (m + 1), if i ≤ a then
          (-1) ^ (m - i) * (m.choose i : ℂ) * ((j - m).choose (a - i) : ℂ)
            * (((a : ℝ) / j : ℝ) : ℂ) ^ (a - i) * ((1 - (a : ℝ) / j : ℝ) : ℂ) ^ (j - m - (a - i))
          else 0) / (theta (a / j) j a : ℂ) := by
  have hj0 : (0 : ℝ) < j := by
    have : 0 < j := by omega
    exact_mod_cast this
  set p : ℝ := a / j with hp_def
  have hp : (0 : ℝ) ≤ p := by positivity
  have hp2 : p < 1 / 2 := by
    rw [hp_def, div_lt_iff₀ hj0]
    have : (2 : ℝ) * a < j := by exact_mod_cast ha
    linarith
  set s : ℂ := (Real.sqrt (j * p * (1 - p)) : ℂ) with hs
  set D : ℂ := ((2 * π * theta p j a : ℝ) : ℂ) with hD
  have e : ∀ φ : ℝ, dens p j a φ * xi p j (circ φ) ^ m
      = ∑ i ∈ range (m + 1), ∑ k ∈ range (j - m + 1),
          (s ^ m / D * ((-1) ^ (m - i) * (m.choose i : ℂ)
            * (((j - m).choose k : ℂ) * (p : ℂ) ^ k * ((1 - p : ℝ) : ℂ) ^ (j - m - k))))
            * (circ φ ^ (i + k) * (circ φ)⁻¹ ^ a) := by
    intro φ
    have h0 := denom_ne_zero hp hp2 φ
    have e1 : dens p j a φ * xi p j (circ φ) ^ m
        = s ^ m / D * ((circ φ - 1) ^ m * denom p (circ φ) ^ (j - m)) * (circ φ)⁻¹ ^ a := by
      have hpow : denom p (circ φ) ^ j = denom p (circ φ) ^ m * denom p (circ φ) ^ (j - m) := by
        rw [← pow_add, Nat.add_sub_cancel' hm]
      unfold dens xi
      rw [div_pow, mul_pow, ← hs, ← hD, hpow]
      field_simp
    have e2 : (circ φ - 1) ^ m
        = ∑ i ∈ range (m + 1), circ φ ^ i * (-1) ^ (m - i) * (m.choose i : ℂ) := by
      rw [sub_eq_add_neg, add_pow]
    have e3 : denom p (circ φ) ^ (j - m) = ∑ k ∈ range (j - m + 1),
        ((p : ℂ) * circ φ) ^ k * ((1 - p : ℝ) : ℂ) ^ (j - m - k) * ((j - m).choose k : ℂ) := by
      unfold denom
      rw [add_comm, add_pow]
    rw [e1, e2, e3, sum_mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow, pow_add]
    ring
  have hint : ∀ (c : ℂ) (k : ℕ), Integrable (fun φ => c * (circ φ ^ k * (circ φ)⁻¹ ^ a)) arc := by
    intro c k
    have h1 : Integrable (fun φ => circ φ ^ k * (circ φ)⁻¹ ^ a) arc := by
      have hm : AEStronglyMeasurable (fun φ => circ φ ^ k * (circ φ)⁻¹ ^ a) arc :=
        ((continuous_circ.pow k).mul ((continuous_circ.inv₀ circ_ne_zero).pow a)).aestronglyMeasurable
      refine Integrable.of_bound hm 1 (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_pow, norm_pow, norm_inv, norm_circ]
      simp
    exact h1.const_mul c
  unfold mom
  rw [← hp_def]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint _ _, mul_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun k _ => hint _ _]
  simp only [integral_const_mul, integral_character, mul_ite, mul_zero]
  have hθ : (theta p j a : ℂ) ≠ 0 := by
    have := theta_pos (p := p) (d := j) (h := a)
      (by rw [hp_def]; exact div_pos (by exact_mod_cast ha1) hj0) (by linarith) (by omega)
    exact_mod_cast this.ne'
  split_ifs with hia
  · have hk : ∀ k, i + k = a ↔ a - i = k := fun k => by omega
    simp only [hk]
    rw [sum_ite_eq]
    split_ifs with hmem
    · have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [hD]
      push_cast
      field_simp
    · have h0 : (j - m).choose (a - i) = 0 := Nat.choose_eq_zero_of_lt (by
        rw [mem_range] at hmem; omega)
      simp [h0]
  · rw [sum_eq_zero fun k _ => if_neg (by omega)]
    simp

lemma sqrt_sq_C {j a : ℕ} (haj : a ≤ j) (hj : j ≠ 0) :
    (Real.sqrt (j * (a / j) * (1 - a / j)) : ℂ) ^ 2 = (a : ℂ) * ((j : ℂ) - a) / j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hp : (a : ℝ) / j ≤ 1 := by
    rw [div_le_one hj']; exact_mod_cast haj
  rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
  have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  push_cast
  field_simp

/-- `Λ[ξ] = 0`. -/
theorem mom_one {j a : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < j) : mom j a 1 = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, j = b + c + 2 := ⟨j - b - 2, by omega⟩
  rw [mom_eq ha1 ha (by omega)]
  have h1 : (b + c + 2 - 1).choose (b + 1 - 0) = (b + c + 1).choose (b + 1) := by
    congr 1
  have h2 : (b + c + 2 - 1).choose (b + 1 - 1) = (b + c + 1).choose b := by
    congr 1
  have e1 : b + c + 2 - 1 - (b + 1 - 0) = c := by omega
  have e2 : b + c + 2 - 1 - (b + 1 - 1) = c + 1 := by omega
  rw [sum_range_succ, sum_range_one, if_pos (by omega), if_pos (by omega), h1, h2, e1, e2]
  have A : ((b + c + 1).choose (b + 1) : ℂ) * (b + c + 2)
      = ((b + c + 2).choose (b + 1) : ℂ) * (c + 1) := by
    have := Nat.choose_mul_succ_eq (b + c + 1) (b + 1)
    rw [show b + c + 1 + 1 - (b + 1) = c + 1 by omega] at this
    exact_mod_cast this
  have B : ((b + c + 1).choose b : ℂ) * (b + c + 2)
      = ((b + c + 2).choose (b + 1) : ℂ) * (b + 1) := by
    have := Nat.add_one_mul_choose_eq (b + c + 1) b
    rw [mul_comm] at this
    exact_mod_cast this
  have hs : (b : ℂ) + c + 2 ≠ 0 := by exact_mod_cast (by omega : b + c + 2 ≠ 0)
  rw [eq_div_of_mul_eq hs A, eq_div_of_mul_eq hs B]
  have hp : ((((b + 1 : ℕ) : ℝ) / ((b + c + 2 : ℕ) : ℝ) : ℝ) : ℂ) = (b + 1) / (b + c + 2) := by
    push_cast; ring
  have hq : ((1 - ((b + 1 : ℕ) : ℝ) / ((b + c + 2 : ℕ) : ℝ) : ℝ) : ℂ) = (c + 1) / (b + c + 2) := by
    have : ((b : ℝ) + c + 2) ≠ 0 := by positivity
    have e : (1 - ((b + 1 : ℕ) : ℝ) / ((b + c + 2 : ℕ) : ℝ) : ℝ) = (c + 1) / (b + c + 2) := by
      push_cast; field_simp; ring
    rw [e]; push_cast; ring
  rw [hp, hq, show b + 1 - 0 = b + 1 by omega, show b + 1 - 1 = b by omega]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_self, pow_zero,
    pow_one, Nat.cast_one]
  rw [pow_succ (((b : ℂ) + 1) / (b + c + 2)) b, pow_succ (((c : ℂ) + 1) / (b + c + 2)) c]
  rw [mul_div_assoc, mul_eq_zero]
  refine Or.inr ?_
  rw [div_eq_zero_iff]
  refine Or.inl ?_
  have h3 : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast c.succ_ne_zero
  have h4 : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast b.succ_ne_zero
  field_simp
  ring

/-- `Λ[ξ²] = -j/(j-1)`. -/
theorem mom_two {j a : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < j) : mom j a 2 = -(j : ℂ) / (j - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  rw [mom_eq ha1 ha (by omega), sqrt_sq_C (by omega) (by omega)]
  have hn2 : n + 2 - 2 = n := by omega
  rw [sum_range_succ, sum_range_succ, sum_range_one, if_pos (by omega : 0 ≤ a),
    if_pos (by omega : 1 ≤ a), hn2]
  set N : ℂ := ((n + 2 : ℕ) : ℂ) with hN
  set A : ℂ := (a : ℂ) with hA
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast (by omega : n + 2 ≠ 0)
  have hN1 : N - 1 ≠ 0 := by
    have : N - 1 = ((n + 1 : ℕ) : ℂ) := by rw [hN]; push_cast; ring
    rw [this]; exact_mod_cast n.succ_ne_zero
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast (by omega : a ≠ 0)
  have hNA : N - A ≠ 0 := by
    have : N - A = ((n + 2 - a : ℕ) : ℂ) := by rw [hN, hA, Nat.cast_sub (by omega)]
    rw [this]; exact_mod_cast (by omega : n + 2 - a ≠ 0)
  set P : ℂ := (((a : ℝ) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) with hPdef
  set Q : ℂ := ((1 - (a : ℝ) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) with hQdef
  have hP : P = A / N := by rw [hPdef, hA, hN]; push_cast; ring
  have hQ : Q = (N - A) / N := by
    have : Q = 1 - P := by rw [hQdef, hPdef]; push_cast; ring
    rw [this, hP]; field_simp
  have hP0 : P ≠ 0 := by rw [hP]; exact div_ne_zero hA0 hN0
  have hQ0 : Q ≠ 0 := by rw [hQ]; exact div_ne_zero hNA hN0
  set C : ℂ := (((n + 2).choose a : ℕ) : ℂ) with hC
  have hC0 : C ≠ 0 := by rw [hC]; exact_mod_cast (Nat.choose_pos (by omega : a ≤ n + 2)).ne'
  have hθ : (theta ((a : ℝ) / ((n + 2 : ℕ) : ℝ)) (n + 2) a : ℂ) = C * P ^ a * Q ^ (n + 2 - a) := by
    rw [hC, hPdef, hQdef, theta]; push_cast; ring
  rw [hθ]
  -- the three terms
  have T0 : ((n.choose (a - 0) : ℕ) : ℂ) * P ^ (a - 0) * Q ^ (n - (a - 0))
      = C * P ^ a * Q ^ (n + 2 - a) * ((N - A) * (N - A - 1) / (N * (N - 1)) / Q ^ 2) := by
    rw [Nat.sub_zero]
    by_cases h : a ≤ n
    · have h1 : (n.choose a : ℂ) * (N * (N - 1)) = C * ((N - A) * (N - A - 1)) := by
        have e1 := Nat.choose_mul_succ_eq n a
        have e2 := Nat.choose_mul_succ_eq (n + 1) a
        have : n.choose a * ((n + 2) * (n + 1))
            = (n + 2).choose a * ((n + 2 - a) * (n + 1 - a)) := by
          calc n.choose a * ((n + 2) * (n + 1)) = (n.choose a * (n + 1)) * (n + 2) := by ring
            _ = ((n + 1).choose a * (n + 2)) * (n + 1 - a) := by rw [e1]; ring
            _ = _ := by
              rw [show n + 2 = n + 1 + 1 by ring, e2]; ring
        have := congrArg (fun m : ℕ => (m : ℂ)) this
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : a ≤ n + 2),
          Nat.cast_sub (by omega : a ≤ n + 1)] at this
        rw [hC, hN, hA]
        push_cast at this ⊢
        linear_combination this
      rw [eq_div_of_mul_eq (mul_ne_zero hN0 hN1) h1, show n + 2 - a = (n - a) + 2 by omega, pow_add]
      field_simp
    · have h2 : N - A - 1 = 0 := by
        have : a = n + 1 := by omega
        rw [hN, hA, this]; push_cast; ring
      rw [Nat.choose_eq_zero_of_lt (by omega), h2]
      simp
  have T1 : ((n.choose (a - 1) : ℕ) : ℂ) * P ^ (a - 1) * Q ^ (n - (a - 1))
      = C * P ^ a * Q ^ (n + 2 - a) * (A * (N - A) / (N * (N - 1)) / (P * Q)) := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have h1 : (n.choose b : ℂ) * (N * (N - 1)) = C * (A * (N - A)) := by
      have e1 := Nat.add_one_mul_choose_eq n b
      have e2 := Nat.choose_mul_succ_eq (n + 1) (b + 1)
      have : n.choose b * ((n + 2) * (n + 1))
          = (n + 2).choose (b + 1) * ((b + 1) * (n + 2 - (b + 1))) := by
        calc n.choose b * ((n + 2) * (n + 1)) = ((n + 1) * n.choose b) * (n + 2) := by ring
          _ = ((n + 1).choose (b + 1) * (n + 2)) * (b + 1) := by rw [e1]; ring
          _ = _ := by rw [show n + 2 = n + 1 + 1 by ring, e2]; ring
      have := congrArg (fun m : ℕ => (m : ℂ)) this
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : b + 1 ≤ n + 2)] at this
      rw [hC, hN, hA]
      push_cast at this ⊢
      linear_combination this
    rw [show b + 1 - 1 = b by omega, eq_div_of_mul_eq (mul_ne_zero hN0 hN1) h1,
      show n + 2 - (b + 1) = (n - b) + 1 by omega, pow_succ Q, pow_succ P b]
    field_simp
  have T2 : (if 2 ≤ a then (-1 : ℂ) ^ (2 - 2) * ((2 : ℕ).choose 2 : ℂ) * (n.choose (a - 2) : ℂ)
        * P ^ (a - 2) * Q ^ (n - (a - 2)) else 0)
      = C * P ^ a * Q ^ (n + 2 - a) * (A * (A - 1) / (N * (N - 1)) / P ^ 2) := by
    split_ifs with h
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
      have h1 : (n.choose b : ℂ) * (N * (N - 1)) = C * (A * (A - 1)) := by
        have e1 := Nat.add_one_mul_choose_eq n b
        have e2 := Nat.add_one_mul_choose_eq (n + 1) (b + 1)
        have : n.choose b * ((n + 2) * (n + 1))
            = (n + 2).choose (b + 2) * ((b + 2) * (b + 1)) := by
          calc n.choose b * ((n + 2) * (n + 1)) = ((n + 1) * n.choose b) * (n + 2) := by ring
            _ = ((n + 1 + 1) * (n + 1).choose (b + 1)) * (b + 1) := by rw [e1]; ring
            _ = _ := by rw [e2]; ring
        have := congrArg (fun m : ℕ => (m : ℂ)) this
        rw [hC, hN, hA]
        push_cast at this ⊢
        linear_combination this
      rw [show b + 2 - 2 = b by omega, eq_div_of_mul_eq (mul_ne_zero hN0 hN1) h1,
        show n + 2 - (b + 2) = n - b by omega, pow_add P b 2, Nat.sub_self, pow_zero,
        Nat.choose_self, Nat.cast_one, one_mul, one_mul]
      field_simp
    · have : A = 1 := by rw [hA]; exact_mod_cast (by omega : a = 1)
      rw [this]; simp
  rw [T2]
  have S0 : (-1 : ℂ) ^ (2 - 0) * ((2 : ℕ).choose 0 : ℂ) * (n.choose (a - 0) : ℂ) * P ^ (a - 0)
      * Q ^ (n - (a - 0)) = (n.choose (a - 0) : ℂ) * P ^ (a - 0) * Q ^ (n - (a - 0)) := by
    simp
  have S1 : (-1 : ℂ) ^ (2 - 1) * ((2 : ℕ).choose 1 : ℂ) * (n.choose (a - 1) : ℂ) * P ^ (a - 1)
      * Q ^ (n - (a - 1)) = -2 * ((n.choose (a - 1) : ℂ) * P ^ (a - 1) * Q ^ (n - (a - 1))) := by
    norm_num; ring
  rw [S0, S1, T0, T1]
  have hθ0 : C * P ^ a * Q ^ (n + 2 - a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hC0 (pow_ne_zero _ hP0)) (pow_ne_zero _ hQ0)
  generalize C * P ^ a * Q ^ (n + 2 - a) = Θ at hθ0 ⊢
  rw [hP, hQ]
  field_simp
  ring

private lemma half_cast {m : ℕ} (h : Even m) : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
  obtain ⟨k, rfl⟩ := h
  rw [show (k + k) / 2 = k by omega]; push_cast; ring

/-- **Lemma XIV.1 (a)**: `c Z_a(G) / B(j,a) = Λ^{⊗n}[∏_{uv ∈ G} (1 + ξ_u ξ_v / j)]`. -/
theorem localMoment_eq_Bf (G : SimpleGraph (Fin n)) {j a : ℕ} (hG : IsRegular G j) (ha : 1 ≤ a)
    (haj : 2 * a < j) (hna : Even (n * a)) (hnj : Even (n * j)) :
    localMoment G j a = ((cc * (Zf G a : ℝ) / Bf n j a : ℝ) : ℂ) := by
  rw [localMoment_eq G hG ha haj hna]
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have haj' : a ≤ j := by omega
  have hja : (0 : ℝ) < (j : ℝ) - a := by
    have : (a : ℝ) < j := by exact_mod_cast (by omega : a < j)
    linarith
  have hp : (0 : ℝ) < a / j := div_pos ha0 hj0
  have hq : (0 : ℝ) < 1 - a / j := by
    rw [sub_pos, div_lt_one hj0]; linarith
  have hθ : 0 < theta (a / j) j a := theta_pos hp (by linarith) haj'
  have hev : Even (n * (j - a)) := by
    rw [Nat.mul_sub]
    exact (Nat.even_sub (Nat.mul_le_mul_left n haj')).mpr ⟨fun _ => hna, fun _ => hnj⟩
  have key : (Zf G a : ℝ) * ((a / j) ^ (n * a / 2) * (1 - a / j) ^ (n * (j - a) / 2))
      / theta (a / j) j a ^ n = cc * (Zf G a : ℝ) / Bf n j a := by
    have hB : cc * (Zf G a : ℝ) / Bf n j a = (Zf G a : ℝ) * (W n a * W n (j - a) / W n j) := by
      unfold Bf
      have := (W_pos n a).ne'
      have := (W_pos n (j - a)).ne'
      have := (W_pos n j).ne'
      have := cc_pos.ne'
      field_simp
    rw [hB, mul_div_assoc]
    congr 1
    have hL : 0 < (a / j : ℝ) ^ (n * a / 2) * (1 - a / j) ^ (n * (j - a) / 2)
        / theta (a / j) j a ^ n := div_pos (mul_pos (pow_pos hp _) (pow_pos hq _)) (pow_pos hθ _)
    have hR : 0 < W n a * W n (j - a) / W n j :=
      div_pos (mul_pos (W_pos _ _) (W_pos _ _)) (W_pos _ _)
    suffices hlog : Real.log ((a / j : ℝ) ^ (n * a / 2) * (1 - a / j) ^ (n * (j - a) / 2)
        / theta (a / j) j a ^ n) = Real.log (W n a * W n (j - a) / W n j) by
      rw [← Real.exp_log hL, ← Real.exp_log hR, hlog]
    have hc : (0 : ℝ) < j.choose a := by exact_mod_cast Nat.choose_pos haj'
    have hfac : Real.log (j.choose a) = Real.log j.factorial - Real.log a.factorial
        - Real.log (j - a).factorial := by
      rw [Nat.cast_choose ℝ haj', Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    have h1q : (1 : ℝ) - a / j = ((j - a : ℕ) : ℝ) / j := by
      rw [Nat.cast_sub haj']; field_simp
    have hja' : (0 : ℝ) < ((j - a : ℕ) : ℝ) := by rw [Nat.cast_sub haj']; exact hja
    have hlθ : Real.log (theta (a / j) j a) = Real.log (j.choose a) + a * Real.log (a / j)
        + ((j - a : ℕ) : ℝ) * Real.log (1 - a / j) := by
      unfold theta
      rw [Real.log_mul (mul_pos hc (pow_pos hp _)).ne' (pow_pos hq _).ne',
        Real.log_mul hc.ne' (pow_pos hp _).ne', Real.log_pow, Real.log_pow]
    rw [Real.log_div (mul_pos (pow_pos hp _) (pow_pos hq _)).ne' (pow_pos hθ _).ne',
      Real.log_mul (pow_pos hp _).ne' (pow_pos hq _).ne', Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div (mul_pos (W_pos _ _) (W_pos _ _)).ne' (W_pos _ _).ne',
      Real.log_mul (W_pos _ _).ne' (W_pos _ _).ne', log_W, log_W, log_W, hlθ, hfac,
      half_cast hna, half_cast hev, h1q, Real.log_div ha0.ne' hj0.ne',
      Real.log_div hja'.ne' hj0.ne']
    push_cast [Nat.cast_sub haj']
    ring
  have := congrArg (fun x : ℝ => (x : ℂ)) key
  push_cast at this ⊢
  exact this

end

end BoundedDegree.Local
