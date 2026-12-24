module

public import DenseHost.Templates.Step13
public import DenseHost.Templates.Section13Main
public import DenseHost.Known

@[expose] public section

/-!
# `Step13`: the traces of `M`, then the assembly
-/

namespace DenseHost.Templates

open Finset Filter Equiv Matrix OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

/-! ## Traces -/

section Traces

variable {N g : ℕ} {G : SimpleGraph (Fin N)}

lemma centred_apply (u v : Fin N) : centred G g u v = (if G.Adj u v then (1 : ℝ) else 0) / g - 1 / N := rfl

lemma centred_symm (u v : Fin N) : centred G g u v = centred G g v u := by
  simp only [centred_apply, G.adj_comm u v]

lemma centred_row (hG : IsRegular G g) (hg : 1 ≤ g) (u : Fin N) : ∑ v, centred G g u v = 0 := by
  have g0 : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt u.pos)
  simp only [centred_apply, sum_sub_distrib, ← sum_div, sum_boole, hG u, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma centred_proj (hG : IsRegular G g) (hg : 1 ≤ g) : centred G g * proj N = centred G g := by
  ext u v
  simp only [Matrix.mul_apply, proj, of_apply, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, if_true, ← sum_mul, centred_row hG hg, zero_mul, sub_zero]

lemma proj_centred (hG : IsRegular G g) (hg : 1 ≤ g) : proj N * centred G g = centred G g := by
  ext u v
  have h : ∑ w, centred G g w v = 0 := by
    rw [← centred_row hG hg v]
    exact sum_congr rfl fun w _ => centred_symm _ _
  simp only [Matrix.mul_apply, proj, of_apply, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq,
    mem_univ, if_true, ← mul_sum, h, mul_zero, sub_zero]

lemma proj_proj (hN : 0 < N) : proj N * proj N = proj N := by
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have row : ∀ u : Fin N, ∑ v, proj N u v = 0 := by
    intro u
    simp only [proj, of_apply, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  ext u v
  have : (proj N * proj N) u v = ∑ w, proj N u w * ((if w = v then 1 else 0) - 1 / (N : ℝ)) := rfl
  rw [this]
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true,
    ← sum_mul, row, zero_mul, sub_zero]

lemma proj_pow (hN : 0 < N) {m : ℕ} (hm : 1 ≤ m) : proj N ^ m = proj N := by
  induction m, hm using Nat.le_induction with
  | base => rw [pow_one]
  | succ m _ ih => rw [pow_succ, ih, proj_proj hN]

lemma trace_proj (hN : 0 < N) : trace (proj N) = (N : ℝ) - 1 := by
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Matrix.trace, Matrix.diag_apply, proj, of_apply, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma trace_centred (hN : 0 < N) : trace (centred G g) = -1 := by
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Matrix.trace, Matrix.diag_apply, centred_apply, SimpleGraph.irrefl, if_false, zero_div, zero_sub, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma sum_col_sq (hG : IsRegular G g) (hg : 1 ≤ g) (hN : 0 < N) :
    ∑ u, ∑ v, centred G g v u ^ 2 = qq N g := by
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have g0 : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
  have row : ∀ u : Fin N, ∑ v, centred G g v u ^ 2 = 1 / (g : ℝ) - 1 / N := by
    intro u
    have e : ∀ v, centred G g v u ^ 2 = (if G.Adj u v then (1 : ℝ) else 0) * (1 / (g : ℝ) ^ 2 - 2 / (g * N)) +
        1 / (N : ℝ) ^ 2 := by
      intro v
      rw [centred_symm, centred_apply]
      split_ifs <;> ring
    simp only [e, sum_add_distrib, ← sum_mul, sum_boole, hG u, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  simp only [row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, qq]
  field_simp

lemma trace_mid (A B : Matrix (Fin N) (Fin N) ℝ) (hA : ∀ u v, A u v = A v u) :
    trace (A * B * A) = ∑ u, ∑ v, A v u * ∑ w, B v w * A w u := by
  refine sum_congr rfl fun u _ => ?_
  show (A * B * A) u u = _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_apply, hA u v]

/-- `|tr R^k| ≤ q τ^(k-2)`. -/
lemma trace_pow_le (hG : IsRegular G g) (hg : 1 ≤ g) (hN : 0 < N) {τ : ℝ} (hτ : opNorm (centred G g) ≤ τ)
    {k : ℕ} (hk : 2 ≤ k) : |trace (centred G g ^ k)| ≤ qq N g * τ ^ (k - 2) := by
  have τ0 : 0 ≤ τ := (opNorm_nonneg _).trans hτ
  set R := centred G g with hR
  have hsym : ∀ u v, R u v = R v u := fun u v => centred_symm u v
  have hq : ∑ u, ∑ v, R v u ^ 2 = qq N g := sum_col_sq hG hg hN
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [zero_add, pow_zero, mul_one, pow_two, ← hq]
    have e : trace (R * R) = ∑ u, ∑ v, R v u ^ 2 := by
      refine sum_congr rfl fun u _ => ?_
      show (R * R) u u = _
      rw [Matrix.mul_apply]
      exact sum_congr rfl fun v _ => by rw [hsym u v, sq]
    rw [e, abs_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  have e : R ^ (m + 2) = R * R ^ m * R := by
    rw [show m + 2 = (m + 1) + 1 by ring, pow_succ, pow_succ']
  rw [e, trace_mid _ _ hsym, ← hq, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  have hB : opNorm (R ^ m) ≤ τ ^ m := (opNorm_pow_le R hm).trans (pow_le_pow_left₀ (opNorm_nonneg _) hτ m)
  have h1 := (opNorm_le_iff (R ^ m) (pow_nonneg τ0 m)).1 hB fun w => R w u
  set x : Fin N → ℝ := fun w => R w u with hx
  set y : Fin N → ℝ := fun v => ∑ w, (R ^ m) v w * x w with hy
  show |∑ v, x v * y v| ≤ (∑ v, x v ^ 2) * τ ^ m
  have S0 : 0 ≤ ∑ v, x v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg S0 (pow_nonneg τ0 m))
  refine (sum_mul_sq_le_sq_mul_sq univ x y).trans ?_
  have h2 := mul_le_mul_of_nonneg_left h1 S0
  refine h2.trans_eq ?_
  ring

/-- The binomial formula for `R + ν (I - J/N)`. -/
lemma trace_binom (hG : IsRegular G g) (hg : 1 ≤ g) (hN : 0 < N) (ν : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    trace ((centred G g + ν • proj N) ^ l) = trace (centred G g ^ l) +
      (∑ k ∈ Ico 1 l, (l.choose k : ℝ) * ν ^ (l - k) * trace (centred G g ^ k)) + ν ^ l * ((N : ℝ) - 1) := by
  set R := centred G g with hR
  have hRP : R * proj N = R := centred_proj hG hg
  have hPR : proj N * R = R := proj_centred hG hg
  have hc : Commute R (ν • proj N) := by
    show R * (ν • proj N) = (ν • proj N) * R
    rw [Matrix.mul_smul, Matrix.smul_mul, hRP, hPR]
  have hpow : ∀ k m : ℕ, 1 ≤ k → R ^ k * proj N ^ m = R ^ k := by
    intro k m hk
    have h1 : R ^ k * proj N = R ^ k := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ, Matrix.mul_assoc, hRP]
    induction m with
    | zero => rw [pow_zero, Matrix.mul_one]
    | succ m ih => rw [pow_succ, ← Matrix.mul_assoc, ih, h1]
  have term : ∀ k ∈ range (l + 1), trace (R ^ k * (ν • proj N) ^ (l - k) * (l.choose k : Matrix (Fin N) (Fin N) ℝ)) =
      (l.choose k : ℝ) * ν ^ (l - k) * trace (R ^ k * proj N ^ (l - k)) := by
    intro k _
    rw [smul_pow, Matrix.mul_smul]
    have e : ((l.choose k : ℕ) : Matrix (Fin N) (Fin N) ℝ) = (l.choose k : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_one]
    rw [e, Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [hc.add_pow, trace_sum, sum_congr rfl term, sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot hl]
  have h0 : (l.choose 0 : ℝ) * ν ^ (l - 0) * trace (R ^ 0 * proj N ^ (l - 0)) = ν ^ l * ((N : ℝ) - 1) := by
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, Matrix.one_mul, proj_pow hN hl,
      trace_proj hN]
  have h1 : (l.choose l : ℝ) * ν ^ (l - l) * trace (R ^ l * proj N ^ (l - l)) = trace (R ^ l) := by
    rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, one_mul, pow_zero, Matrix.mul_one]
  rw [h0, h1, zero_add]
  have h2 : ∑ k ∈ Ico 1 l, (l.choose k : ℝ) * ν ^ (l - k) * trace (R ^ k * proj N ^ (l - k)) =
      ∑ k ∈ Ico 1 l, (l.choose k : ℝ) * ν ^ (l - k) * trace (R ^ k) :=
    sum_congr rfl fun k hk => by rw [hpow k _ (mem_Ico.1 hk).1]
  rw [h2]
  ring

/-- The corrections of order at least `4`. -/
lemma trace_err (hG : IsRegular G g) (hg : 1 ≤ g) (hN : 0 < N) {τ ν : ℝ} (hτ : opNorm (centred G g) ≤ τ)
    (ν0 : 0 ≤ ν) (hν : ν ≤ τ) (hq : 0 ≤ qq N g) {l : ℕ} (hl : 4 ≤ l) (hνN : ν * ((N : ℝ) - 1) = 1) :
    |trace ((centred G g + ν • proj N) ^ l) - trace (centred G g ^ l)| ≤
      2 ^ l * τ ^ (l - 4) * (qq N g * ν * τ + ν ^ 3) := by
  have τ0 : 0 ≤ τ := ν0.trans hν
  set q := qq N g with hqdef
  rw [trace_binom hG hg hN ν (by omega : 1 ≤ l), add_assoc, add_sub_cancel_left]
  rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < l)]
  have hlast : ν ^ l * ((N : ℝ) - 1) = ν ^ (l - 1) := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
    rw [mul_assoc, hνN, mul_one]
  have h1 : ((l.choose 1 : ℕ) : ℝ) * ν ^ (l - 1) * trace (centred G g ^ 1) = -(l * ν ^ (l - 1)) := by
    rw [Nat.choose_one_right, pow_one, trace_centred hN]; ring
  rw [hlast, h1]
  have hsum : |∑ k ∈ Ico (1 + 1) l, (l.choose k : ℝ) * ν ^ (l - k) * trace (centred G g ^ k)| ≤
      2 ^ l * (q * ν * τ ^ (l - 3)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Ico (1 + 1) l, |(l.choose k : ℝ) * ν ^ (l - k) * trace (centred G g ^ k)| ≤
        (l.choose k : ℝ) * (q * ν * τ ^ (l - 3)) := by
      intro k hk
      rw [mem_Ico] at hk
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg ν0 _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h2 := trace_pow_le hG hg hN hτ (k := k) (by omega)
      have h3 : ν ^ (l - k) ≤ ν * τ ^ (l - k - 1) := by
        rw [show l - k = (l - k - 1) + 1 by omega, pow_succ', Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ν0 hν _) ν0
      refine (mul_le_mul h3 h2 (abs_nonneg _) (mul_nonneg ν0 (pow_nonneg τ0 _))).trans_eq ?_
      rw [show l - 3 = (l - k - 1) + (k - 2) by omega, pow_add]
      ring
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hq ν0) (pow_nonneg τ0 _))
    have h4 : ∑ k ∈ Ico (1 + 1) l, l.choose k ≤ 2 ^ l := by
      rw [← Nat.sum_range_choose l]
      refine sum_le_sum_of_subset fun k hk => ?_
      rw [mem_Ico] at hk; rw [mem_range]; omega
    exact_mod_cast h4
  have htail : (l : ℝ) * ν ^ (l - 1) + ν ^ (l - 1) ≤ 2 ^ l * (ν ^ 3 * τ ^ (l - 4)) := by
    have h2 : (l : ℝ) + 1 ≤ 2 ^ l := by
      have : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
      exact_mod_cast this
    have h3 : ν ^ (l - 1) ≤ ν ^ 3 * τ ^ (l - 4) := by
      rw [show l - 1 = 3 + (l - 4) by omega, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ν0 hν _) (pow_nonneg ν0 _)
    have h5 := mul_le_mul h2 h3 (pow_nonneg ν0 _) (by positivity)
    linarith
  have a1 : |-((l : ℝ) * ν ^ (l - 1))| = l * ν ^ (l - 1) := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ν0 _))]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  rw [a1, abs_of_nonneg (pow_nonneg ν0 (l - 1))]
  have e : τ ^ (l - 3) = τ ^ (l - 4) * τ := by
    rw [show l - 3 = (l - 4) + 1 by omega, pow_succ]
  rw [e] at hsum
  have e2 : 2 ^ l * τ ^ (l - 4) * (q * ν * τ + ν ^ 3) =
      2 ^ l * (q * ν * (τ ^ (l - 4) * τ)) + 2 ^ l * (ν ^ 3 * τ ^ (l - 4)) := by ring
  rw [e2]
  linarith

/-- The series of `gammaStar` and the series of `pmTerm`. -/
lemma gamma_series (hG : IsRegular G g) (hg : 1 ≤ g) (hN : 2 ≤ N) {τ ν : ℝ} (hτ : opNorm (centred G g) ≤ τ)
    (hτ4 : τ ≤ 1 / 4) (hνdef : ν = ((N : ℝ) - 1)⁻¹) (hν : ν ≤ τ) (hq : 0 ≤ qq N g)
    (s1 : Summable fun l : ℕ => trace (Mstar G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ)))
    (s2 : Summable fun l : ℕ => (-1) ^ (l + 3) * trace (centred G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ))) :
    |(∑' l : ℕ, trace (Mstar G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ))) -
        ((∑' l : ℕ, (-1) ^ (l + 3) * trace (centred G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ))) -
          qq N g * ν / 2)| ≤ ν ^ 2 + 4 * (qq N g * ν * τ + ν ^ 3) := by
  have N0 : 0 < N := by omega
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have N1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have ν0 : 0 ≤ ν := by rw [hνdef]; exact (inv_pos.2 N1).le
  have τ0 : 0 ≤ τ := ν0.trans hν
  have hνN : ν * ((N : ℝ) - 1) = 1 := by rw [hνdef]; exact inv_mul_cancel₀ N1.ne'
  set q := qq N g with hqdef
  set R := centred G g with hR
  set E := q * ν * τ + ν ^ 3 with hE
  have E0 : 0 ≤ E := add_nonneg (mul_nonneg (mul_nonneg hq ν0) τ0) (pow_nonneg ν0 3)
  have hM : ∀ l : ℕ, trace (Mstar G g ^ l) = (-1) ^ l * trace ((R + ν • proj N) ^ l) := by
    intro l
    have e : Mstar G g = -(R + ν • proj N) := by
      rw [Mstar_eq hN, neg_add, neg_smul, ← hνdef]
    rw [e, neg_pow]
    have : (-1 : Matrix (Fin N) (Fin N) ℝ) ^ l = ((-1 : ℝ) ^ l) • 1 := by
      rw [show (-1 : Matrix (Fin N) (Fin N) ℝ) = (-1 : ℝ) • 1 by rw [neg_one_smul], smul_pow, one_pow]
    rw [this, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  set d : ℕ → ℝ := fun l => trace (Mstar G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ)) -
    (-1) ^ (l + 3) * trace (R ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ)) with hd
  have sd : Summable d := s1.sub s2
  have e0 : (∑' l : ℕ, trace (Mstar G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ))) -
      (∑' l : ℕ, (-1) ^ (l + 3) * trace (R ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ))) = ∑' l, d l :=
    (Summable.tsum_sub s1 s2).symm
  have h3 : d 0 = -(q * ν / 2) + ν ^ 2 / 3 := by
    have t3 : trace ((R + ν • proj N) ^ 3) = trace (R ^ 3) + 3 * ν * q - 2 * ν ^ 2 := by
      rw [trace_binom hG hg N0 ν (by omega : 1 ≤ 3)]
      have e : Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
      have c1 : Nat.choose 3 1 = 3 := rfl
      have c2 : Nat.choose 3 2 = 3 := rfl
      have tr2 : trace (R ^ 2) = q := by
        have h := sum_col_sq hG hg N0
        rw [pow_two, hqdef, ← h]
        refine sum_congr rfl fun u _ => ?_
        show (R * R) u u = _
        rw [Matrix.mul_apply]
        exact sum_congr rfl fun v _ => by rw [hR, centred_symm u v, sq]
      rw [← hR, e, sum_pair (by omega : (1 : ℕ) ≠ 2), pow_one, tr2, c1, c2, hR, trace_centred N0]
      have : ν ^ 3 * ((N : ℝ) - 1) = ν ^ 2 := by
        rw [pow_succ, mul_assoc, hνN, mul_one]
      rw [this]
      push_cast
      ring
    simp only [hd, zero_add]
    rw [hM, t3]
    push_cast
    ring
  have hl : ∀ m : ℕ, |d (m + 1)| ≤ 2 * E * (2 * τ) ^ m := by
    intro m
    have herr := trace_err hG hg N0 hτ ν0 hν hq (l := m + 4) (by omega) hνN
    rw [Nat.add_sub_cancel] at herr
    have e : d (m + 1) = (-1) ^ (m + 4) * (trace ((R + ν • proj N) ^ (m + 4)) - trace (R ^ (m + 4))) /
        (2 * ((m + 4 : ℕ) : ℝ)) := by
      simp only [hd]
      rw [show m + 1 + 3 = m + 4 by ring, hM]
      ring
    rw [e, abs_div, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * ((m + 4 : ℕ) : ℝ)), div_le_iff₀ (by positivity)]
    refine herr.trans ?_
    have e2 : (2 : ℝ) ^ (m + 4) * τ ^ m * E = 16 * E * (2 * τ) ^ m := by rw [mul_pow, pow_add]; ring
    rw [← hE, e2]
    have h8 : (8 : ℝ) ≤ 2 * ((m + 4 : ℕ) : ℝ) := by
      have : (4 : ℝ) ≤ ((m + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m + 4)
      linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * E * (2 * τ) ^ m by positivity)
    linarith
  have r1 : 2 * τ < 1 := by linarith
  have sg : Summable fun m : ℕ => 2 * E * (2 * τ) ^ m :=
    (summable_geometric_of_lt_one (by positivity) r1).mul_left _
  have stail : Summable fun m => d (m + 1) := (summable_nat_add_iff 1).2 sd
  have htail : |∑' m, d (m + 1)| ≤ 4 * E := by
    have h1 : ‖∑' m, d (m + 1)‖ ≤ ∑' m : ℕ, 2 * E * (2 * τ) ^ m :=
      tsum_of_norm_bounded sg.hasSum fun m => by rw [Real.norm_eq_abs]; exact hl m
    rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) r1] at h1
    refine h1.trans ?_
    have h4 : (1 - 2 * τ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * E by positivity)
    linarith
  have e1 : (∑' l : ℕ, trace (Mstar G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ))) -
      ((∑' l : ℕ, (-1) ^ (l + 3) * trace (R ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ))) - q * ν / 2) =
      ν ^ 2 / 3 + ∑' m, d (m + 1) := by
    have h6 := sd.tsum_eq_zero_add
    rw [h3] at h6
    linear_combination e0 + h6
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ν ^ 2 / 3)]
  have : 0 ≤ ν ^ 2 := sq_nonneg _
  linarith

end Traces

end

end DenseHost.Templates
