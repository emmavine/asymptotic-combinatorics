module

public import MixedDegree.Blocks.Second
public import MixedDegree.FirstMoment
public import MixedDegree.Hypotheses

@[expose] public section

/-!
# Lemma M holds: the second moment of the blocks with mixed degrees
-/

namespace MixedDegree.Blocks

open Finset Equiv Filter Topology BoundedDegree BoundedDegree.Small
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

variable {N k t M : ℕ} {m : Fin t → ℕ}

/-! ## The pairs of lists -/

lemma card_Pset_one {m : ℕ} (a : Fin m → ℕ)
    (e : (Σ _ι : Fin 1, Fin m) ≃ Fin m) (h0 : Jb (m := fun _ => m) e 0 = univ) :
    (Pset (m := fun _ => m) e N a).card = ∑ H ∈ regs N (∑ i, a i), (Tn a univ H) ^ 2 := by
  have mem : ∀ p ∈ Pset (m := fun _ => m) e N a, p.1 ∈ lists N a univ ∧ p.2 ∈ lists N a univ ∧
      unionG univ p.1 = unionG univ p.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨x, y⟩ := mem_product.1 h1
    have := h2 0
    rw [h0] at this
    exact ⟨x, y, this⟩
  rw [card_eq_sum_card_fiberwise (f := fun p => unionG univ p.1) (t := regs N (∑ i, a i)) (fun p hp =>
    unionG_mem_regs (mem p hp).1)]
  refine sum_congr rfl fun H _ => ?_
  have : (Pset (m := fun _ => m) e N a).filter (fun p => unionG univ p.1 = H)
      = decs a univ H ×ˢ decs a univ H := by
    ext ⟨F, G⟩
    rw [mem_filter, mem_product]
    unfold decs
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨hp, hH⟩
      obtain ⟨x, y, z⟩ := mem _ hp
      exact ⟨⟨x, hH⟩, y, z.symm.trans hH⟩
    · rintro ⟨⟨x, hF⟩, y, hG⟩
      refine ⟨mem_filter.2 ⟨mem_product.2 ⟨x, y⟩, fun ι => ?_⟩, hF⟩
      rw [Subsingleton.elim ι 0, h0]
      exact hF.trans hG.symm
  rw [this, card_product, pow_two]
  rfl

lemma card_Pset_two {m' : Fin 2 → ℕ} (e : (Σ ι, Fin (m' ι)) ≃ Fin M) (d : Fin M → ℕ) (J1 J2 : Finset (Fin M))
    (hJ0 : Jb e 0 = J1) (hJ1 : Jb e 1 = J2) (cover : ∀ i, i ∈ J1 ∨ i ∈ J2) (excl : ∀ i, i ∈ J1 → i ∉ J2) :
    (Pset e N d).card = ∑ F ∈ lists N d univ, Tn d J1 (unionG J1 F) * Tn d J2 (unionG J2 F) := by
  have mem : ∀ p ∈ Pset e N d, p.1 ∈ lists N d univ ∧ p.2 ∈ lists N d univ ∧
      unionG J1 p.1 = unionG J1 p.2 ∧ unionG J2 p.1 = unionG J2 p.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨a, b⟩ := mem_product.1 h1
    have z := h2 0
    have o := h2 1
    rw [hJ0] at z
    rw [hJ1] at o
    exact ⟨a, b, z, o⟩
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := lists N d univ) (fun p hp => (mem p hp).1)]
  refine sum_congr rfl fun F hF => ?_
  have hF' := mem_lists.1 hF
  -- the two unions are disjoint
  have dis : Disjoint (unionG J1 F) (unionG J2 F) := by
    unfold unionG
    rw [Finset.disjoint_sup_left]
    intro i hi
    rw [Finset.disjoint_sup_right]
    intro j hj
    exact hF'.2.2 i (mem_univ _) j (mem_univ _) (fun h => excl i hi (h ▸ hj))
  have le_union : ∀ (J : Finset (Fin M)) (G : Fin M → SimpleGraph (Fin N)), ∀ i ∈ J, G i ≤ unionG J G :=
    fun J G i hi => Finset.le_sup (f := G) hi
  have un_restr : ∀ (J : Finset (Fin M)) (G : Fin M → SimpleGraph (Fin N)),
      unionG J (restr J G) = unionG J G := by
    intro J G
    unfold unionG
    exact Finset.sup_congr rfl fun i hi => by simp [restr, hi]
  unfold Tn
  rw [← card_product]
  refine card_bij (fun p _ => (restr J1 p.2, restr J2 p.2)) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun x hx => ?_)
  · obtain ⟨hp1, hpF⟩ := mem_filter.1 hp
    obtain ⟨-, b, z, o⟩ := mem p hp1
    rw [mem_product]
    unfold decs
    rw [mem_filter, mem_filter, un_restr, un_restr, ← hpF]
    exact ⟨⟨restr_mem_lists b (subset_univ _), z.symm⟩, restr_mem_lists b (subset_univ _), o.symm⟩
  · obtain ⟨-, hpF⟩ := mem_filter.1 hp
    obtain ⟨-, hqF⟩ := mem_filter.1 hq
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext (hpF.trans hqF.symm) (funext fun i => ?_)
    rcases cover i with hi | hi
    · have := congrFun h1 i
      simpa [restr, hi] using this
    · have := congrFun h2 i
      simpa [restr, hi] using this
  · obtain ⟨G1, G2⟩ := x
    obtain ⟨x1, x2⟩ := mem_product.1 hx
    unfold decs at x1 x2
    obtain ⟨l1, u1⟩ := mem_filter.1 x1
    obtain ⟨l2, u2⟩ := mem_filter.1 x2
    have L1 := mem_lists.1 l1
    have L2 := mem_lists.1 l2
    set G : Fin M → SimpleGraph (Fin N) := fun i => if i ∈ J1 then G1 i else G2 i with hG
    have g1 : ∀ i ∈ J1, G i = G1 i := fun i hi => by rw [hG]; exact if_pos hi
    have g2 : ∀ i ∈ J2, G i = G2 i := fun i hi => by rw [hG]; exact if_neg (fun h => excl i h hi)
    have G1le : ∀ i ∈ J1, G1 i ≤ unionG J1 F := fun i hi => u1 ▸ le_union J1 G1 i hi
    have G2le : ∀ i ∈ J2, G2 i ≤ unionG J2 F := fun i hi => u2 ▸ le_union J2 G2 i hi
    have Gmem : G ∈ lists N d univ := by
      refine mem_lists.2 ⟨fun i _ => ?_, fun i hi => absurd (mem_univ i) hi, fun i _ j _ hij => ?_⟩
      · rcases cover i with hi | hi
        · rw [g1 i hi]; exact L1.1 i hi
        · rw [g2 i hi]; exact L2.1 i hi
      · rcases cover i with hi | hi <;> rcases cover j with hj | hj
        · rw [g1 i hi, g1 j hj]; exact L1.2.2 i hi j hj hij
        · rw [g1 i hi, g2 j hj]; exact dis.mono (G1le i hi) (G2le j hj)
        · rw [g2 i hi, g1 j hj]; exact dis.symm.mono (G2le i hi) (G1le j hj)
        · rw [g2 i hi, g2 j hj]; exact L2.2.2 i hi j hj hij
    have r1 : restr J1 G = G1 := by
      funext i
      unfold restr
      split_ifs with hi
      · exact g1 i hi
      · exact (L1.2.1 i hi).symm
    have r2 : restr J2 G = G2 := by
      funext i
      unfold restr
      split_ifs with hi
      · exact g2 i hi
      · exact (L2.2.1 i hi).symm
    have U1 : unionG J1 G = unionG J1 F := by rw [← un_restr, r1]; exact u1
    have U2 : unionG J2 G = unionG J2 F := by rw [← un_restr, r2]; exact u2
    refine ⟨(F, G), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hF, Gmem⟩, fun ι => ?_⟩, rfl⟩,
      Prod.ext r1 r2⟩
    have two : ∀ ι : Fin 2, ι = 0 ∨ ι = 1 := by decide
    rcases two ι with rfl | rfl
    · rw [hJ0]; exact U1.symm
    · rw [hJ1]; exact U2.symm

/-! ## Logarithms of the main terms -/

/-- `Δ = (s² - 2k + 1)/4 - A - (k-1)²/2 log (1 - 1/(s-1))`. -/
def Dlt {k : ℕ} (b : Fin k → ℕ) : ℝ :=
  (((∑ i, b i : ℕ) : ℝ) ^ 2 - 2 * k + 1) / 4 - A0 b
    - ((k : ℝ) - 1) ^ 2 / 2 * Real.log (1 - 1 / (((∑ i, b i : ℕ) : ℝ) - 1))

lemma Dlt_le {b : Fin k → ℕ} (hb : ∀ i, 0 < b i) (hs : 3 ≤ ∑ i, b i) :
    Dlt b ≤ 1 / (((∑ i, b i : ℕ) : ℝ) - 1) := by
  have s3 : (3 : ℝ) ≤ ((∑ i, b i : ℕ) : ℝ) := by exact_mod_cast hs
  have ks : (k : ℝ) ≤ ((∑ i, b i : ℕ) : ℝ) := by exact_mod_cast card_le_size hb
  have k1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast m_pos (b := b) (by omega)
  unfold Dlt A0
  set s : ℝ := ((∑ i, b i : ℕ) : ℝ)
  set m := s - 1 with hm
  set n := (k : ℝ) - 1 with hn
  have m2 : 2 ≤ m := by linarith
  have n0 : 0 ≤ n := by linarith
  have nm : n ≤ m := by linarith
  have sm : s = m + 1 := by rw [hm]; ring
  have kn : (k : ℝ) = n + 1 := by rw [hn]; ring
  have m0 : (0 : ℝ) < m := by linarith
  set x : ℝ := 1 / m with hx
  have x0 : 0 ≤ x := by positivity
  have xh : x ≤ 1 / 2 := one_div_le_one_div_of_le two_pos m2
  have h3 : |Real.log (1 - x) + x + x ^ 2 / 2| ≤ 2 * x ^ 3 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg x0]; linarith) 2
    rw [abs_of_nonneg x0] at h
    have e2 : ∑ i ∈ range 2, x ^ (i + 1) / ((i : ℝ) + 1) = x + x ^ 2 / 2 := by
      rw [sum_range_succ, sum_range_one]; norm_num
    rw [e2] at h
    have e3 : Real.log (1 - x) + x + x ^ 2 / 2 = x + x ^ 2 / 2 + Real.log (1 - x) := by ring
    rw [e3]
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ x ^ 3 * (1 - 2 * x) := mul_nonneg (pow_nonneg x0 3) (by linarith)
    have e5 : x ^ (2 + 1) = x ^ 3 := by norm_num
    rw [e5]
    nlinarith [this]
  have e : (s ^ 2 - 2 * k + 1) / 4 - ((s - k) ^ 2 / (2 * (s - 1)) + (s ^ 2 - 2 * s + k) ^ 2 / (4 * (s - 1) ^ 2))
        - n ^ 2 / 2 * Real.log (1 - x)
      = n ^ 2 / 2 * (-(Real.log (1 - x) + x + x ^ 2 / 2)) := by
    have m1 : m ≠ 0 := m0.ne'
    rw [hx, sm, kn]
    have e1 : m + 1 - 1 = m := by ring
    rw [e1]
    field_simp
    ring
  rw [e]
  have h4 : -(Real.log (1 - x) + x + x ^ 2 / 2) ≤ 2 * x ^ 3 := by linarith [(abs_le.1 h3).1]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have h5 : n ^ 2 / 2 * (2 * x ^ 3) = n ^ 2 / m ^ 2 * (1 / m) := by rw [hx]; field_simp
  rw [h5]
  have h6 : n ^ 2 / m ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ n0 nm 2
  exact (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq (one_mul _)

lemma log_Kf {b : Fin k → ℕ} (hb : ∀ i, 0 < b i) (hs : 3 ≤ ∑ i, b i) (hN : 0 < N) :
    Real.log (Cm N b)
      = (∑ i, b i : ℕ) * N / 2 * (Real.log N - 1 - Real.log (∑ i, b i : ℕ))
        + N * (∑ i, (b i : ℝ) * Real.log (b i))
        + N * Real.log (∑ i, b i)! + (2 * k - 1) / 2 * Real.log 2
        - ((k : ℝ) - 1) ^ 2 / 2 * Real.log (1 - 1 / (((∑ i, b i : ℕ) : ℝ) - 1)) := by
  have hk : 0 < k := m_pos (b := b) (by omega)
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have s3 : (3 : ℝ) ≤ ((∑ i, b i : ℕ) : ℝ) := by exact_mod_cast hs
  have sR : (0 : ℝ) < ((∑ i, b i : ℕ) : ℝ) := by linarith
  have F0 : (0 : ℝ) < (∑ i, b i)! := by exact_mod_cast Nat.factorial_pos _
  have a0 : ∀ i, (0 : ℝ) < b i := fun i => by exact_mod_cast hb i
  have A0' : 0 < Aa b := prod_pos fun i _ => pow_pos (a0 i) _
  have h1 : 0 < Real.sqrt (N / (∑ i, b i : ℕ)) := Real.sqrt_pos.2 (div_pos NR sR)
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h3 : 0 < Real.sqrt (2 / (∑ i, b i : ℕ)) := Real.sqrt_pos.2 (div_pos two_pos sR)
  have h4 : 0 < Real.sqrt (hh (∑ i, b i)) := Real.sqrt_pos.2 (hh_pos hs)
  have h5 : 0 < Real.sqrt (2 * Real.pi / N) := Real.sqrt_pos.2 (div_pos (by positivity) NR)
  have d0 := det_Tb_pos hb hk hs
  have lA : Real.log (Aa b) = ∑ i, (b i : ℝ) * Real.log (b i) := by
    unfold Aa
    rw [Real.log_prod fun i _ => (pow_pos (a0 i) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have lK : Real.log (Kf N b) = (k * k + (∑ i, b i) * N : ℕ) * (Real.log (N / (∑ i, b i : ℕ)) / 2)
      - (k * k : ℕ) * (Real.log (2 * Real.pi) / 2) + N * (∑ i, (b i : ℝ) * Real.log (b i))
      + N * Real.log (∑ i, b i)! - (N : ℝ) * (∑ i, b i : ℕ) / 2 := by
    unfold Kf
    rw [Real.log_mul (mul_pos (mul_pos (div_pos (pow_pos h1 _) (pow_pos h2 _)) (pow_pos A0' _)) (pow_pos F0 _)).ne'
        (Real.exp_ne_zero _),
      Real.log_mul (mul_pos (div_pos (pow_pos h1 _) (pow_pos h2 _)) (pow_pos A0' _)).ne' (pow_pos F0 _).ne',
      Real.log_mul (div_pos (pow_pos h1 _) (pow_pos h2 _)).ne' (pow_pos A0' _).ne',
      Real.log_div (pow_pos h1 _).ne' (pow_pos h2 _).ne', Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      lA, Real.log_sqrt (div_pos NR sR).le, Real.log_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.log_exp]
    ring
  have lG : Real.log (Gb N b) = -((2 * k - 1 : ℕ) * (Real.log (2 / (∑ i, b i : ℕ)) / 2)
        + ((k - 1) * (k - 1) : ℕ) * (Real.log (hh (∑ i, b i)) / 2))
      + (k * k : ℕ) * (Real.log (2 * Real.pi / N) / 2) := by
    unfold Gb
    rw [Real.log_mul (inv_ne_zero d0.ne') (pow_pos h5 _).ne', Real.log_inv, Real.log_pow,
      Real.log_sqrt (div_pos (by positivity) NR).le, det_Tb hb hk (by omega),
      Real.log_mul (pow_pos h3 _).ne' (pow_pos h4 _).ne', Real.log_pow, Real.log_pow,
      Real.log_sqrt (div_pos two_pos sR).le, Real.log_sqrt (hh_pos hs).le]
  have hhv : Real.log (hh (∑ i, b i))
      = -Real.log (∑ i, b i : ℕ) + Real.log (1 - 1 / (((∑ i, b i : ℕ) : ℝ) - 1)) := by
    have s1 : ((∑ i, b i : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    have e : hh (∑ i, b i) = (((∑ i, b i : ℕ) : ℝ))⁻¹ * (1 - 1 / (((∑ i, b i : ℕ) : ℝ) - 1)) := by
      unfold hh
      have := sR.ne'
      field_simp
      ring
    have p : 0 < 1 - 1 / (((∑ i, b i : ℕ) : ℝ) - 1) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [e, Real.log_mul (inv_ne_zero sR.ne') p.ne', Real.log_inv]
  have lp : Real.log (2 ^ (2 * (k - 1) + 1) : ℝ) = (2 * k - 1) * Real.log 2 := by
    rw [Real.log_pow, show 2 * (k - 1) + 1 = 2 * k - 1 by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  have Gp := Gb_pos (N := N) hb hs hN
  unfold Cm
  rw [Real.log_mul (Kf_pos hb (by omega) hN).ne' (mul_pos (pow_pos two_pos _) Gp).ne',
    Real.log_mul (pow_pos two_pos _).ne' Gp.ne', lK, lG, lp, hhv,
    Real.log_div NR.ne' sR.ne', Real.log_div two_ne_zero sR.ne',
    Real.log_div (by positivity : (2 * Real.pi : ℝ) ≠ 0) NR.ne']
  have c1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : (((k - 1) * (k - 1) : ℕ) : ℝ) = ((k : ℝ) - 1) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [c1, c2]
  push_cast
  ring

lemma log_phi {r : ℕ} (d : Fin r → ℕ) (J : Finset (Fin r)) {b : Fin k → ℕ} (hk : 0 < k)
    (f : Fin k ↪ Fin r) (hJ : univ.map f = J) (hf : ∀ i, d (f i) = b i) (N : ℕ) :
    0 < phiJ N d J ∧
    Real.log (phiJ N d J)
      = ((k : ℝ) - 1) * (Real.log 2 / 2 + 1 / 4)
        + N * Real.log (∑ i, b i)! - N * (∑ i, b i : ℕ) / 2 * Real.log (∑ i, b i : ℕ)
        - N * (∑ i, Real.log (b i)!) + N * (∑ i, (b i : ℝ) * Real.log (b i)) / 2 := by
  refine ⟨phiJ_pos _ _ _, ?_⟩
  have e : sdeg d J = ∑ i, b i := by
    unfold sdeg
    rw [← hJ, sum_map]
    exact sum_congr rfl fun i _ => hf i
  have p : ∏ i ∈ J, W N (d i) = ∏ i, W N (b i) := by
    rw [← hJ, prod_map]
    exact prod_congr rfl fun i _ => by rw [hf i]
  have c : J.card = k := by rw [← hJ, card_map, card_univ, Fintype.card_fin]
  have pp : 0 < ∏ i, W N (b i) := prod_pos fun i _ => W_pos _ _
  unfold phiJ
  rw [e, p, c, Real.log_div (mul_pos (pow_pos cc_pos _) (W_pos _ _)).ne' pp.ne',
    Real.log_mul (pow_pos cc_pos _).ne' (W_pos _ _).ne', Real.log_pow, log_cc, log_W,
    Real.log_prod fun i _ => (W_pos _ _).ne', Nat.cast_sub hk, Nat.cast_one]
  have q : ∑ i, Real.log (W N (b i))
      = N * (∑ i, Real.log (b i)!) - N * (∑ i, (b i : ℝ) * Real.log (b i)) / 2 := by
    rw [mul_sum, mul_sum, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [log_W]; ring
  rw [q]
  ring

/-! ## The second moments -/

/-- A lower bound for the number of lists. -/
lemma log_lists_ge {m N : ℕ} {a : Fin m → ℕ} (hm : 1 ≤ m) (ha : ∀ i, 0 < a i) (heven : ∀ i, Even (N * a i))
    (hbig : 168 * (∑ i, a i) ^ 2 ≤ N) (hN : 0 < N) :
    0 < (lists N a univ).card ∧
      (m : ℝ) * (Real.log 2 / 2) + (N : ℝ) * (∑ i, a i : ℕ) / 2 * (Real.log N - 1)
        + (N : ℝ) * (∑ i, (a i : ℝ) * Real.log (a i)) / 2 - N * (∑ i, Real.log (a i)!)
        - ((((∑ i, a i : ℕ) : ℝ) - m) / 2 + (((∑ i, a i : ℕ) : ℝ) ^ 2 - 2 * (∑ i, a i : ℕ) + m) / 4)
        - (m / N + 100 * ((∑ i, a i : ℕ) : ℝ) ^ 4 / N)
      ≤ Real.log (lists N a univ).card := by
  obtain ⟨hpos, h⟩ := log_lists (N := N) (a := a) ha hm heven hbig
  refine ⟨hpos, ?_⟩
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have sm : (∑ i : Fin m, (a i : ℝ)) = ((∑ i, a i : ℕ) : ℝ) := by rw [Nat.cast_sum]
  have T : Tsum N a = (((∑ i, a i : ℕ) : ℝ) - m) / 2
      + (1 - 1 / N) * (((∑ i, a i : ℕ) : ℝ) ^ 2 - 2 * (∑ i, a i : ℕ) + m) / 4 := by
    unfold Tsum
    rw [sm]
  have ms : (m : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast card_le_size ha
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have s1 : (1 : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := m1.trans ms
  have mc : ∀ i : Fin m, Real.log 2 / 2 + ((N * a i : ℕ) : ℝ) / 2 * (Real.log (N * a i : ℕ) - 1) - 1 / N
      ≤ Real.log (mcount (N * a i)) := by
    intro i
    have q := (abs_le.1 (log_mcount (Nat.mul_pos hN (ha i)) (heven i))).1
    have : (1 : ℝ) / (N * a i : ℕ) ≤ 1 / N :=
      one_div_le_one_div_of_le NR (by exact_mod_cast Nat.le_mul_of_pos_right N (ha i))
    linarith
  have mcs := sum_le_sum (s := univ) fun i _ => mc i
  have lhs : ∑ i : Fin m, (Real.log 2 / 2 + ((N * a i : ℕ) : ℝ) / 2 * (Real.log (N * a i : ℕ) - 1) - 1 / N)
      = (m : ℝ) * (Real.log 2 / 2) + (N : ℝ) * (∑ i, a i : ℕ) / 2 * (Real.log N - 1)
        + (N : ℝ) * (∑ i, (a i : ℝ) * Real.log (a i)) / 2 - m / N := by
    have one : ∀ i : Fin m, Real.log 2 / 2 + ((N * a i : ℕ) : ℝ) / 2 * (Real.log (N * a i : ℕ) - 1) - 1 / N
        = (Real.log 2 / 2 - 1 / N) + (N : ℝ) / 2 * (Real.log N - 1) * (a i : ℝ)
          + (N : ℝ) / 2 * ((a i : ℝ) * Real.log (a i)) := by
      intro i
      have ai : (a i : ℝ) ≠ 0 := by exact_mod_cast (ha i).ne'
      rw [Nat.cast_mul, Real.log_mul NR.ne' ai]
      ring
    rw [sum_congr rfl fun i _ => one i, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← mul_sum, sm]
    ring
  rw [lhs] at mcs
  set s : ℝ := ((∑ i, a i : ℕ) : ℝ) with hs
  have q0 : 0 ≤ s ^ 2 - 2 * s + m := by nlinarith [sq_nonneg (s - 1)]
  have N1 : (1 : ℝ) / N ≤ 1 := by
    rw [div_le_one NR]; exact_mod_cast hN
  have N0 : (0 : ℝ) ≤ 1 / N := by positivity
  have Tle : Tsum N a ≤ (s - m) / 2 + (s ^ 2 - 2 * s + m) / 4 := by
    rw [T]
    have := mul_le_of_le_one_left q0 (show 1 - 1 / (N : ℝ) ≤ 1 by linarith)
    linarith
  have T0 : 0 ≤ Tsum N a := by
    rw [T]
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - 1 / N by linarith) q0
    linarith
  have Ts : Tsum N a ≤ s ^ 2 := by
    refine Tle.trans ?_
    have : s ≤ s ^ 2 := le_self_pow₀ s1 two_ne_zero
    linarith
  have err : 100 * s ^ 2 / N * Tsum N a ≤ 100 * s ^ 4 / N := by
    have := mul_le_mul_of_nonneg_left Ts (show 0 ≤ 100 * s ^ 2 / N by positivity)
    exact this.trans_eq (by ring)
  have low := (abs_le.1 (h.trans err)).1
  linarith

/-- Errors which are negligible. -/
lemma eventually_errors (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 3 ≤ bN N ∧ ∀ m s : ℕ, m ≤ s → (s : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) →
      168 * s ^ 2 ≤ N ∧ ∀ s₁ s₂ : ℕ, bN N ≤ s₁ → bN N ≤ s₂ →
        Real.log (1 + ε / 2) + 1 / ((s₁ : ℝ) - 1) + 1 / ((s₂ : ℝ) - 1) + (m / N + 100 * (s : ℝ) ^ 4 / N)
          ≤ Real.log (1 + ε) := by
  set g : ℝ := Real.log (1 + ε) - Real.log (1 + ε / 2) with hg
  have g0 : 0 < g := by
    rw [hg, sub_pos]
    exact Real.log_lt_log (by linarith) (by linarith)
  have ha : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 200)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ha.eventually (eventually_ge_atTop (max (4 : ℝ) (4 / g + 2))),
    MixedDegree.eventually_small (g / 4) (by positivity)] with N haN ⟨h4, hsm⟩
  have a4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := le_trans (le_max_left _ _) haN
  have ag : 4 / g + 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := le_trans (le_max_right _ _) haN
  have blo : (N : ℝ) ^ ((1 : ℝ) / 200) - 1 < (bN N : ℝ) := by
    have h : (N : ℝ) ^ ((1 : ℝ) / 200) < (bN N : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have b3 : 3 ≤ bN N := Nat.le_floor (show ((3 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) by
    push_cast; linarith)
  have NR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨by omega, b3, fun m s hms hs => ?_⟩
  obtain ⟨h168, herr⟩ := hsm s hs
  refine ⟨h168, fun s₁ s₂ h1 h2 => ?_⟩
  have part : ∀ x : ℕ, bN N ≤ x → 1 / ((x : ℝ) - 1) ≤ g / 4 := by
    intro x hx
    have : (bN N : ℝ) ≤ x := by exact_mod_cast hx
    have d : 4 / g ≤ (x : ℝ) - 1 := by linarith
    have p : 0 < 4 / g := by positivity
    refine (one_div_le_one_div_of_le p d).trans_eq ?_
    rw [one_div_div]
  have mm : (m : ℝ) / N ≤ 100 * (s : ℝ) ^ 4 / N := by
    refine div_le_div_of_nonneg_right ?_ NR.le
    have h5 : s ≤ 100 * s ^ 4 :=
      (Nat.le_self_pow (by norm_num) s).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    exact_mod_cast hms.trans h5
  have p1 := part s₁ h1
  have p2 := part s₂ h2
  linarith

/-- The family with two blocks. -/
def two {m₁ m₂ : ℕ} (a₁ : Fin m₁ → ℕ) (a₂ : Fin m₂ → ℕ) : (ι : Fin 2) → Fin (![m₁, m₂] ι) → ℕ
  | 0 => a₁
  | 1 => a₂

def e2 (m₁ m₂ : ℕ) : (Σ ι : Fin 2, Fin (![m₁, m₂] ι)) ≃ Fin (m₁ + m₂) :=
  finSigmaFinEquiv.trans (finCongr (by rw [Fin.sum_univ_two]; rfl))

lemma e2_zero {m₁ m₂ : ℕ} (i : Fin m₁) : e2 m₁ m₂ ⟨0, i⟩ = Fin.castAdd m₂ i := by
  refine Fin.ext ?_
  simp [e2, finSigmaFinEquiv_apply]

lemma e2_one {m₁ m₂ : ℕ} (i : Fin m₂) : e2 m₁ m₂ ⟨1, i⟩ = Fin.natAdd m₁ i := by
  refine Fin.ext ?_
  simp [e2, finSigmaFinEquiv_apply]

set_option maxHeartbeats 1000000 in
/-- **Lemma M, one list.** -/
theorem moment_one (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) → (∀ i, Even (N * a i)) → bN N ≤ ∑ i, a i →
      ((∑ i, a i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) →
        avg (regs N (∑ i, a i)) (fun H => fJ a univ H ^ 2) ≤ 1 + ε := by
  filter_upwards [main_sum (ε / 2) (by positivity), eventually_errors ε hε] with N hmain ⟨hN0, b3, herr⟩
  intro m a ha heven hb hsize
  obtain ⟨e, he⟩ : ∃ e : (Σ _ι : Fin 1, Fin m) ≃ Fin m, ∀ x, e x = x.2 :=
    ⟨⟨fun x => x.2, fun i => ⟨0, i⟩, fun ⟨ι, i⟩ => by rw [Subsingleton.elim ι 0], fun _ => rfl⟩, fun _ => rfl⟩
  have J0 : Jb (m := fun _ => m) e 0 = univ := by
    refine eq_univ_of_forall fun i => mem_image.2 ⟨i, mem_univ _, he _⟩
  have tzv : tz (m := fun _ : Fin 1 => m) (fun _ => a) = ∑ i, a i := Fin.sum_univ_one _
  obtain ⟨s3', sum1⟩ := hmain 1 (fun _ => m) (fun _ => a) (fun _ => ha) (fun _ => heven) (fun _ => hb)
    (by rw [tzv]; exact hsize) le_rfl one_le_two
  have s3 : 3 ≤ ∑ i, a i := s3' 0
  have k0 : 0 < m := m_pos (b := a) (by omega)
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have sR : (3 : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast s3
  have s0 : (0 : ℝ) < ((∑ i, a i : ℕ) : ℝ) := by linarith
  have eps1 : (0 : ℝ) < 1 + ε := by linarith
  have eps2 : (0 : ℝ) < 1 + ε / 2 := by linarith
  have F0 : (0 : ℝ) < ∏ i, ((a i)! : ℝ) ^ N := prod_pos fun i _ => pow_pos (by exact_mod_cast Nat.factorial_pos _) _
  have lF : Real.log (∏ i, ((a i)! : ℝ) ^ N) = N * ∑ i, Real.log (a i)! := by
    rw [Real.log_prod fun i _ => (pow_pos (show (0 : ℝ) < (a i)! by exact_mod_cast Nat.factorial_pos _) _).ne',
      mul_sum]
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have Cm0 := Cm_pos ha s3 hN0
  have lC := log_Kf ha s3 hN0
  have Dle := Dlt_le ha s3
  set L := (regs N (∑ i, a i)).card with hL
  set P := (Pset (m := fun _ => m) e N a).card with hP
  set ph := phiJ N a univ with hph
  have val : avg (regs N (∑ i, a i)) (fun H => fJ a univ H ^ 2) = P / ph ^ 2 / L := by
    unfold avg fJ
    rw [hP, card_Pset_one a e J0, Nat.cast_sum]
    congr 1
    rw [sum_div]
    exact sum_congr rfl fun H _ => by beta_reduce; rw [← hph, div_pow, Nat.cast_pow]
  rw [val]
  rcases Nat.eq_zero_or_pos P with hP0 | hP0
  · rw [hP0, Nat.cast_zero, zero_div, zero_div]; exact eps1.le
  have PR : (0 : ℝ) < P := by exact_mod_cast hP0
  have eN : Even (N * ∑ i, a i) := by
    rw [mul_sum]; exact even_sum _ fun i _ => heven i
  obtain ⟨hbig, hlast⟩ := herr 1 (∑ i, a i) (by omega) hsize
  obtain ⟨Lpos, lL⟩ := log_lists_ge (m := 1) (a := cst 1 (∑ i, a i)) le_rfl (fun _ => by change 0 < ∑ i, a i; omega)
    (fun _ => eN) (by
      have e1 : ∑ _i : Fin 1, (∑ i, a i) = ∑ i, a i := Fin.sum_univ_one _
      change 168 * (∑ _i : Fin 1, (∑ i, a i)) ^ 2 ≤ N
      rw [e1]; exact hbig) hN0
  have e1 : ∑ i : Fin 1, cst 1 (∑ i, a i) i = ∑ i, a i := Fin.sum_univ_one _
  have e2' : ∑ i : Fin 1, (cst 1 (∑ i, a i) i : ℝ) * Real.log (cst 1 (∑ i, a i) i)
      = ((∑ i, a i : ℕ) : ℝ) * Real.log (∑ i, a i : ℕ) := Fin.sum_univ_one _
  have e3 : ∑ i : Fin 1, Real.log (cst 1 (∑ i, a i) i)! = Real.log (∑ i, a i)! := Fin.sum_univ_one _
  rw [e1, e2', e3, ← card_regs_eq, ← hL] at lL
  rw [← card_regs_eq, ← hL] at Lpos
  have LR : (0 : ℝ) < L := by exact_mod_cast Lpos
  obtain ⟨ph0, lph⟩ := log_phi a univ (b := a) k0 (Function.Embedding.refl _) (by simp) (fun _ => rfl) N
  rw [← hph] at ph0 lph
  have cnt : (P : ℝ) * ((∏ i, ((a i)! : ℝ) ^ N) * ∏ i, ((a i)! : ℝ) ^ N)
      ≤ (1 + ε / 2) * Real.exp (-A0 a) * Cm N a := by
    have h := sum_simpleB (m := fun _ => m) (a := fun _ => a) e (d := a) (fun x => by rw [he]) (N := N)
    have h' : ∑ π : Fam (m := fun _ : Fin 1 => m) N (fun _ => a), ((simpleB π).card : ℝ)
        = (P : ℝ) * ((∏ i, ((a i)! : ℝ) ^ N) * ∏ i, ((a i)! : ℝ) ^ N) := by
      rw [← Nat.cast_sum, h]; push_cast; rfl
    have A1 : Asum (m := fun _ : Fin 1 => m) (fun _ => a) = A0 a := by
      rw [Asum_eq (m := fun _ : Fin 1 => m) (fun _ => ha) (fun _ => by
        change 2 ≤ ∑ i, a i
        omega)]
      simp
    rw [← h', ← A1]
    refine sum1.trans_eq ?_
    rw [Fin.prod_univ_one]
  have lcnt := Real.log_le_log (mul_pos PR (mul_pos F0 F0)) cnt
  rw [Real.log_mul PR.ne' (mul_pos F0 F0).ne', Real.log_mul F0.ne' F0.ne', lF,
    Real.log_mul (mul_pos eps2 (Real.exp_pos _)).ne' Cm0.ne', Real.log_mul eps2.ne' (Real.exp_ne_zero _),
    Real.log_exp, lC] at lcnt
  have goal : Real.log (P / ph ^ 2 / L) ≤ Real.log (1 + ε) := by
    rw [Real.log_div (div_pos PR (pow_pos ph0 2)).ne' LR.ne', Real.log_div PR.ne' (pow_pos ph0 2).ne',
      Real.log_pow, lph]
    have last := hlast (∑ i, a i) (∑ i, a i) hb hb
    have inv0 : (0 : ℝ) ≤ 1 / (((∑ i, a i : ℕ) : ℝ) - 1) := one_div_nonneg.2 (by linarith)
    have id : Dlt a = (((∑ i, a i : ℕ) : ℝ) ^ 2 - 2 * m + 1) / 4 - A0 a
        - ((m : ℝ) - 1) ^ 2 / 2 * Real.log (1 - 1 / (((∑ i, a i : ℕ) : ℝ) - 1)) := rfl
    have key : Real.log P - 2 * (((m : ℝ) - 1) * (Real.log 2 / 2 + 1 / 4)
            + N * Real.log (∑ i, a i)! - N * (∑ i, a i : ℕ) / 2 * Real.log (∑ i, a i : ℕ)
            - N * (∑ i, Real.log (a i)!) + N * (∑ i, (a i : ℝ) * Real.log (a i)) / 2) - Real.log L
        ≤ Real.log (1 + ε / 2) + Dlt a + (((1 : ℕ) : ℝ) / N + 100 * ((∑ i, a i : ℕ) : ℝ) ^ 4 / N) := by
      rw [id]
      linear_combination lcnt + lL
    refine (le_of_eq (by push_cast; ring)).trans (key.trans ?_)
    linarith
  exact (Real.log_le_log_iff (div_pos (div_pos PR (pow_pos ph0 2)) LR) eps1).1 goal

set_option maxHeartbeats 1000000 in
/-- **Lemma M, two lists (XI.7).** -/
theorem moment_two (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (m₁ m₂ : ℕ) (a₁ : Fin m₁ → ℕ) (a₂ : Fin m₂ → ℕ), (∀ i, 0 < a₁ i) → (∀ i, 0 < a₂ i) →
      (∀ i, Even (N * a₁ i)) → (∀ i, Even (N * a₂ i)) → bN N ≤ ∑ i, a₁ i → bN N ≤ ∑ i, a₂ i →
      ((∑ i, a₁ i + ∑ i, a₂ i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) →
        avg (lists N (Fin.append a₁ a₂) univ) (fun F =>
          fJ (Fin.append a₁ a₂) (univ.map (Fin.castAddEmb m₂)) (unionG (univ.map (Fin.castAddEmb m₂)) F) *
          fJ (Fin.append a₁ a₂) (univ.map (Fin.natAddEmb m₁)) (unionG (univ.map (Fin.natAddEmb m₁)) F))
          ≤ 1 + ε := by
  filter_upwards [main_sum (ε / 2) (by positivity), eventually_errors ε hε] with N hmain ⟨hN0, b3, herr⟩
  intro m₁ m₂ a₁ a₂ ha1 ha2 heven1 heven2 hb1 hb2 hsize
  set d := Fin.append a₁ a₂ with hd
  set J1 : Finset (Fin (m₁ + m₂)) := univ.map (Fin.castAddEmb m₂) with hJ1
  set J2 : Finset (Fin (m₁ + m₂)) := univ.map (Fin.natAddEmb m₁) with hJ2
  have cover : ∀ i : Fin (m₁ + m₂), i ∈ J1 ∨ i ∈ J2 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl (mem_map.2 ⟨j, mem_univ _, rfl⟩)
    · exact Or.inr (mem_map.2 ⟨j, mem_univ _, rfl⟩)
  have excl : ∀ i, i ∈ J1 → i ∉ J2 := by
    intro i h1 h2
    obtain ⟨x, -, hx⟩ := mem_map.1 h1
    obtain ⟨y, -, hy⟩ := mem_map.1 h2
    have h := congrArg Fin.val (hx.trans hy.symm)
    simp at h
    omega
  have J0 : Jb (e2 m₁ m₂) 0 = J1 := by
    unfold Jb
    rw [hJ1, map_eq_image]
    exact image_congr fun i _ => e2_zero i
  have J0' : Jb (e2 m₁ m₂) 1 = J2 := by
    unfold Jb
    rw [hJ2, map_eq_image]
    exact image_congr fun i _ => e2_one i
  have two_ : ∀ ι : Fin 2, ι = 0 ∨ ι = 1 := by decide
  have pos : ∀ ι i, 0 < two a₁ a₂ ι i := by
    intro ι i
    rcases two_ ι with rfl | rfl
    · exact ha1 i
    · exact ha2 i
  have ev : ∀ ι i, Even (N * two a₁ a₂ ι i) := by
    intro ι i
    rcases two_ ι with rfl | rfl
    · exact heven1 i
    · exact heven2 i
  have bb : ∀ ι, bN N ≤ sz (two a₁ a₂) ι := by
    intro ι
    rcases two_ ι with rfl | rfl
    · exact hb1
    · exact hb2
  have tzv : tz (two a₁ a₂) = ∑ i, a₁ i + ∑ i, a₂ i := Fin.sum_univ_two _
  obtain ⟨s3', sum2⟩ := hmain 2 _ (two a₁ a₂) pos ev bb (by rw [tzv]; exact hsize) one_le_two le_rfl
  have s31 : 3 ≤ ∑ i, a₁ i := s3' 0
  have s32 : 3 ≤ ∑ i, a₂ i := s3' 1
  have k1 : 0 < m₁ := m_pos (b := a₁) (by omega)
  have k2 : 0 < m₂ := m_pos (b := a₂) (by omega)
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have sR1 : (3 : ℝ) ≤ ((∑ i, a₁ i : ℕ) : ℝ) := by exact_mod_cast s31
  have sR2 : (3 : ℝ) ≤ ((∑ i, a₂ i : ℕ) : ℝ) := by exact_mod_cast s32
  have eps1 : (0 : ℝ) < 1 + ε := by linarith
  have eps2 : (0 : ℝ) < 1 + ε / 2 := by linarith
  have fac : ∀ (n : ℕ) (b : Fin n → ℕ), 0 < ∏ i, ((b i)! : ℝ) ^ N := fun n b =>
    prod_pos fun i _ => pow_pos (by exact_mod_cast Nat.factorial_pos _) _
  have lF : ∀ (n : ℕ) (b : Fin n → ℕ), Real.log (∏ i, ((b i)! : ℝ) ^ N) = N * ∑ i, Real.log (b i)! := by
    intro n b
    rw [Real.log_prod fun i _ => (pow_pos (show (0 : ℝ) < (b i)! by exact_mod_cast Nat.factorial_pos _) _).ne',
      mul_sum]
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have Cm1 := Cm_pos ha1 s31 hN0
  have Cm2 := Cm_pos ha2 s32 hN0
  have lC1 := log_Kf ha1 s31 hN0
  have lC2 := log_Kf ha2 s32 hN0
  have Dle1 := Dlt_le ha1 s31
  have Dle2 := Dlt_le ha2 s32
  have dl : ∀ i, d (Fin.castAdd m₂ i) = a₁ i := fun i => Fin.append_left _ _ _
  have dr : ∀ i, d (Fin.natAdd m₁ i) = a₂ i := fun i => Fin.append_right _ _ _
  have dpos : ∀ i, 0 < d i := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [dl]; exact ha1 j
    · rw [dr]; exact ha2 j
  have dev : ∀ i, Even (N * d i) := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [dl]; exact heven1 j
    · rw [dr]; exact heven2 j
  have dsum : ∑ i, d i = ∑ i, a₁ i + ∑ i, a₂ i := by
    rw [Fin.sum_univ_add]
    exact congrArg₂ _ (sum_congr rfl fun i _ => dl i) (sum_congr rfl fun i _ => dr i)
  have dlog : ∑ i, (d i : ℝ) * Real.log (d i)
      = ∑ i, (a₁ i : ℝ) * Real.log (a₁ i) + ∑ i, (a₂ i : ℝ) * Real.log (a₂ i) := by
    rw [Fin.sum_univ_add]
    exact congrArg₂ _ (sum_congr rfl fun i _ => by rw [dl]) (sum_congr rfl fun i _ => by rw [dr])
  have dfac : ∑ i, Real.log (d i)! = ∑ i, Real.log (a₁ i)! + ∑ i, Real.log (a₂ i)! := by
    rw [Fin.sum_univ_add]
    exact congrArg₂ _ (sum_congr rfl fun i _ => by rw [dl]) (sum_congr rfl fun i _ => by rw [dr])
  have dprod : ∏ i, ((d i)! : ℝ) ^ N = (∏ i, ((a₁ i)! : ℝ) ^ N) * ∏ i, ((a₂ i)! : ℝ) ^ N := by
    rw [Fin.prod_univ_add]
    exact congrArg₂ _ (prod_congr rfl fun i _ => by rw [dl]) (prod_congr rfl fun i _ => by rw [dr])
  set L := (lists N d univ).card with hL
  set P := (Pset (e2 m₁ m₂) N d).card with hP
  set ph1 := phiJ N d J1 with hph1
  set ph2 := phiJ N d J2 with hph2
  obtain ⟨p10, lp1⟩ := log_phi d J1 (b := a₁) k1 (Fin.castAddEmb m₂) hJ1.symm dl N
  obtain ⟨p20, lp2⟩ := log_phi d J2 (b := a₂) k2 (Fin.natAddEmb m₁) hJ2.symm dr N
  rw [← hph1] at p10 lp1
  rw [← hph2] at p20 lp2
  have val : avg (lists N d univ) (fun F => fJ d J1 (unionG J1 F) * fJ d J2 (unionG J2 F))
      = P / (ph1 * ph2) / L := by
    unfold avg fJ
    rw [hP, card_Pset_two (e2 m₁ m₂) d J1 J2 J0 J0' cover excl, Nat.cast_sum]
    congr 1
    rw [sum_div]
    exact sum_congr rfl fun F _ => by beta_reduce; rw [← hph1, ← hph2, div_mul_div_comm, Nat.cast_mul]
  rw [val]
  rcases Nat.eq_zero_or_pos P with hP0 | hP0
  · rw [hP0, Nat.cast_zero, zero_div, zero_div]; exact eps1.le
  have PR : (0 : ℝ) < P := by exact_mod_cast hP0
  obtain ⟨hbig, hlast⟩ := herr (m₁ + m₂) (∑ i, a₁ i + ∑ i, a₂ i)
    (Nat.add_le_add (card_le_size ha1) (card_le_size ha2)) hsize
  obtain ⟨Lpos, lL⟩ := log_lists_ge (m := m₁ + m₂) (a := d) (by omega) dpos dev (by rw [dsum]; exact hbig) hN0
  rw [← hL, dsum, dlog, dfac] at lL
  rw [← hL] at Lpos
  have LR : (0 : ℝ) < L := by exact_mod_cast Lpos
  have F1 := fac _ a₁
  have F2 := fac _ a₂
  have FF := mul_pos F1 F2
  have cnt : (P : ℝ) * (((∏ i, ((a₁ i)! : ℝ) ^ N) * ∏ i, ((a₂ i)! : ℝ) ^ N)
        * ((∏ i, ((a₁ i)! : ℝ) ^ N) * ∏ i, ((a₂ i)! : ℝ) ^ N))
      ≤ (1 + ε / 2) * Real.exp (-(A0 a₁ + A0 a₂ + ((∑ i, a₁ i : ℕ) : ℝ) * (∑ i, a₂ i : ℕ) / 2))
        * (Cm N a₁ * Cm N a₂) := by
    have h := sum_simpleB (a := two a₁ a₂) (e2 m₁ m₂) (d := d) (fun x => by
      obtain ⟨ι, i⟩ := x
      rcases two_ ι with rfl | rfl
      · exact (congrArg d (e2_zero i)).trans (dl i)
      · exact (congrArg d (e2_one i)).trans (dr i)) (N := N)
    have h' : ∑ π : Fam N (two a₁ a₂), ((simpleB π).card : ℝ)
        = (P : ℝ) * ((∏ i, ((d i)! : ℝ) ^ N) * ∏ i, ((d i)! : ℝ) ^ N) := by
      rw [← Nat.cast_sum, h]; push_cast; rfl
    have s2 : ∀ ι, 2 ≤ sz (two a₁ a₂) ι := fun ι => by have := s3' ι; omega
    have A2 : Asum (two a₁ a₂)
        = A0 a₁ + A0 a₂ + ((∑ i, a₁ i : ℕ) : ℝ) * (∑ i, a₂ i : ℕ) / 2 := by
      rw [Asum_eq pos s2, Fin.sum_univ_two, Fin.sum_univ_two,
        show (univ : Finset (Fin 2)).erase 0 = {1} by decide,
        show (univ : Finset (Fin 2)).erase 1 = {0} by decide, sum_singleton, sum_singleton]
      change A0 a₁ + A0 a₂ + (((∑ i, a₁ i : ℕ) : ℝ) * (∑ i, a₂ i : ℕ)
          + ((∑ i, a₂ i : ℕ) : ℝ) * (∑ i, a₁ i : ℕ)) / 4 = _
      ring
    rw [← dprod, ← h', ← A2]
    refine sum2.trans_eq ?_
    rw [Fin.prod_univ_two]
    rfl
  have lcnt := Real.log_le_log (mul_pos PR (mul_pos FF FF)) cnt
  rw [Real.log_mul PR.ne' (mul_pos FF FF).ne', Real.log_mul FF.ne' FF.ne', Real.log_mul F1.ne' F2.ne', lF, lF,
    Real.log_mul (mul_pos eps2 (Real.exp_pos _)).ne' (mul_pos Cm1 Cm2).ne',
    Real.log_mul eps2.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_mul Cm1.ne' Cm2.ne', lC1, lC2] at lcnt
  have goal : Real.log (P / (ph1 * ph2) / L) ≤ Real.log (1 + ε) := by
    rw [Real.log_div (div_pos PR (mul_pos p10 p20)).ne' LR.ne', Real.log_div PR.ne' (mul_pos p10 p20).ne',
      Real.log_mul p10.ne' p20.ne', lp1, lp2]
    have last := hlast _ _ hb1 hb2
    have id1 : Dlt a₁ = (((∑ i, a₁ i : ℕ) : ℝ) ^ 2 - 2 * m₁ + 1) / 4 - A0 a₁
        - ((m₁ : ℝ) - 1) ^ 2 / 2 * Real.log (1 - 1 / (((∑ i, a₁ i : ℕ) : ℝ) - 1)) := rfl
    have id2 : Dlt a₂ = (((∑ i, a₂ i : ℕ) : ℝ) ^ 2 - 2 * m₂ + 1) / 4 - A0 a₂
        - ((m₂ : ℝ) - 1) ^ 2 / 2 * Real.log (1 - 1 / (((∑ i, a₂ i : ℕ) : ℝ) - 1)) := rfl
    have cs : ((∑ i, a₁ i + ∑ i, a₂ i : ℕ) : ℝ) = ((∑ i, a₁ i : ℕ) : ℝ) + (∑ i, a₂ i : ℕ) := Nat.cast_add _ _
    have cm' : ((m₁ + m₂ : ℕ) : ℝ) = (m₁ : ℝ) + m₂ := Nat.cast_add _ _
    have key : Real.log P - (((m₁ : ℝ) - 1) * (Real.log 2 / 2 + 1 / 4)
            + N * Real.log (∑ i, a₁ i)! - N * (∑ i, a₁ i : ℕ) / 2 * Real.log (∑ i, a₁ i : ℕ)
            - N * (∑ i, Real.log (a₁ i)!) + N * (∑ i, (a₁ i : ℝ) * Real.log (a₁ i)) / 2
          + (((m₂ : ℝ) - 1) * (Real.log 2 / 2 + 1 / 4)
            + N * Real.log (∑ i, a₂ i)! - N * (∑ i, a₂ i : ℕ) / 2 * Real.log (∑ i, a₂ i : ℕ)
            - N * (∑ i, Real.log (a₂ i)!) + N * (∑ i, (a₂ i : ℝ) * Real.log (a₂ i)) / 2)) - Real.log L
        ≤ Real.log (1 + ε / 2) + Dlt a₁ + Dlt a₂
          + (((m₁ + m₂ : ℕ) : ℝ) / N + 100 * ((∑ i, a₁ i + ∑ i, a₂ i : ℕ) : ℝ) ^ 4 / N) := by
      rw [id1, id2]
      rw [cs, cm'] at lL ⊢
      linear_combination lcnt + lL
    refine key.trans ?_
    linarith
  exact (Real.log_le_log_iff (div_pos (div_pos PR (mul_pos p10 p20)) LR) eps1).1 goal

/-- **Lemma M.** -/
theorem mixedSecondMoment : MixedDegree.MixedSecondMoment := by
  intro ε hε
  obtain ⟨N₀, h⟩ := eventually_atTop.1 ((moment_one ε hε).and (moment_two ε hε))
  exact ⟨N₀, fun N hN => h N hN⟩

end

end MixedDegree.Blocks
