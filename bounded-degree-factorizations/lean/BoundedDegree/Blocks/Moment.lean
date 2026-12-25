module

public import BoundedDegree.Blocks.Second

@[expose] public section

/-!
# `BlockSecondMoment` holds (Proposition XI.1)
-/

namespace BoundedDegree.Blocks

open Finset Equiv Filter Topology BoundedDegree.Small
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

variable {N k σ : ℕ}

/-! ## The pairs of lists -/

/-- One block. -/
def e1 (k : ℕ) : Fin 1 × Fin k ≃ Fin k := Equiv.uniqueProd (Fin k) (Fin 1)

/-- Two blocks. -/
def e2 (k : ℕ) : Fin 2 × Fin k ≃ Fin (k + k) := finProdFinEquiv.trans (finCongr (two_mul k))

lemma Jb_e1 : Jb (e1 k) 0 = univ := by
  unfold Jb e1
  refine eq_univ_of_forall fun i => mem_image.2 ⟨i, mem_univ _, rfl⟩

lemma Jb_e2_zero : Jb (e2 k) 0 = univ.map (Fin.castAddEmb k) := by
  unfold Jb
  rw [map_eq_image]
  refine image_congr fun i _ => Fin.ext ?_
  simp [e2, finProdFinEquiv]

lemma Jb_e2_one : Jb (e2 k) 1 = univ.map (Fin.natAddEmb k) := by
  unfold Jb
  rw [map_eq_image]
  refine image_congr fun i _ => Fin.ext ?_
  simp [e2, finProdFinEquiv, add_comm]

lemma card_Pset_one : (Pset (e1 k) N σ).card = ∑ H ∈ regs N (k * σ), (Tn (cst k σ) univ H) ^ 2 := by
  have e : sdeg (cst k σ) univ = k * σ := by
    unfold sdeg
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have mem : ∀ p ∈ Pset (e1 k) N σ, p.1 ∈ lists N (cst k σ) univ ∧ p.2 ∈ lists N (cst k σ) univ ∧
      unionG univ p.1 = unionG univ p.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨a, b⟩ := mem_product.1 h1
    have := h2 0
    rw [Jb_e1] at this
    exact ⟨a, b, this⟩
  rw [card_eq_sum_card_fiberwise (f := fun p => unionG univ p.1) (t := regs N (k * σ)) (fun p hp => by
    rw [← e]; exact unionG_mem_regs (mem p hp).1)]
  refine sum_congr rfl fun H _ => ?_
  have : (Pset (e1 k) N σ).filter (fun p => unionG univ p.1 = H)
      = decs (cst k σ) univ H ×ˢ decs (cst k σ) univ H := by
    ext ⟨F, G⟩
    rw [mem_filter, mem_product]
    unfold decs
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨hp, hH⟩
      obtain ⟨a, b, c⟩ := mem _ hp
      exact ⟨⟨a, hH⟩, b, c.symm.trans hH⟩
    · rintro ⟨⟨a, hF⟩, b, hG⟩
      refine ⟨mem_filter.2 ⟨mem_product.2 ⟨a, b⟩, fun ι => ?_⟩, hF⟩
      rw [Subsingleton.elim ι 0, Jb_e1]
      exact hF.trans hG.symm
  rw [this, card_product, pow_two]
  rfl

lemma card_Pset_two :
    (Pset (e2 k) N σ).card = ∑ F ∈ lists N (cst (k + k) σ) univ,
      Tn (cst (k + k) σ) (univ.map (Fin.castAddEmb k)) (unionG (univ.map (Fin.castAddEmb k)) F)
        * Tn (cst (k + k) σ) (univ.map (Fin.natAddEmb k)) (unionG (univ.map (Fin.natAddEmb k)) F) := by
  set d := cst (k + k) σ with hd
  set J1 : Finset (Fin (k + k)) := univ.map (Fin.castAddEmb k) with hJ1
  set J2 : Finset (Fin (k + k)) := univ.map (Fin.natAddEmb k) with hJ2
  have cover : ∀ i : Fin (k + k), i ∈ J1 ∨ i ∈ J2 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl (mem_map.2 ⟨j, mem_univ _, rfl⟩)
    · exact Or.inr (mem_map.2 ⟨j, mem_univ _, rfl⟩)
  have excl : ∀ i, i ∈ J1 → i ∉ J2 := by
    intro i h1 h2
    obtain ⟨a, -, ha⟩ := mem_map.1 h1
    obtain ⟨b, -, hb⟩ := mem_map.1 h2
    have := congrArg Fin.val (ha.trans hb.symm)
    simp at this
    omega
  have mem : ∀ p ∈ Pset (e2 k) N σ, p.1 ∈ lists N d univ ∧ p.2 ∈ lists N d univ ∧
      unionG J1 p.1 = unionG J1 p.2 ∧ unionG J2 p.1 = unionG J2 p.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨a, b⟩ := mem_product.1 h1
    have z := h2 0
    have o := h2 1
    rw [Jb_e2_zero] at z
    rw [Jb_e2_one] at o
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
  have le_union : ∀ (J : Finset (Fin (k + k))) (G : Fin (k + k) → SimpleGraph (Fin N)), ∀ i ∈ J, G i ≤ unionG J G :=
    fun J G i hi => Finset.le_sup (f := G) hi
  have un_restr : ∀ (J : Finset (Fin (k + k))) (G : Fin (k + k) → SimpleGraph (Fin N)),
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
    set G : Fin (k + k) → SimpleGraph (Fin N) := fun i => if i ∈ J1 then G1 i else G2 i with hG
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
    · rw [Jb_e2_zero]; exact U1.symm
    · rw [Jb_e2_one]; exact U2.symm

/-! ## Logarithms of the main terms -/

/-- `Δ = (s² - 2k + 1)/4 - A - (k-1)²/2 log (1 - 1/(s-1))`. -/
def Dlt (k s : ℕ) (A : ℝ) : ℝ :=
  ((s : ℝ) ^ 2 - 2 * k + 1) / 4 - A - ((k : ℝ) - 1) ^ 2 / 2 * Real.log (1 - 1 / ((s : ℝ) - 1))

lemma Dlt_le (hk : 0 < k) (hσ : 0 < σ) (hs : 3 ≤ k * σ) :
    Dlt k (k * σ) (A0 k σ) ≤ 1 / (((k * σ : ℕ) : ℝ) - 1) := by
  have s3 : (3 : ℝ) ≤ ((k * σ : ℕ) : ℝ) := by exact_mod_cast hs
  have ks : (k : ℝ) ≤ ((k * σ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right k hσ
  have k1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold Dlt A0
  set s : ℝ := ((k * σ : ℕ) : ℝ)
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

lemma log_Kf (hk : 0 < k) (hσ : 0 < σ) (hs : 3 ≤ k * σ) (hN : 0 < N) :
    Real.log (Cm N k σ)
      = (k * σ : ℕ) * N * Real.log σ + (k * σ : ℕ) * N / 2 * (Real.log N - 1 - Real.log (k * σ : ℕ))
        + N * Real.log (k * σ)! + (2 * k - 1) / 2 * Real.log 2
        - ((k : ℝ) - 1) ^ 2 / 2 * Real.log (1 - 1 / (((k * σ : ℕ) : ℝ) - 1)) := by
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have s3 : (3 : ℝ) ≤ ((k * σ : ℕ) : ℝ) := by exact_mod_cast hs
  have sR : (0 : ℝ) < ((k * σ : ℕ) : ℝ) := by linarith
  have F0 : (0 : ℝ) < (k * σ)! := by exact_mod_cast Nat.factorial_pos _
  have h1 : 0 < Real.sqrt (N / (k * σ : ℕ)) := Real.sqrt_pos.2 (div_pos NR sR)
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h3 : 0 < Real.sqrt (2 / (k * σ : ℕ)) := Real.sqrt_pos.2 (div_pos two_pos sR)
  have h4 : 0 < Real.sqrt (hh (k * σ)) := Real.sqrt_pos.2 (hh_pos hs)
  have h5 : 0 < Real.sqrt (2 * Real.pi / N) := Real.sqrt_pos.2 (div_pos (by positivity) NR)
  have d0 := det_Tb_pos hk hσ hs
  have lK : Real.log (Kf N k σ) = (k * k + k * σ * N : ℕ) * (Real.log σ + Real.log (N / (k * σ : ℕ)) / 2)
      - (k * k : ℕ) * (Real.log (2 * Real.pi) / 2) + N * Real.log (k * σ)! - (N : ℝ) * (k * σ : ℕ) / 2 := by
    unfold Kf
    rw [Real.log_mul (mul_pos (div_pos (pow_pos (mul_pos σR h1) _) (pow_pos h2 _)) (pow_pos F0 _)).ne'
        (Real.exp_ne_zero _),
      Real.log_mul (div_pos (pow_pos (mul_pos σR h1) _) (pow_pos h2 _)).ne' (pow_pos F0 _).ne',
      Real.log_div (pow_pos (mul_pos σR h1) _).ne' (pow_pos h2 _).ne', Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_mul σR.ne' h1.ne', Real.log_sqrt (div_pos NR sR).le, Real.log_sqrt (by positivity),
      Real.log_exp]
    ring
  have lG : Real.log (Gb N k σ) = -((2 * k - 1 : ℕ) * (Real.log σ + Real.log (2 / (k * σ : ℕ)) / 2)
        + ((k - 1) * (k - 1) : ℕ) * (Real.log σ + Real.log (hh (k * σ)) / 2))
      + (k * k : ℕ) * (Real.log (2 * Real.pi / N) / 2) := by
    unfold Gb
    rw [Real.log_mul (inv_ne_zero d0.ne') (pow_pos h5 _).ne', Real.log_inv, Real.log_pow,
      Real.log_sqrt (div_pos (by positivity) NR).le, det_Tb hk,
      Real.log_mul (pow_pos (mul_pos σR h3) _).ne' (pow_pos (mul_pos σR h4) _).ne', Real.log_pow, Real.log_pow,
      Real.log_mul σR.ne' h3.ne', Real.log_mul σR.ne' h4.ne', Real.log_sqrt (div_pos two_pos sR).le,
      Real.log_sqrt (hh_pos hs).le]
  have hhv : Real.log (hh (k * σ))
      = -Real.log (k * σ : ℕ) + Real.log (1 - 1 / (((k * σ : ℕ) : ℝ) - 1)) := by
    have s1 : ((k * σ : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    have e : hh (k * σ) = (((k * σ : ℕ) : ℝ))⁻¹ * (1 - 1 / (((k * σ : ℕ) : ℝ) - 1)) := by
      unfold hh
      have := sR.ne'
      field_simp
      ring
    have p : 0 < 1 - 1 / (((k * σ : ℕ) : ℝ) - 1) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [e, Real.log_mul (inv_ne_zero sR.ne') p.ne', Real.log_inv]
  have lp : Real.log (2 ^ (2 * (k - 1) + 1) : ℝ) = (2 * k - 1) * Real.log 2 := by
    rw [Real.log_pow, show 2 * (k - 1) + 1 = 2 * k - 1 by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  unfold Cm
  rw [Real.log_mul (Kf_pos hk hσ hN).ne' (mul_pos (pow_pos two_pos _) (Gb_pos hk hσ hs hN)).ne',
    Real.log_mul (pow_pos two_pos _).ne' (Gb_pos hk hσ hs hN).ne', lK, lG, lp, hhv,
    Real.log_div NR.ne' sR.ne', Real.log_div two_ne_zero sR.ne',
    Real.log_div (by positivity : (2 * Real.pi : ℝ) ≠ 0) NR.ne']
  have c1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : (((k - 1) * (k - 1) : ℕ) : ℝ) = ((k : ℝ) - 1) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [c1, c2]
  push_cast
  ring

lemma log_phi (hk : 0 < k) (hσ : 0 < σ) (m : ℕ) (J : Finset (Fin m)) (hJ : J.card = k) (N : ℕ) :
    0 < phiJ N (cst m σ) J ∧
    Real.log (phiJ N (cst m σ) J)
      = ((k : ℝ) - 1) * (Real.log 2 / 2 + 1 / 4)
        + N * (Real.log (k * σ)! - (k * σ : ℕ) / 2 * Real.log (k * σ : ℕ))
        - k * (N * (Real.log σ ! - σ / 2 * Real.log σ)) := by
  refine ⟨phiJ_pos _ _ _, ?_⟩
  have e : sdeg (cst m σ) J = k * σ := by
    unfold sdeg
    rw [sum_const, hJ, smul_eq_mul]
  unfold phiJ
  rw [e, hJ]
  have p : ∏ i ∈ J, W N (cst m σ i) = W N σ ^ k := by
    change ∏ _i ∈ J, W N σ = _
    rw [prod_const, hJ]
  rw [p, Real.log_div (mul_pos (pow_pos cc_pos _) (W_pos _ _)).ne' (pow_pos (W_pos _ _) _).ne',
    Real.log_mul (pow_pos cc_pos _).ne' (W_pos _ _).ne', Real.log_pow, Real.log_pow, log_cc, log_W, log_W,
    Nat.cast_sub hk, Nat.cast_one]

/-! ## The second moments -/

/-- The error of Stirling for the matchings. -/
lemma log_mcount_ge {M N : ℕ} (hM : 0 < M) (he : Even M) (hMN : N ≤ M) (hN : 0 < N) :
    Real.log 2 / 2 + (M / 2 : ℝ) * (Real.log M - 1) - 1 / N ≤ Real.log (mcount M) := by
  have h := (abs_le.1 (log_mcount hM he)).1
  have : (1 : ℝ) / M ≤ 1 / N := one_div_le_one_div_of_le (by exact_mod_cast hN) (by exact_mod_cast hMN)
  linarith

/-- A lower bound for the number of lists. -/
lemma log_lists_ge {m σ N : ℕ} (hm : 1 ≤ m) (hσ : 0 < σ) (heven : Even (N * σ))
    (hbig : 168 * (m * σ) ^ 2 ≤ N) (hN : 0 < N) :
    0 < (lists N (cst m σ) univ).card ∧
      (m : ℝ) * (Real.log 2 / 2 + ((N * σ : ℕ) / 2 : ℝ) * (Real.log (N * σ : ℕ) - 1))
        - m * (N * Real.log σ !)
        - ((((m * σ : ℕ) : ℝ) - m) / 2 + (((m * σ : ℕ) : ℝ) ^ 2 - 2 * (m * σ : ℕ) + m) / 4)
        - (m / N + 100 * ((m * σ : ℕ) : ℝ) ^ 4 / N)
      ≤ Real.log (lists N (cst m σ) univ).card := by
  have hsum : (∑ _i : Fin m, σ : ℕ) = m * σ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨hpos, h⟩ := log_lists (N := N) (a := cst m σ) (fun _ => hσ) hm (fun _ => heven)
    (by change 168 * (∑ _i : Fin m, σ) ^ 2 ≤ N; rw [hsum]; exact hbig)
  refine ⟨hpos, ?_⟩
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have sm : (∑ i : Fin m, ((cst m σ i : ℕ) : ℝ)) = ((m * σ : ℕ) : ℝ) := by
    change ∑ _i : Fin m, (σ : ℝ) = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have T : Tsum N (cst m σ) = (((m * σ : ℕ) : ℝ) - m) / 2
      + (1 - 1 / N) * (((m * σ : ℕ) : ℝ) ^ 2 - 2 * (m * σ : ℕ) + m) / 4 := by
    unfold Tsum
    rw [sm]
  have e1 : (∑ i : Fin m, cst m σ i) = m * σ := hsum
  rw [e1] at h
  have s1 : (1 : ℝ) ≤ ((m * σ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hσ
  have ms : (m : ℝ) ≤ ((m * σ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right m hσ
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set s : ℝ := ((m * σ : ℕ) : ℝ) with hs
  have q0 : 0 ≤ s ^ 2 - 2 * s + m := by nlinarith [sq_nonneg (s - 1)]
  have N1 : (1 : ℝ) / N ≤ 1 := by
    rw [div_le_one NR]; exact_mod_cast hN
  have N0 : (0 : ℝ) ≤ 1 / N := by positivity
  have Tle : Tsum N (cst m σ) ≤ (s - m) / 2 + (s ^ 2 - 2 * s + m) / 4 := by
    rw [T]
    have := mul_le_of_le_one_left q0 (show 1 - 1 / (N : ℝ) ≤ 1 by linarith)
    linarith
  have T0 : 0 ≤ Tsum N (cst m σ) := by
    rw [T]
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - 1 / N by linarith) q0
    linarith
  have Ts : Tsum N (cst m σ) ≤ s ^ 2 := by
    refine Tle.trans ?_
    have : s ≤ s ^ 2 := le_self_pow₀ s1 two_ne_zero
    linarith
  have err : 100 * s ^ 2 / N * Tsum N (cst m σ) ≤ 100 * s ^ 4 / N := by
    have := mul_le_mul_of_nonneg_left Ts (show 0 ≤ 100 * s ^ 2 / N by positivity)
    exact this.trans_eq (by ring)
  have mc : ∀ i : Fin m, Real.log 2 / 2 + ((N * σ : ℕ) / 2 : ℝ) * (Real.log (N * σ : ℕ) - 1) - 1 / N
      ≤ Real.log (mcount (N * cst m σ i)) := fun _ =>
    log_mcount_ge (Nat.mul_pos hN hσ) heven (Nat.le_mul_of_pos_right N hσ) hN
  have mcs := sum_le_sum (s := univ) fun i _ => mc i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at mcs
  have facs : (N : ℝ) * ∑ i : Fin m, Real.log (cst m σ i)! = m * (N * Real.log σ !) := by
    change (N : ℝ) * ∑ _i : Fin m, Real.log σ ! = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have low := (abs_le.1 (h.trans err)).1
  rw [facs] at low
  have e : (m : ℝ) / N = m * (1 / N) := by ring
  rw [e]
  have e' : (m : ℝ) * (Real.log 2 / 2 + ((N * σ : ℕ) / 2 : ℝ) * (Real.log (N * σ : ℕ) - 1) - 1 / N)
      = m * (Real.log 2 / 2 + ((N * σ : ℕ) / 2 : ℝ) * (Real.log (N * σ : ℕ) - 1)) - m * (1 / N) := by ring
  rw [e'] at mcs
  linarith

/-- Errors which are negligible. -/
lemma eventually_errors (ε δ : ℝ) (hε : 0 < ε) (hδ : δ = ε / 2) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 3 ≤ bN N ∧ ∀ s : ℕ, bN N ≤ s → s ≤ 4 * bN N →
      168 * (2 * s) ^ 2 ≤ N ∧
        Real.log (1 + δ) + 2 / ((s : ℝ) - 1) + (2 * (s : ℝ) / N + 100 * (2 * (s : ℝ)) ^ 4 / N)
          ≤ Real.log (1 + ε) := by
  set g : ℝ := Real.log (1 + ε) - Real.log (1 + δ) with hg
  have g0 : 0 < g := by
    rw [hg, sub_pos]
    exact Real.log_lt_log (by linarith) (by linarith)
  have ha : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 200)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ha.eventually (eventually_ge_atTop (max (100000 : ℝ) (16 / g))), eventually_ge_atTop 1]
    with N haN hN1
  obtain ⟨a, haa⟩ : ∃ a : ℝ, a = (N : ℝ) ^ ((1 : ℝ) / 200) := ⟨_, rfl⟩
  rw [← haa] at haN
  have a6 : (100000 : ℝ) ≤ a := le_trans (le_max_left _ _) haN
  have ag : 16 / g ≤ a := le_trans (le_max_right _ _) haN
  have a0 : (0 : ℝ) < a := by linarith
  have a1 : (1 : ℝ) ≤ a := by linarith
  have NR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have Na : (N : ℝ) = a ^ 200 := by
    rw [haa, ← Real.rpow_natCast, ← Real.rpow_mul NR.le]
    norm_num
  have bup : (bN N : ℝ) ≤ a := by rw [haa]; exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have blo : a - 1 < (bN N : ℝ) := by
    have h : a < (bN N : ℝ) + 1 := by rw [haa]; exact Nat.lt_floor_add_one _
    linarith
  have b3 : 3 ≤ bN N := by
    have : (3 : ℝ) ≤ bN N := by linarith
    exact_mod_cast this
  refine ⟨by omega, b3, fun s h1 h2 => ?_⟩
  have s4 : (s : ℝ) ≤ 4 * a := by
    have : (s : ℝ) ≤ 4 * bN N := by exact_mod_cast h2
    linarith
  have slo : a - 1 < (s : ℝ) := by
    have : (bN N : ℝ) ≤ s := by exact_mod_cast h1
    linarith
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have big : 1000000 * a ^ 5 ≤ (N : ℝ) := by
    have h3 : (1000000 : ℝ) ≤ a ^ 2 := by
      rw [pow_two]; exact le_trans (by norm_num) (mul_le_mul a6 a6 (by norm_num) a0.le)
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg a0.le 5)
    have h5 : a ^ 2 * a ^ 5 ≤ a ^ 200 := by
      rw [← pow_add]; exact pow_le_pow_right₀ a1 (by norm_num)
    rw [Na]; exact h4.trans h5
  have p25 : a ^ 2 ≤ a ^ 5 := pow_le_pow_right₀ a1 (by norm_num)
  have p15 : a ≤ a ^ 5 := le_self_pow₀ a1 (by norm_num)
  have p45 : a ^ 4 ≤ a ^ 5 := pow_le_pow_right₀ a1 (by norm_num)
  have p40 : (0 : ℝ) ≤ a ^ 5 := pow_nonneg a0.le _
  constructor
  · have h3 : (168 : ℝ) * (2 * s) ^ 2 ≤ N := by
      have h4 : (2 * (s : ℝ)) ^ 2 ≤ 64 * a ^ 2 :=
        (pow_le_pow_left₀ (by positivity) (show 2 * (s : ℝ) ≤ 8 * a by linarith) 2).trans_eq (by ring)
      linarith
    exact_mod_cast h3
  · have t1 : 2 / ((s : ℝ) - 1) ≤ 8 / a := by
      rw [div_le_div_iff₀ (by linarith) a0]
      linarith
    have t2 : 2 * (s : ℝ) / N + 100 * (2 * (s : ℝ)) ^ 4 / N ≤ 1 / a := by
      rw [← add_div, div_le_div_iff₀ NR a0, one_mul]
      have h4 : (2 * (s : ℝ)) ^ 4 ≤ 4096 * a ^ 4 :=
        (pow_le_pow_left₀ (by positivity) (show 2 * (s : ℝ) ≤ 8 * a by linarith) 4).trans_eq (by ring)
      have h5 : 2 * (s : ℝ) + 100 * (2 * (s : ℝ)) ^ 4 ≤ 8 * a + 409600 * a ^ 4 := by linarith
      refine (mul_le_mul_of_nonneg_right h5 a0.le).trans ?_
      have e : (8 * a + 409600 * a ^ 4) * a = 8 * a ^ 2 + 409600 * a ^ 5 := by ring
      rw [e]
      linarith
    have t3 : 9 / a ≤ g := by
      rw [div_le_iff₀ a0]
      have := (div_le_iff₀ g0).1 ag
      linarith
    have e : 8 / a + 1 / a = 9 / a := by ring
    rw [hg] at t3
    linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`BlockSecondMoment` holds.** -/
theorem blockSecondMoment : BlockSecondMoment := by
  intro Δ ε hε
  obtain ⟨N₁, h1⟩ := eventually_atTop.1 (main_sum Δ (ε / 2) (by positivity))
  obtain ⟨N₂, h2⟩ := eventually_atTop.1 (eventually_errors ε (ε / 2) hε rfl)
  refine ⟨max N₁ N₂, fun N hN k σ hσ hΔ heven hb hb4 => ?_⟩
  obtain ⟨hN0, b3, herr⟩ := h2 N (le_trans (le_max_right _ _) hN)
  have σ0 : 0 < σ := hσ
  obtain ⟨hbig, hlast⟩ := herr (k * σ) hb hb4
  have H := h1 N (le_trans (le_max_left _ _) hN) k σ
  obtain ⟨s3, hk, sum1⟩ := H 1 hσ hΔ heven hb hb4 le_rfl one_le_two
  obtain ⟨-, -, sum2⟩ := H 2 hσ hΔ heven hb hb4 one_le_two le_rfl
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have σR : (0 : ℝ) < σ := by exact_mod_cast σ0
  have sR : (3 : ℝ) ≤ ((k * σ : ℕ) : ℝ) := by exact_mod_cast s3
  have s0 : (0 : ℝ) < ((k * σ : ℕ) : ℝ) := by linarith
  have F0 : (0 : ℝ) < σ ! := by exact_mod_cast Nat.factorial_pos σ
  have Cm0 := Cm_pos hk σ0 s3 hN0
  have lC := log_Kf hk σ0 s3 hN0
  have Dle := Dlt_le hk σ0 s3
  have dpos : (0 : ℝ) < ((k * σ : ℕ) : ℝ) - 1 := by linarith
  have inv0 : (0 : ℝ) ≤ 1 / (((k * σ : ℕ) : ℝ) - 1) := by positivity
  have two : (2 : ℝ) / (((k * σ : ℕ) : ℝ) - 1) = 2 * (1 / (((k * σ : ℕ) : ℝ) - 1)) := by ring
  have eps1 : (0 : ℝ) < 1 + ε := by linarith
  have eps2 : (0 : ℝ) < 1 + ε / 2 := by linarith
  have ks : (k : ℝ) ≤ ((k * σ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right k σ0
  refine ⟨?_, fun h2b => ?_⟩
  · -- one block
    set L := (regs N (k * σ)).card with hL
    set P := (Pset (e1 k) N σ).card with hP
    set ph := phiJ N (cst k σ) univ with hph
    have val : avg (regs N (k * σ)) (fun H => fJ (cst k σ) univ H ^ 2) = P / ph ^ 2 / L := by
      unfold avg fJ
      rw [hP, card_Pset_one, Nat.cast_sum]
      congr 1
      rw [sum_div]
      exact sum_congr rfl fun H _ => by beta_reduce; rw [← hph, div_pow, Nat.cast_pow]
    rw [val]
    rcases Nat.eq_zero_or_pos P with hP0 | hP0
    · rw [hP0, Nat.cast_zero, zero_div, zero_div]; exact eps1.le
    have PR : (0 : ℝ) < P := by exact_mod_cast hP0
    have eN : Even (N * (k * σ)) := by
      rw [mul_left_comm]; exact heven.mul_left k
    have hbig1 : 168 * (1 * (k * σ)) ^ 2 ≤ N := by
      refine le_trans (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left ?_ 2)) hbig
      omega
    obtain ⟨Lpos, lL⟩ := log_lists_ge (m := 1) (σ := k * σ) le_rfl (Nat.mul_pos hk σ0) eN hbig1 hN0
    rw [← card_regs_eq_lists, ← hL] at lL Lpos
    have LR : (0 : ℝ) < L := by exact_mod_cast Lpos
    obtain ⟨ph0, lph⟩ := log_phi hk σ0 k univ (by simp) N
    rw [← hph] at ph0 lph
    -- the number of simple data
    have cnt : (P : ℝ) * (σ ! : ℝ) ^ (2 * (k * N)) ≤ (1 + ε / 2) * Real.exp (-Asum 1 k σ) * Cm N k σ ^ 1 := by
      have h := sum_simpleB (e1 k) (N := N) (σ := σ)
      have h' : ∑ π : Fam N 1 k σ, ((simpleB π).card : ℝ) = (P : ℝ) * (σ ! : ℝ) ^ (2 * (k * N)) := by
        rw [← Nat.cast_sum, h]; push_cast; rfl
      rw [← h']
      exact sum1
    have A1 : Asum 1 k σ = A0 k σ := by
      rw [Asum_eq hk σ0 (by omega)]; simp
    rw [A1, pow_one] at cnt
    have lcnt := Real.log_le_log (mul_pos PR (pow_pos F0 _)) cnt
    rw [Real.log_mul PR.ne' (pow_pos F0 _).ne', Real.log_pow,
      Real.log_mul (mul_pos eps2 (Real.exp_pos _)).ne' Cm0.ne', Real.log_mul eps2.ne' (Real.exp_ne_zero _),
      Real.log_exp, lC] at lcnt
    have goal : Real.log (P / ph ^ 2 / L) ≤ Real.log (1 + ε) := by
      rw [Real.log_div (div_pos PR (pow_pos ph0 2)).ne' LR.ne', Real.log_div PR.ne' (pow_pos ph0 2).ne',
        Real.log_pow, lph]
      have nlog : Real.log ((N * (k * σ) : ℕ) : ℝ) = Real.log N + Real.log (k * σ : ℕ) := by
        rw [Nat.cast_mul, Real.log_mul NR.ne' s0.ne']
      rw [nlog] at lL
      have c1 : ((N * (k * σ) : ℕ) : ℝ) = N * (k * σ : ℕ) := Nat.cast_mul _ _
      have c2 : ((1 * (k * σ) : ℕ) : ℝ) = (k * σ : ℕ) := by rw [one_mul]
      have c3 : ((2 * (k * N) : ℕ) : ℝ) = 2 * (k * N) := by push_cast; ring
      rw [c1, c2] at lL
      rw [c3] at lcnt
      simp only [Nat.cast_one, one_mul] at lL
      have id : Dlt k (k * σ) (A0 k σ)
          = (((k * σ : ℕ) : ℝ) ^ 2 - 2 * k + 1) / 4 - A0 k σ
            - ((k : ℝ) - 1) ^ 2 / 2 * Real.log (1 - 1 / (((k * σ : ℕ) : ℝ) - 1)) := rfl
      have skN : ((k * σ : ℕ) : ℝ) = k * σ := Nat.cast_mul _ _
      have errs : 1 / (N : ℝ) + 100 * ((k * σ : ℕ) : ℝ) ^ 4 / N
          ≤ 2 * ((k * σ : ℕ) : ℝ) / N + 100 * (2 * ((k * σ : ℕ) : ℝ)) ^ 4 / N := by
        refine add_le_add (div_le_div_of_nonneg_right (by linarith) NR.le)
          (div_le_div_of_nonneg_right ?_ NR.le)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0.le (by linarith) 4) (by norm_num)
      have key : Real.log P - 2 * (((k : ℝ) - 1) * (Real.log 2 / 2 + 1 / 4)
              + N * (Real.log (k * σ)! - (k * σ : ℕ) / 2 * Real.log (k * σ : ℕ))
              - k * (N * (Real.log σ ! - σ / 2 * Real.log σ))) - Real.log L
          ≤ Real.log (1 + ε / 2) + Dlt k (k * σ) (A0 k σ)
            + (1 / (N : ℝ) + 100 * ((k * σ : ℕ) : ℝ) ^ 4 / N) := by
        rw [id]
        rw [skN] at lcnt lL ⊢
        linear_combination lcnt + lL
      refine key.trans ?_
      linarith
    exact (Real.log_le_log_iff (div_pos (div_pos PR (pow_pos ph0 2)) LR) eps1).1 goal
  · -- two blocks
    set L := (lists N (cst (k + k) σ) univ).card with hL
    set P := (Pset (e2 k) N σ).card with hP
    set J1 : Finset (Fin (k + k)) := univ.map (Fin.castAddEmb k) with hJ1
    set J2 : Finset (Fin (k + k)) := univ.map (Fin.natAddEmb k) with hJ2
    set ph := phiJ N (cst (k + k) σ) J1 with hph
    obtain ⟨ph0, lph⟩ := log_phi hk σ0 (k + k) J1 (by simp [hJ1]) N
    rw [← hph] at ph0 lph
    have ph2 : phiJ N (cst (k + k) σ) J2 = ph := by
      obtain ⟨p2, l2⟩ := log_phi hk σ0 (k + k) J2 (by simp [hJ2]) N
      rw [← Real.exp_log p2, ← Real.exp_log ph0, l2, lph]
    have val : avg (lists N (cst (k + k) σ) univ) (fun F =>
          fJ (cst (k + k) σ) J1 (unionG J1 F) * fJ (cst (k + k) σ) J2 (unionG J2 F)) = P / ph ^ 2 / L := by
      unfold avg fJ
      rw [ph2, ← hph, hP, card_Pset_two, Nat.cast_sum]
      congr 1
      rw [sum_div]
      exact sum_congr rfl fun F _ => by beta_reduce; rw [div_mul_div_comm, ← pow_two, Nat.cast_mul]
    rw [val]
    rcases Nat.eq_zero_or_pos P with hP0 | hP0
    · rw [hP0, Nat.cast_zero, zero_div, zero_div]; exact eps1.le
    have PR : (0 : ℝ) < P := by exact_mod_cast hP0
    have hbig2 : 168 * ((k + k) * σ) ^ 2 ≤ N := by
      have e : (k + k) * σ = 2 * (k * σ) := by ring
      rw [e]; exact hbig
    obtain ⟨Lpos, lL⟩ := log_lists_ge (m := k + k) (σ := σ) (by omega) σ0 heven hbig2 hN0
    rw [← hL] at lL Lpos
    have LR : (0 : ℝ) < L := by exact_mod_cast Lpos
    have cnt : (P : ℝ) * (σ ! : ℝ) ^ (2 * ((k + k) * N))
        ≤ (1 + ε / 2) * Real.exp (-Asum 2 k σ) * Cm N k σ ^ 2 := by
      have h := sum_simpleB (e2 k) (N := N) (σ := σ)
      have h' : ∑ π : Fam N 2 k σ, ((simpleB π).card : ℝ) = (P : ℝ) * (σ ! : ℝ) ^ (2 * ((k + k) * N)) := by
        rw [← Nat.cast_sum, h]; push_cast; rfl
      rw [← h']
      exact sum2
    have A2 : Asum 2 k σ = 2 * A0 k σ + ((k * σ : ℕ) : ℝ) ^ 2 / 2 := by
      rw [Asum_eq hk σ0 (by omega)]; push_cast; ring
    rw [A2] at cnt
    have lcnt := Real.log_le_log (mul_pos PR (pow_pos F0 _)) cnt
    rw [Real.log_mul PR.ne' (pow_pos F0 _).ne', Real.log_pow,
      Real.log_mul (mul_pos eps2 (Real.exp_pos _)).ne' (pow_pos Cm0 2).ne',
      Real.log_mul eps2.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_pow, lC] at lcnt
    have goal : Real.log (P / ph ^ 2 / L) ≤ Real.log (1 + ε) := by
      rw [Real.log_div (div_pos PR (pow_pos ph0 2)).ne' LR.ne', Real.log_div PR.ne' (pow_pos ph0 2).ne',
        Real.log_pow, lph]
      have nlog : Real.log ((N * σ : ℕ) : ℝ) = Real.log N + Real.log σ := by
        rw [Nat.cast_mul, Real.log_mul NR.ne' σR.ne']
      have c1 : ((N * σ : ℕ) : ℝ) = N * σ := Nat.cast_mul _ _
      have c2 : (((k + k) * σ : ℕ) : ℝ) = 2 * (k * σ : ℕ) := by push_cast; ring
      have c3 : ((2 * ((k + k) * N) : ℕ) : ℝ) = 4 * (k * N) := by push_cast; ring
      have c4 : ((k + k : ℕ) : ℝ) = 2 * k := by push_cast; ring
      rw [nlog, c1, c2, c4] at lL
      rw [c3, Nat.cast_ofNat] at lcnt
      have id : Dlt k (k * σ) (A0 k σ)
          = (((k * σ : ℕ) : ℝ) ^ 2 - 2 * k + 1) / 4 - A0 k σ
            - ((k : ℝ) - 1) ^ 2 / 2 * Real.log (1 - 1 / (((k * σ : ℕ) : ℝ) - 1)) := rfl
      have skN : ((k * σ : ℕ) : ℝ) = k * σ := Nat.cast_mul _ _
      have errs : 2 * (k : ℝ) / N + 100 * (2 * ((k * σ : ℕ) : ℝ)) ^ 4 / N
          ≤ 2 * ((k * σ : ℕ) : ℝ) / N + 100 * (2 * ((k * σ : ℕ) : ℝ)) ^ 4 / N :=
        add_le_add (div_le_div_of_nonneg_right (by linarith) NR.le) le_rfl
      have key : Real.log P - 2 * (((k : ℝ) - 1) * (Real.log 2 / 2 + 1 / 4)
              + N * (Real.log (k * σ)! - (k * σ : ℕ) / 2 * Real.log (k * σ : ℕ))
              - k * (N * (Real.log σ ! - σ / 2 * Real.log σ))) - Real.log L
          ≤ Real.log (1 + ε / 2) + 2 * Dlt k (k * σ) (A0 k σ)
            + (2 * (k : ℝ) / N + 100 * (2 * ((k * σ : ℕ) : ℝ)) ^ 4 / N) := by
        rw [id]
        rw [skN] at lcnt lL ⊢
        linear_combination lcnt + lL
      refine key.trans ?_
      linarith
    exact (Real.log_le_log_iff (div_pos (div_pos PR (pow_pos ph0 2)) LR) eps1).1 goal

end

end BoundedDegree.Blocks
