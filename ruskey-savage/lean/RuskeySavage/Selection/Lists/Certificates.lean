module

public import RuskeySavage.Selection.Lists.RootedForests

@[expose] public section

/-!
# The certificates

For a rooted forest `F` and `0 < zeta < 1`, every vertex `v` of the parity `Q` (`isP v = false`) gets the
certificate `A v = I v * B' v`, where `I v` is the bit "`v` has its minimal degree" and `B' v` is an
independent Bernoulli of parameter `1 - zeta`. `certFam` is the family of the forests redrawn after
conditioning on the set `c = {v | A v = 1}`:

* `certFam_joint`: the joint law of `c` and of the selection is `law F * ∏ v, gfac v (v ∈ c)`;
* the double probability of the new forest is at most `q0 / zeta` on `P` (`qc_le`); nothing is claimed
  on `Q`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw.SForest

open Finset RuskeySavage Combined

variable {V : Type*} [Fintype V] [DecidableEq V] (F : SForest V) (z : ℝ)

/-- Likelihood of `A v = b` when the bit of `v` is `0` (`x0`) resp. `1` (`x1`). -/
def lik0 (isP b : Bool) : ℝ := if b then 0 else 1
def lik1 (z : ℝ) (isP b : Bool) : ℝ :=
  if isP then (if b then 0 else 1) else (if b then 1 - z else z)

/-- The certificate factor of `v` for the outcome `b`, when the degree of `v` is `d`. -/
noncomputable def gfac (v : V) (b : Bool) (d : ℕ) : ℝ :=
  if F.isP v then (if b then 0 else 1)
  else max 0 (lik0 (F.isP v) b + (lik1 z (F.isP v) b - lik0 (F.isP v) b) * F.bitc v d)

lemma gfac_nonneg (v : V) (b : Bool) (d : ℕ) : 0 ≤ F.gfac z v b d := by
  unfold gfac
  split_ifs
  exacts [le_rfl, zero_le_one, le_max_left _ _]

lemma gfac_P {v : V} (h : F.isP v = true) (b : Bool) (d : ℕ) : F.gfac z v b d = if b then 0 else 1 :=
  if_pos h

lemma gfac_Q {v : V} (h : F.isP v = false) (b : Bool) {d : ℕ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hb : F.bitc v d = 0 ∨ F.bitc v d = 1) :
    F.gfac z v b d = if b then (1 - z) * F.bitc v d else 1 - (1 - z) * F.bitc v d := by
  unfold gfac lik0 lik1
  rw [h]
  simp only [Bool.false_eq_true, if_false]
  rcases hb with e | e <;> rw [e] <;> cases b <;> simp [hz, sub_nonneg.2 hz1]

/-- The factors of the two outcomes add up to one. -/
lemma gfac_sum (hz : 0 ≤ z) (hz1 : z ≤ 1) (v : V) {d : ℕ} (hb : F.bitc v d = 0 ∨ F.bitc v d = 1) :
    F.gfac z v true d + F.gfac z v false d = 1 := by
  cases h : F.isP v
  · rw [F.gfac_Q z h true hz hz1 hb, F.gfac_Q z h false hz hz1 hb]; simp
  · rw [F.gfac_P z h, F.gfac_P z h]; simp

/-- Joint weight of the certificates `c` and of the edges `S`. -/
noncomputable def Wc (c : Finset V) (S : Finset (Sym2 V)) : ℝ :=
  F.law0 S * ∏ v, F.gfac z v (decide (v ∈ c)) (S ∩ inc F.edges v).card

noncomputable def kap (c : Finset V) : ℝ := ∑ S ∈ F.edges.powerset, F.Wc z c S

noncomputable def muc (c : Finset V) (S : Finset (Sym2 V)) : ℝ := F.Wc z c S / F.kap z c

lemma Wc_nonneg (c : Finset V) (S : Finset (Sym2 V)) : 0 ≤ F.Wc z c S :=
  mul_nonneg F.law0_nonneg (prod_nonneg fun _ _ => F.gfac_nonneg _ _ _ _)

lemma kap_nonneg (c : Finset V) : 0 ≤ F.kap z c := sum_nonneg fun _ _ => F.Wc_nonneg _ _ _

lemma muc_nonneg (c : Finset V) (S : Finset (Sym2 V)) : 0 ≤ F.muc z c S :=
  div_nonneg (F.Wc_nonneg _ _ _) (F.kap_nonneg _ _)

lemma muc_sum {c : Finset V} (h : 0 < F.kap z c) : ∑ S ∈ F.edges.powerset, F.muc z c S = 1 := by
  unfold muc
  rw [← sum_div]
  exact div_self h.ne'

lemma muc_supp {c : Finset V} {S : Finset (Sym2 V)} (h : F.muc z c S ≠ 0) : F.law0 S ≠ 0 := by
  intro c0
  apply h
  unfold muc Wc
  rw [c0, zero_mul, zero_div]

/-- Summing the certificates out. -/
lemma Wc_sum (hz : 0 ≤ z) (hz1 : z ≤ 1) (S : Finset (Sym2 V)) : ∑ c, F.Wc z c S = F.law0 S := by
  unfold Wc
  rw [← mul_sum]
  by_cases h : F.law0 S = 0
  · rw [h, zero_mul]
  have one : ∑ c : Finset V, ∏ v, F.gfac z v (decide (v ∈ c)) (S ∩ inc F.edges v).card = 1 := by
    have e : ∏ v, (F.gfac z v true (S ∩ inc F.edges v).card +
        F.gfac z v false (S ∩ inc F.edges v).card) = 1 :=
      prod_eq_one fun v _ => F.gfac_sum z hz hz1 v (F.bit_01 h v)
    rw [prod_add, powerset_univ] at e
    refine Eq.trans (sum_congr rfl fun c _ => ?_) e
    rw [← prod_sdiff (subset_univ c), mul_comm]
    congr 1
    · exact prod_congr rfl fun v hv => by rw [decide_eq_true hv]
    · exact prod_congr rfl fun v hv => by rw [decide_eq_false (mem_sdiff.1 hv).2]
  rw [one, mul_one]

lemma kap_sum (hz : 0 ≤ z) (hz1 : z ≤ 1) : ∑ c, F.kap z c = 1 := by
  unfold kap
  rw [sum_comm]
  simp only [F.Wc_sum z hz hz1]
  exact F.law0_sum

/-- The conditioned law is a vertex product (the constant is given to `v0`). -/
lemma muc_gw (v0 : V) (c : Finset V) (S : Finset (Sym2 V)) :
    gw F.edges (fun v T => F.phi v T *
      (F.gfac z v (decide (v ∈ c)) T.card * (if v = v0 then (F.kap z c)⁻¹ else 1))) S = F.muc z c S := by
  unfold gw muc Wc
  rw [← F.gw_phi]
  unfold gw
  rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ v0, if_pos (mem_univ _), div_eq_mul_inv,
    mul_assoc]

/-- The redrawn law is determined by its local marginals. -/
lemma muc_fweight [Nonempty V] {c : Finset V} (h : 0 < F.kap z c) {S : Finset (Sym2 V)} (hS : S ⊆ F.edges) :
    fweight F.edges (xm F.edges (F.muc z c)) (Pm F.edges (F.muc z c)) S = F.muc z c S := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  set φ : V → Finset (Sym2 V) → ℝ := fun v T => F.phi v T *
    (F.gfac z v (decide (v ∈ c)) T.card * (if v = v0 then (F.kap z c)⁻¹ else 1)) with hφ
  have e : gw F.edges φ = F.muc z c := funext fun S => F.muc_gw z v0 c S
  have φ0 : ∀ v T, 0 ≤ φ v T := fun v T => by
    refine mul_nonneg (F.phi_nonneg _ _) (mul_nonneg (F.gfac_nonneg _ _ _ _) ?_)
    split_ifs
    exacts [inv_nonneg.2 h.le, zero_le_one]
  have := fweight_of_gw F.edges F.loopless F.acyc φ φ0 (by rw [e]; exact F.muc_sum z h) S hS
  rwa [e] at this

/-! ## The degrees under the conditioned law -/

/-- The new probability of a double. -/
noncomputable def qc (c : Finset V) (u : V) : ℝ :=
  if 0 < F.q u then ∑ S ∈ F.edges.powerset, (if (S ∩ inc F.edges u).card = 2 then F.muc z c S else 0)
  else 0

noncomputable def wc (c : Finset V) (j : V) : ℝ :=
  if F.par j = none then 0 else xm F.edges (F.muc z c) (F.pe j)

lemma xm_nonneg (c : Finset V) (e : Sym2 V) : 0 ≤ xm F.edges (F.muc z c) e :=
  sum_nonneg fun S _ => by split_ifs; exacts [F.muc_nonneg _ _ _, le_rfl]

lemma xm_le_one {c : Finset V} (h : 0 < F.kap z c) (e : Sym2 V) : xm F.edges (F.muc z c) e ≤ 1 := by
  rw [← F.muc_sum z h]
  exact sum_le_sum fun S _ => by split_ifs; exacts [le_rfl, F.muc_nonneg _ _ _]

lemma wc_nonneg (c : Finset V) (j : V) : 0 ≤ F.wc z c j := by
  unfold wc; split_ifs; exacts [le_rfl, F.xm_nonneg _ _ _]

/-- The expected degree is the sum of the new weights at `u`. -/
lemma deg_mean (c : Finset V) (u : V) :
    ∑ S ∈ F.edges.powerset, F.muc z c S * ((S ∩ inc F.edges u).card : ℝ) =
      F.wc z c u + ∑ j ∈ univ.filter (fun j => F.par j = some u), F.wc z c j := by
  have a : ∑ S ∈ F.edges.powerset, F.muc z c S * ((S ∩ inc F.edges u).card : ℝ) =
      ∑ e ∈ inc F.edges u, xm F.edges (F.muc z c) e := by
    unfold xm
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_comm, inter_comm]
  have kids : ∑ e ∈ (F.ch u).image F.pe, xm F.edges (F.muc z c) e =
      ∑ j ∈ univ.filter (fun j => F.par j = some u), F.wc z c j := by
    rw [sum_image fun i hi j hj e => F.pe_inj (F.pe_ch hi).1 (F.pe_ch hj).1 e]
    exact sum_congr rfl fun j hj => (if_neg (F.pe_ch hj).1).symm
  rw [a, F.inc_edges]
  unfold wc
  split_ifs with h
  · rw [empty_union, zero_add]; exact kids
  · rw [← insert_eq, sum_insert (F.pe_notMem h)]
    congr 1

lemma supp_card {c : Finset V} {S : Finset (Sym2 V)} (h : F.muc z c S ≠ 0) (u : V) :
    (0 < F.q u → 1 ≤ (S ∩ inc F.edges u).card ∧ (S ∩ inc F.edges u).card ≤ 2 ∧
      ((S ∩ inc F.edges u).card = 2 → F.pe u ∈ S ∩ inc F.edges u)) ∧
    (¬ 0 < F.q u → (S ∩ inc F.edges u).card ≤ 1) :=
  (F.loc_props u).2.2.2.2 _ (F.law0_support (F.muc_supp z h) u)

lemma qc_nonneg (c : Finset V) (u : V) : 0 ≤ F.qc z c u := by
  unfold qc
  split_ifs
  · exact sum_nonneg fun S _ => by split_ifs; exacts [F.muc_nonneg _ _ _, le_rfl]
  · exact le_rfl

lemma qc_pos {c : Finset V} {u : V} (h : 0 < F.qc z c u) : 0 < F.q u := by
  unfold qc at h
  split_ifs at h with c'
  · exact c'
  · exact absurd h (lt_irrefl 0)

lemma mean_reg {c : Finset V} (h : 0 < F.kap z c) {u : V} (hu : 0 < F.q u) :
    ∑ S ∈ F.edges.powerset, F.muc z c S * ((S ∩ inc F.edges u).card : ℝ) = 1 + F.qc z c u := by
  unfold qc
  rw [if_pos hu, ← F.muc_sum z h, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rcases eq_or_ne (F.muc z c S) 0 with q | q
  · rw [q]; simp
  obtain ⟨c1, c2, -⟩ := (F.supp_card z q u).1 hu
  have : (S ∩ inc F.edges u).card = 1 ∨ (S ∩ inc F.edges u).card = 2 := by omega
  rcases this with e | e <;> rw [e] <;> simp [two_mul, mul_two]

lemma qc_le_wc {c : Finset V} {u : V} : F.qc z c u ≤ F.wc z c u := by
  unfold qc
  split_ifs with hu
  swap
  · exact F.wc_nonneg _ _ _
  have pn := F.par_of_reg hu
  unfold wc xm
  rw [if_neg pn]
  refine sum_le_sum fun S _ => ?_
  split_ifs with a b
  · exact le_rfl
  · rcases eq_or_ne (F.muc z c S) 0 with q | q
    · rw [q]
    exact absurd (mem_inter.1 (((F.supp_card z q u).1 hu).2.2 a)).1 b
  · exact F.muc_nonneg _ _ _
  · exact le_rfl

/-! ## The price of the certificates -/

/-- **The certificate lemma**: on `P`, the probability of a double is at most `q / z`. -/
lemma qc_le (hz : 0 < z) (hz1 : z < 1) {c : Finset V} (h : 0 < F.kap z c) {u0 : V} (hP : F.isP u0 = true) :
    F.qc z c u0 ≤ F.q u0 / z := by
  classical
  by_cases hu : 0 < F.q u0
  swap
  · unfold qc
    rw [if_neg hu]
    exact div_nonneg (F.q_nonneg _) hz.le
  -- `u0` is not certified
  have nc : u0 ∉ c := by
    intro m
    refine h.ne' (sum_eq_zero fun S _ => ?_)
    unfold Wc
    rw [prod_eq_zero (f := fun v => F.gfac z v (decide (v ∈ c)) (S ∩ inc F.edges v).card) (mem_univ u0)
      (by rw [F.gfac_P z hP, decide_eq_true m]; rfl), mul_zero]
  have zi : 1 ≤ z⁻¹ := (one_le_inv₀ hz).2 hz1.le
  -- the increasing factors
  set lo : V → ℝ := fun v => if F.isP v then 1 else if v ∈ c then 0 else 1 with hlo
  set hi : V → ℝ := fun v => if F.isP v then z⁻¹ else if v ∈ c then z⁻¹ else 1 with hhi
  set f : V → ℕ → ℝ := fun v d => max 0 (lo v + (hi v - lo v) * F.bitc v d) with hf
  have lo0 : ∀ v, 0 ≤ lo v := fun v => by simp only [hlo]; split_ifs <;> norm_num
  have lohi : ∀ v, lo v ≤ hi v := fun v => by
    simp only [hlo, hhi]; split_ifs <;> linarith
  have fval : ∀ v d, F.bitc v d = 0 ∨ F.bitc v d = 1 →
      f v d = lo v + (hi v - lo v) * F.bitc v d := by
    intro v d hb
    simp only [hf]
    refine max_eq_right ?_
    rcases hb with e | e <;> rw [e]
    · rw [mul_zero, add_zero]; exact lo0 v
    · rw [mul_one]; linarith [lo0 v, lohi v]
  set g : Finset V → V → ℕ → ℝ := fun U v d => if v ∈ U then f v d else 1 with hg
  set ν : Finset V → Finset (Sym2 V) → ℝ := fun U =>
    gw F.edges (fun v T => F.phi v T * g U v T.card) with hν
  have g0 : ∀ U v d, 0 ≤ g U v d := fun U v d => by
    simp only [hg, hf]; split_ifs
    exacts [le_max_left _ _, zero_le_one]
  have νval : ∀ U S, ν U S = F.law0 S * ∏ v ∈ U, f v (S ∩ inc F.edges v).card := by
    intro U S
    simp only [hν, gw, prod_mul_distrib, hg]
    rw [prod_ite_mem, univ_inter, ← F.gw_phi]
    rfl
  have ν0 : ∀ U S, 0 ≤ ν U S := fun U S =>
    gw_nonneg (fun v T => mul_nonneg (F.phi_nonneg _ _) (g0 _ _ _)) S
  -- each factor can only decrease the mean of the bit of `u0`
  have bound : ∀ U : Finset V, u0 ∉ U →
      ∑ S ∈ F.edges.powerset, ν U S * F.bit u0 S ≤ F.q u0 * ∑ S ∈ F.edges.powerset, ν U S := by
    intro U
    induction U using Finset.induction with
    | empty =>
      intro _
      have e : ∀ S, ν ∅ S = F.law0 S := fun S => by rw [νval, prod_empty, mul_one]
      simp only [e]
      rw [F.law0_sum, mul_one]
      have val : ∀ S ∈ F.edges.powerset, F.law0 S * F.bit u0 S =
          F.law0 S * ((S ∩ inc F.edges u0).card : ℝ) - F.law0 S := by
        intro S _
        have s : F.sig u0 = 1 := if_pos hP
        have r : F.rg u0 = 1 := if_pos hu
        unfold bit bitc
        rw [s, r]; ring
      rw [sum_congr rfl val, sum_sub_distrib, F.law0_sum]
      have mean : ∑ S ∈ F.edges.powerset, F.law0 S * ((S ∩ inc F.edges u0).card : ℝ) = 1 + F.q u0 := by
        rw [F.law0_local u0 (fun T => (T.card : ℝ)), ← F.reg' hu, ← F.sum_inc]
        have : ∀ T ∈ (inc F.edges u0).powerset, F.loc u0 T * (T.card : ℝ) =
            ∑ e ∈ inc F.edges u0, if e ∈ T then F.loc u0 T else 0 := by
          intro T hT
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hT), sum_const,
            nsmul_eq_mul, mul_comm]
        rw [sum_congr rfl this, sum_comm]
        exact sum_congr rfl fun e he => (F.loc_props u0).2.2.1 e he
      rw [mean]; linarith
    | insert v U vU ih =>
      intro hm
      rw [mem_insert, not_or] at hm
      have IH := ih hm.2
      have cov := F.bit_cov (g U) (g0 U) hm.1
      change wcov F.edges.powerset (ν U) (F.bit u0) (F.bit v) ≤ 0 at cov
      unfold wcov at cov
      have val : ∀ S, ν (insert v U) S = lo v * ν U S + (hi v - lo v) * (ν U S * F.bit v S) := by
        intro S
        rw [νval, νval, prod_insert vU]
        rcases eq_or_ne (F.law0 S) 0 with q | q
        · rw [q]; ring
        rw [fval v _ (F.bit_01 q v)]
        unfold bit; ring
      have a1 : ∑ S ∈ F.edges.powerset, ν (insert v U) S =
          lo v * (∑ S ∈ F.edges.powerset, ν U S) +
            (hi v - lo v) * ∑ S ∈ F.edges.powerset, ν U S * F.bit v S := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun S _ => val S
      have a2 : ∑ S ∈ F.edges.powerset, ν (insert v U) S * F.bit u0 S =
          lo v * (∑ S ∈ F.edges.powerset, ν U S * F.bit u0 S) +
            (hi v - lo v) * ∑ S ∈ F.edges.powerset, ν U S * (F.bit u0 S * F.bit v S) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun S _ => by rw [val S]; ring
      set Z := ∑ S ∈ F.edges.powerset, ν U S with hZ
      set A := ∑ S ∈ F.edges.powerset, ν U S * F.bit u0 S with hA
      set Bv := ∑ S ∈ F.edges.powerset, ν U S * F.bit v S
      set C := ∑ S ∈ F.edges.powerset, ν U S * (F.bit u0 S * F.bit v S)
      have Z0 : 0 ≤ Z := sum_nonneg fun S _ => ν0 _ _
      have le : ∀ S ∈ F.edges.powerset, ν (insert v U) S ≤ hi v * ν U S := by
        intro S _
        rcases eq_or_ne (F.law0 S) 0 with q | q
        · rw [νval, νval, q]; simp
        rw [val S]
        have b : F.bit v S ≤ 1 := by rcases F.bit_01 q v with e | e <;> rw [e]; norm_num
        have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (ν0 U S) b) (sub_nonneg.2 (lohi v))
        linarith
      rcases Z0.eq_or_lt with z0 | z0
      · have Z' : ∑ S ∈ F.edges.powerset, ν (insert v U) S = 0 := by
          refine le_antisymm ((sum_le_sum le).trans_eq ?_) (sum_nonneg fun S _ => ν0 _ _)
          rw [← mul_sum, ← hZ, ← z0, mul_zero]
        have each := (sum_eq_zero_iff_of_nonneg fun S _ => ν0 _ _).1 Z'
        rw [Z', mul_zero, sum_eq_zero fun S hS => by rw [each S hS, zero_mul]]
      have key : Z * (∑ S ∈ F.edges.powerset, ν (insert v U) S * F.bit u0 S) ≤
          Z * (F.q u0 * ∑ S ∈ F.edges.powerset, ν (insert v U) S) := by
        rw [a1, a2]
        have d0 : 0 ≤ hi v - lo v := sub_nonneg.2 (lohi v)
        have m1 := mul_le_mul_of_nonneg_left (show Z * C ≤ A * Bv by linarith) d0
        have Bv0 : 0 ≤ Bv := sum_nonneg fun S _ => by
          rcases eq_or_ne (F.law0 S) 0 with q | q
          · rw [νval, q, zero_mul, zero_mul]
          exact mul_nonneg (ν0 _ _) (by rcases F.bit_01 q v with e | e <;> rw [e]; norm_num)
        have m2 := mul_le_mul_of_nonneg_right IH
          (add_nonneg (mul_nonneg (lo0 v) Z0) (mul_nonneg d0 Bv0))
        nlinarith
      exact le_of_mul_le_mul_left key z0
  -- the factor of `u0` last
  set U := univ.erase u0 with hUdef
  have u0U : u0 ∉ U := notMem_erase _ _
  have A := bound U u0U
  set K : ℝ := ∑ v, ((1 - F.sig v) / 2 - F.sig v * F.rg v) with hK
  set κ : V → ℝ := fun v => if F.isP v then 1 else if v ∈ c then 1 - z else 1 with hκ
  have zpow : ∀ (t : Finset V) (a : V → ℝ), ∏ v ∈ t, z ^ a v = z ^ ∑ v ∈ t, a v := by
    intro t a
    induction t using Finset.induction with
    | empty => rw [prod_empty, sum_empty, Real.rpow_zero]
    | insert v t hv ih => rw [prod_insert hv, sum_insert hv, ih, ← Real.rpow_add hz]
  have weight : ∀ S ∈ F.edges.powerset, F.Wc z c S =
      (∏ v ∈ U, κ v) * z ^ K * (ν U S * z ^ (-(F.bit u0 S))) := by
    intro S hS
    rcases eq_or_ne (F.law0 S) 0 with q | q
    · unfold Wc
      rw [νval, q]; ring
    have per : ∀ v ∈ U, F.gfac z v (decide (v ∈ c)) (S ∩ inc F.edges v).card =
        κ v * f v (S ∩ inc F.edges v).card * z ^ F.bit v S := by
      intro v _
      have b := F.bit_01 q v
      rw [fval v _ b]
      have b' : F.bitc v (S ∩ inc F.edges v).card = F.bit v S := rfl
      rw [b']
      cases hP' : F.isP v
      · rw [F.gfac_Q z hP' _ hz.le hz1.le (b' ▸ b), b']
        simp only [hκ, hlo, hhi, hP', Bool.false_eq_true, if_false]
        by_cases m : v ∈ c
        · rcases b with e | e <;> rw [e] <;> simp [m, Real.rpow_one, Real.rpow_zero]
          field_simp
        · rcases b with e | e <;> rw [e] <;> simp [m, Real.rpow_one, Real.rpow_zero]
      · have vc : v ∉ c := by
          intro m
          refine h.ne' (sum_eq_zero fun S _ => ?_)
          unfold Wc
          rw [prod_eq_zero (f := fun v => F.gfac z v (decide (v ∈ c)) (S ∩ inc F.edges v).card) (mem_univ v)
            (by rw [F.gfac_P z hP', decide_eq_true m]; rfl), mul_zero]
        rw [F.gfac_P z hP', decide_eq_false vc]
        simp only [hκ, hlo, hhi, hP', if_true, Bool.false_eq_true, if_false]
        rcases b with e | e <;> rw [e] <;> simp [Real.rpow_one, Real.rpow_zero]
        field_simp
    have own : F.gfac z u0 (decide (u0 ∈ c)) (S ∩ inc F.edges u0).card = 1 := by
      rw [F.gfac_P z hP, decide_eq_false nc]; rfl
    have total : ∑ v ∈ U, F.bit v S = K - F.bit u0 S := by
      rw [hK, ← F.bit_total (mem_powerset.1 hS), ← sum_erase_add univ _ (mem_univ u0), ← hUdef]
      ring
    unfold Wc
    rw [← mul_prod_erase univ _ (mem_univ u0), own, one_mul, ← hUdef, prod_congr rfl per,
      prod_mul_distrib, prod_mul_distrib, zpow, total, νval, sub_eq_add_neg, Real.rpow_add hz]
    ring
  -- conclusion
  have κpos : 0 < (∏ v ∈ U, κ v) * z ^ K := by
    refine mul_pos (prod_pos fun v _ => ?_) (Real.rpow_pos_of_pos hz _)
    simp only [hκ]; split_ifs <;> linarith
  set Cst := (∏ v ∈ U, κ v) * z ^ K with hCst
  set Z := ∑ S ∈ F.edges.powerset, ν U S with hZ
  set a := ∑ S ∈ F.edges.powerset, ν U S * F.bit u0 S with ha
  have a0 : 0 ≤ a := sum_nonneg fun S _ => by
    rcases eq_or_ne (F.law0 S) 0 with q | q
    · rw [νval, q, zero_mul, zero_mul]
    exact mul_nonneg (ν0 _ _) (by rcases F.bit_01 q u0 with e | e <;> rw [e]; norm_num)
  have W2 : ∀ S ∈ F.edges.powerset, F.Wc z c S =
      Cst * (ν U S + (z⁻¹ - 1) * (ν U S * F.bit u0 S)) := by
    intro S hS
    rw [weight S hS]
    rcases eq_or_ne (F.law0 S) 0 with q | q
    · rw [νval, q]; ring
    rcases F.bit_01 q u0 with e | e <;> rw [e]
    · rw [neg_zero, Real.rpow_zero]; ring
    · rw [Real.rpow_neg_one]; ring
  have kv : F.kap z c = Cst * (Z + (z⁻¹ - 1) * a) := by
    unfold kap
    rw [sum_congr rfl W2, ← mul_sum, sum_add_distrib, ← mul_sum]
  have num : ∑ S ∈ F.edges.powerset, (if (S ∩ inc F.edges u0).card = 2 then F.Wc z c S else 0) =
      Cst * (z⁻¹ * a) := by
    rw [ha, mul_sum, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rcases eq_or_ne (F.law0 S) 0 with q | q
    · have : F.Wc z c S = 0 := by unfold Wc; rw [q, zero_mul]
      rw [this, νval, q]; simp
    have c' := (F.loc_props u0).2.2.2.2 _ (F.law0_support q u0)
    have s : F.sig u0 = 1 := if_pos hP
    have r : F.rg u0 = 1 := if_pos hu
    have bv : F.bit u0 S = ((S ∩ inc F.edges u0).card : ℝ) - 1 := by
      unfold bit bitc; rw [s, r]; ring
    obtain ⟨c1, c2, -⟩ := c'.1 hu
    have : (S ∩ inc F.edges u0).card = 1 ∨ (S ∩ inc F.edges u0).card = 2 := by omega
    rcases this with e | e
    · rw [if_neg (by omega), bv, e]; simp
    · have b1 : F.bit u0 S = 1 := by rw [bv, e]; norm_num
      rw [if_pos e, weight S hS, b1, Real.rpow_neg_one]; ring
  have val : F.qc z c u0 = z⁻¹ * a / (Z + (z⁻¹ - 1) * a) := by
    unfold qc muc
    rw [if_pos hu]
    have : ∀ S, (if (S ∩ inc F.edges u0).card = 2 then F.Wc z c S / F.kap z c else 0) =
        (if (S ∩ inc F.edges u0).card = 2 then F.Wc z c S else 0) / F.kap z c := by
      intro S; split_ifs <;> simp
    simp only [this]
    rw [← sum_div, num, kv, mul_div_mul_left _ _ κpos.ne']
  have den : 0 < Z + (z⁻¹ - 1) * a := by
    have := h
    rw [kv] at this
    exact (mul_pos_iff_of_pos_left κpos).1 this
  rw [val, div_le_iff₀ den]
  have Z0 : 0 ≤ Z := sum_nonneg fun S _ => ν0 _ _
  have q0 := F.q_nonneg u0
  have m : 0 ≤ (z⁻¹ - 1) * a := mul_nonneg (by linarith) a0
  have h1 : z⁻¹ * a ≤ z⁻¹ * (F.q u0 * Z) := mul_le_mul_of_nonneg_left A (by positivity)
  have h2 : z⁻¹ * (F.q u0 * Z) ≤ F.q u0 / z * (Z + (z⁻¹ - 1) * a) := by
    have : F.q u0 / z = z⁻¹ * F.q u0 := by rw [div_eq_inv_mul]
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) q0) (by positivity)
  exact h1.trans h2

/-! ## The redrawn forest -/

variable (hz : 0 < z) (hz1 : z < 1) {q0 qb : ℝ} (q00 : 0 ≤ q0) (hq0 : ∀ v, F.isP v = true → F.q v ≤ q0)
  (hqb : q0 / z ≤ qb) (h36 : q0 / z ≤ 1 / 36)

/-- The forest redrawn with the new probabilities (`F` itself on a null event). -/
noncomputable def Gc (hz : 0 < z) (hz1 : z < 1) (q00 : 0 ≤ q0) (hq0 : ∀ v, F.isP v = true → F.q v ≤ q0)
    (h36 : q0 / z ≤ 1 / 36) (c : Finset V) : SForest V :=
  if h : 0 < F.kap z c then
    { par := F.par
      depth := F.depth
      depth_par := F.depth_par
      isP := F.isP
      isP_par := F.isP_par
      w := F.wc z c
      q := F.qc z c
      w_nonneg := F.wc_nonneg z c
      w_le := fun v => by
        unfold wc; split_ifs
        exacts [zero_le_one, F.xm_le_one z h _]
      q_nonneg := F.qc_nonneg z c
      root := fun v hv => by
        refine ⟨if_pos hv, ?_⟩
        unfold qc
        rw [if_neg (by rw [(F.root v hv).2]; exact lt_irrefl 0)]
      ord := fun v hv => by
        rw [← F.deg_mean, ← F.muc_sum z h]
        refine sum_le_sum fun S hS => ?_
        rcases eq_or_ne (F.muc z c S) 0 with q | q
        · rw [q, zero_mul]
        refine mul_le_of_le_one_right (F.muc_nonneg _ _ _) ?_
        have le : (S ∩ inc F.edges v).card ≤ 1 := by
          by_cases hu : 0 < F.q v
          · obtain ⟨-, c2, -⟩ := (F.supp_card z q v).1 hu
            by_contra c3
            have e2 : (S ∩ inc F.edges v).card = 2 := by omega
            have pos : 0 < F.qc z c v := by
              unfold qc
              rw [if_pos hu]
              refine lt_of_lt_of_le ((F.muc_nonneg z c S).lt_of_ne' q) (le_trans (le_of_eq ?_)
                (single_le_sum (f := fun S => if (S ∩ inc F.edges v).card = 2 then F.muc z c S else 0)
                  (fun S _ => by split_ifs; exacts [F.muc_nonneg _ _ _, le_rfl])
                  hS))
              exact (if_pos e2).symm
            exact pos.ne' hv
          · exact (F.supp_card z q v).2 hu
        exact_mod_cast le
      reg := fun v hv => by
        rw [← F.deg_mean]
        exact F.mean_reg z h (F.qc_pos z hv)
      q_le := fun v => F.qc_le_wc z
      q_small := fun v hv => by
        refine (F.qc_le z hz hz1 h hv).trans (le_trans ?_ h36)
        exact div_le_div_of_nonneg_right (hq0 v hv) hz.le }
  else F

/-! ## The local laws of the redrawn forest -/

section Local

variable {c : Finset V} (h : 0 < F.kap z c)
include h

lemma Gc_edges :
    (F.Gc z hz hz1 q00 hq0 h36 c).edges = F.edges ∧ (F.Gc z hz hz1 q00 hq0 h36 c).pe = F.pe ∧
      (F.Gc z hz hz1 q00 hq0 h36 c).nonroot = F.nonroot ∧ (F.Gc z hz hz1 q00 hq0 h36 c).par = F.par ∧
      (F.Gc z hz hz1 q00 hq0 h36 c).w = F.wc z c ∧ (F.Gc z hz hz1 q00 hq0 h36 c).q = F.qc z c := by
  unfold Gc
  rw [dif_pos h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma Gc_xw {e : Sym2 V} (he : e ∈ F.edges) :
    (F.Gc z hz hz1 q00 hq0 h36 c).xw e = xm F.edges (F.muc z c) e := by
  obtain ⟨ee, epe, -, epar, ew, -⟩ := F.Gc_edges z hz hz1 q00 hq0 h36 h
  obtain ⟨j, hj, rfl⟩ := mem_image.1 he
  have pn := F.mem_nonroot.1 hj
  have pn' : (F.Gc z hz hz1 q00 hq0 h36 c).par j ≠ none := by rw [epar]; exact pn
  have := (F.Gc z hz hz1 q00 hq0 h36 c).xw_pe pn'
  rw [epe, ew] at this
  rw [this]
  exact if_neg pn

/-- The local marginal at `u` of the conditioned law is the local law of the redrawn forest. -/
lemma Gc_loc (u : V) {T : Finset (Sym2 V)} (hT : T ⊆ inc F.edges u) :
    (F.Gc z hz hz1 q00 hq0 h36 c).loc u T = Pm F.edges (F.muc z c) u T := by
  set G := F.Gc z hz hz1 q00 hq0 h36 c with hG
  obtain ⟨ee, epe, -, epar, ew, eq⟩ := F.Gc_edges z hz hz1 q00 hq0 h36 h
  rw [← hG] at ee epe epar ew eq
  set I := inc F.edges u with hI
  set x' := xm F.edges (F.muc z c) with hx'
  set P := Pm F.edges (F.muc z c) u with hP
  have xI : ∀ e ∈ I, G.xw e = x' e := fun e he => F.Gc_xw z hz hz1 q00 hq0 h36 h (mem_inc.1 he).1
  have tot : ∑ S ∈ F.edges.powerset, F.muc z c S = 1 := F.muc_sum z h
  have Psum : ∀ f : Finset (Sym2 V) → ℝ,
      ∑ T ∈ I.powerset, P T * f T = ∑ S ∈ F.edges.powerset, F.muc z c S * f (S ∩ I) := by
    intro f
    simp only [hP, Pm, ← hI, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_ite_eq I.powerset (S ∩ I), if_pos (mem_powerset.2 inter_subset_right)]
  have P0 : ∀ T, 0 ≤ P T := fun T => sum_nonneg fun S _ => by
    split_ifs; exacts [F.muc_nonneg _ _ _, le_rfl]
  have Psupp : ∀ T, P T ≠ 0 → ∃ S, S ⊆ F.edges ∧ F.muc z c S ≠ 0 ∧ S ∩ I = T := by
    intro T hT
    obtain ⟨S, mS, hS⟩ := exists_ne_zero_of_sum_ne_zero hT
    split_ifs at hS with a
    · exact ⟨S, mem_powerset.1 mS, hS, a⟩
    · exact absurd rfl hS
  have Pone : ∑ T ∈ I.powerset, P T = 1 := by
    have := Psum (fun _ => 1)
    simp only [mul_one] at this
    rw [this, tot]
  have Pmarg : ∀ e ∈ I, ∑ T ∈ I.powerset, (if e ∈ T then P T else 0) = x' e := by
    intro e he
    have := Psum (fun T => if e ∈ T then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at this
    rw [this]
    refine sum_congr rfl fun S _ => ?_
    exact if_congr (by rw [mem_inter]; exact ⟨fun a => a.1, fun a => ⟨a, he⟩⟩) rfl rfl
  have eqinc : inc G.edges u = I := by rw [ee]
  have eqq : G.q u = F.qc z c u := by rw [eq]
  unfold loc
  rw [eqinc]
  split_ifs with hq
  swap
  · -- ordinary: at most one edge
    have q0' : F.qc z c u = 0 := le_antisymm (by rw [← eqq]; exact not_lt.1 hq) (F.qc_nonneg z c u)
    have card1 : ∀ T, P T ≠ 0 → T.card ≤ 1 := by
      intro T hT
      obtain ⟨S, sub, hS, rfl⟩ := Psupp T hT
      by_cases hu : 0 < F.q u
      · obtain ⟨-, c2, -⟩ := (F.supp_card z hS u).1 hu
        by_contra c3
        have e2 : (S ∩ I).card = 2 := by rw [hI] at c3 ⊢; omega
        have : F.muc z c S ≤ F.qc z c u := by
          unfold qc
          rw [if_pos hu]
          refine le_trans (le_of_eq (if_pos e2).symm) (single_le_sum
            (f := fun S => if (S ∩ inc F.edges u).card = 2 then F.muc z c S else 0)
            (fun S _ => by split_ifs; exacts [F.muc_nonneg _ _ _, le_rfl]) (mem_powerset.2 sub))
        exact hS (le_antisymm (q0' ▸ this) (F.muc_nonneg _ _ _))
      · exact (F.supp_card z hS u).2 hu
    have one : ∀ e ∈ I, P {e} = x' e := by
      intro e he
      rw [← Pmarg e he, sum_eq_single {e}]
      · rw [if_pos (mem_singleton_self _)]
      · intro T _ ne
        split_ifs with a
        swap
        · rfl
        by_contra c3
        refine ne (eq_singleton_iff_unique_mem.2 ⟨a, fun f hf => ?_⟩)
        exact card_le_one.1 (card1 T c3) f hf e a
      · exact fun a => absurd (mem_powerset.2 (singleton_subset_iff.2 he)) a
    have ov : ∀ i ∈ insertNone I, ordA i ⊆ I := ordA_sub I
    rcases T.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · have a : ordLaw I G.xw ∅ = 1 - ∑ e ∈ I, G.xw e := by
        unfold ordLaw atoms
        rw [sum_insertNone, sum_eq_zero fun e _ => if_neg (show (∅ : Finset (Sym2 V)) ≠ ordA (some e) from (singleton_ne_empty e).symm), add_zero]
        exact if_pos rfl
      have b : P ∅ + ∑ e ∈ I, P {e} = 1 := by
        rw [← Pone]
        have img : insert ∅ (I.image fun e => ({e} : Finset (Sym2 V))) ⊆ I.powerset := by
          refine insert_subset (empty_mem_powerset _) fun T hT => ?_
          obtain ⟨e, he, rfl⟩ := mem_image.1 hT
          exact mem_powerset.2 (singleton_subset_iff.2 he)
        rw [← sum_subset img, sum_insert, sum_image]
        · exact fun a _ b _ e => singleton_injective e
        · rw [mem_image]
          rintro ⟨e, -, c3⟩
          exact singleton_ne_empty e c3
        · intro T hT hn
          by_contra c3
          have := card1 T c3
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with d | d
          · exact hn (mem_insert.2 (Or.inl (card_eq_zero.1 d)))
          · obtain ⟨e, rfl⟩ := card_eq_one.1 d
            exact hn (mem_insert_of_mem (mem_image_of_mem _
              (singleton_subset_iff.1 (mem_powerset.1 hT))))
      rw [a, sum_congr rfl xI, ← sum_congr rfl one]
      linarith
    · by_cases d : T.card ≤ 1
      · have : T = {e} := eq_singleton_iff_unique_mem.2 ⟨he, fun f hf => card_le_one.1 d f hf e he⟩
        subst this
        have eI : e ∈ I := singleton_subset_iff.1 hT
        rw [one e eI, ← xI e eI]
        unfold ordLaw atoms
        rw [sum_insertNone, sum_eq_single e]
        · rw [if_neg (show ({e} : Finset (Sym2 V)) ≠ ordA none from singleton_ne_empty e), zero_add]
          exact if_pos rfl
        · exact fun f _ ne => if_neg fun c3 => ne (singleton_injective c3).symm
        · exact fun c3 => absurd eI c3
      · have l : ordLaw I G.xw T = 0 := by
          by_contra c3
          exact d (ord_card _ _ c3)
        have r : P T = 0 := by
          by_contra c3
          exact d (card1 T c3)
        rw [l, r]
  · -- regular: the identity of the child does not see the parent
    have hu : 0 < F.q u := F.qc_pos z (eqq ▸ hq)
    have pn := F.par_of_reg hu
    set p := F.pe u with hp
    have pI : p ∈ I := F.pe_mem_inc pn
    have Gp : G.pe u = p := by rw [epe]
    rw [Gp]
    have supp : ∀ T, P T ≠ 0 → T = {p} ∨ (∃ y ∈ I.erase p, T = {y}) ∨
        ∃ y ∈ I.erase p, T = {p, y} := by
      intro T hT
      obtain ⟨S, sub, hS, rfl⟩ := Psupp T hT
      obtain ⟨c1, c2, c3⟩ := (F.supp_card z hS u).1 hu
      rw [← hI] at c1 c2 c3
      have sub : S ∩ I ⊆ I := inter_subset_right
      have : (S ∩ I).card = 1 ∨ (S ∩ I).card = 2 := by omega
      rcases this with d | d
      · obtain ⟨y, hy⟩ := card_eq_one.1 d
        by_cases c4 : y = p
        · exact Or.inl (c4 ▸ hy)
        · exact Or.inr (Or.inl ⟨y, mem_erase.2 ⟨c4, sub (hy ▸ mem_singleton_self _)⟩, hy⟩)
      · have pm := c3 d
        have : ((S ∩ I).erase p).card = 1 := by rw [card_erase_of_mem pm, d]
        obtain ⟨y, hy⟩ := card_eq_one.1 this
        have ym := mem_erase.1 (show y ∈ (S ∩ I).erase p from hy ▸ mem_singleton_self _)
        refine Or.inr (Or.inr ⟨y, mem_erase.2 ⟨ym.1, sub ym.2⟩, ?_⟩)
        rw [← insert_erase pm, hy]
    -- the tree factorisation at `u`
    obtain ⟨v0⟩ : Nonempty V := ⟨u⟩
    set φ : V → Finset (Sym2 V) → ℝ := fun v T => F.phi v T *
      (F.gfac z v (decide (v ∈ c)) T.card * (if v = v0 then (F.kap z c)⁻¹ else 1)) with hφ
    have e : gw F.edges φ = F.muc z c := funext fun S => F.muc_gw z v0 c S
    have φ0 : ∀ v T, 0 ≤ φ v T := fun v T => by
      refine mul_nonneg (F.phi_nonneg _ _) (mul_nonneg (F.gfac_nonneg _ _ _ _) ?_)
      split_ifs
      exacts [inv_nonneg.2 h.le, zero_le_one]
    obtain ⟨K, m, -, -, loc⟩ := local_tilt F.loopless F.acyc φ0 u
    rw [← hI] at loc
    have Pv : ∀ T ⊆ I, P T = K * tilt I (φ u) m (fun _ => 1) T := by
      intro T hT
      have l := loc (fun U => if U = T then 1 else 0)
      rw [e] at l
      simp only [mul_ite, mul_one, mul_zero] at l
      rw [sum_ite_eq' I.powerset T, if_pos (mem_powerset.2 hT)] at l
      exact l
    set g : ℕ → ℝ := fun d => F.gfac z u (decide (u ∈ c)) d * (if u = v0 then (F.kap z c)⁻¹ else 1) with hg
    set pr : Finset (Sym2 V) → ℝ := fun T =>
      ∏ e ∈ I, F.fac u e (decide (e ∈ T)) * m e (decide (e ∈ T)) with hpr
    have Pv' : ∀ T ⊆ I, P T = K * (F.loc u T * pr T * g T.card) := by
      intro T hT
      rw [Pv T hT]
      simp only [tilt, hφ, phi, ← hI, hg, hpr, prod_mul_distrib]
      ring
    have Floc : F.loc u = regLaw I p F.xw := if_pos hu
    set R := I.erase p with hR
    have l1 : ∀ y ∈ R, F.loc u {y} = (1 - F.xw p) * F.xw y / ∑ e ∈ R, F.xw e := by
      intro y hy
      have yp : y ≠ p := (mem_erase.1 hy).1
      rw [Floc]
      unfold regLaw atoms regJ
      rw [sum_disjSum, sum_disjSum, Fintype.sum_unique, ← hR, sum_eq_single y, sum_eq_zero, add_zero]
      · rw [if_neg (show ({y} : Finset (Sym2 V)) ≠ regA p (Sum.inl default) from
          fun c3 => yp (singleton_injective c3)), zero_add]
        exact if_pos rfl
      · intro a _
        refine if_neg fun c3 => ?_
        have : p ∈ ({y} : Finset (Sym2 V)) := c3 ▸ mem_insert_self _ _
        exact yp (mem_singleton.1 this).symm
      · exact fun a _ ne => if_neg fun c3 => ne (singleton_injective c3).symm
      · exact fun c3 => absurd hy c3
    have l2 : ∀ y ∈ R, F.loc u {p, y} =
        ((∑ e ∈ I, F.xw e) - 1) * F.xw y / ∑ e ∈ R, F.xw e := by
      intro y hy
      have yp : y ≠ p := (mem_erase.1 hy).1
      have two : ({p, y} : Finset (Sym2 V)).card = 2 := card_pair yp.symm
      have ns : ∀ a : Sym2 V, ({p, y} : Finset (Sym2 V)) ≠ {a} := fun a c3 => by
        rw [c3, card_singleton] at two; omega
      rw [Floc]
      unfold regLaw atoms regJ
      rw [sum_disjSum, sum_disjSum, Fintype.sum_unique, ← hR,
        sum_eq_zero (s := R) (f := fun a => if ({p, y} : Finset (Sym2 V)) = regA p (Sum.inr (Sum.inl a))
          then regR I p F.xw (Sum.inr (Sum.inl a)) else 0) (fun a _ => if_neg (ns a)),
        sum_eq_single y]
      · rw [if_neg (show ({p, y} : Finset (Sym2 V)) ≠ regA p (Sum.inl default) from ns p), zero_add,
          zero_add]
        exact if_pos rfl
      · intro a ha ne
        refine if_neg fun c3 => ne ?_
        have : y ∈ ({p, a} : Finset (Sym2 V)) := by
          have c4 : ({p, y} : Finset (Sym2 V)) = {p, a} := c3
          rw [← c4]
          exact mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with d | d
        · exact absurd d yp
        · exact (mem_singleton.1 d).symm
      · exact fun c3 => absurd hy c3
    -- the common factor of the child `y`
    set th : Sym2 V → ℝ := fun y => F.xw y * (F.fac u y true * m y true *
      ∏ e ∈ R.erase y, F.fac u e false * m e false) with hth
    have split : ∀ (y : Sym2 V), y ∈ R → ∀ T : Finset (Sym2 V), (∀ e ∈ R, (e ∈ T ↔ e = y)) →
        pr T = (F.fac u p (decide (p ∈ T)) * m p (decide (p ∈ T))) *
          (F.fac u y true * m y true * ∏ e ∈ R.erase y, F.fac u e false * m e false) := by
      intro y hy T hT
      simp only [hpr]
      rw [← mul_prod_erase I _ pI, ← hR, ← mul_prod_erase R _ hy]
      congr 2
      · rw [decide_eq_true ((hT y hy).2 rfl)]
      · refine prod_congr rfl fun e he => ?_
        obtain ⟨ne, eR⟩ := mem_erase.1 he
        rw [decide_eq_false fun c3 => ne ((hT e eR).1 c3)]
    set A : ℝ := K * ((∑ e ∈ I, F.xw e) - 1) / (∑ e ∈ R, F.xw e) * (F.fac u p true * m p true) * g 2 with hA
    set B : ℝ := K * (1 - F.xw p) / (∑ e ∈ R, F.xw e) * (F.fac u p false * m p false) * g 1 with hB
    have subR : ∀ y ∈ R, y ∈ I ∧ y ≠ p := fun y hy => ⟨(mem_erase.1 hy).2, (mem_erase.1 hy).1⟩
    have P1 : ∀ y ∈ R, P {y} = B * th y := by
      intro y hy
      obtain ⟨yI, yp⟩ := subR y hy
      rw [Pv' _ (singleton_subset_iff.2 yI), l1 y hy, card_singleton,
        split y hy {y} (fun e _ => mem_singleton),
        decide_eq_false (show p ∉ ({y} : Finset (Sym2 V)) from fun c3 => yp (mem_singleton.1 c3).symm)]
      simp only [hB, hth]; ring
    have P2 : ∀ y ∈ R, P {p, y} = A * th y := by
      intro y hy
      obtain ⟨yI, yp⟩ := subR y hy
      rw [Pv' _ (insert_subset pI (singleton_subset_iff.2 yI)), l2 y hy, card_pair yp.symm,
        split y hy {p, y} (fun e he => by
          rw [mem_insert, mem_singleton]
          exact ⟨fun c3 => c3.resolve_left (subR e he).2, Or.inr⟩),
        decide_eq_true (mem_insert_self p {y})]
      simp only [hA, hth]; ring
    -- the expansion of a sum against `P`
    have expand : ∀ f : Finset (Sym2 V) → ℝ, ∑ T ∈ I.powerset, P T * f T =
        P {p} * f {p} + (∑ y ∈ R, P {y} * f {y} + ∑ y ∈ R, P {p, y} * f {p, y}) := by
      intro f
      set w : Finset (Sym2 V) → ℝ := atoms (regJ I p) (regA p) (fun i => P (regA p i)) with hw
      have PW : ∀ T ∈ I.powerset, P T = w T := by
        intro T _
        rcases eq_or_ne (P T) 0 with q | q
        · rw [q, hw]
          refine (sum_eq_zero fun i _ => ?_).symm
          split_ifs with a
          · show P (regA p i) = 0
            rw [← a, q]
          · rfl
        have key : ∃ i ∈ regJ I p, T = regA p i ∧ ∀ j ∈ regJ I p, T = regA p j → j = i := by
          have pair : ∀ y ∈ R, ({p, y} : Finset (Sym2 V)).card = 2 := fun y hy =>
            card_pair (subR y hy).2.symm
          have mR : ∀ y, y ∈ R ↔ y ∈ I.erase p := fun y => Iff.rfl
          rcases supp T q with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
          · refine ⟨Sum.inl (), by simp [regJ], rfl, fun j hj e' => ?_⟩
            rcases j with _ | (a | a)
            · rfl
            · have a' : a ∈ R := by simpa [regJ, hR] using hj
              exact absurd (singleton_injective e').symm (subR a a').2
            · have a' : a ∈ R := by simpa [regJ, hR] using hj
              have c3 := congrArg card e'
              change ({p} : Finset (Sym2 V)).card = ({p, a} : Finset (Sym2 V)).card at c3
              rw [card_singleton, pair a a'] at c3
              omega
          · refine ⟨Sum.inr (Sum.inl y), by simpa [regJ, hR] using hy, rfl, fun j hj e' => ?_⟩
            rcases j with _ | (a | a)
            · exact absurd (singleton_injective e') (subR y hy).2
            · rw [singleton_injective e']
            · have a' : a ∈ R := by simpa [regJ, hR] using hj
              have c3 := congrArg card e'
              change ({y} : Finset (Sym2 V)).card = ({p, a} : Finset (Sym2 V)).card at c3
              rw [card_singleton, pair a a'] at c3
              omega
          · refine ⟨Sum.inr (Sum.inr y), by simpa [regJ, hR] using hy, rfl, fun j hj e' => ?_⟩
            rcases j with _ | (a | a)
            · have c3 := congrArg card e'
              change ({p, y} : Finset (Sym2 V)).card = ({p} : Finset (Sym2 V)).card at c3
              rw [card_singleton, pair y hy] at c3
              omega
            · have c3 := congrArg card e'
              change ({p, y} : Finset (Sym2 V)).card = ({a} : Finset (Sym2 V)).card at c3
              rw [card_singleton, pair y hy] at c3
              omega
            · have : y ∈ ({p, a} : Finset (Sym2 V)) := by
                have e'' : ({p, y} : Finset (Sym2 V)) = {p, a} := e'
                rw [← e'']
                exact mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.1 this with d | d
              · exact absurd d (subR y hy).2
              · rw [mem_singleton.1 d]
        obtain ⟨i, hi, ei, uniq⟩ := key
        rw [hw]
        unfold atoms
        rw [sum_eq_single i]
        · rw [if_pos ei]
          show P T = P (regA p i)
          rw [← ei]
        · exact fun j hj ne => if_neg fun a => ne (uniq j hj a)
        · exact fun a => absurd hi a
      rw [sum_congr rfl fun T hT => by rw [PW T hT], hw, sum_atoms (regA_sub I p pI), regJ, sum_disjSum,
        sum_disjSum, Fintype.sum_unique, ← hR]
      rfl
    set Th := ∑ y ∈ R, th y with hTh
    have childm : ∀ y ∈ R, x' y = (B + A) * th y := by
      intro y hy
      obtain ⟨yI, yp⟩ := subR y hy
      rw [← Pmarg y yI]
      have := expand (fun T => if y ∈ T then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero] at this
      rw [this, if_neg (show y ∉ ({p} : Finset (Sym2 V)) from fun c3 => yp (mem_singleton.1 c3)),
        zero_add]
      have a : ∑ a ∈ R, (if y ∈ ({a} : Finset (Sym2 V)) then P {a} else 0) = P {y} := by
        simp only [mem_singleton]
        rw [sum_ite_eq R y, if_pos hy]
      have b : ∑ a ∈ R, (if y ∈ ({p, a} : Finset (Sym2 V)) then P {p, a} else 0) = P {p, y} := by
        simp only [mem_insert, mem_singleton, yp, false_or]
        rw [sum_ite_eq R y, if_pos hy]
      rw [a, b, P1 y hy, P2 y hy]; ring
    have par : x' p = P {p} + A * Th := by
      rw [← Pmarg p pI]
      have := expand (fun T => if p ∈ T then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero] at this
      rw [this, if_pos (mem_singleton_self p), sum_eq_zero fun y hy => if_neg fun c3 =>
        (subR y hy).2 (mem_singleton.1 c3).symm, zero_add, hTh, mul_sum]
      congr 1
      exact sum_congr rfl fun y hy => by rw [if_pos (mem_insert_self _ _), P2 y hy]
    have one' : P {p} + (B + A) * Th = 1 := by
      have := expand (fun _ => 1)
      simp only [mul_one] at this
      rw [Pone] at this
      rw [this, sum_congr rfl P1, sum_congr rfl P2, ← mul_sum, ← mul_sum, ← hTh]; ring
    have massx : ∑ e ∈ R, G.xw e = (B + A) * Th := by
      rw [hTh, mul_sum]
      exact sum_congr rfl fun y hy => by rw [xI y (subR y hy).1, childm y hy]
    have sumx : ∑ e ∈ I, G.xw e = x' p + (B + A) * Th := by
      rw [← add_sum_erase I _ pI, ← hR, massx, xI p pI]
    have mean : ∑ e ∈ I, G.xw e = 1 + G.q u := by
      have s := G.sum_inc u
      rw [eqinc] at s
      have gq : 0 < G.q u := hq
      rw [s, G.reg' gq]
    have qA : G.q u = A * Th := by linarith
    have Gpx : G.xw p = x' p := xI p pI
    have massne : (B + A) * Th ≠ 0 := by
      have le : x' p ≤ 1 := F.xm_le_one z h p
      have : (0 : ℝ) < G.q u := hq
      intro c3
      linarith
    have r0 : ∀ T, P T = 0 → T ≠ {p} → (∀ y ∈ R, T ≠ {y}) → (∀ y ∈ R, T ≠ {p, y}) →
        regLaw I p G.xw T = P T := by
      intro T q a b d
      rw [q]
      unfold regLaw atoms
      refine sum_eq_zero fun i hi => ?_
      rcases i with _ | (y | y)
      · exact if_neg a
      · exact if_neg (b y (by simpa [regJ, hR] using hi))
      · exact if_neg (d y (by simpa [regJ, hR] using hi))
    have exG : ∀ f : Finset (Sym2 V) → ℝ, ∑ T ∈ I.powerset, regLaw I p G.xw T * f T =
        (x' p - G.q u) * f {p} +
          (∑ y ∈ R, B * th y * f {y} + ∑ y ∈ R, A * th y * f {p, y}) := by
      intro f
      rw [reg_expand I p G.xw pI]
      have ex : (∑ e ∈ I, G.xw e) - 1 = G.q u := by rw [mean]; ring
      have c1 : regR I p G.xw (Sum.inl ()) = x' p - G.q u := by
        show G.xw p - ((∑ e ∈ I, G.xw e) - 1) = _
        rw [Gpx, ex]
      rw [c1, ← hR, ex, massx, Gpx]
      congr 2
      · refine sum_congr rfl fun y hy => ?_
        rw [xI y (subR y hy).1, childm y hy]
        have : 1 - x' p = B * Th := by linarith
        rw [this]
        congr 1
        rw [div_eq_iff massne]; ring
      · refine sum_congr rfl fun y hy => ?_
        rw [xI y (subR y hy).1, childm y hy, qA]
        congr 1
        rw [div_eq_iff massne]; ring
    have both : ∀ f : Finset (Sym2 V) → ℝ, ∑ T ∈ I.powerset, regLaw I p G.xw T * f T = ∑ T ∈ I.powerset, P T * f T := by
      intro f
      rw [exG, expand]
      have : x' p - G.q u = P {p} := by linarith
      rw [this]
      congr 2
      · exact sum_congr rfl fun y hy => by rw [P1 y hy]
      · exact sum_congr rfl fun y hy => by rw [P2 y hy]
    have := both (fun U => if U = T then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at this
    rwa [sum_ite_eq' I.powerset T, sum_ite_eq' I.powerset T, if_pos (mem_powerset.2 hT),
      if_pos (mem_powerset.2 hT)] at this

end Local

/-! ## The family -/

/-- The kernels of the redrawn forest, weighted: the joint law of the certificates and the selection. -/
theorem joint [Nonempty V] (c : Finset V) {S : Finset V} (hS : S ⊆ F.nonroot) :
    F.kap z c * ∏ u, (F.Gc z hz hz1 q00 hq0 h36 c).kern u (decide (u ∈ S)) S =
      F.Wc z c (S.image F.pe) := by
  have sub : S.image F.pe ⊆ F.edges := image_subset_image hS
  rcases (F.kap_nonneg z c).eq_or_lt with k0 | k0
  · rw [← k0, zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg fun S _ => F.Wc_nonneg _ _ _).1 k0.symm _ (mem_powerset.2 sub)).symm
  set G := F.Gc z hz hz1 q00 hq0 h36 c with hG
  obtain ⟨ee, epe, enr, -, -, -⟩ := F.Gc_edges z hz hz1 q00 hq0 h36 k0
  rw [← hG] at ee epe enr
  rw [G.kern_prod_law0 (enr.symm ▸ hS), epe]
  have : G.law0 (S.image F.pe) = F.muc z c (S.image F.pe) := by
    rw [← F.muc_fweight z k0 sub]
    unfold law0 fweight
    rw [ee]
    congr 1
    · exact prod_congr rfl fun v _ =>
        F.Gc_loc z hz hz1 q00 hq0 h36 k0 v inter_subset_right
    · refine prod_congr rfl fun e he => ?_
      unfold edgeP
      rw [F.Gc_xw z hz hz1 q00 hq0 h36 k0 he]
  rw [this]
  unfold muc
  rw [mul_div_cancel₀ _ k0.ne']

/-- **The certificate lemma**: the certificates as a `CertFam`. -/
noncomputable def certFam [Nonempty V] (hz : 0 < z) (hz1 : z < 1) (q00 : 0 ≤ q0)
    (hq0 : ∀ v, F.isP v = true → F.q v ≤ q0) (hqb : q0 / z ≤ qb) (h36 : q0 / z ≤ 1 / 36) :
    CertFam F qb where
  κ := F.kap z
  G := F.Gc z hz hz1 q00 hq0 h36
  κ_nn := F.kap_nonneg z
  κ_sum := F.kap_sum z hz.le hz1.le
  par_eq c := by unfold Gc; split_ifs <;> rfl
  depth_eq c := by unfold Gc; split_ifs <;> rfl
  isP_eq c := by unfold Gc; split_ifs <;> rfl
  qpos c v h := by
    unfold Gc at h
    split_ifs at h with k0
    exacts [F.qc_pos z h, h]
  q_le c v h := by
    have le : q0 ≤ q0 / z := by
      rw [le_div_iff₀ hz]; exact mul_le_of_le_one_right q00 hz1.le
    unfold Gc at h ⊢
    split_ifs at h ⊢ with k0
    · refine (F.qc_le z hz hz1 k0 h).trans (le_trans ?_ hqb)
      exact div_le_div_of_nonneg_right (hq0 v h) hz.le
    · exact (hq0 v h).trans (le.trans hqb)
  mix S hS := by
    rw [sum_congr rfl fun c _ => F.joint z hz hz1 q00 hq0 h36 c hS, F.Wc_sum z hz.le hz1.le,
      F.kern_prod_law0 hS]

/-- The joint law of the certificates `c` and of the selection `S`: the certificates are independent
coins given `S`. -/
theorem certFam_joint [Nonempty V] (hqb : q0 / z ≤ qb) (c : Finset V) {S : Finset V} (hS : S ⊆ F.nonroot) :
    (F.certFam z hz hz1 q00 hq0 hqb h36).κ c *
        ∏ u, ((F.certFam z hz hz1 q00 hq0 hqb h36).G c).kern u (decide (u ∈ S)) S =
      (∏ u, F.kern u (decide (u ∈ S)) S) *
        ∏ v, F.gfac z v (decide (v ∈ c)) (S.image F.pe ∩ inc F.edges v).card := by
  rw [F.kern_prod_law0 hS]
  exact F.joint z hz hz1 q00 hq0 h36 c hS

end Combined.Draw.SForest
