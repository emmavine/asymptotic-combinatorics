module

public import BoundedDegree.Local.Core.Price.Coef.Count

@[expose] public section

/-!
# `CoefCore`
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary BoundedDegree.Local.Polymers BoundedDegree.Local.Core.Price Filter
open BoundedDegree.Local.Boundary (GC)
open scoped Real Classical Topology

noncomputable section

/-! ## The constants -/

def K1 (Δ : ℕ) : ℝ := 2 * KZones.PS Δ * Real.exp (R0 Δ) + 1
def M0 (Δ : ℕ) : ℝ := K1 Δ * R0 Δ
def Eb (Δ : ℕ) : ℝ := R0 Δ + M0 Δ + 1
def Ab (Δ : ℕ) : ℝ := K1 Δ * Eb Δ
def Ds (Δ : ℕ) : ℝ := 2 * KZones.PS Δ ^ 2 * Real.exp (R0 Δ)
  + 4 * (KZones.PS Δ / (2 * π)) * Real.exp (R0 Δ) * Price.A1 Δ
def Sb (Δ : ℕ) : ℝ := KZones.PS Δ / (2 * π) * Real.exp (R0 Δ) * 2
def Qd (L : ℕ) : ℕ := (2 * L + 1) * (L + 2)
def D2 (L Δ : ℕ) : ℝ := 2 * π * (Ds Δ + Sb Δ * (Qd L : ℝ) * Price.A2 Δ) * Eb Δ ^ Qd L
def AQ (L Δ : ℕ) : ℝ := Ab Δ ^ Qd L
def Cc (L Δ : ℕ) : ℝ := 4 ^ L * Eb Δ ^ (2 * L) * (1 + L * Price.A2 Δ) + 1
def CD (L Δ : ℕ) : ℝ := ∑ n ∈ range (L + 3), cD (AQ L Δ) n
def K0 (L Δ : ℕ) : ℝ := Cc L Δ ^ (L + 2)
  * (CD L Δ * (AQ L Δ * D2 L Δ) + 2 * (L + 2) * cB (AQ L Δ) (L + 2))

lemma K1_one (Δ : ℕ) : 1 ≤ K1 Δ := by
  unfold K1
  have := KZones.one_le_PS Δ
  have : 0 ≤ 2 * KZones.PS Δ * Real.exp (R0 Δ) := by
    have := Real.exp_pos (R0 Δ); positivity
  linarith

lemma Eb_one (Δ : ℕ) : 1 ≤ Eb Δ := by
  unfold Eb M0
  have := R0_nonneg Δ
  have := mul_nonneg (le_trans zero_le_one (K1_one Δ)) (R0_nonneg Δ)
  linarith

lemma Ab_one (Δ : ℕ) : 1 ≤ Ab Δ := one_le_mul_of_one_le_of_one_le (K1_one Δ) (Eb_one Δ)

lemma A1_nn (Δ : ℕ) : 0 ≤ Price.A1 Δ := by
  unfold Price.A1
  have := E0_nonneg Δ
  have := Real.pi_pos
  positivity

lemma A2_nn (Δ : ℕ) : 0 ≤ Price.A2 Δ := by
  unfold Price.A2 Price.A0
  have := A1_nn Δ
  have := E0_nonneg Δ
  have := R0_nonneg Δ
  have := Real.exp_pos (R0 Δ)
  have := le_trans zero_le_one (KZones.one_le_PS Δ)
  have := Real.pi_pos
  positivity

lemma Ds_nn (Δ : ℕ) : 0 ≤ Ds Δ := by
  unfold Ds
  have := A1_nn Δ
  have := Real.exp_pos (R0 Δ)
  have := le_trans zero_le_one (KZones.one_le_PS Δ)
  have := Real.pi_pos
  positivity

lemma Sb_nn (Δ : ℕ) : 0 ≤ Sb Δ := by
  unfold Sb
  have := Real.exp_pos (R0 Δ)
  have := le_trans zero_le_one (KZones.one_le_PS Δ)
  have := Real.pi_pos
  positivity

lemma D2_nn (L Δ : ℕ) : 0 ≤ D2 L Δ := by
  unfold D2
  have := Ds_nn Δ
  have := Sb_nn Δ
  have := A2_nn Δ
  have := le_trans zero_le_one (Eb_one Δ)
  have := Real.pi_pos
  positivity

lemma AQ_one (L Δ : ℕ) : 1 ≤ AQ L Δ := one_le_pow₀ (Ab_one Δ)

lemma Cc_one (L Δ : ℕ) : 1 ≤ Cc L Δ := by
  unfold Cc
  have := A2_nn Δ
  have := le_trans zero_le_one (Eb_one Δ)
  have : 0 ≤ (4 : ℝ) ^ L * Eb Δ ^ (2 * L) * (1 + L * Price.A2 Δ) := by positivity
  linarith

lemma CD_nn (L Δ : ℕ) : 0 ≤ CD L Δ :=
  sum_nonneg fun _ _ => cD_nonneg (le_trans zero_le_one (AQ_one L Δ)) _

lemma K0_nn (L Δ : ℕ) : 0 ≤ K0 L Δ := by
  unfold K0
  have := le_trans zero_le_one (Cc_one L Δ)
  have := CD_nn L Δ
  have := le_trans zero_le_one (AQ_one L Δ)
  have := D2_nn L Δ
  have := le_trans zero_le_one (one_le_cB (le_trans zero_le_one (AQ_one L Δ)) (L + 2))
  have := le_trans zero_le_one (AQ_one L Δ)
  positivity

lemma norm_pow_sub {a b : ℂ} {E : ℝ} (hE : 0 ≤ E) (ha : ‖a‖ ≤ E) (hb : ‖b‖ ≤ E) (q : ℕ) :
    ‖a ^ q - b ^ q‖ ≤ q * E ^ (q - 1) * ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ range q, ‖a ^ i * b ^ (q - 1 - i)‖ ≤ E ^ (q - 1) := by
    intro i hi
    rw [mem_range] at hi
    rw [norm_mul, norm_pow, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _) (pow_le_pow_left₀ (norm_nonneg _) hb _)
      (by positivity) (by positivity)).trans_eq ?_
    rw [← pow_add]
    congr 1
    omega
  refine (sum_le_sum this).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

/-! ## The site bounds -/

variable {N L Δ j a : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
  (b : Base Δ G S j a) {x : ℝ} (x1 : |x| ≤ 1)
  (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2)

include b x1 in
lemma exp_obs (v : Fin N) (φ : ℝ) : ‖cexp (x * obs S j a v φ)‖ ≤ Real.exp (R0 Δ) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul x1 (b.ole v φ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

variable {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d)

include b x1 hx hd in
lemma inv_psi (v : Fin N) : ‖(psiV S j a x d v)⁻¹‖ ≤ 2 := by
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num) (b.psi_ge x1 hx hd v)).trans (by norm_num)

include b x1 hx hd in
lemma site_le (v : Fin N) (φ : ℝ) : ‖site S j a x d v φ‖ ≤ Sb Δ := by
  have := le_trans zero_le_one (KZones.one_le_PS Δ)
  unfold site Sb
  rw [div_eq_mul_inv, norm_mul, norm_mul]
  refine mul_le_mul (mul_le_mul (b.dnorm hd v φ) (exp_obs b x1 v φ) (norm_nonneg _) (by positivity))
    (inv_psi b x1 hx hd v) (norm_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)

include b hd in
lemma csite (v : Fin N) : Continuous (site S j a x d v) := by
  unfold site
  exact ((b.dcont hd v).mul (continuous_const.mul (b.ocont v)).cexp).div_const _

lemma arc_int_le (f : ℝ → ℂ) (C : ℝ) (h : ∀ φ, ‖f φ‖ ≤ C) : ‖∫ φ, f φ ∂arc‖ ≤ C * (2 * π) := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall h)).trans_eq ?_
  rw [KZones.arc_univ]

include b x1 hx hd in
lemma norm_mV (v : Fin N) : ‖mV S j a x d v‖ ≤ M0 Δ := by
  unfold mV M0
  have h1 : ∀ φ, ‖site S j a x d v φ * obs S j a v φ‖ ≤ Sb Δ * R0 Δ := fun φ => by
    rw [norm_mul]
    exact mul_le_mul (site_le b x1 hx hd v φ) (b.ole v φ) (norm_nonneg _) (Sb_nn Δ)
  refine (arc_int_le _ _ h1).trans ?_
  have e : Sb Δ * R0 Δ * (2 * π) = 2 * KZones.PS Δ * Real.exp (R0 Δ) * R0 Δ := by
    unfold Sb
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (by unfold K1; linarith) (R0_nonneg Δ)

include b x1 hx hd in
lemma norm_eta (v : Fin N) (φ : ℝ) : ‖obs S j a v φ - mV S j a x d v‖ ≤ Eb Δ := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := b.ole v φ
  have h2 := norm_mV b x1 hx hd v
  unfold Eb
  linarith

include b x1 hx hd in
lemma norm_m_le (v : Fin N) : ‖mV S j a x d v‖ ≤ Eb Δ := by
  refine (norm_mV b x1 hx hd v).trans ?_
  unfold Eb
  have := R0_nonneg Δ
  linarith

include b x1 hx hd in
lemma norm_mu (v : Fin N) (q : ℕ) :
    ‖(sys G S j a b x1 hx hd L).mu v q‖ ≤ Ab Δ ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [Sys.mu_zero, norm_one, pow_zero]
  have E1 := Eb_one Δ
  have h1 : ∀ φ, ‖site S j a x d v φ * (obs S j a v φ - mV S j a x d v) ^ q‖ ≤ Sb Δ * Eb Δ ^ q := by
    intro φ
    rw [norm_mul, norm_pow]
    exact mul_le_mul (site_le b x1 hx hd v φ)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_eta b x1 hx hd v φ) _) (by positivity) (Sb_nn Δ)
  refine (arc_int_le _ _ h1).trans ?_
  have h2 : Sb Δ * (2 * π) ≤ K1 Δ := by
    have e : Sb Δ * (2 * π) = 2 * KZones.PS Δ * Real.exp (R0 Δ) := by
      unfold Sb
      field_simp
    rw [e]
    unfold K1
    linarith
  have h3 : K1 Δ ≤ K1 Δ ^ q := le_self_pow₀ (K1_one Δ) hq.ne'
  unfold Ab
  rw [mul_pow]
  have : Sb Δ * Eb Δ ^ q * (2 * π) = (Sb Δ * (2 * π)) * Eb Δ ^ q := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)

/-! ## The differences between `dB` and `d0` -/

section Diff
variable {l : Fin N → ℕ} (hl : Adm S a l)

local notation "δ" => dlt G S a j l

include hl

lemma dlt_nn (v : Fin N) : 0 ≤ δ v := by
  unfold dlt
  split_ifs <;> positivity

lemma fB : Fam G S j a (dB G S j a l) := Or.inr ⟨l, hl, rfl⟩

omit hl in
lemma f0 : Fam G S j a (d0 S j a) := Or.inl rfl

include b x1 hx

lemma m_diff (v : Fin N) :
    ‖mV S j a x (dB G S j a l) v - mV S j a x (d0 S j a) v‖ ≤ Price.A2 Δ * δ v :=
  b.mean_diff x1 hx hl v

lemma site_diff (v : Fin N) (φ : ℝ) :
    ‖site S j a x (dB G S j a l) v φ - site S j a x (d0 S j a) v φ‖ ≤ Ds Δ * δ v := by
  have P0 := le_trans zero_le_one (KZones.one_le_PS Δ)
  have dn := dlt_nn (G := G) (j := j) hl v
  set e := cexp (x * obs S j a v φ) with he
  set p1 := psiV S j a x (dB G S j a l) v with hp1
  set p0 := psiV S j a x (d0 S j a) v with hp0
  have n1 : p1 ≠ 0 := b.psi_ne x1 hx (fB hl) v
  have n0 : p0 ≠ 0 := b.psi_ne x1 hx f0 v
  have eq : site S j a x (dB G S j a l) v φ - site S j a x (d0 S j a) v φ
      = (dB G S j a l v φ - d0 S j a v φ) * e * p1⁻¹
        + d0 S j a v φ * e * (p0 - p1) * (p1⁻¹ * p0⁻¹) := by
    unfold site
    rw [← he, ← hp1, ← hp0]
    field_simp
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  have eb : ‖e‖ ≤ Real.exp (R0 Δ) := exp_obs b x1 v φ
  have i1 : ‖p1⁻¹‖ ≤ 2 := inv_psi b x1 hx (fB hl) v
  have i0 : ‖p0⁻¹‖ ≤ 2 := inv_psi b x1 hx f0 v
  have pd : ‖p0 - p1‖ ≤ Price.A1 Δ * δ v := by
    rw [norm_sub_rev]
    refine (b.psi_diff x1 hx hl v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ dn
    exact mul_le_of_le_one_right (A1_nn Δ) x1
  have t1 : ‖(dB G S j a l v φ - d0 S j a v φ) * e * p1⁻¹‖
      ≤ (KZones.PS Δ ^ 2 * δ v) * Real.exp (R0 Δ) * 2 := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (b.ddist v φ) eb (norm_nonneg _) (mul_nonneg (by positivity) dn)) i1
      (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) dn) (Real.exp_pos _).le)
  have t2 : ‖d0 S j a v φ * e * (p0 - p1) * (p1⁻¹ * p0⁻¹)‖
      ≤ (KZones.PS Δ / (2 * π)) * Real.exp (R0 Δ) * (Price.A1 Δ * δ v) * (2 * 2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have hP : 0 ≤ KZones.PS Δ / (2 * π) := by positivity
    have hA := mul_nonneg (A1_nn Δ) dn
    refine mul_le_mul (mul_le_mul (mul_le_mul (b.dnorm f0 v φ) eb (norm_nonneg _) hP) pd
      (norm_nonneg _) (mul_nonneg hP (Real.exp_pos _).le))
      (mul_le_mul i1 i0 (norm_nonneg _) zero_le_two) (by positivity)
      (mul_nonneg (mul_nonneg hP (Real.exp_pos _).le) hA)
  refine (add_le_add t1 t2).trans_eq ?_
  unfold Ds
  ring

lemma mu_diff (v : Fin N) (q : ℕ) (hq : q ≤ Qd L) :
    ‖(sys G S j a b x1 hx (fB hl) L).mu v q - (sys G S j a b x1 hx f0 L).mu v q‖
      ≤ D2 L Δ * δ v := by
  have dn := dlt_nn (G := G) (j := j) hl v
  have E1 := Eb_one Δ
  have E0' := le_trans zero_le_one E1
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  have cB' : Continuous fun φ => site S j a x (dB G S j a l) v φ
      * (obs S j a v φ - mV S j a x (dB G S j a l) v) ^ q :=
    (csite b (fB hl) v).mul (((b.ocont v).sub continuous_const).pow _)
  have c0' : Continuous fun φ => site S j a x (d0 S j a) v φ
      * (obs S j a v φ - mV S j a x (d0 S j a) v) ^ q :=
    (csite b f0 v).mul (((b.ocont v).sub continuous_const).pow _)
  have e : (sys G S j a b x1 hx (fB hl) L).mu v q - (sys G S j a b x1 hx f0 L).mu v q
      = ∫ φ, (site S j a x (dB G S j a l) v φ * (obs S j a v φ - mV S j a x (dB G S j a l) v) ^ q
          - site S j a x (d0 S j a) v φ * (obs S j a v φ - mV S j a x (d0 S j a) v) ^ q) ∂arc := by
    rw [integral_sub (b.int _ cB') (b.int _ c0')]
    rfl
  rw [e]
  have pt : ∀ φ, ‖site S j a x (dB G S j a l) v φ * (obs S j a v φ - mV S j a x (dB G S j a l) v) ^ q
        - site S j a x (d0 S j a) v φ * (obs S j a v φ - mV S j a x (d0 S j a) v) ^ q‖
      ≤ (Ds Δ + Sb Δ * (Qd L : ℝ) * Price.A2 Δ) * Eb Δ ^ Qd L * δ v := by
    intro φ
    set sB := site S j a x (dB G S j a l) v φ
    set s0 := site S j a x (d0 S j a) v φ
    set eB := obs S j a v φ - mV S j a x (dB G S j a l) v with heB
    set e0 := obs S j a v φ - mV S j a x (d0 S j a) v with he0
    have split : sB * eB ^ q - s0 * e0 ^ q = (sB - s0) * eB ^ q + s0 * (eB ^ q - e0 ^ q) := by ring
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have nB : ‖eB‖ ≤ Eb Δ := norm_eta b x1 hx (fB hl) v φ
    have n0 : ‖e0‖ ≤ Eb Δ := norm_eta b x1 hx f0 v φ
    have dE : ‖eB - e0‖ ≤ Price.A2 Δ * δ v := by
      have : eB - e0 = mV S j a x (d0 S j a) v - mV S j a x (dB G S j a l) v := by
        rw [heB, he0]; ring
      rw [this, norm_sub_rev]
      exact m_diff b x1 hx hl v
    have pq : ‖eB‖ ^ q ≤ Eb Δ ^ Qd L :=
      (pow_le_pow_left₀ (norm_nonneg _) nB _).trans (pow_le_pow_right₀ E1 hq)
    have t1 : ‖sB - s0‖ * ‖eB‖ ^ q ≤ (Ds Δ * δ v) * Eb Δ ^ Qd L :=
      mul_le_mul (site_diff b x1 hx hl v φ) pq (by positivity) (mul_nonneg (Ds_nn Δ) dn)
    have t2 : ‖eB ^ q - e0 ^ q‖ ≤ Qd L * Eb Δ ^ Qd L * (Price.A2 Δ * δ v) := by
      refine (norm_pow_sub E0' nB n0 q).trans ?_
      refine mul_le_mul (mul_le_mul (by exact_mod_cast hq)
        (pow_le_pow_right₀ E1 ((Nat.sub_le _ _).trans hq)) (by positivity) (Nat.cast_nonneg _))
        dE (norm_nonneg _) (by positivity)
    have t3 : ‖s0‖ * ‖eB ^ q - e0 ^ q‖ ≤ Sb Δ * (Qd L * Eb Δ ^ Qd L * (Price.A2 Δ * δ v)) :=
      mul_le_mul (site_le b x1 hx f0 v φ) t2 (norm_nonneg _) (Sb_nn Δ)
    refine (add_le_add t1 t3).trans_eq (by ring)
  refine (arc_int_le _ _ pt).trans_eq ?_
  unfold D2
  ring

end Diff

/-! ## The coefficients of the items -/

/-- The admissible orders and powers. -/
def okk (τ : TT L) : Prop :=
  (tk τ = 1 ∧ ta τ = 1 ∧ tb τ = 1) ∨ (τ.1 = true ∧ 2 ≤ tk τ ∧ ta τ ≤ tk τ ∧ tb τ ≤ tk τ)

/-- The structural bound of a coefficient, without the extra powers of `1/j`. -/
def bs (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (i : It N L) : ℝ :=
  if i.2.1 ∉ S ∧ i.2.2 ∉ S ∧ okk i.1 then
    (if i.1.1 = true then (if G.Adj i.2.1 i.2.2 then 1 else 0) / (j : ℝ) else 1 / (N : ℝ))
  else 0

def bt (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (i : It N L) : ℝ :=
  bs G S j i * (1 / (j : ℝ)) ^ (tk i.1 - 1)

lemma bs_nn (i : It N L) : 0 ≤ bs G S j i := by
  unfold bs
  split_ifs <;> positivity

lemma bt_nn (i : It N L) : 0 ≤ bt G S j i := mul_nonneg (bs_nn i) (by positivity)

/-- The three shapes of a coefficient. -/
lemma cf_cases (m : Fin N → ℂ) (i : It N L) :
    (cf G S j m i = 0 ∧ ∀ m', cf G S j m' i = 0)
    ∨ ((∀ m', cf G S j m' i = cf G S j m i) ∧ ‖cf G S j m i‖ ≤ bt G S j i)
    ∨ (2 ≤ tk i.1 ∧ ta i.1 ≤ tk i.1 ∧ tb i.1 ≤ tk i.1 ∧ bt G S j i = (1 / (j : ℝ)) ^ tk i.1
        ∧ ∀ m', cf G S j m' i = ((-1) ^ (tk i.1 + 1) * ((tk i.1).choose (ta i.1) : ℂ)
          * ((tk i.1).choose (tb i.1) : ℂ) / (2 * (tk i.1 : ℂ) * (j : ℂ) ^ tk i.1))
            * (m' i.2.1 ^ (tk i.1 - ta i.1) * m' i.2.2 ^ (tk i.1 - tb i.1))) := by
  by_cases hS : i.2.1 ∈ S ∨ i.2.2 ∈ S
  · exact Or.inl ⟨by simp [cf, hS], fun _ => by simp [cf, hS]⟩
  have hS' : i.2.1 ∉ S ∧ i.2.2 ∉ S := not_or.1 hS
  by_cases hb : i.1.1 = true
  swap
  · by_cases h1 : tk i.1 = 1 ∧ ta i.1 = 1 ∧ tb i.1 = 1
    · refine Or.inr (Or.inl ⟨fun _ => by unfold cf; simp only [if_neg hS, if_neg hb], ?_⟩)
      have hok : okk i.1 := Or.inl h1
      unfold bt bs cf
      rw [if_neg hS, if_neg hb, if_pos h1, if_pos ⟨hS'.1, hS'.2, hok⟩, if_neg hb, h1.1, Nat.sub_self,
        pow_zero, mul_one, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_natCast,
        RCLike.norm_ofNat]
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h]
      have : (0 : ℝ) < N := by exact_mod_cast h
      exact one_div_le_one_div_of_le this (by linarith)
    · exact Or.inl ⟨by unfold cf; simp only [if_neg hS, if_neg hb, if_neg h1],
        fun _ => by unfold cf; simp only [if_neg hS, if_neg hb, if_neg h1]⟩
  by_cases hA : G.Adj i.2.1 i.2.2
  swap
  · exact Or.inl ⟨by unfold cf; simp only [if_neg hS, if_pos hb, if_neg hA],
      fun _ => by unfold cf; simp only [if_neg hS, if_pos hb, if_neg hA]⟩
  by_cases hk : tk i.1 = 1
  · refine Or.inr (Or.inl ⟨fun _ => by unfold cf; simp only [if_neg hS, if_pos hb, if_pos hA, if_pos hk], ?_⟩)
    by_cases h1 : ta i.1 = 1 ∧ tb i.1 = 1
    swap
    · have : cf G S j m i = 0 := by
        unfold cf; simp only [if_neg hS, if_pos hb, if_pos hA, if_pos hk, if_neg h1]
      rw [this, norm_zero]; exact bt_nn i
    have hok : okk i.1 := Or.inl ⟨hk, h1⟩
    unfold bt bs cf
    rw [if_neg hS, if_pos hb, if_pos hA, if_pos hk, if_pos h1, if_pos ⟨hS'.1, hS'.2, hok⟩, if_pos hb,
      if_pos hA, hk, Nat.sub_self, pow_zero, mul_one, norm_div, norm_one, norm_mul,
      Complex.norm_natCast, RCLike.norm_ofNat]
    rcases Nat.eq_zero_or_pos j with h | h
    · simp [h]
    have : (0 : ℝ) < j := by exact_mod_cast h
    exact one_div_le_one_div_of_le this (by linarith)
  by_cases h2 : 2 ≤ tk i.1 ∧ ta i.1 ≤ tk i.1 ∧ tb i.1 ≤ tk i.1
  swap
  · exact Or.inl ⟨by unfold cf; simp only [if_neg hS, if_pos hb, if_pos hA, if_neg hk, if_neg h2],
      fun _ => by unfold cf; simp only [if_neg hS, if_pos hb, if_pos hA, if_neg hk, if_neg h2]⟩
  have hok : okk i.1 := Or.inr ⟨hb, h2⟩
  refine Or.inr (Or.inr ⟨h2.1, h2.2.1, h2.2.2, ?_, fun m' => ?_⟩)
  · unfold bt bs
    rw [if_pos ⟨hS'.1, hS'.2, hok⟩, if_pos hb, if_pos hA, ← pow_succ']
    congr 1
    omega
  · unfold cf
    simp only [if_neg hS, if_pos hb, if_pos hA, if_neg hk, if_pos h2]
    ring

section CoefB

include b in
lemma norm_const (i : It N L) :
    ‖(-1 : ℂ) ^ (tk i.1 + 1) * ((tk i.1).choose (ta i.1) : ℂ) * ((tk i.1).choose (tb i.1) : ℂ)
      / (2 * (tk i.1 : ℂ) * (j : ℂ) ^ tk i.1)‖ ≤ 4 ^ L * (1 / (j : ℝ)) ^ tk i.1 := by
  have j0 := b.j0
  have hk : tk i.1 ≤ L := Nat.lt_succ_iff.1 i.1.2.1.isLt
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
    norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_natCast, RCLike.norm_ofNat, one_div_pow, mul_one_div]
  have h1 : ∀ q : ℕ, ((tk i.1).choose q : ℝ) ≤ 2 ^ L := fun q => by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hk)
  have h2 : ((tk i.1).choose (ta i.1) : ℝ) * ((tk i.1).choose (tb i.1) : ℝ) ≤ 4 ^ L := by
    rw [show (4 : ℝ) ^ L = 2 ^ L * 2 ^ L by rw [← mul_pow]; norm_num]
    exact mul_le_mul (h1 _) (h1 _) (Nat.cast_nonneg _) (by positivity)
  rcases Nat.eq_zero_or_pos (tk i.1) with h | h
  · rw [h]; simp
  have h3 : (j : ℝ) ^ tk i.1 ≤ 2 * (tk i.1 : ℝ) * (j : ℝ) ^ tk i.1 := by
    refine le_mul_of_one_le_left (by positivity) ?_
    have : (1 : ℝ) ≤ tk i.1 := by exact_mod_cast h
    linarith
  exact div_le_div₀ (by positivity) h2 (by positivity) h3

include b x1 hx in
lemma cf_le {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d) (i : It N L) :
    ‖cf G S j (mV S j a x d) i‖ ≤ Cc L Δ * bt G S j i := by
  have Cc1 := Cc_one L Δ
  have E1 := Eb_one Δ
  rcases cf_cases (G := G) (S := S) (j := j) (mV S j a x d) i with h | h | h
  · rw [h.1, norm_zero]
    exact mul_nonneg (le_trans zero_le_one Cc1) (bt_nn i)
  · exact h.2.trans (le_mul_of_one_le_left (bt_nn i) Cc1)
  obtain ⟨h2, ha, hb, hbt, he⟩ := h
  have hk : tk i.1 ≤ L := Nat.lt_succ_iff.1 i.1.2.1.isLt
  rw [he, norm_mul, hbt]
  have m1 : ‖mV S j a x d i.2.1 ^ (tk i.1 - ta i.1) * mV S j a x d i.2.2 ^ (tk i.1 - tb i.1)‖
      ≤ Eb Δ ^ (2 * L) := by
    rw [norm_mul, norm_pow, norm_pow, two_mul, pow_add]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact (pow_le_pow_left₀ (norm_nonneg _) (norm_m_le b x1 hx hd _) _).trans
        (pow_le_pow_right₀ E1 (by omega))
    · exact (pow_le_pow_left₀ (norm_nonneg _) (norm_m_le b x1 hx hd _) _).trans
        (pow_le_pow_right₀ E1 (by omega))
  refine (mul_le_mul (norm_const b i) m1 (norm_nonneg _) (by positivity)).trans ?_
  have : 4 ^ L * (1 / (j : ℝ)) ^ tk i.1 * Eb Δ ^ (2 * L)
      = (4 ^ L * Eb Δ ^ (2 * L)) * (1 / (j : ℝ)) ^ tk i.1 := by ring
  rw [this]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold Cc
  have := A2_nn Δ
  have h4 : (4 : ℝ) ^ L * Eb Δ ^ (2 * L) ≤ 4 ^ L * Eb Δ ^ (2 * L) * (1 + L * Price.A2 Δ) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  linarith

include b x1 hx in
lemma cf_diff {l : Fin N → ℕ} (hl : Adm S a l) (i : It N L) :
    ‖cf G S j (mV S j a x (dB G S j a l)) i - cf G S j (mV S j a x (d0 S j a)) i‖
      ≤ Cc L Δ * bt G S j i * (dlt G S a j l i.2.1 + dlt G S a j l i.2.2) := by
  have Cc1 := Cc_one L Δ
  have E1 := Eb_one Δ
  have E0' := le_trans zero_le_one E1
  have d1 := dlt_nn (G := G) (j := j) hl i.2.1
  have d2 := dlt_nn (G := G) (j := j) hl i.2.2
  have rhs : 0 ≤ Cc L Δ * bt G S j i * (dlt G S a j l i.2.1 + dlt G S a j l i.2.2) :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one Cc1) (bt_nn i)) (add_nonneg d1 d2)
  rcases cf_cases (G := G) (S := S) (j := j) (mV S j a x (d0 S j a)) i with h | h | h
  · rw [h.1, h.2, sub_zero, norm_zero]; exact rhs
  · rw [h.1, sub_self, norm_zero]; exact rhs
  obtain ⟨h2, ha, hb, hbt, he⟩ := h
  have hk : tk i.1 ≤ L := Nat.lt_succ_iff.1 i.1.2.1.isLt
  rw [he, he, ← mul_sub, norm_mul]
  set p := tk i.1 - ta i.1 with hp
  set q := tk i.1 - tb i.1 with hq
  set u1 := mV S j a x (dB G S j a l) i.2.1
  set u0 := mV S j a x (d0 S j a) i.2.1
  set w1 := mV S j a x (dB G S j a l) i.2.2
  set w0 := mV S j a x (d0 S j a) i.2.2
  have nu1 : ‖u1‖ ≤ Eb Δ := norm_m_le b x1 hx (fB hl) _
  have nu0 : ‖u0‖ ≤ Eb Δ := norm_m_le b x1 hx f0 _
  have nw1 : ‖w1‖ ≤ Eb Δ := norm_m_le b x1 hx (fB hl) _
  have nw0 : ‖w0‖ ≤ Eb Δ := norm_m_le b x1 hx f0 _
  have du : ‖u1 - u0‖ ≤ Price.A2 Δ * dlt G S a j l i.2.1 := m_diff b x1 hx hl _
  have dw : ‖w1 - w0‖ ≤ Price.A2 Δ * dlt G S a j l i.2.2 := m_diff b x1 hx hl _
  have pl : p ≤ L := by omega
  have ql : q ≤ L := by omega
  have A20 := A2_nn Δ
  have pw : ∀ {a1 a0 : ℂ} {n : ℕ} {e : ℝ}, 0 ≤ e → ‖a1‖ ≤ Eb Δ → ‖a0‖ ≤ Eb Δ → ‖a1 - a0‖ ≤ e →
      n ≤ L → ‖a1 ^ n - a0 ^ n‖ ≤ L * Eb Δ ^ L * e := by
    intro a1 a0 n e e0 h1 h0 h hn
    refine (norm_pow_sub E0' h1 h0 n).trans ?_
    exact mul_le_mul (mul_le_mul (by exact_mod_cast hn) (pow_le_pow_right₀ E1 (by omega))
      (by positivity) (Nat.cast_nonneg _)) h (norm_nonneg _) (by positivity)
  have md : ‖u1 ^ p * w1 ^ q - u0 ^ p * w0 ^ q‖
      ≤ Eb Δ ^ (2 * L) * L * Price.A2 Δ * (dlt G S a j l i.2.1 + dlt G S a j l i.2.2) := by
    have split : u1 ^ p * w1 ^ q - u0 ^ p * w0 ^ q
        = (u1 ^ p - u0 ^ p) * w1 ^ q + u0 ^ p * (w1 ^ q - w0 ^ q) := by ring
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow w1, norm_pow u0]
    have a1 : ‖w1‖ ^ q ≤ Eb Δ ^ L :=
      (pow_le_pow_left₀ (norm_nonneg _) nw1 _).trans (pow_le_pow_right₀ E1 ql)
    have a0 : ‖u0‖ ^ p ≤ Eb Δ ^ L :=
      (pow_le_pow_left₀ (norm_nonneg _) nu0 _).trans (pow_le_pow_right₀ E1 pl)
    have t1 := mul_le_mul (pw (n := p) (mul_nonneg A20 d1) nu1 nu0 du pl) a1 (by positivity)
      (mul_nonneg (by positivity) (mul_nonneg A20 d1))
    have t2 := mul_le_mul a0 (pw (n := q) (mul_nonneg A20 d2) nw1 nw0 dw ql) (norm_nonneg _)
      (by positivity)
    refine (add_le_add t1 t2).trans_eq ?_
    rw [two_mul, pow_add]
    ring
  refine (mul_le_mul (norm_const b i) md (norm_nonneg _) (by positivity)).trans ?_
  rw [hbt]
  have : 4 ^ L * (1 / (j : ℝ)) ^ tk i.1
        * (Eb Δ ^ (2 * L) * L * Price.A2 Δ * (dlt G S a j l i.2.1 + dlt G S a j l i.2.2))
      = (4 ^ L * Eb Δ ^ (2 * L) * (L * Price.A2 Δ)) * (1 / (j : ℝ)) ^ tk i.1
        * (dlt G S a j l i.2.1 + dlt G S a j l i.2.2) := by ring
  rw [this]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (add_nonneg d1 d2)
  unfold Cc
  have h4 : (4 : ℝ) ^ L * Eb Δ ^ (2 * L) * (L * Price.A2 Δ) ≤ 4 ^ L * Eb Δ ^ (2 * L) * (1 + L * Price.A2 Δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end CoefB

end

end BoundedDegree.Local.Core.Coef
