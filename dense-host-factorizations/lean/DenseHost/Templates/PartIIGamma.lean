module

public import DenseHost.Templates.PartIIXi
public import DenseHost.Templates.Step13Main

@[expose] public section

/-!
# Part (ii) in a host: the covariance `Γ(z) = (1 + zR)⁻¹ zR` and the value of `Ξ`
-/

namespace DenseHost.Templates

open Finset Filter Matrix OneFactorizations OneFactorizations.Common DenseHost.Blocks
open OneFactorizations.ClusterExpansion
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N g : ℕ} {G : SimpleGraph (Fin N)} {c₀ β : ℝ}

/-- The complex centred matrix. -/
def Rc (G : SimpleGraph (Fin N)) (g : ℕ) : Matrix (Fin N) (Fin N) ℂ := (centred G g).map Complex.ofReal

def Xm (G : SimpleGraph (Fin N)) (g : ℕ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Ring.inverse (1 + z • Rc G g) * (z • Rc G g)

/-- The hypotheses on the host, in the range where the estimates hold. -/
structure Hyp (G : SimpleGraph (Fin N)) (g : ℕ) (c₀ β : ℝ) : Prop where
  hc : 0 < c₀
  reg : IsRegular G g
  dense : c₀ * (N : ℝ) ≤ g
  norm : opNorm (centred G g) ≤ β
  N0 : 0 < N
  β0 : 0 < β
  β1 : β ≤ 1 / 100000

namespace Hyp

variable (H : Hyp G g c₀ β)
include H

lemma NR : (0 : ℝ) < N := by exact_mod_cast H.N0
lemma gR : (0 : ℝ) < g := lt_of_lt_of_le (mul_pos H.hc H.NR) H.dense
lemma g1 : 1 ≤ g := by exact_mod_cast (show (0 : ℝ) < g from H.gR)

lemma gN : g < N := by
  have v : Fin N := ⟨0, H.N0⟩
  have h1 := H.reg v
  have h2 : (univ.filter (G.Adj v)) ⊆ univ.erase v := fun u hu =>
    mem_erase.2 ⟨fun h => G.irrefl (h ▸ (mem_filter.1 hu).2), mem_univ _⟩
  have h3 := card_le_card h2
  rw [h1, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3
  have := H.N0
  omega

lemma kappa_one : (1 : ℝ) ≤ 136 / c₀ := by
  have h1 : c₀ * (N : ℝ) ≤ 1 * N := by
    rw [one_mul]
    exact H.dense.trans (by exact_mod_cast H.gN.le)
  have := le_of_mul_le_mul_right h1 H.NR
  rw [le_div_iff₀ H.hc]; linarith

omit H in
lemma Rsym (a b : Fin N) : centred G g a b = centred G g b a := centred_symm a b

lemma Rabs (a b : Fin N) : |centred G g a b| ≤ 1 / g := by
  have g0R := H.gR
  have h1 : (1 : ℝ) / N ≤ 1 / g := one_div_le_one_div_of_le g0R (by exact_mod_cast H.gN.le)
  have h2 : (0 : ℝ) ≤ 1 / N := by positivity
  rw [centred_apply, abs_le]
  split_ifs
  · constructor <;> linarith [show (0 : ℝ) ≤ 1 / g by positivity]
  · rw [zero_div]; constructor <;> linarith [show (0 : ℝ) ≤ 1 / g by positivity]

lemma Rsq (a : Fin N) : ∑ b, centred G g a b ^ 2 = qq N g / N := by
  have g0 : (g : ℝ) ≠ 0 := H.gR.ne'
  have N0 : (N : ℝ) ≠ 0 := H.NR.ne'
  have e : ∀ b, centred G g a b ^ 2 = (if G.Adj a b then (1 : ℝ) else 0) * (1 / (g : ℝ) ^ 2 - 2 / (g * N)) +
      1 / (N : ℝ) ^ 2 := by
    intro b
    rw [centred_apply]
    split_ifs <;> ring
  simp only [e, sum_add_distrib, ← sum_mul, sum_boole, H.reg a, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, qq]
  field_simp
  ring

lemma q0 : 0 ≤ qq N g := by
  unfold qq
  rw [sub_nonneg, one_le_div H.gR]; exact_mod_cast H.gN.le

lemma qc : qq N g ≤ c₀⁻¹ := by
  have h1 : (N : ℝ) / g ≤ c₀⁻¹ := by
    rw [div_le_iff₀ H.gR]
    have := mul_le_mul_of_nonneg_left H.dense (inv_nonneg.2 H.hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ H.hc.ne', one_mul] at this
  unfold qq; linarith

omit H in
lemma Rcsym (a b : Fin N) : Rc G g a b = Rc G g b a := by
  simp only [Rc, Matrix.map_apply, centred_symm a b]

lemma nRc : ‖Rc G g‖ ≤ β := norm_map_le _ H.β0.le H.norm

lemma ginv : (1 : ℝ) / g ≤ 1 / (c₀ * N) := one_div_le_one_div_of_le (mul_pos H.hc H.NR) H.dense

/-- The facts about `Γ(z)`, `|z| ≤ 8`. -/
lemma facts (z : ℂ) (hz : ‖z‖ ≤ 8) :
    (1 + z • Rc G g) * Xm G g z = z • Rc G g ∧ (∀ a b, Xm G g z a b = Xm G g z b a) ∧
      ‖Xm G g z‖ ≤ 16 * β ∧ (∀ a b, ‖Xm G g z a b‖ ≤ 136 / (c₀ * N)) ∧ ‖z • Rc G g‖ ≤ 1 / 2 := by
  have β0 := H.β0
  have β1 := H.β1
  set R := Rc G g with hR
  set A : Matrix (Fin N) (Fin N) ℂ := z • R with hA
  have nA : ‖A‖ ≤ 8 * β := by
    rw [hA, norm_smul]; exact mul_le_mul hz H.nRc (norm_nonneg _) (by norm_num)
  have nA2 : ‖A‖ ≤ 1 / 2 := nA.trans (by linarith)
  have Asym : ∀ a b, A a b = A b a := fun a b => by
    simp only [hA, hR, Matrix.smul_apply, Rcsym a b]
  have hu : IsUnit (1 + A) := by
    have h1 : ‖-A‖ < 1 := by rw [norm_neg]; linarith
    have := isUnit_one_sub_of_norm_lt_one h1
    rwa [sub_neg_eq_add] at this
  have hXA : Xm G g z = Ring.inverse (1 + A) * A := rfl
  have hXe : (1 + A) * Xm G g z = A := by
    rw [hXA]; exact Ring.mul_inverse_cancel_left _ _ hu
  have hXsym : ∀ a b, Xm G g z a b = Xm G g z b a := by
    have h1 : (Xm G g z)ᵀ * (1 + A) = A := by
      have h2 := congrArg Matrix.transpose hXe
      have At : Aᵀ = A := by ext a b; exact Asym b a
      rwa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, At] at h2
    have h3 : Xm G g z * (1 + A) = A := by
      apply hu.mul_left_cancel
      rw [← mul_assoc, hXe, add_mul, mul_add, one_mul, mul_one]
    have h4 : (Xm G g z)ᵀ = Xm G g z := hu.mul_right_cancel (h1.trans h3.symm)
    intro a b
    exact congrFun (congrFun h4 b) a
  have nX : ‖Xm G g z‖ ≤ 16 * β := by
    have h1 : Xm G g z = A - A * Xm G g z := by
      have := hXe
      rw [add_mul, one_mul] at this
      exact eq_sub_of_add_eq this
    have h2 : ‖Xm G g z‖ ≤ 8 * β + 1 / 2 * ‖Xm G g z‖ := by
      conv_lhs => rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add nA
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right nA2 (norm_nonneg _))))
    linarith
  refine ⟨hXe, hXsym, nX, ?_, nA2⟩
  intro a b
  have g0R := H.gR
  have h1 : ∀ a b, ‖A a b‖ ≤ 8 / g := by
    intro a b
    rw [hA, Matrix.smul_apply, smul_eq_mul, norm_mul, hR, Rc, Matrix.map_apply, Complex.norm_real,
      Real.norm_eq_abs, show (8 : ℝ) / g = 8 * (1 / g) by ring]
    exact mul_le_mul hz (H.Rabs a b) (abs_nonneg _) (by norm_num)
  have h2 : ∀ a, ∑ b, ‖A a b‖ ^ 2 ≤ 64 / g := by
    intro a
    have e : ∀ b, ‖A a b‖ ^ 2 = ‖z‖ ^ 2 * centred G g a b ^ 2 := fun b => by
      rw [hA, Matrix.smul_apply, smul_eq_mul, norm_mul, hR, Rc, Matrix.map_apply, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [e]
    rw [← mul_sum, H.Rsq, show (64 : ℝ) / g = 64 * (1 / g) by ring]
    refine mul_le_mul ?_ ?_ (div_nonneg H.q0 H.NR.le) (by norm_num)
    · exact (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by norm_num)
    · have e : qq N g / N = 1 / g - 1 / N := by
        have : (g : ℝ) ≠ 0 := g0R.ne'
        have : (N : ℝ) ≠ 0 := H.NR.ne'
        unfold qq; field_simp
      rw [e]; exact sub_le_self _ (by positivity)
  have h3 := resolvent_entry A (Xm G g z) Asym hXe nA2 (s := 64 / g) (by positivity) h1 h2 a b
  refine h3.trans ?_
  rw [show (8 : ℝ) / g + 2 * (64 / g) = 136 * (1 / g) by ring,
    show (136 : ℝ) / (c₀ * N) = 136 * (1 / (c₀ * N)) by ring]
  exact mul_le_mul_of_nonneg_left H.ginv (by norm_num)

/-- The norm of the restrictions of `Γ(z)`. -/
lemma restrict (z : ℂ) (hz : ‖z‖ ≤ 8) (J : Finset (Fin N)) :
    Bd (fun a b => if a ∈ J ∧ b ∈ J then Xm G g z a b else 0) (min (16 * β) (136 * J.card / (c₀ * N))) := by
  have β0 := H.β0
  have hc := H.hc
  have NR := H.NR
  obtain ⟨-, -, nX, ent, -⟩ := H.facts z hz
  set X := Xm G g z with hX
  have hbdX : Bd (fun a b => X a b) (16 * β) := bd_of_norm _ nX
  intro t
  set t' : Fin N → ℂ := fun a => if a ∈ J then t a else 0 with ht'
  have e : ∑ a, ∑ b, (if a ∈ J ∧ b ∈ J then X a b else 0) * (t a * t b) = ∑ a, ∑ b, X a b * (t' a * t' b) := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [ht']
    by_cases ha : a ∈ J <;> by_cases hb : b ∈ J <;> simp [ha, hb]
  have n1 : ∑ a, ‖t' a‖ ^ 2 = ∑ a ∈ J, ‖t a‖ ^ 2 := by
    have : ∀ a, ‖t' a‖ ^ 2 = if a ∈ J then ‖t a‖ ^ 2 else 0 := fun a => by
      simp only [ht']; split_ifs <;> simp
    simp only [this, sum_ite_mem, univ_inter]
  have n2 : ∑ a ∈ J, ‖t a‖ ^ 2 ≤ ∑ a, ‖t a‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have b1 : ‖∑ a, ∑ b, X a b * (t' a * t' b)‖ ≤ 16 * β * ∑ a, ‖t a‖ ^ 2 := by
    refine (hbdX t').trans ?_
    rw [n1]; exact mul_le_mul_of_nonneg_left n2 (by positivity)
  have b2 : ‖∑ a, ∑ b, X a b * (t' a * t' b)‖ ≤ 136 * J.card / (c₀ * N) * ∑ a, ‖t a‖ ^ 2 := by
    have h1 : ‖∑ a, ∑ b, X a b * (t' a * t' b)‖ ≤ 136 / (c₀ * N) * (∑ a, ‖t' a‖) ^ 2 := by
      rw [sq, sum_mul_sum, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (ent a b) (by positivity)
    have h2 : ∑ a, ‖t' a‖ = ∑ a ∈ J, ‖t a‖ := by
      have : ∀ a, ‖t' a‖ = if a ∈ J then ‖t a‖ else 0 := fun a => by
        simp only [ht']; split_ifs <;> simp
      simp only [this, sum_ite_mem, univ_inter]
    have h3 : (∑ a ∈ J, ‖t a‖) ^ 2 ≤ J.card * ∑ a, ‖t a‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left n2 (Nat.cast_nonneg _))
    refine h1.trans ?_
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    ring
  change ‖∑ a, ∑ b, (if a ∈ J ∧ b ∈ J then X a b else 0) * (t a * t b)‖ ≤ _ * ∑ a, ‖t a‖ ^ 2
  rw [e, min_mul_of_nonneg _ _ (sum_nonneg fun _ _ => sq_nonneg _)]
  exact le_min b1 b2

/-- The terms of order `1/N` are `O(1/N)`, uniformly for `|z| ≤ 8`. -/
lemma Mx_le (z : ℂ) (hz : ‖z‖ ≤ 8) :
    ‖Mx (fun a b => Xm G g z a b)‖ ≤ ((136 / c₀) ^ 2 + (136 / c₀) ^ 3) / N := by
  have NR := H.NR
  have hc := H.hc
  obtain ⟨-, -, -, ent, -⟩ := H.facts z hz
  set κ := 136 / c₀ with hκ
  have κ0 : 0 ≤ κ := by positivity
  have ent' : ∀ a b, ‖Xm G g z a b‖ ≤ κ / N := fun a b => (ent a b).trans_eq (by rw [hκ, div_div])
  set e := κ / N with he
  have e0 : 0 ≤ e := by positivity
  unfold Mx
  refine (norm_add_le _ _).trans ?_
  have b1 : ‖∑ v, -(3 / 4 : ℂ) * Xm G g z v v ^ 2‖ ≤ (N : ℝ) * e ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ v ∈ (univ : Finset (Fin N)), ‖-(3 / 4 : ℂ) * Xm G g z v v ^ 2‖ ≤ e ^ 2 := by
      intro v _
      rw [norm_mul, norm_neg, norm_pow]
      have h34 : ‖(3 / 4 : ℂ)‖ ≤ 1 := by norm_num
      refine (mul_le_mul h34 (pow_le_pow_left₀ (norm_nonneg _) (ent' v v) 2) (by positivity) zero_le_one).trans_eq ?_
      rw [one_mul]
    refine (sum_le_sum this).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have b2 : ‖(1 / 2 : ℂ) * ∑ a, ∑ b ∈ univ.erase a, (1 / 9 : ℂ) * (9 * Xm G g z a a * Xm G g z b b * Xm G g z a b +
      6 * Xm G g z a b ^ 3)‖ ≤ (N : ℝ) ^ 2 * e ^ 3 := by
    rw [norm_mul]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have term : ∀ a b : Fin N, ‖(1 / 9 : ℂ) * (9 * Xm G g z a a * Xm G g z b b * Xm G g z a b +
        6 * Xm G g z a b ^ 3)‖ ≤ 2 * e ^ 3 := by
      intro a b
      rw [norm_mul]
      have h19 : ‖(1 / 9 : ℂ)‖ = 1 / 9 := by norm_num
      have t1 : ‖9 * Xm G g z a a * Xm G g z b b * Xm G g z a b‖ ≤ 9 * e ^ 3 := by
        rw [norm_mul, norm_mul, norm_mul, show ‖(9 : ℂ)‖ = 9 by norm_num,
          show 9 * e ^ 3 = 9 * e * e * e by ring]
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (ent' a a) (by norm_num)) (ent' b b)
          (norm_nonneg _) (by positivity)) (ent' a b) (norm_nonneg _) (by positivity)
      have t2 : ‖6 * Xm G g z a b ^ 3‖ ≤ 6 * e ^ 3 := by
        rw [norm_mul, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ent' a b) 3) (by norm_num)
      have := (norm_add_le _ _).trans (add_le_add t1 t2)
      have e3 : 0 ≤ e ^ 3 := pow_nonneg e0 3
      rw [h19]
      linarith
    have : ‖∑ a, ∑ b ∈ univ.erase a, (1 / 9 : ℂ) * (9 * Xm G g z a a * Xm G g z b b * Xm G g z a b +
        6 * Xm G g z a b ^ 3)‖ ≤ (N : ℝ) * ((N : ℝ) * (2 * e ^ 3)) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ a ∈ (univ : Finset (Fin N)), ‖∑ b ∈ univ.erase a, (1 / 9 : ℂ) * (9 * Xm G g z a a * Xm G g z b b *
          Xm G g z a b + 6 * Xm G g z a b ^ 3)‖ ≤ (N : ℝ) * (2 * e ^ 3) := by
        intro a _
        refine (norm_sum_le _ _).trans ((sum_le_sum fun b _ => term a b).trans ?_)
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (card_erase_le).trans_eq (by rw [card_univ, Fintype.card_fin])
      refine (sum_le_sum this).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h12]
    refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans_eq ?_
    ring
  refine (add_le_add b1 b2).trans_eq ?_
  rw [he]
  field_simp

set_option maxHeartbeats 2000000 in
/-- The value of the terms of order `1/N` at `z = 1`. -/
lemma Mx_one : ‖Mx (fun a b => Xm G g 1 a b) -
      ((-(3 / 4) * (1 + qq N g) ^ 2 / N + qq N g * (qq N g - 1) / (3 * N) : ℝ) : ℂ)‖ ≤
    (12 * (136 / c₀) ^ 2 * (1 + c₀⁻¹) ^ 2 * β) / N + (((136 / c₀) ^ 2 * (1 + c₀⁻¹) + 1) / N) / N := by
  have NR := H.NR
  have N0 : (N : ℝ) ≠ 0 := NR.ne'
  have NC : (N : ℂ) ≠ 0 := by exact_mod_cast H.N0.ne'
  have hc := H.hc
  have β0 := H.β0
  have h1z : ‖(1 : ℂ)‖ ≤ 8 := by norm_num
  obtain ⟨hXe, hXsym, -, ent, nA2⟩ := H.facts 1 h1z
  rw [one_smul] at hXe nA2
  set A := Rc G g with hA
  set X := Xm G g 1 with hX
  set q := qq N g with hqd
  have q0 : 0 ≤ q := H.q0
  set c := c₀⁻¹ with hcd
  have c0 : 0 ≤ c := inv_nonneg.2 hc.le
  have qc : q ≤ c := H.qc
  set κ := 136 / c₀ with hκ
  have κ0 : 0 ≤ κ := by positivity
  have cκ : c ≤ κ := by
    rw [hcd, hκ, inv_eq_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hc.le
  have ent' : ∀ a b, ‖X a b‖ ≤ κ / N := fun a b => (ent a b).trans_eq (by rw [hκ, div_div])
  have Asym : ∀ a b, A a b = A b a := fun a b => Rcsym a b
  have Aent : ∀ a b, A a b = ((centred G g a b : ℝ) : ℂ) := fun a b => rfl
  have nA : ‖A‖ ≤ β := H.nRc
  have colA : ∀ u, ∑ w, ‖A w u‖ ^ 2 = q / N := by
    intro u
    rw [hqd, ← H.Rsq u]
    refine sum_congr rfl fun w _ => ?_
    rw [Aent, Complex.norm_real, Real.norm_eq_abs, sq_abs, centred_symm]
  have eX : X = A - A * X := by
    have := hXe
    rw [add_mul, one_mul] at this
    exact eq_sub_of_add_eq this
  set cx : ℝ := 2 * (q / N) with hcx
  have colX : ∀ u, ∑ w, ‖X w u‖ ^ 2 ≤ 4 * (q / N) := by
    intro u
    have h1 := vec_bound A nA2 (fun w => X w u)
    have h2 : ∀ w, X w u = A w u - (A *ᵥ fun v => X v u) w := by
      intro w
      conv_lhs => rw [eX]
      rfl
    have h3 : ∑ w, ‖X w u‖ ^ 2 ≤ 2 * ∑ w, ‖A w u‖ ^ 2 + 2 * ∑ w, ‖(A *ᵥ fun v => X v u) w‖ ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      have := norm_sub_le (A w u) ((A *ᵥ fun v => X v u) w)
      rw [← h2] at this
      have p := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [sq_nonneg (‖A w u‖ - ‖(A *ᵥ fun v => X v u) w‖)]
    rw [colA] at h3
    nlinarith
  have CS : ∀ (f h : Fin N → ℂ) (a b : ℝ), 0 ≤ a → 0 ≤ b → ∑ w, ‖f w‖ ^ 2 ≤ a ^ 2 → ∑ w, ‖h w‖ ^ 2 ≤ b ^ 2 →
      ‖∑ w, f w * h w‖ ≤ a * b := by
    intro f h a b a0 b0 hf hh
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg a0 b0) |>.2
    refine (sum_mul_sq_le_sq_mul_sq univ (fun w => ‖f w‖) (fun w => ‖h w‖)).trans ?_
    rw [mul_pow]
    exact mul_le_mul hf hh (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  set s := Real.sqrt (q / N) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = q / N := Real.sq_sqrt (div_nonneg q0 NR.le)
  have colA' : ∀ u, ∑ w, ‖A w u‖ ^ 2 ≤ s ^ 2 := fun u => (colA u).trans_le s2.ge
  have rowA' : ∀ u, ∑ w, ‖A u w‖ ^ 2 ≤ s ^ 2 := fun u => by
    simp only [Asym u]; exact colA' u
  have colX' : ∀ u, ∑ w, ‖X w u‖ ^ 2 ≤ (2 * s) ^ 2 := fun u => (colX u).trans_eq (by rw [mul_pow, s2]; ring)
  set Ex : Matrix (Fin N) (Fin N) ℂ := X - A with hEx
  have Ev : ∀ v u, Ex v u = -(∑ w, A v w * X w u) := by
    intro v u
    have : Ex = -(A * X) := by rw [hEx]; conv_lhs => rw [eX]
                               abel
    rw [this, Matrix.neg_apply, Matrix.mul_apply]
  have Eent : ∀ v u, ‖Ex v u‖ ≤ 2 * q / N := by
    intro v u
    rw [Ev, norm_neg]
    refine (CS _ _ s (2 * s) s0 (by positivity) (rowA' v) (colX' u)).trans_eq ?_
    rw [show s * (2 * s) = 2 * s ^ 2 by ring, s2]; ring
  have Esq : ∑ u, ∑ v, ‖Ex v u‖ ^ 2 ≤ 4 * β ^ 2 * q := by
    have h1 : ∀ u, ∑ v, ‖Ex v u‖ ^ 2 ≤ 4 * β ^ 2 * (q / N) := by
      intro u
      have h2 := vec_bound A nA (fun w => X w u)
      have h3 : ∀ v, ‖Ex v u‖ = ‖(A *ᵥ fun w => X w u) v‖ := fun v => by
        rw [Ev, norm_neg]; rfl
      simp only [h3]
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left (colX u) (sq_nonneg β)
      linarith
    refine (sum_le_sum fun u _ => h1 u).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have Esum : ∑ a, ∑ b, ‖Ex a b‖ ≤ N * (2 * β * Real.sqrt q) := by
    have h1 : (∑ p : Fin N × Fin N, ‖Ex p.1 p.2‖) ^ 2 ≤ ((N : ℝ) * (2 * β * Real.sqrt q)) ^ 2 := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type, sum_comm]
      have e : ((N : ℝ) * (2 * β * Real.sqrt q)) ^ 2 = ((N * N : ℕ) : ℝ) * (4 * β ^ 2 * q) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt q0]; push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left Esq (Nat.cast_nonneg _)
    rw [← Fintype.sum_prod_type']
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  -- the diagonal
  set d : ℝ := -(1 + q) / N with hd
  have Xdiag : ∀ v, ‖X v v - (d : ℂ)‖ ≤ 2 * β * q / N := by
    intro v
    have e1 : X = A - A * A + A * A * X := by
      conv_lhs => rw [eX]
      conv_lhs => arg 2; arg 2; rw [eX]
      rw [mul_sub, ← mul_assoc]; abel
    have e2 : (A * A) v v = ((q / N : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, hqd, ← H.Rsq v]
      push_cast
      refine sum_congr rfl fun w _ => ?_
      rw [Aent, Aent, centred_symm w v, sq]
    have e3 : A v v = ((-(1 / N) : ℝ) : ℂ) := by
      rw [Aent, centred_apply, if_neg (G.irrefl), zero_div, zero_sub]
    have e4 : X v v - (d : ℂ) = ∑ w, A v w * (A *ᵥ fun u => X u v) w := by
      have h : X v v = A v v - (A * A) v v + (A * A * X) v v := by
        conv_lhs => rw [e1]
        rfl
      rw [h, e2, e3, hd, Matrix.mul_assoc, Matrix.mul_apply]
      have e5 : ∀ w, (A * X) w v = (A *ᵥ fun u => X u v) w := fun w => rfl
      simp only [e5]
      push_cast
      ring
    rw [e4]
    have h5 : ∑ w, ‖(A *ᵥ fun u => X u v) w‖ ^ 2 ≤ (β * (2 * s)) ^ 2 := by
      refine (vec_bound A nA _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (colX' v) (sq_nonneg _)
    refine (CS _ _ s (β * (2 * s)) s0 (by positivity) (rowA' v) h5).trans_eq ?_
    rw [show s * (β * (2 * s)) = 2 * β * s ^ 2 by ring, s2]; ring
  have Xrow : ∀ a, ∑ b, X a b = 0 := by
    intro a
    have Arow : ∀ w, ∑ b, A w b = 0 := fun w => by
      simp only [Aent]
      exact_mod_cast centred_row H.reg H.g1 w
    have h1 : ∀ w, ∑ b, (1 + A) w b * X b a = A w a := fun w => by
      rw [← Matrix.mul_apply, hXe]
    have h2 : (fun w => ∑ b, X w b) + (A *ᵥ fun w => ∑ b, X w b) = 0 := by
      funext w
      have e : ∑ b, X w b + ∑ c, A w c * ∑ b, X c b = ∑ b, ((1 + A) * X) w b := by
        rw [add_mul, one_mul]
        simp only [Matrix.add_apply, Matrix.mul_apply, sum_add_distrib, mul_sum]
        congr 1
        exact sum_comm
      rw [Pi.add_apply, Pi.zero_apply]
      show ∑ b, X w b + ∑ c, A w c * ∑ b, X c b = 0
      rw [e, hXe, Arow]
    have h3 : ∑ w, ‖∑ b, X w b‖ ^ 2 ≤ (1 / 2) ^ 2 * ∑ w, ‖∑ b, X w b‖ ^ 2 := by
      have h4 := vec_bound A nA2 (fun w => ∑ b, X w b)
      refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_)) h4
      have := congrFun h2 w
      rw [Pi.add_apply, Pi.zero_apply] at this
      rw [eq_neg_of_add_eq_zero_right this, norm_neg]
    have h5 : ∑ w, ‖∑ b, X w b‖ ^ 2 = 0 := by
      have : 0 ≤ ∑ w, ‖∑ b, X w b‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h5 a (mem_univ _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  -- the three sums
  set T0 := ∑ v, X v v ^ 2 with hT0
  set T1 := ∑ a, ∑ b ∈ univ.erase a, X a a * X b b * X a b with hT1
  set T2 := ∑ a, ∑ b ∈ univ.erase a, X a b ^ 3 with hT2
  have eM : Mx (fun a b => X a b) = -(3 / 4) * T0 + (1 / 2) * T1 + (1 / 3) * T2 := by
    unfold Mx
    have e1 : ∑ v, -(3 / 4 : ℂ) * X v v ^ 2 = -(3 / 4) * T0 := by rw [hT0, mul_sum]
    have e2 : ∑ a, ∑ b ∈ univ.erase a, (1 / 9 : ℂ) * (9 * X a a * X b b * X a b + 6 * X a b ^ 3) =
        T1 + (2 / 3) * T2 := by
      rw [hT1, hT2, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [e1, e2]
    ring
  have Xd : ∀ v, ‖X v v‖ ≤ κ / N := fun v => ent' v v
  have dn : ‖(d : ℂ)‖ = (1 + q) / N := by
    rw [Complex.norm_real, Real.norm_eq_abs, hd, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have qκ : (1 + q) ≤ (1 + c) := by linarith
  set C1 := 1 + c with hC1
  have C10 : 1 ≤ C1 := by linarith
  -- T0
  have b0 : ‖T0 - (((1 + q) ^ 2 / N : ℝ) : ℂ)‖ ≤ 4 * κ * C1 * β / N := by
    have e : (((1 + q) ^ 2 / N : ℝ) : ℂ) = ∑ _v : Fin N, (d : ℂ) ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hd]
      push_cast; field_simp
    rw [e, hT0, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ v ∈ (univ : Finset (Fin N)), ‖X v v ^ 2 - (d : ℂ) ^ 2‖ ≤ (2 * β * q / N) * ((κ + C1) / N) := by
      intro v _
      rw [sq_sub_sq, norm_mul, mul_comm]
      refine mul_le_mul (Xdiag v) ?_ (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans ?_
      rw [dn, add_div κ]
      exact add_le_add (Xd v) (div_le_div_of_nonneg_right qκ NR.le)
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e2 : (N : ℝ) * (2 * β * q / N * ((κ + C1) / N)) = 2 * q * (κ + C1) * β / N := by field_simp
    rw [e2]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ β0.le) NR.le
    have h1 : q ≤ C1 := by linarith
    have h2 : κ + C1 ≤ 2 * κ * 1 + C1 := by linarith
    have h3 : C1 ≤ κ + 1 := by linarith
    have h4 : (1 : ℝ) ≤ κ := by
      exact H.kappa_one
    nlinarith
  -- T1
  have b1 : ‖T1‖ ≤ (κ ^ 2 * C1 / N) / N + 2 * κ ^ 2 * C1 * β / N := by
    have e : T1 = ∑ a, X a a * ((d : ℂ) * (-(X a a)) + ∑ b ∈ univ.erase a, (X b b - d) * X a b) := by
      rw [hT1]
      refine sum_congr rfl fun a _ => ?_
      have h1 : ∑ b ∈ univ.erase a, X a b = -(X a a) := by
        rw [sum_erase_eq_sub (mem_univ a), Xrow, zero_sub]
      rw [← h1, mul_sum (s := univ.erase a) (a := (d : ℂ)), ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ a ∈ (univ : Finset (Fin N)), ‖X a a * ((d : ℂ) * (-(X a a)) + ∑ b ∈ univ.erase a, (X b b - d) * X a b)‖ ≤
        (κ / N) * (C1 / N * (κ / N) + (N : ℝ) * (2 * β * q / N * (κ / N))) := by
      intro a _
      rw [norm_mul]
      refine mul_le_mul (Xd a) ?_ (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_neg, dn]
        exact mul_le_mul (div_le_div_of_nonneg_right qκ NR.le) (Xd a) (norm_nonneg _) (by positivity)
      · refine (norm_sum_le _ _).trans ?_
        have : ∀ b ∈ univ.erase a, ‖(X b b - (d : ℂ)) * X a b‖ ≤ 2 * β * q / N * (κ / N) := fun b _ => by
          rw [norm_mul]; exact mul_le_mul (Xdiag b) (ent' a b) (norm_nonneg _) (by positivity)
        refine (sum_le_sum this).trans ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (card_erase_le).trans_eq (by rw [card_univ, Fintype.card_fin])
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e2 : (N : ℝ) * (κ / N * (C1 / N * (κ / N) + (N : ℝ) * (2 * β * q / N * (κ / N)))) =
        (κ ^ 2 * C1 / N) / N + 2 * κ ^ 2 * q * β / N := by field_simp
    rw [e2]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) β0.le) NR.le)
  -- T2
  have b2 : ‖T2 - ((q * (q - 1) / N + (1 / N) / N : ℝ) : ℂ)‖ ≤ 6 * κ ^ 2 * C1 * β / N := by
    have e : ((q * (q - 1) / N + (1 / N) / N : ℝ) : ℂ) = ∑ a, ∑ b ∈ univ.erase a, A a b ^ 3 := by
      have h1 : ∀ a : Fin N, ∑ b ∈ univ.erase a, centred G g a b ^ 3 = (q * (q - 1) / N + (1 / N) / N) / N := by
        intro a
        have g0 : (g : ℝ) ≠ 0 := H.gR.ne'
        have t : ∀ b, centred G g a b ^ 3 = (if G.Adj a b then (1 : ℝ) else 0) *
            ((1 / (g : ℝ) - 1 / N) ^ 3 + (1 / (N : ℝ)) ^ 3) - (1 / (N : ℝ)) ^ 3 := by
          intro b
          rw [centred_apply]
          split_ifs <;> ring
        rw [sum_erase_eq_sub (mem_univ a)]
        simp only [t, sum_sub_distrib, ← sum_mul, sum_boole, H.reg a, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, if_neg (G.irrefl), zero_mul]
        rw [hqd, qq]
        field_simp
        ring
      simp only [Aent, ← Complex.ofReal_pow, ← Complex.ofReal_sum, h1]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      field_simp
    rw [e, hT2, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have term : ∀ a b, ‖X a b ^ 3 - A a b ^ 3‖ ≤ ‖Ex a b‖ * (3 * (κ / N) ^ 2) := by
      intro a b
      have e1 : X a b ^ 3 - A a b ^ 3 = Ex a b * (X a b ^ 2 + X a b * A a b + A a b ^ 2) := by
        rw [hEx, Matrix.sub_apply]; ring
      have hA1 : ‖A a b‖ ≤ κ / N := by
        rw [Aent, Complex.norm_real, Real.norm_eq_abs]
        refine (H.Rabs a b).trans (H.ginv.trans ?_)
        have e2 : 1 / (c₀ * (N : ℝ)) = c / N := by rw [hcd, one_div, mul_inv, div_eq_mul_inv]
        rw [e2]
        exact div_le_div_of_nonneg_right cκ NR.le
      rw [e1, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have p1 : ‖X a b ^ 2‖ ≤ (κ / N) ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ent' a b) 2
      have p2 : ‖X a b * A a b‖ ≤ (κ / N) ^ 2 := by
        rw [norm_mul, sq]; exact mul_le_mul (ent' a b) hA1 (norm_nonneg _) (by positivity)
      have p3 : ‖A a b ^ 2‖ ≤ (κ / N) ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hA1 2
      have := norm_add₃_le (a := X a b ^ 2) (b := X a b * A a b) (c := A a b ^ 2)
      linarith
    have : ∀ a ∈ (univ : Finset (Fin N)), ‖∑ b ∈ univ.erase a, X a b ^ 3 - ∑ b ∈ univ.erase a, A a b ^ 3‖ ≤
        (∑ b, ‖Ex a b‖) * (3 * (κ / N) ^ 2) := by
      intro a _
      rw [← sum_sub_distrib, sum_mul]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun b _ => term a b).trans ?_)
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    refine (sum_le_sum this).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right Esum (by positivity)).trans ?_
    have e2 : (N : ℝ) * (2 * β * Real.sqrt q) * (3 * (κ / N) ^ 2) = 6 * κ ^ 2 * Real.sqrt q * β / N := by
      field_simp; ring
    rw [e2]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) β0.le)
      NR.le
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have eT : Mx (fun a b => X a b) - ((-(3 / 4) * (1 + q) ^ 2 / N + q * (q - 1) / (3 * N) : ℝ) : ℂ) =
      -(3 / 4) * (T0 - (((1 + q) ^ 2 / N : ℝ) : ℂ)) + (1 / 2) * T1 +
        (1 / 3) * (T2 - ((q * (q - 1) / N + (1 / N) / N : ℝ) : ℂ)) + ((((1 / N) / N) / 3 : ℝ) : ℂ) := by
    rw [eM]
    push_cast
    ring
  rw [eT]
  have n1 : ‖(-(3 / 4) : ℂ)‖ ≤ 1 := by norm_num
  have n2 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  have n3 : ‖(1 / 3 : ℂ)‖ ≤ 1 := by norm_num
  have m : ∀ (a b : ℂ) (B : ℝ), ‖a‖ ≤ 1 → ‖b‖ ≤ B → ‖a * b‖ ≤ B := fun a b B ha hb => by
    rw [norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have n4 : ‖((((1 / N) / N) / 3 : ℝ) : ℂ)‖ ≤ (1 / N) / N := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by norm_num)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (m _ _ _ n1 b0) (m _ _ _ n2 b1))) (m _ _ _ n3 b2))) n4).trans ?_)
  have h1 : (1 : ℝ) ≤ κ := by
    exact H.kappa_one
  have hb : 0 ≤ β / N := div_nonneg β0.le NR.le
  have e3 : 4 * κ * C1 * β / N + ((κ ^ 2 * C1 / N) / N + 2 * κ ^ 2 * C1 * β / N) + 6 * κ ^ 2 * C1 * β / N +
      (1 / N) / N = (4 * κ * C1 + 8 * κ ^ 2 * C1) * (β / N) + ((κ ^ 2 * C1 + 1) / N) / N := by ring
  have e4 : 12 * κ ^ 2 * C1 ^ 2 * β / N = 12 * κ ^ 2 * C1 ^ 2 * (β / N) := by ring
  rw [e3, e4]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hb) le_rfl
  have k2 : κ ≤ κ ^ 2 := by nlinarith
  have C2 : C1 ≤ C1 ^ 2 := by nlinarith
  have h5 : κ * C1 ≤ κ ^ 2 * C1 ^ 2 := mul_le_mul k2 C2 (by linarith) (sq_nonneg _)
  have h6 : κ ^ 2 * C1 ≤ κ ^ 2 * C1 ^ 2 := mul_le_mul_of_nonneg_left C2 (sq_nonneg _)
  have h7 : 0 ≤ κ ^ 2 * C1 ^ 2 := by positivity
  nlinarith

end Hyp

end

end DenseHost.Templates
