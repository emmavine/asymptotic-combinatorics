module

public import HamRows.Moments.Weak
public import HamRows.All.Main
public import HamRows.Unif.Main
public import HamRows.Basic

/-!
# The mean and the variance of the number of Hamiltonian pairs

The rows are cut into `K + 1` classes. For each pair of classes the rows concerned are brought to the first places, where `UniformSquare`
applies; so the squares of the normalised number of pairs are uniformly integrable, and the limit law gives the first two moments.
-/

@[expose] public section

namespace HamRows.Moments

open Finset Equiv Intercalates Filter HamRows.All
open Intercalates.Assembly (EU rounds EU_comp_perm EU_const card_latin_ne)
open Variance.BlockUI (ovr ovr_nonneg EU_mono EU_add EU_mul)
open HamRows.MomentTools (ovr_sum_le ovr_anti EU_sum mean_eq)
open scoped Topology NNReal

noncomputable section

variable {n K : ℕ}

/-- The centred number of pairs of the class `p`, divided by `√n`. -/
def Wp (K n : ℕ) (p : Fin (K + 1) × Fin (K + 1)) (F : Fin n → Perm (Fin n)) : ℝ :=
  (psum (act n n) fun i j => (if cl K i j = p then 1 else 0) * hF n F i j) / √n

/-- The normalised number of Hamiltonian pairs. -/
def Xn (n : ℕ) (F : Fin n → Perm (Fin n)) : ℝ := ((numHam F : ℝ) - Real.exp 1 / 2 * n) / √n

theorem Xn_eq (hn : 0 < n) (F : Fin n → Perm (Fin n)) : Xn n F = ∑ p, Wp K n p F + -(Real.exp 1 / 2) / √n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s1 : ∑ p : Fin (K + 1) × Fin (K + 1), Wp K n p F = (psum (act n n) fun i j => hF n F i j) / √n := by
    unfold Wp
    rw [← sum_div, ← psum_sum]
    congr 1
    refine psum_congr fun i _ j _ => ?_
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  have h : psum (act n n) (fun i j => hF n F i j) = numHam F - Real.exp 1 / n * ((n : ℝ) * (n - 1) / 2) := by
    unfold hF
    rw [psum_sub, psum_ham, numHamFirst_self]
    have : psum (act n n) (fun _ _ => Real.exp 1 / n) = Real.exp 1 / n * psum (act n n) fun _ _ => 1 := by
      rw [← psum_mul]; simp only [mul_one]
    rw [this, psum_one le_rfl]
  rw [s1, h, ← add_div]
  unfold Xn
  congr 1
  field_simp
  ring

/-! ## One pair of classes -/

theorem Wp_UI {κ : ℝ} (hκ : 0 < κ) (US : ∀ c₁ > (0 : ℝ), ∀ c₂ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ L : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ,
    (m : ℝ) ≤ κ * n → c₂ * n ≤ m → ∀ u, Coef u → c₁ * (m : ℝ) ^ 2 / n ≤ Vu u m n →
      EU n (fun F => if L * √n < |statL u (rounds m F)| then statL u (rounds m F) ^ 2 / n else 0) ≤ ε)
    (hK : 4 ≤ κ * (K + 1)) (p : Fin (K + 1) × Fin (K + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, EU n (fun F => ovr L (Wp K n p F)) ≤ ε := by
  have k0 : (0 : ℝ) < K + 1 := by positivity
  have e0 := Real.exp_pos 1
  by_cases hp : p.1 ≤ p.2
  swap
  · -- no pair of this class
    refine ⟨0, Eventually.of_forall fun n => ?_⟩
    have z : ∀ F : Fin n → Perm (Fin n), Wp K n p F = 0 := fun F => by
      unfold Wp psum
      rw [sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_, zero_div]
      have : ¬cl K i j = p := fun e => hp (by rw [← e]; exact min_le_max)
      simp [this]
    have : (fun F : Fin n → Perm (Fin n) => ovr 0 (Wp K n p F)) = fun _ => (0 : ℝ) := funext fun F => by rw [z]; unfold ovr; simp
    rw [this, EU_const]; exact hε.le
  have v0 : 0 < vb K p := by
    unfold vb
    rcases hp.lt_or_eq with q | q
    · rw [if_pos q]; positivity
    · rw [if_neg (by rw [q]; exact lt_irrefl _), if_pos q]; positivity
  obtain ⟨L, n₀, H⟩ := US (Real.exp 1 * vb K p / 4) (by positivity) (1 / (2 * (K + 1))) (by positivity) ε hε
  refine ⟨L, ?_⟩
  have cnt := (tendsto_order.1 (tendsto_Np (K := K) (m := fun n => n) (fun n => le_rfl) tendsto_natCast_atTop_atTop p)).1 (vb K p / 2) (by linarith)
  filter_upwards [cnt, eventually_ge_atTop (max n₀ (2 * (K + 1)))] with n h1 h2
  have nK : 2 * (K + 1) ≤ n := (le_max_right _ _).trans h2
  have nKr : 2 * ((K : ℝ) + 1) ≤ n := by exact_mod_cast nK
  have n0 : (0 : ℝ) < n := by linarith
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
  -- the rows of the two classes
  set J : Finset (Fin (K + 1)) := {p.1, p.2} with hJ
  set S := Sj K n n J with hS
  set g : Fin n → Fin n → ℝ := fun i j => if cl K i j = p then 1 else 0 with hg
  have SA : S ⊆ act n n := filter_subset _ _
  have all : ∀ i : Fin n, i ∈ act n n := fun i => mem_filter.2 ⟨mem_univ _, i.2⟩
  have gz : ∀ i j, (i ∉ S ∨ j ∉ S) → g i j = 0 := by
    intro i j h
    refine if_neg fun e => ?_
    have e1 : min (cls K i) (cls K j) = p.1 := congrArg Prod.fst e
    have e2 : max (cls K i) (cls K j) = p.2 := congrArg Prod.snd e
    have mem : ∀ i : Fin n, cls K i = p.1 ∨ cls K i = p.2 → i ∈ S := fun i q => mem_filter.2 ⟨all i, by
      rcases q with q | q <;> rw [q, hJ] <;> simp⟩
    rcases le_total (cls K i) (cls K j) with c | c
    · rw [min_eq_left c] at e1; rw [max_eq_right c] at e2
      exact h.elim (fun o => o (mem i (.inl e1))) fun o => o (mem j (.inr e2))
    · rw [min_eq_right c] at e1; rw [max_eq_left c] at e2
      exact h.elim (fun o => o (mem i (.inr e2))) fun o => o (mem j (.inl e1))
  have red : ∀ f : Fin n → Fin n → ℝ, psum (act n n) (fun i j => g i j * f i j) = psum S fun i j => g i j * f i j := fun f =>
    psum_subset SA fun i j h => by rw [gz i j h, zero_mul]
  -- the size
  have M1 : (S.card : ℝ) ≤ κ * n := by
    refine (card_Sj le_rfl J).trans ?_
    have cJ : (J.card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
    have x1 : 1 ≤ (n : ℝ) / (K + 1) := by rw [le_div_iff₀ k0]; linarith
    calc (J.card : ℝ) * (n / (K + 1) + 1) ≤ 2 * (2 * (n / (K + 1))) := by gcongr; linarith
      _ = 4 * (n / (K + 1)) := by ring
      _ ≤ κ * (K + 1) * (n / (K + 1)) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = κ * n := by field_simp
  have M2 : 1 / (2 * ((K : ℝ) + 1)) * n ≤ S.card := by
    have a := (abs_le.1 (nc_close (K := K) (le_refl n) p.1)).1
    have b : (nc n n p.1 : ℝ) ≤ S.card := Nat.cast_le.2 (card_le_card fun i hi => by
      obtain ⟨q1, q2⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨q1, by rw [q2, hJ]; simp⟩)
    have c : 1 ≤ (n : ℝ) / (2 * (K + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
    have d : (n : ℝ) / (K + 1) = 2 * (n / (2 * (K + 1))) := by field_simp
    have e : 1 / (2 * ((K : ℝ) + 1)) * n = n / (2 * (K + 1)) := by ring
    rw [e]; linarith
  have hu : Coef (pull S g) := by
    intro r t
    unfold pull
    split_ifs
    · rw [hg]; dsimp only; split_ifs <;> norm_num
    · simp
  have SM : (S.card : ℝ) ≤ n := Nat.cast_le.2 ((card_le_card SA).trans (card_act _))
  have M3 : Real.exp 1 * vb K p / 4 * (S.card : ℝ) ^ 2 / n ≤ Vu (pull S g) S.card n := by
    rw [Vu_front]
    have q : psum S (fun i j => g i j ^ 2) = Np n n p := by
      have e : (fun i j => g i j ^ 2) = fun i j => g i j * g i j := funext fun i => funext fun j => sq _
      rw [e, ← red g]
      unfold Np
      refine psum_congr fun i _ j _ => ?_
      rw [hg]; dsimp only; split_ifs <;> simp
    rw [q]
    have h1' : vb K p / 2 * (n : ℝ) ^ 2 < 2 * Np n n p := (lt_div_iff₀ (by positivity)).1 h1
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) SM 2
    have a : vb K p / 4 * (S.card : ℝ) ^ 2 ≤ Np n n p := by
      have := mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ vb K p / 4)
      linarith
    calc Real.exp 1 * vb K p / 4 * (S.card : ℝ) ^ 2 / n = Real.exp 1 / n * (vb K p / 4 * (S.card : ℝ) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
  have main := H n ((le_max_left _ _).trans h2) S.card M1 M2 (pull S g) hu M3
  obtain ⟨ρ, hρ⟩ := exists_front S
  rw [← EU_comp_perm ρ] at main
  refine le_trans (le_of_eq (congrArg (EU n) (funext fun F => ?_))) main
  rw [statL_front S hρ g F, ← red (hF n F)]
  have w : Wp K n p F = (psum (act n n) fun i j => g i j * hF n F i j) / √n := rfl
  rw [w]
  set y := psum (act n n) fun i j => g i j * hF n F i j
  unfold ovr
  have c : (L < |y / √n|) ↔ L * √n < |y| := by rw [abs_div, abs_of_pos s0]; exact lt_div_iff₀ s0
  rw [div_pow, s2]
  exact if_congr c rfl rfl

/-! ## All the pairs -/

theorem Xn_UI (US : UniformSquare) : UI Xn := by
  obtain ⟨κ, hκ, -, US⟩ := US
  obtain ⟨K, hK⟩ := exists_nat_ge (4 / κ)
  have hK' : 4 ≤ κ * (K + 1) := by rw [div_le_iff₀ hκ] at hK; linarith
  intro ε hε
  set I : Finset (Fin (K + 1) × Fin (K + 1)) := univ with hI
  have ne : I.Nonempty := univ_nonempty
  set m : ℝ := (I.card : ℝ) with hm
  have m0 : 0 < m := by rw [hm]; exact_mod_cast ne.card_pos
  have δ0 : 0 < ε / (8 * m ^ 3) := by positivity
  choose L hL using fun p => Wp_UI (K := K) hκ US hK' p δ0
  set B : ℝ := ∑ p ∈ I, |L p| with hB
  refine ⟨2 * (m * B), fun L' hL' => ?_⟩
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_all.2 hL, cast.eventually_ge_atTop (2 * Real.exp 1 ^ 2 / ε), eventually_ge_atTop 1] with n hn hn2 hn3
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn3
  have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
  have lev : ∀ p, L p ≤ L' / 2 / m := by
    intro p
    have h1 : L p ≤ B := (le_abs_self _).trans (single_le_sum (f := fun p => |L p|) (fun _ _ => abs_nonneg _) (mem_univ p))
    rw [le_div_iff₀ m0]
    have := mul_le_mul_of_nonneg_right h1 m0.le
    linarith [mul_comm m B]
  have point : ∀ F : Fin n → Perm (Fin n), ovr L' (Xn n F) ≤ 4 * (m ^ 2 * ∑ p ∈ I, ovr (L p) (Wp K n p F)) + Real.exp 1 ^ 2 / n := by
    intro F
    have sp := Unif.split_ovr (l := L' / 2) (Xn_eq (K := K) hn3 F)
    rw [show 2 * (L' / 2) = L' by ring] at sp
    refine sp.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (le_of_eq ?_))
    · refine (ovr_sum_le I ne _ (L' / 2)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      exact sum_le_sum fun p _ => ovr_anti (lev p) _
    · rw [div_pow, s2]; ring
  refine (EU_mono point).trans ?_
  rw [EU_add, EU_const, EU_mul, EU_mul, EU_sum]
  have a : ∑ p ∈ I, EU n (fun F => ovr (L p) (Wp K n p F)) ≤ m * (ε / (8 * m ^ 3)) :=
    (sum_le_card_nsmul _ _ _ fun p _ => hn p).trans (le_of_eq (by rw [nsmul_eq_mul, ← hm]))
  have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 4 * m ^ 2)
  have c : 4 * m ^ 2 * (m * (ε / (8 * m ^ 3))) = ε / 2 := by field_simp; norm_num
  have d : Real.exp 1 ^ 2 / n ≤ ε / 2 := by
    rw [div_le_iff₀ hε] at hn2
    rw [div_le_iff₀ n0]; linarith
  linarith

theorem stepMoments : StepMoments := by
  intro US TN
  have ui := Xn_UI US
  have first := first_lim (X := Xn) TN ui
  have second := second_lim (X := Xn) TN ui
  have vr : (((Real.exp 1 / 2).toNNReal : ℝ≥0) : ℝ) = Real.exp 1 / 2 := Real.coe_toNNReal _ (by positivity)
  rw [vr] at second
  have mean1 : ∀ n : ℕ, (mean n (fun F => (numHam F : ℝ)) - Real.exp 1 / 2 * n) / √n = EU n (Xn n) := by
    intro n
    rw [mean_eq]
    have e : Xn n = fun F => (√(n : ℝ))⁻¹ * (numHam F : ℝ) + -((√(n : ℝ))⁻¹ * (Real.exp 1 / 2 * n)) := funext fun F => by unfold Xn; ring
    rw [e, EU_add, EU_const, EU_mul]; ring
  refine ⟨first.congr fun n => (mean1 n).symm, ?_⟩
  have lim := second.sub (first.pow 2)
  rw [show Real.exp 1 / 2 - (0 : ℝ) ^ 2 = Real.exp 1 / 2 by ring] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
  have s0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 n0).ne'
  set a := mean n (fun F => (numHam F : ℝ)) with ha
  have e : (fun F : Fin n → Perm (Fin n) => ((numHam F : ℝ) - a) ^ 2) = fun F => n * Xn n F ^ 2 +
      ((-2 * ((a - Real.exp 1 / 2 * n) * √n)) * Xn n F + (a - Real.exp 1 / 2 * n) ^ 2) := funext fun F => by
    have x : (numHam F : ℝ) = √n * Xn n F + Real.exp 1 / 2 * n := by unfold Xn; field_simp; ring
    rw [x]
    linear_combination Xn n F ^ 2 * s2
  have m1 : EU n (fun F => Xn n F) = (a - Real.exp 1 / 2 * n) / √n := (mean1 n).symm
  rw [mean_eq (fun F => ((numHam F : ℝ) - a) ^ 2), e, EU_add, EU_mul, EU_add, EU_mul, EU_const]
  rw [m1, div_pow, s2]
  field_simp
  ring

end

end HamRows.Moments
