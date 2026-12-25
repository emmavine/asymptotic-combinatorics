module

public import Marginals.Full.Steps

@[expose] public section

/-!
# The steps imply the theorem

`main_of_steps` is **conditional**: its hypotheses are the propositions of `Steps.lean`.
-/

namespace Marginals.Full
open Finset

variable {n : ℕ}

/-! ## Elementary facts -/

theorem exists_of_weighted {ι : Type*} [Fintype ι] {p F : ι → ℝ} {v : ℝ} (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (h : v ≤ ∑ i, p i * F i) : ∃ i, p i ≠ 0 ∧ v ≤ F i := by
  by_contra hc
  push Not at hc
  have h2 : ∑ i, p i * F i < ∑ i, p i * v := by
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra h'
      push Not at h'
      simp [h'] at h1
    refine sum_lt_sum (fun j _ => ?_)
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left (hc i hi) ((h0 i).lt_of_ne' hi)⟩
    rcases eq_or_ne (p j) 0 with hj | hj
    · simp [hj]
    · exact mul_le_mul_of_nonneg_left (hc j hj).le (h0 j)
  rw [← sum_mul, h1, one_mul] at h2
  linarith

theorem free_update {σ : ℕ → Equiv.Perm (Fin n)} {k j : ℕ} (τ : Equiv.Perm (Fin n)) (hj : j ≤ k) (x u : Fin n) :
    Free (Function.update σ k τ) j x u ↔ Free σ j x u := by
  refine forall₂_congr fun i hi => ?_
  rw [Function.update_of_ne (by omega)]

theorem Compatible.update {σ : ℕ → Equiv.Perm (Fin n)} {k : ℕ} (h : Compatible σ k) {τ : Equiv.Perm (Fin n)}
    (hτ : ∀ x, Free σ k x (τ x)) : Compatible (Function.update σ k τ) (k + 1) := by
  intro i hi x
  rw [free_update τ (by omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
  · rw [Function.update_of_ne (by omega)]; exact h i h' x
  · rw [Function.update_self]; exact hτ x

theorem sum_range_timed (ρ : Equiv.Perm (Fin n)) (g : ℕ → ℝ) (G : Fin n → ℝ)
    (h : ∀ j : Fin n, g j = G (ρ j)) : ∑ j ∈ range n, g j = ∑ c, G c := by
  rw [← Equiv.sum_comp ρ, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => h j

@[simp] theorem timed_fin (ρ : Equiv.Perm (Fin n)) (Y : Fin n → Fin n → Fin n → ℝ) (x u j : Fin n) :
    timed ρ Y x u j = Y x u (ρ j) := by simp [timed]

theorem weight_timed {a ω : ℝ} {Y : Fin n → Fin n → Fin n → ℝ} (hY : Tristochastic Y) (hl : ∀ i j k, a / n ≤ Y i j k)
    (hu : ∀ i j k, Y i j k ≤ ω) (ρ : Equiv.Perm (Fin n)) : Weight a ω (timed ρ Y) where
  lower x u j hj := by simp only [timed, hj, dif_pos]; exact hl _ _ _
  upper x u j hj := by simp only [timed, hj, dif_pos]; exact hu _ _ _
  cell x u := by rw [sum_range_timed ρ _ (fun c => Y x u c) (fun j => timed_fin ρ Y x u j)]; exact hY.symbol x u
  row x j hj := by simp only [timed, hj, dif_pos]; exact hY.column _ _
  col u j hj := by simp only [timed, hj, dif_pos]; exact hY.row _ _

/-- From `n` disjoint permutations to a Latin square, with the value of a linear form. -/
theorem latin_of_compatible {σ : ℕ → Equiv.Perm (Fin n)} (h : Compatible σ n) (ρ : Equiv.Perm (Fin n))
    (l : Fin n → Fin n → Fin n → ℝ) : ∃ L : LatinSquare n,
      ∑ i, ∑ j, l i j (L.1 i j) = ∑ j ∈ range n, ∑ x, timed ρ l x (σ j x) j := by
  have hinj : ∀ x, Function.Injective fun j : Fin n => σ j x := by
    intro x i j hij
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact absurd hij (h j j.2 x i hlt)
    · rfl
    · exact absurd hij.symm (h i i.2 x j hlt)
  have hbij := fun x => Finite.injective_iff_bijective.1 (hinj x)
  choose J hJ using fun x => (hbij x).2
  have hJ' : ∀ x (j : Fin n), J x (σ j x) = j := fun x j => hinj x (hJ x _)
  refine ⟨⟨fun x u => ρ (J x u), fun x => Finite.injective_iff_bijective.1 fun u u' e => ?_,
    fun u => Finite.injective_iff_bijective.1 fun x x' e => ?_⟩, ?_⟩
  · have e := ρ.injective e
    have h1 := hJ x u; have h2 := hJ x u'
    simp only [e] at h1
    exact h1.symm.trans h2
  · have e : J x u = J x' u := ρ.injective e
    have h1 := hJ x u; have h2 := hJ x' u
    simp only [e] at h1
    exact (σ _).injective (h1.trans h2.symm)
  · rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ x, timed ρ l x (σ j x) j)]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← (hbij x).sum_comp]
    exact sum_congr rfl fun j _ => by simp [hJ']

theorem nonempty_latin (n : ℕ) : Nonempty (LatinSquare n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  · have : NeZero n := ⟨hn.ne'⟩
    exact ⟨⟨fun i j => i + j, fun i => (Equiv.addLeft i).bijective, fun j => (Equiv.addRight j).bijective⟩⟩

namespace Pars.Valid
variable {P : Pars}

theorem s_pos (h : P.Valid n) : 0 < P.s := mul_pos h.eps_pos h.a_pos
theorem s_le_a (h : P.Valid n) : P.s ≤ P.a := by
  have := mul_le_mul_of_nonneg_right h.eps_le h.a_pos.le
  have h2 := h.a_pos
  unfold Pars.s; linarith
theorem n_pos (h : P.Valid n) : 0 < n := by have := h.m_lt; omega
theorem phi_pos (h : P.Valid n) : 0 < P.φ :=
  lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (mul_pos h.theta_pos (Real.exp_pos _)))
    (mul_pos h.eps_pos (pow_pos h.s_pos 2))) h.phi_ge

/-- The total loss of the value is at most `1/20` of the size of the form. -/
theorem loss_le (h : P.Valid n) : P.φ * (1 / P.a + 4 / P.s) ≤ 1 / 20 := by
  have hs := h.s_pos
  have ha := h.a_pos
  have h1 : 1 / P.a ≤ 1 / P.s := one_div_le_one_div_of_le hs h.s_le_a
  have h2 : 1 / P.a + 4 / P.s ≤ 5 / P.s := by
    have : 5 / P.s = 1 / P.s + 4 / P.s := by ring
    linarith
  have h3 : P.s ≤ 1 := by have := h.s_le_a; have := h.a_le; linarith
  calc P.φ * (1 / P.a + 4 / P.s) ≤ P.s ^ 2 / 100 * (5 / P.s) :=
        mul_le_mul h.phi_le_s h2 (by positivity) (by positivity)
    _ = P.s / 20 := by field_simp; ring
    _ ≤ 1 / 20 := by linarith
end Pars.Valid

/-! ## The potential decreases in the mean -/

theorem pot_step (hR : RowStep) (hC : ColStep) (hD : CodegreeStep) {P : Pars} (hP : P.Valid n)
    {Y : Fin n → Fin n → ℕ → ℝ} (hY : Weight P.a P.ω Y) {σ : ℕ → Equiv.Perm (Fin n)} {k : ℕ} (hk : k < P.m)
    (hg : Good P Y σ k) {f p} (hp : IsDraw Y σ k (P.corr n k) f p) :
    ∑ τ, p τ * pot P Y (Function.update σ k τ) (k + 1) ≤ pot P Y σ k := by
  have sw : ∀ {ι κ : Type} [Fintype ι] (S : Finset κ) (F : Equiv.Perm (Fin n) → ι → κ → ℝ),
      ∑ τ, p τ * ∑ i, ∑ c ∈ S, F τ i c = ∑ i, ∑ c ∈ S, ∑ τ, p τ * F τ i c := by
    intro ι κ _ S F
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  simp only [pot, mul_add, sum_add_distrib]
  have e1 := sw (range n) (fun τ x c => rowPot P Y 1 (Function.update σ k τ) (k + 1) x c)
  have e2 := sw (range n) (fun τ x c => rowPot P Y (-1) (Function.update σ k τ) (k + 1) x c)
  have e3 := sw (range n) (fun τ x c => colPot P Y 1 (Function.update σ k τ) (k + 1) x c)
  have e4 := sw (range n) (fun τ x c => colPot P Y (-1) (Function.update σ k τ) (k + 1) x c)
  have e5 := sw (univ : Finset (Fin n))
    (fun τ x x' => if x ≠ x' then coPot P Y (Function.update σ k τ) (k + 1) x x' else 0)
  rw [e1, e2, e3, e4, e5]
  gcongr with x _ c hc x _ c hc x _ c hc x _ c hc x _ x' _
  · exact hR n P hP Y hY σ k hk hg f p hp 1 (Or.inl rfl) x c (mem_range.1 hc)
  · exact hR n P hP Y hY σ k hk hg f p hp (-1) (Or.inr rfl) x c (mem_range.1 hc)
  · exact hC n P hP Y hY σ k hk hg f p hp 1 (Or.inl rfl) x c (mem_range.1 hc)
  · exact hC n P hP Y hY σ k hk hg f p hp (-1) (Or.inr rfl) x c (mem_range.1 hc)
  · by_cases h : x = x'
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, if_true]
      exact hD n P hP Y hY σ k hk hg f p hp x x' h

theorem value_zero (l Y : Fin n → Fin n → ℕ → ℝ) (m : ℕ) (σ σ' : ℕ → Equiv.Perm (Fin n)) :
    value l Y m σ 0 = value l Y m σ' 0 := by
  simp [value, dens, Free]

theorem pot_zero (P : Pars) (Y : Fin n → Fin n → ℕ → ℝ) (σ σ' : ℕ → Equiv.Perm (Fin n)) :
    pot P Y σ 0 = pot P Y σ' 0 := by
  simp [pot, rowPot, colPot, coPot, rowSum, colSum, coDeg, dens, Free]

/-! ## The greedy choice -/

/-- Loss of value at step `k`. -/
noncomputable def loss (P : Pars) (l Y : Fin n → Fin n → ℕ → ℝ) (k : ℕ) : ℝ :=
  P.φ / n * (∑ x, ∑ u, |l x u k| + 4 / P.s * mass l Y)

theorem mass_nonneg {a ω : ℝ} (ha : 0 < a) {l Y : Fin n → Fin n → ℕ → ℝ} (hY : Weight a ω Y) : 0 ≤ mass l Y :=
  sum_nonneg fun x _ => sum_nonneg fun u _ => sum_nonneg fun j hj =>
    mul_nonneg (abs_nonneg _) ((by positivity : 0 ≤ a / n).trans (hY.lower x u j (mem_range.1 hj)))

theorem sum_loss_le {P : Pars} (hP : P.Valid n) {l Y : Fin n → Fin n → ℕ → ℝ} (hY : Weight P.a P.ω Y) {k : ℕ}
    (hk : k ≤ P.m) : ∑ j ∈ range k, loss P l Y j ≤ 1 / 20 * mass l Y := by
  have ha := hP.a_pos
  have hs := hP.s_pos
  have hφ := hP.phi_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have hM := mass_nonneg ha hY (l := l)
  have hkn : k ≤ n := hk.trans hP.m_lt.le
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have h1 : ∑ j ∈ range k, ∑ x, ∑ u, |l x u j| ≤ n / P.a * mass l Y := by
    calc ∑ j ∈ range k, ∑ x, ∑ u, |l x u j|
        ≤ ∑ j ∈ range n, ∑ x, ∑ u, |l x u j| :=
          sum_le_sum_of_subset_of_nonneg (range_mono hkn) fun j _ _ => by positivity
      _ = ∑ x, ∑ u, ∑ j ∈ range n, |l x u j| := by
          rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
      _ ≤ ∑ x, ∑ u, ∑ j ∈ range n, n / P.a * (|l x u j| * Y x u j) := by
          refine sum_le_sum fun x _ => sum_le_sum fun u _ => sum_le_sum fun j hj => ?_
          have := hY.lower x u j (mem_range.1 hj)
          have h2 : 1 ≤ n / P.a * Y x u j := by
            calc (1 : ℝ) = n / P.a * (P.a / n) := by field_simp
              _ ≤ _ := by gcongr
          calc |l x u j| = |l x u j| * 1 := (mul_one _).symm
            _ ≤ |l x u j| * (n / P.a * Y x u j) := by gcongr
            _ = _ := by ring
      _ = _ := by simp only [mass, mul_sum]
  calc ∑ j ∈ range k, loss P l Y j
      = P.φ / n * (∑ j ∈ range k, ∑ x, ∑ u, |l x u j| + k * (4 / P.s * mass l Y)) := by
        simp only [loss, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ P.φ / n * (n / P.a * mass l Y + n * (4 / P.s * mass l Y)) := by gcongr
    _ = P.φ * (1 / P.a + 4 / P.s) * mass l Y := by field_simp
    _ ≤ _ := by gcongr; exact hP.loss_le

theorem greedy (hDr : Draw) (hR : RowStep) (hC : ColStep) (hD : CodegreeStep) (hS : PotentialStart)
    (hG : PotentialGood) (hV : ValueStep) (hVR : ValueRange) {P : Pars} (hP : P.Valid n)
    {l Y : Fin n → Fin n → ℕ → ℝ} (hY : Weight P.a P.ω Y) (hc : lastCost l Y P.m ≤ mass l Y)
    (hM : 0 < mass l Y) (σ₀ : ℕ → Equiv.Perm (Fin n)) : ∀ k ≤ P.m, ∃ σ, Compatible σ k ∧
      value l Y P.m σ₀ 0 - ∑ j ∈ range k, loss P l Y j - 1 / 20 * mass l Y ≤
        value l Y P.m σ k - 4 * n / P.a * mass l Y * pot P Y σ k := by
  have ha := hP.a_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨σ₀, fun i hi => absurd hi (by omega), ?_⟩
    have h1 := hS n P hP Y hY σ₀
    have h2 : 4 * n / P.a * mass l Y * pot P Y σ₀ 0 ≤ 1 / 20 * mass l Y := by
      calc _ ≤ 4 * n / P.a * mass l Y * (5 * n ^ 2 * Real.exp (-(P.L * P.θ / 2))) := by gcongr
        _ = 4 * n / P.a * (5 * n ^ 2 * Real.exp (-(P.L * P.θ / 2))) * mass l Y := by ring
        _ ≤ _ := by gcongr; exact hP.start_small
    simp only [range_zero, sum_empty, sub_zero]
    linarith
  | succ k ih =>
    intro hk
    obtain ⟨σ, hσ, hσV⟩ := ih (by omega)
    have hk' : k < P.m := by omega
    -- the state is good
    have h1 : pot P Y σ k ≤ 1 := by
      have h2 := hVR n P hP Y hY l hc σ k hk'.le
      rw [value_zero l Y P.m σ σ₀] at h2
      have h3 := sum_loss_le hP hY (l := l) hk'.le
      have h4 : 1 ≤ n / P.a := by
        have := hP.n_large
        have := hP.s_pos
        have : 0 < 2 / P.s := by positivity
        linarith
      have h5 : 4 * n / P.a * mass l Y * pot P Y σ k ≤ 4 * n / P.a * mass l Y * 1 := by
        have e1 : 2 * n / P.a * mass l Y = 2 * (n / P.a * mass l Y) := by ring
        have e2 : 4 * n / P.a * mass l Y * 1 = 4 * (n / P.a * mass l Y) := by ring
        have h6 : mass l Y ≤ n / P.a * mass l Y := le_mul_of_one_le_left hM.le h4
        rw [e2]; rw [e1] at h2
        linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    have hgood := hG n P hP Y hY σ k hk'.le hσ h1
    obtain ⟨f, p, hp⟩ := hDr n P hP Y hY σ k hk' hgood
    have h2 := pot_step hR hC hD hP hY hk' hgood hp
    have h3 := hV n P hP Y hY l hc σ k hk' hgood f p hp
    have h4 : value l Y P.m σ₀ 0 - ∑ j ∈ range (k + 1), loss P l Y j - 1 / 20 * mass l Y ≤
        ∑ τ, p τ * (value l Y P.m (Function.update σ k τ) (k + 1) -
          4 * n / P.a * mass l Y * pot P Y (Function.update σ k τ) (k + 1)) := by
      have e : ∑ τ, p τ * (value l Y P.m (Function.update σ k τ) (k + 1) -
          4 * n / P.a * mass l Y * pot P Y (Function.update σ k τ) (k + 1)) =
          ∑ τ, p τ * value l Y P.m (Function.update σ k τ) (k + 1) -
          4 * n / P.a * mass l Y * ∑ τ, p τ * pot P Y (Function.update σ k τ) (k + 1) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun τ _ => by ring
      have h5 : 4 * n / P.a * mass l Y * ∑ τ, p τ * pot P Y (Function.update σ k τ) (k + 1) ≤
          4 * n / P.a * mass l Y * pot P Y σ k := by gcongr
      rw [e, sum_range_succ]
      have : loss P l Y k = P.φ / n * (∑ x, ∑ u, |l x u k| + 4 / P.s * mass l Y) := rfl
      linarith
    obtain ⟨τ, hτ, hτV⟩ := exists_of_weighted hp.nonneg hp.total h4
    exact ⟨_, hσ.update (hp.free τ hτ), hτV⟩

/-! ## The approximate theorem and the main theorem -/

theorem tail_pos {P : Pars} (hP : P.Valid n) {Y : Fin n → Fin n → ℕ → ℝ} (hY : Weight P.a P.ω Y) {k : ℕ} (hk : k < n)
    (x u : Fin n) : 0 < tail Y k x u := by
  have ha := hP.a_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  refine sum_pos (fun j hj => ?_) ⟨k, by simp [hk]⟩
  exact (by positivity : 0 < P.a / n).trans_le (hY.lower x u j (mem_Ico.1 hj).2)

/-- Every linear form is almost reached by a Latin square. -/
theorem approx_of_steps (hO : Order) (hDr : Draw) (hR : RowStep) (hC : ColStep) (hD : CodegreeStep)
    (hS : PotentialStart) (hG : PotentialGood) (hV : ValueStep) (hVR : ValueRange) (hF : Completion)
    {P : Pars} (hP : P.Valid n) {Y : Fin n → Fin n → Fin n → ℝ} (hY : Tristochastic Y)
    (hl : ∀ i j k, P.a / n ≤ Y i j k) (hu : ∀ i j k, Y i j k ≤ P.ω) (l : Fin n → Fin n → Fin n → ℝ) :
    ∃ L : LatinSquare n, ∑ i, ∑ j, ∑ k, l i j k * Y i j k - 1 / 3 * ∑ i, ∑ j, ∑ k, |l i j k| * Y i j k ≤
      ∑ i, ∑ j, l i j (L.1 i j) := by
  have ha := hP.a_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have hYpos : ∀ i j k, 0 < Y i j k := fun i j k => (by positivity : 0 < P.a / n).trans_le (hl i j k)
  obtain ⟨ρ, hρ⟩ := hO n P.m hP.m_lt P.a ha Y hl hY.symbol l
  have hW := weight_timed hY hl hu ρ
  set Y' := timed ρ Y with hY'
  set l' := timed ρ l with hl'
  have hmass : mass l' Y' = ∑ i, ∑ j, ∑ k, |l i j k| * Y i j k :=
    sum_congr rfl fun x _ => sum_congr rfl fun u _ =>
      sum_range_timed ρ _ (fun c => |l x u c| * Y x u c) fun j => by simp [hl', hY']
  have hval : ∑ x, ∑ u, ∑ j ∈ range n, l' x u j * Y' x u j = ∑ i, ∑ j, ∑ k, l i j k * Y i j k :=
    sum_congr rfl fun x _ => sum_congr rfl fun u _ =>
      sum_range_timed ρ _ (fun c => l x u c * Y x u c) fun j => by simp [hl', hY']
  rw [← hmass] at hρ ⊢
  rw [← hval]
  have hM0 := mass_nonneg ha hW (l := l')
  rcases hM0.eq_or_lt with h0 | hM
  · -- the form vanishes
    obtain ⟨L⟩ := nonempty_latin n
    refine ⟨L, ?_⟩
    have hz : ∀ i j k, l i j k = 0 := by
      rw [hmass] at h0
      intro i j k
      have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
        mul_nonneg (abs_nonneg (l i j k)) (hYpos i j k).le).1 h0.symm i (mem_univ _)
      have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => sum_nonneg fun k _ =>
        mul_nonneg (abs_nonneg (l i j k)) (hYpos i j k).le).1 h1 j (mem_univ _)
      have h3 := (sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (abs_nonneg (l i j k)) (hYpos i j k).le).1 h2 k (mem_univ _)
      exact abs_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (hYpos i j k).ne')
    rw [hval, ← h0]; simp [hz]
  have hrest : lastMass l' Y' P.m + lastCost l' Y' P.m ≤ 1 / 10 * mass l' Y' :=
    hρ.trans (mul_le_mul_of_nonneg_right hP.rest_le hM0)
  have hlm : 0 ≤ lastMass l' Y' P.m := sum_nonneg fun x _ => sum_nonneg fun u _ => sum_nonneg fun j hj =>
    mul_nonneg (abs_nonneg _) ((by positivity : 0 ≤ P.a / n).trans (hW.lower x u j (mem_Ico.1 hj).2))
  have hmn : (0 : ℝ) < n - P.m := by have : (P.m : ℝ) < n := by exact_mod_cast hP.m_lt
                                     linarith
  obtain ⟨σ, hσ, hσV⟩ := greedy hDr hR hC hD hS hG hV hVR hP hW (l := l') (by linarith) hM (fun _ => 1) P.m le_rfl
  have hloss := sum_loss_le hP hW (l := l') le_rfl
  have hpot : 0 ≤ 4 * n / P.a * mass l' Y' * pot P Y' σ P.m := by
    refine mul_nonneg (by positivity) ?_
    unfold pot rowPot colPot coPot
    refine add_nonneg (add_nonneg ?_ ?_) (sum_nonneg fun x _ => sum_nonneg fun x' _ => ?_)
    · positivity
    · positivity
    · split_ifs <;> positivity
  -- the initial value
  have hV0 : ∑ x, ∑ u, ∑ j ∈ range n, l' x u j * Y' x u j - 1 / 10 * mass l' Y' ≤
      value l' Y' P.m (fun _ => 1) 0 := by
    have e1 : value l' Y' P.m (fun _ => 1) 0 =
        ∑ x, ∑ u, ∑ j ∈ range P.m, l' x u j * Y' x u j - lastCost l' Y' P.m := by
      have ht : ∀ x u, tail Y' 0 x u = 1 := fun x u => by
        rw [← hW.cell x u, tail, range_eq_Ico]
      simp only [value, range_zero, sum_empty, zero_add, lastCost, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
      simp [coef, dens, Free, ht]
    have e2 : ∑ x, ∑ u, ∑ j ∈ range n, l' x u j * Y' x u j ≤
        ∑ x, ∑ u, ∑ j ∈ range P.m, l' x u j * Y' x u j + lastMass l' Y' P.m := by
      simp only [lastMass, ← sum_add_distrib]
      refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
      rw [← sum_range_add_sum_Ico _ hP.m_lt.le]
      gcongr with j hj
      · exact (by positivity : 0 ≤ P.a / n).trans (hW.lower x u j (mem_Ico.1 hj).2)
      · exact le_abs_self _
    linarith
  -- the completion
  obtain ⟨σ', hσ', hcomp, hlast⟩ := hF n P.m hP.m_lt σ hσ l'
  obtain ⟨L, hL⟩ := latin_of_compatible hcomp ρ l
  refine ⟨L, ?_⟩
  have hVm : value l' Y' P.m σ P.m ≤ ∑ i, ∑ j, l i j (L.1 i j) := by
    rw [hL, ← sum_range_add_sum_Ico _ hP.m_lt.le, value]
    refine add_le_add (le_of_eq (sum_congr rfl fun j hj => ?_)) (le_trans ?_ hlast)
    · rw [hσ' j (mem_range.1 hj)]
    · rw [(sum_comm.trans (sum_congr rfl fun x _ => sum_comm) : ∑ j ∈ Ico P.m n, ∑ x, ∑ u,
        (if Free σ P.m x u then l' x u j else 0) / ((n : ℝ) - P.m) = _)]
      refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
      have ht := tail_pos hP hW hP.m_lt x u
      by_cases hf : Free σ P.m x u
      · simp only [coef, dens, hf, if_true, Ico_self, sum_empty, zero_sub, ← sum_div]
        rw [neg_mul, neg_le, ← neg_div]
        have : (∑ j ∈ Ico P.m n, |l' x u j|) * tail Y' P.m x u / ((n : ℝ) - P.m) * (1 / tail Y' P.m x u) =
            (∑ j ∈ Ico P.m n, |l' x u j|) / ((n : ℝ) - P.m) := by field_simp
        rw [this]
        gcongr
        rw [← sum_neg_distrib]
        exact sum_le_sum fun j _ => neg_le_abs _
      · simp [dens, hf]
  linarith

/-- **Conditional theorem**: the steps of `Steps.lean` imply the main theorem. -/
theorem main_of_steps (hDu : Duality) (hO : Order) (hDr : Draw) (hR : RowStep) (hC : ColStep) (hD : CodegreeStep)
    (hS : PotentialStart) (hG : PotentialGood) (hV : ValueStep) (hVR : ValueRange) (hF : Completion)
    (hK : Constants) : MainTheorem := by
  intro c hc
  have hc' : 0 < min c 1 / 2 := by positivity
  obtain ⟨κ, hκ, n₀, h⟩ := hK (min c 1 / 2) hc' (by have := min_le_right c 1; linarith)
  refine ⟨2 / 3 * κ, by positivity, n₀, fun n hn w hw hlow hup => ?_⟩
  obtain ⟨P, hPa, hPω, hP⟩ := h n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  refine hDu n w (fun i j k => (by positivity : 0 < c / n).trans_le (hlow i j k)) hw fun Y hY hYw l => ?_
  refine approx_of_steps hO hDr hR hC hD hS hG hV hVR hF hP hY (fun i j k => ?_) (fun i j k => ?_) l
  · refine le_trans ?_ (hYw i j k).1
    refine le_trans ?_ (div_le_div_of_nonneg_right (hlow i j k) (by norm_num : (0 : ℝ) ≤ 2))
    rw [hPa, div_right_comm]
    gcongr
    exact min_le_left _ _
  · refine (hYw i j k).2.trans ?_
    rw [hPω]
    calc 3 / 2 * w i j k ≤ 3 / 2 * (2 / 3 * κ / Real.log n) := by gcongr; exact hup i j k
      _ = κ / Real.log n := by ring

/-! ## Corollaries -/

theorem power_of_main (h : MainTheorem) : PowerTheorem := by
  intro c hc β hβ
  obtain ⟨κ, hκ, n₀, h⟩ := h c hc
  have h1 := ((isLittleO_log_rpow_atTop hβ).bound hκ).natCast_atTop
  obtain ⟨n₁, h1⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max (max n₀ n₁) 2, fun n hn w hw hl hu => h n (by omega) w hw hl fun i j k => (hu i j k).trans ?_⟩
  have h2 := h1 n (by omega)
  have hn2 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog := Real.log_pos hn2
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity)] at h2
  rw [Real.rpow_neg (by positivity), le_div_iff₀ hlog, inv_mul_le_iff₀ (by positivity)]
  linarith

theorem bounded_of_main (h : MainTheorem) : BoundedTheorem := by
  intro c hc C
  obtain ⟨n₀, h⟩ := power_of_main h c hc (1 / 2) (by norm_num)
  obtain ⟨n₁, h1⟩ := exists_nat_ge (C ^ 2)
  refine ⟨max (max n₀ n₁) 1, fun n hn w hw hl hu => h n (by omega) w hw hl fun i j k => (hu i j k).trans ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : C ^ 2 ≤ n := h1.trans (by exact_mod_cast (by omega : n₁ ≤ n))
  have h3 : C ≤ Real.sqrt n := Real.le_sqrt_of_sq_le h2
  rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hn0]
  have h4 := Real.mul_self_sqrt hn0.le
  have h5 := Real.sqrt_pos.2 hn0
  calc C ≤ Real.sqrt n := h3
    _ = (Real.sqrt n)⁻¹ * n := by field_simp; rw [sq, h4]

end Marginals.Full
