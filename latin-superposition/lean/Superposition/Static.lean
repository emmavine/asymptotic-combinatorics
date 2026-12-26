module

public import Superposition.StepsNormal

/-!
# One step of the revelation of `V`, and the orthogonality of the increments
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

theorem mem_unused {σ : Perm (Fin n)} {t : ℕ} {y : Fin n} : y ∈ unused σ t ↔ t ≤ (σ.symm y).val := by
  simp [unused]

/-- The positions which are still free. -/
def pos (n t : ℕ) : Finset (Fin n) := univ.filter fun j => t ≤ j.val

theorem mem_pos {t : ℕ} {j : Fin n} : j ∈ pos n t ↔ t ≤ j.val := by simp [pos]

theorem card_pos (t : ℕ) : (pos n t).card = n - t := by
  have h : (pos n t).card + (univ.filter fun j : Fin n => j.val < t).card = n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun j => t ≤ j.val
    rw [card_univ, Fintype.card_fin] at this
    simpa only [pos, not_le] using this
  have k : (univ.filter fun j : Fin n => j.val < t).card = min n t := by
    rw [Fin.card_filter_val_lt]
  omega

theorem unused_eq (σ : Perm (Fin n)) (t : ℕ) : unused σ t = (pos n t).map σ.toEmbedding := by
  ext y
  rw [mem_unused, mem_map]
  constructor
  · intro h; exact ⟨σ.symm y, mem_pos.2 h, apply_symm_apply _ _⟩
  · rintro ⟨j, hj, rfl⟩
    rw [Equiv.coe_toEmbedding, symm_apply_apply]; exact mem_pos.1 hj

theorem sum_unused (σ : Perm (Fin n)) (t : ℕ) (f : Fin n → ℝ) : ∑ y ∈ unused σ t, f y = ∑ j ∈ pos n t, f (σ j) := by
  rw [unused_eq, sum_map]; rfl

theorem card_unused (σ : Perm (Fin n)) (t : ℕ) : (unused σ t).card = n - t := by
  rw [unused_eq, card_map, card_pos]

/-- The permutation where the position `t` receives the position `j`. -/
def sw (σ : Perm (Fin n)) (t j : Fin n) : Perm (Fin n) := σ * swap t j

theorem sw_lt {σ : Perm (Fin n)} {t j i : Fin n} (hj : t ≤ j) (hi : i < t) : sw σ t j i = σ i := by
  unfold sw
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne hi.ne (hi.trans_le hj).ne]

theorem sw_self (σ : Perm (Fin n)) (t j : Fin n) : sw σ t j t = σ j := by
  unfold sw; rw [Perm.mul_apply, swap_apply_left]

theorem unused_sw (σ : Perm (Fin n)) {t j : Fin n} (hj : t ≤ j) :
    unused (sw σ t j) (t.val + 1) = (unused σ t).erase (σ j) := by
  ext y
  obtain ⟨i, rfl⟩ := σ.surjective y
  rw [mem_erase, mem_unused, mem_unused, symm_apply_apply]
  have e : (sw σ t j).symm (σ i) = swap t j i := by
    rw [symm_apply_eq]; unfold sw; rw [Perm.mul_apply, swap_apply_self]
  rw [e]
  have inj : σ i ≠ σ j ↔ i ≠ j := σ.injective.ne_iff
  rw [inj]
  by_cases h1 : i = j
  · subst h1; rw [swap_apply_right]; simp
  by_cases h2 : i = t
  · subst h2; rw [swap_apply_left]
    have : i < j := lt_of_le_of_ne hj h1
    exact ⟨fun _ => ⟨h1, le_rfl⟩, fun _ => this⟩
  · rw [swap_apply_of_ne_of_ne h2 h1]
    have : i.val ≠ t.val := fun e => h2 (Fin.ext e)
    constructor
    · intro h; exact ⟨h1, by omega⟩
    · rintro ⟨_, h⟩; omega

theorem mart_sw (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t j k : Fin n} (hj : t ≤ j) (hk : t ≤ k) :
    mart a b U (sw σ t j) (sw τ t k) (t.val + 1) = martNext a b U σ τ t (σ j) (τ k) := by
  unfold mart martNext
  refine sum_congr rfl fun p _ => ?_
  have al : Alive a b U (sw σ t j) (sw τ t k) (t.val + 1) p ↔ Alive a b U σ τ t p ∧ tg a b U p (σ j) ≠ τ k := by
    unfold Alive
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i (by omega)
        rwa [sw_lt hj hi, sw_lt hk hi] at this
      · have := h t (Nat.lt_succ_self _)
        rwa [sw_self, sw_self] at this
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [sw_lt hj h, sw_lt hk h]; exact h1 i h
      · have : i = t := Fin.ext h
        rw [this, sw_self, sw_self]; exact h2
  have c : cells a b U (sw σ t j) (sw τ t k) (t.val + 1) p =
      (((unused σ t).erase (σ j)).filter fun z => tg a b U p z ∈ (unused τ t).erase (τ k)).card := by
    unfold cells; rw [unused_sw σ hj, unused_sw τ hk]
  rw [c, Nat.sub_sub]
  exact if_congr al rfl rfl

theorem mart_zero (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) : mart a b U σ τ 0 = (n : ℝ) ^ 2 * gg n n := by
  have u : ∀ ρ : Perm (Fin n), unused ρ 0 = univ := fun ρ => by ext y; simp [mem_unused]
  have e : ∀ p, (if Alive a b U σ τ 0 p then gg (n - 0) (cells a b U σ τ 0 p) else 0) = gg n n := by
    intro p
    have al : Alive a b U σ τ 0 p := fun j hj => absurd hj (Nat.not_lt_zero _)
    have c : cells a b U σ τ 0 p = n := by unfold cells; rw [u, u]; simp
    rw [if_pos al, c, Nat.sub_zero]
  unfold mart
  rw [sum_congr rfl fun p _ => e p, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem mart_last (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) :
    mart a b U σ τ n = missing a b U (τ * σ⁻¹) := by
  have u : ∀ ρ : Perm (Fin n), unused ρ n = ∅ := fun ρ => by
    ext y; simp [mem_unused]
  unfold mart missing
  rw [← sum_boole]
  refine sum_congr rfl fun p _ => ?_
  have c : cells a b U σ τ n p = 0 := by unfold cells; rw [u]; simp
  have g : gg (n - n) 0 = 1 := by unfold gg; rfl
  rw [c, g]
  refine if_congr ⟨fun h y => ?_, fun h j _ => ?_⟩ rfl rfl
  · have := h (σ⁻¹ y) (σ⁻¹ y).isLt
    rw [show σ (σ⁻¹ y) = y from apply_symm_apply σ y] at this
    rw [Perm.mul_apply]; exact this.symm
  · have := h (σ j)
    rw [Perm.mul_apply, show σ⁻¹ (σ j) = j from symm_apply_apply σ j] at this
    exact this.symm

/-! ## One step -/

/-- The mean over the next edge. -/
noncomputable def stepMean (t : Fin n) (F : Perm (Fin n) → Perm (Fin n) → ℝ) (σ τ : Perm (Fin n)) : ℝ :=
  (∑ j ∈ pos n t, ∑ k ∈ pos n t, F (sw σ t j) (sw τ t k)) / ((n - t.val : ℕ) : ℝ) ^ 2

theorem av2_step (t : Fin n) (F : Perm (Fin n) → Perm (Fin n) → ℝ) : av2 (stepMean t F) = av2 F := by
  have np : (0 : ℝ) < ((n - t.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt t.isLt
  have inv : ∀ j k, av2 (fun σ τ => F (sw σ t j) (sw τ t k)) = av2 F := by
    intro j k
    unfold av2 sw
    have h1 : ∀ σ : Perm (Fin n), av (fun τ => F (σ * swap t j) (τ * swap t k)) = av fun τ => F (σ * swap t j) τ := by
      intro σ
      have := av_comp 1 (swap t k) fun τ => F (σ * swap t j) τ
      simpa only [one_mul] using this
    simp only [h1]
    have := av_comp 1 (swap t j) fun σ => av fun τ => F σ τ
    simpa only [one_mul] using this
  unfold stepMean
  have e : av2 (fun σ τ => (∑ j ∈ pos n t, ∑ k ∈ pos n t, F (sw σ t j) (sw τ t k)) / ((n - t.val : ℕ) : ℝ) ^ 2) =
      (∑ j ∈ pos n t, ∑ k ∈ pos n t, av2 fun σ τ => F (sw σ t j) (sw τ t k)) / ((n - t.val : ℕ) : ℝ) ^ 2 := by
    unfold av2
    simp only [div_eq_inv_mul, av_mul, av_sum]
  change av2 (fun σ τ => (∑ j ∈ pos n t, ∑ k ∈ pos n t, F (sw σ t j) (sw τ t k)) / ((n - t.val : ℕ) : ℝ) ^ 2) = _
  rw [e]
  simp only [inv, sum_const, card_pos, nsmul_eq_mul]
  field_simp

theorem stepMean_eq (t : Fin n) (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (φ : ℝ → ℝ) :
    stepMean t (fun σ' τ' => φ (mart a b U σ' τ' (t.val + 1))) σ τ =
      freeMean σ τ t fun y v => φ (martNext a b U σ τ t y v) := by
  unfold stepMean freeMean
  congr 1
  rw [sum_unused]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_unused]
  exact sum_congr rfl fun k hk => congrArg φ (mart_sw a b U σ τ (mem_pos.1 hj) (mem_pos.1 hk))

theorem freeMean_const (σ τ : Perm (Fin n)) {t : ℕ} (ht : t < n) (c : ℝ) : freeMean σ τ t (fun _ _ => c) = c := by
  have np : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  unfold freeMean
  simp only [sum_const, card_unused, nsmul_eq_mul]
  field_simp

theorem freeMean_add (σ τ : Perm (Fin n)) (t : ℕ) (f g : Fin n → Fin n → ℝ) :
    freeMean σ τ t (fun y v => f y v + g y v) = freeMean σ τ t f + freeMean σ τ t g := by
  unfold freeMean; simp only [sum_add_distrib, add_div]

theorem freeMean_mul (σ τ : Perm (Fin n)) (t : ℕ) (c : ℝ) (f : Fin n → Fin n → ℝ) :
    freeMean σ τ t (fun y v => c * f y v) = c * freeMean σ τ t f := by
  unfold freeMean; simp only [← mul_sum, mul_div_assoc]

theorem freeMean_mono (σ τ : Perm (Fin n)) (t : ℕ) {f g : Fin n → Fin n → ℝ} (h : ∀ y v, f y v ≤ g y v) :
    freeMean σ τ t f ≤ freeMean σ τ t g :=
  div_le_div_of_nonneg_right (sum_le_sum fun y _ => sum_le_sum fun v _ => h y v) (by positivity)

theorem freeMean_incr (G : Centred) (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t : ℕ} (ht : t < n) :
    freeMean σ τ t (incr a b U σ τ t) = 0 := by
  unfold freeMean
  rw [sum_eq_zero fun y hy => (G n a b U σ τ t ht).2 y hy, zero_div]

theorem av2_const (c : ℝ) : av2 (fun _ _ : Perm (Fin n) => c) = c := by unfold av2; simp only [av_const]
theorem av2_add (f g : Perm (Fin n) → Perm (Fin n) → ℝ) :
    av2 (fun σ τ => f σ τ + g σ τ) = av2 f + av2 g := by unfold av2; simp only [av_add]
theorem av2_mul (c : ℝ) (f : Perm (Fin n) → Perm (Fin n) → ℝ) : av2 (fun σ τ => c * f σ τ) = c * av2 f := by
  unfold av2; simp only [av_mul]
theorem av2_mono {f g : Perm (Fin n) → Perm (Fin n) → ℝ} (h : ∀ σ τ, f σ τ ≤ g σ τ) : av2 f ≤ av2 g :=
  av_mono fun σ => av_mono fun τ => h σ τ
theorem av2_nonneg {f : Perm (Fin n) → Perm (Fin n) → ℝ} (h : ∀ σ τ, 0 ≤ f σ τ) : 0 ≤ av2 f :=
  av_nonneg fun σ => av_nonneg fun τ => h σ τ

/-- A function of `V = τ σ⁻¹`. -/
theorem av2_quot (f : Perm (Fin n) → ℝ) : av2 (fun σ τ => f (τ * σ⁻¹)) = av f := by
  unfold av2
  have h : ∀ σ : Perm (Fin n), av (fun τ => f (τ * σ⁻¹)) = av f := fun σ => by
    have := av_comp 1 σ⁻¹ f
    simpa only [one_mul] using this
  simp only [h, av_const]

/-- The mean of the martingale is constant, equal to `n² D_n / n!`. -/
theorem mart_mean (G : Centred) (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) : ∀ t ≤ n,
    av2 (fun σ τ => mart a b U σ τ t) = (n : ℝ) ^ 2 * gg n n := by
  intro t
  induction t with
  | zero => intro _; simp only [mart_zero, av2_const]
  | succ t ih =>
    intro ht
    have h := av2_step (⟨t, ht⟩ : Fin n) fun σ τ => mart a b U σ τ (t + 1)
    rw [← h, ← ih (by omega)]
    congr 1; funext σ τ
    have e := stepMean_eq (⟨t, ht⟩ : Fin n) a b U σ τ fun x => x
    refine e.trans ?_
    have i : (fun y v => martNext a b U σ τ t y v) = fun y v => incr a b U σ τ t y v + mart a b U σ τ t := by
      funext y v; unfold incr; ring
    change freeMean σ τ t (fun y v => martNext a b U σ τ t y v) = _
    rw [i, freeMean_add, freeMean_incr G a b U σ τ ht, freeMean_const σ τ ht, zero_add]

theorem centre_eq (G : Centred) (a b : Fin n → Perm (Fin n)) : (n : ℝ) ^ 2 * gg n n = (n : ℝ) ^ 2 * dr n := by
  rw [← mart_mean G a b 1 n le_rfl, ← av_missing a b 1, ← av2_quot]
  congr 1; funext σ τ; exact mart_last a b 1 σ τ

/-- The increments are orthogonal: the variance for a fixed `U` is the sum of the mean conditional variances. -/
theorem sum_condVar (G : Centred) (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) :
    ∑ t ∈ range n, av2 (fun σ τ => condVar a b U σ τ t) = varV a b U := by
  set c := (n : ℝ) ^ 2 * gg n n with hc
  have h : ∀ t ≤ n, ∑ s ∈ range t, av2 (fun σ τ => condVar a b U σ τ s) =
      av2 fun σ τ => (mart a b U σ τ t - c) ^ 2 := by
    intro t
    induction t with
    | zero => intro _; simp only [mart_zero, ← hc, sub_self]; norm_num [av2_const]
    | succ t ih =>
      intro ht
      rw [sum_range_succ, ih (by omega), ← av2_add,
        ← av2_step (⟨t, ht⟩ : Fin n) fun σ τ => (mart a b U σ τ (t + 1) - c) ^ 2]
      congr 1; funext σ τ
      have e := stepMean_eq (⟨t, ht⟩ : Fin n) a b U σ τ fun x => (x - c) ^ 2
      refine Eq.symm (e.trans ?_)
      change freeMean σ τ t (fun y v => (martNext a b U σ τ t y v - c) ^ 2) = _
      have i : (fun y v => (martNext a b U σ τ t y v - c) ^ 2) = fun y v => incr a b U σ τ t y v ^ 2 +
          (2 * (mart a b U σ τ t - c) * incr a b U σ τ t y v + (mart a b U σ τ t - c) ^ 2) := by
        funext y v; unfold incr; ring
      rw [i, freeMean_add, freeMean_add, freeMean_mul, freeMean_incr G a b U σ τ ht, freeMean_const σ τ ht]
      unfold condVar; ring
  rw [h n le_rfl]
  unfold varV
  rw [← av2_quot fun V => ((missing a b U V : ℝ) - (n : ℝ) ^ 2 * dr n) ^ 2, hc, centre_eq G a b]
  congr 1; funext σ τ; rw [mart_last]

end Superposition
