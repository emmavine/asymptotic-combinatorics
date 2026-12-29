module

public import Decomp.Sector.Basic

@[expose] public section

/-!
# From rectangles to the operator norm

`norm_of_rect`: if `|∑ M| ≤ τ (|S| + |T|)` on all rectangles and the absolute row and column sums of `M` are at most `3`, then
`‖M‖ ≤ 16 √τ`. Vectors with values in `ℕ` are written as sums of indicators of their level sets.
-/

namespace Decomp.Thin

open Finset Filter Topology Realization

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma count_odd (N : ℕ) {z : ℝ} (z0 : 0 ≤ z) : ∑ t ∈ range N, (if 2 * (t : ℝ) + 1 ≤ z then (1 : ℝ) else 0) ≤ z := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine le_trans ?_ (Nat.floor_le z0)
  have : (range N).filter (fun t : ℕ => 2 * (t : ℝ) + 1 ≤ z) ⊆ range ⌊z⌋₊ := by
    intro t ht
    refine mem_range.2 (Nat.lt_of_succ_le (Nat.le_floor ?_))
    have := (mem_filter.1 ht).2
    push_cast
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  exact_mod_cast (card_le_card this).trans_eq (card_range _)

lemma sum_odd (u : ℕ) : ∑ s ∈ range u, (2 * (s : ℝ) + 1) = (u : ℝ) ^ 2 := by
  induction u with
  | zero => simp
  | succ u ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The layers. -/
lemma sum_layers {γ : Type} [Fintype γ] (u : γ → ℕ) {N : ℕ} (hN : ∀ x, u x ≤ N) :
    ∑ s ∈ range N, (2 * (s : ℝ) + 1) * #(univ.filter fun x => s < u x) = ∑ x, (u x : ℝ) ^ 2 := by
  have e1 : ∀ s : ℕ, (2 * (s : ℝ) + 1) * #(univ.filter fun x => s < u x) = ∑ x, if s < u x then 2 * (s : ℝ) + 1 else 0 := fun s => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl fun s _ => e1 s, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_odd, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext s
  simp only [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.trans_le (hN x), h⟩⟩

/-- Vectors with values in `ℕ`. -/
lemma form_nat {M : α → β → ℝ} {τ : ℝ} (τ0 : 0 < τ) (hrect : ∀ (S : Finset α) (T : Finset β), |∑ x ∈ S, ∑ y ∈ T, M x y| ≤ τ * (#S + #T))
    (hr : ∀ x, ∑ y, |M x y| ≤ 3) (hc : ∀ y, ∑ x, |M x y| ≤ 3) (u : α → ℕ) (v : β → ℕ) :
    |∑ x, ∑ y, M x y * u x * v y| ≤ 4 * √τ * (∑ x, (u x : ℝ) ^ 2 + ∑ y, (v y : ℝ) ^ 2) := by
  set N := univ.sup u + univ.sup v with hN
  have hu : ∀ x, u x ≤ N := fun x => (le_sup (f := u) (mem_univ x)).trans (Nat.le_add_right _ _)
  have hv : ∀ y, v y ≤ N := fun y => (le_sup (f := v) (mem_univ y)).trans (Nat.le_add_left _ _)
  set S : ℕ → Finset α := fun s => univ.filter fun x => s < u x with hS
  set T : ℕ → Finset β := fun t => univ.filter fun y => t < v y with hT
  have s0 : 0 < √τ := Real.sqrt_pos.2 τ0
  have ss : √τ * √τ = τ := Real.mul_self_sqrt τ0.le
  set L := (√τ)⁻¹ with hL
  have L0 : 0 < L := inv_pos.2 s0
  have layer : ∀ k : ℕ, k ≤ N → (k : ℝ) = ∑ s ∈ range N, if s < k then 1 else 0 := by
    intro k hk
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (range N).filter (fun s => s < k) = range k := by
      ext s; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  have e1 : ∑ x, ∑ y, M x y * u x * v y = ∑ s ∈ range N, ∑ t ∈ range N, ∑ x ∈ S s, ∑ y ∈ T t, M x y := by
    have e2 : ∀ x y, M x y * u x * v y = ∑ s ∈ range N, ∑ t ∈ range N, if s < u x then (if t < v y then M x y else 0) else 0 := by
      intro x y
      rw [layer _ (hu x), layer _ (hv y), mul_assoc, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by split_ifs <;> simp
    simp only [e2]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp only [hS, hT, sum_filter]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  have cell : ∀ s t : ℕ, |∑ x ∈ S s, ∑ y ∈ T t, M x y| ≤
      τ * #(S s) * (if 2 * (t : ℝ) + 1 ≤ L * (2 * s + 1) then 1 else 0) + τ * #(T t) * (if 2 * (s : ℝ) + 1 ≤ L * (2 * t + 1) then 1 else 0)
      + 3 * #(T t) * (if 2 * (s : ℝ) + 1 ≤ (2 * t + 1) / L then 1 else 0) + 3 * #(S s) * (if 2 * (t : ℝ) + 1 ≤ (2 * s + 1) / L then 1 else 0) := by
    intro s t
    have a0 : (0 : ℝ) ≤ #(S s) := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ #(T t) := Nat.cast_nonneg _
    have b1 : |∑ x ∈ S s, ∑ y ∈ T t, M x y| ≤ 3 * #(S s) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 3 fun x _ => ?_).trans_eq (by rw [nsmul_eq_mul, mul_comm]))
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans (hr x))
    have b2 : |∑ x ∈ S s, ∑ y ∈ T t, M x y| ≤ 3 * #(T t) := by
      rw [sum_comm]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 3 fun y _ => ?_).trans_eq (by rw [nsmul_eq_mul, mul_comm]))
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans (hc y))
    have b3 := hrect (S s) (T t)
    have c1 : 0 ≤ τ * #(S s) := mul_nonneg τ0.le a0
    have c2 : 0 ≤ τ * #(T t) := mul_nonneg τ0.le b0
    rcases le_or_gt (2 * (t : ℝ) + 1) (L * (2 * s + 1)) with h1 | h1
    · rcases le_or_gt (2 * (s : ℝ) + 1) (L * (2 * t + 1)) with h2 | h2
      · rw [if_pos h1, if_pos h2]
        split_ifs <;> linarith
      · rw [if_pos h1, if_neg (not_le.2 h2), if_pos (show 2 * (t : ℝ) + 1 ≤ (2 * s + 1) / L by rw [le_div_iff₀ L0]; linarith)]
        split_ifs <;> linarith
    · rw [if_neg (not_le.2 h1), if_pos (show 2 * (s : ℝ) + 1 ≤ (2 * t + 1) / L by rw [le_div_iff₀ L0]; linarith)]
      split_ifs <;> linarith
  have odd0 : ∀ s : ℕ, (0 : ℝ) ≤ 2 * s + 1 := fun s => by positivity
  have p1 : ∑ s ∈ range N, ∑ t ∈ range N, τ * #(S s) * (if 2 * (t : ℝ) + 1 ≤ L * (2 * s + 1) then (1 : ℝ) else 0) ≤ √τ * ∑ x, (u x : ℝ) ^ 2 := by
    rw [← sum_layers u hu, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (count_odd N (mul_nonneg L0.le (odd0 s))) (by positivity)).trans (le_of_eq ?_)
    rw [show τ * (#(S s) : ℝ) * (L * (2 * s + 1)) = (τ * L) * ((2 * s + 1) * #(S s)) by ring, hL]
    congr 1
    rw [← div_eq_mul_inv, div_eq_iff s0.ne', ss]
  have p2 : ∑ s ∈ range N, ∑ t ∈ range N, τ * #(T t) * (if 2 * (s : ℝ) + 1 ≤ L * (2 * t + 1) then (1 : ℝ) else 0) ≤ √τ * ∑ y, (v y : ℝ) ^ 2 := by
    rw [← sum_layers v hv, mul_sum, sum_comm]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (count_odd N (mul_nonneg L0.le (odd0 s))) (by positivity)).trans (le_of_eq ?_)
    rw [show τ * (#(T s) : ℝ) * (L * (2 * s + 1)) = (τ * L) * ((2 * s + 1) * #(T s)) by ring, hL]
    congr 1
    rw [← div_eq_mul_inv, div_eq_iff s0.ne', ss]
  have p3 : ∑ s ∈ range N, ∑ t ∈ range N, 3 * #(T t) * (if 2 * (s : ℝ) + 1 ≤ (2 * t + 1) / L then (1 : ℝ) else 0) ≤ 3 * √τ * ∑ y, (v y : ℝ) ^ 2 := by
    rw [← sum_layers v hv, mul_sum, sum_comm]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (count_odd N (div_nonneg (odd0 s) L0.le)) (by positivity)).trans (le_of_eq ?_)
    rw [hL, div_inv_eq_mul]; ring
  have p4 : ∑ s ∈ range N, ∑ t ∈ range N, 3 * #(S s) * (if 2 * (t : ℝ) + 1 ≤ (2 * s + 1) / L then (1 : ℝ) else 0) ≤ 3 * √τ * ∑ x, (u x : ℝ) ^ 2 := by
    rw [← sum_layers u hu, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (count_odd N (div_nonneg (odd0 s) L0.le)) (by positivity)).trans (le_of_eq ?_)
    rw [hL, div_inv_eq_mul]; ring
  rw [e1]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => cell s t)).trans ?_)
  simp only [sum_add_distrib]
  linarith

/-- Nonnegative vectors, by homogeneity and a limit. -/
lemma form_nonneg {M : α → β → ℝ} {K : ℝ} (h : ∀ (u : α → ℕ) (v : β → ℕ), |∑ x, ∑ y, M x y * u x * v y| ≤ K * (∑ x, (u x : ℝ) ^ 2 + ∑ y, (v y : ℝ) ^ 2))
    {f : α → ℝ} {g : β → ℝ} (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ y, 0 ≤ g y) :
    |∑ x, ∑ y, M x y * f x * g y| ≤ K * (∑ x, f x ^ 2 + ∑ y, g y ^ 2) := by
  have lim : ∀ r : ℝ, 0 ≤ r → Tendsto (fun N : ℕ => (⌊r * N⌋₊ : ℝ) / N) atTop (𝓝 r) := fun r hr =>
    (tendsto_nat_floor_mul_div_atTop hr).comp tendsto_natCast_atTop_atTop
  have l1 : Tendsto (fun N : ℕ => |∑ x, ∑ y, M x y * ((⌊f x * N⌋₊ : ℝ) / N) * ((⌊g y * N⌋₊ : ℝ) / N)|) atTop (𝓝 |∑ x, ∑ y, M x y * f x * g y|) :=
    (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ((lim _ (f0 x)).const_mul _).mul (lim _ (g0 y))).abs
  have l2 : Tendsto (fun N : ℕ => K * (∑ x, ((⌊f x * N⌋₊ : ℝ) / N) ^ 2 + ∑ y, ((⌊g y * N⌋₊ : ℝ) / N) ^ 2)) atTop
      (𝓝 (K * (∑ x, f x ^ 2 + ∑ y, g y ^ 2))) :=
    ((tendsto_finsetSum _ fun x _ => (lim _ (f0 x)).pow 2).add (tendsto_finsetSum _ fun y _ => (lim _ (g0 y)).pow 2)).const_mul _
  refine le_of_tendsto_of_tendsto l1 l2 ((eventually_gt_atTop 0).mono fun N hN => ?_)
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := h (fun x => ⌊f x * N⌋₊) fun y => ⌊g y * N⌋₊
  have e1 : ∑ x, ∑ y, M x y * ((⌊f x * N⌋₊ : ℝ) / N) * ((⌊g y * N⌋₊ : ℝ) / N) = (∑ x, ∑ y, M x y * ⌊f x * N⌋₊ * ⌊g y * N⌋₊) / (N : ℝ) ^ 2 := by
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun y _ => by field_simp
  have e2 : K * (∑ x, ((⌊f x * N⌋₊ : ℝ) / N) ^ 2 + ∑ y, ((⌊g y * N⌋₊ : ℝ) / N) ^ 2)
      = K * (∑ x, (⌊f x * N⌋₊ : ℝ) ^ 2 + ∑ y, (⌊g y * N⌋₊ : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
    simp only [div_pow, ← sum_div]; ring
  simp only
  rw [e1, e2, abs_div, abs_of_pos (pow_pos N0 2)]
  exact div_le_div_of_nonneg_right h1 (pow_pos N0 2).le

/-- All vectors. -/
lemma form_all {M : α → β → ℝ} {K : ℝ} (h : ∀ (f : α → ℝ) (g : β → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      |∑ x, ∑ y, M x y * f x * g y| ≤ K * (∑ x, f x ^ 2 + ∑ y, g y ^ 2)) (f : α → ℝ) (g : β → ℝ) :
    |∑ x, ∑ y, M x y * f x * g y| ≤ 2 * K * (∑ x, f x ^ 2 + ∑ y, g y ^ 2) := by
  have split : ∀ r : ℝ, r = max r 0 - max (-r) 0 := fun r => by
    rcases le_total r 0 with c | c
    · rw [max_eq_right c, max_eq_left (by linarith)]; ring
    · rw [max_eq_left c, max_eq_right (by linarith)]; ring
  have sq2 : ∀ r : ℝ, r ^ 2 = max r 0 ^ 2 + max (-r) 0 ^ 2 := fun r => by
    rcases le_total r 0 with c | c
    · rw [max_eq_right c, max_eq_left (by linarith)]; ring
    · rw [max_eq_left c, max_eq_right (by linarith)]; ring
  have e : ∑ x, ∑ y, M x y * f x * g y = ∑ x, ∑ y, M x y * max (f x) 0 * max (g y) 0 - ∑ x, ∑ y, M x y * max (f x) 0 * max (-g y) 0
      - ∑ x, ∑ y, M x y * max (-f x) 0 * max (g y) 0 + ∑ x, ∑ y, M x y * max (-f x) 0 * max (-g y) 0 := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    conv_lhs => rw [split (f x), split (g y)]
    ring
  have h1 := abs_le.1 (h (fun x => max (f x) 0) (fun y => max (g y) 0) (fun _ => le_max_right _ _) fun _ => le_max_right _ _)
  have h2 := abs_le.1 (h (fun x => max (f x) 0) (fun y => max (-g y) 0) (fun _ => le_max_right _ _) fun _ => le_max_right _ _)
  have h3 := abs_le.1 (h (fun x => max (-f x) 0) (fun y => max (g y) 0) (fun _ => le_max_right _ _) fun _ => le_max_right _ _)
  have h4 := abs_le.1 (h (fun x => max (-f x) 0) (fun y => max (-g y) 0) (fun _ => le_max_right _ _) fun _ => le_max_right _ _)
  have s1 : ∑ x, f x ^ 2 = ∑ x, max (f x) 0 ^ 2 + ∑ x, max (-f x) 0 ^ 2 := by rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => sq2 _
  have s2 : ∑ y, g y ^ 2 = ∑ y, max (g y) 0 ^ 2 + ∑ y, max (-g y) 0 ^ 2 := by rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => sq2 _
  rw [e, s1, s2]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [h1.1, h2.2, h3.2, h4.1]
  · linarith [h1.2, h2.1, h3.1, h4.2]

/-- **The norm from the rectangles.** -/
theorem norm_of_rect {M : α → β → ℝ} {τ : ℝ} (τ0 : 0 < τ) (hrect : ∀ (S : Finset α) (T : Finset β), |∑ x ∈ S, ∑ y ∈ T, M x y| ≤ τ * (#S + #T))
    (hr : ∀ x, ∑ y, |M x y| ≤ 3) (hc : ∀ y, ∑ x, |M x y| ≤ 3) : LocalNormLE M univ univ (16 * √τ) := by
  intro f g
  have key := form_all fun f g f0 g0 => form_nonneg (form_nat τ0 hrect hr hc) (f := f) (g := g) f0 g0
  set b := ∑ x, ∑ y, M x y * f x * g y with hb
  set X := ∑ x, f x ^ 2
  set Z := ∑ y, g y ^ 2
  have quad : ∀ s : ℝ, 0 ≤ (8 * √τ * X) * (s * s) + (-b) * s + 8 * √τ * Z := by
    intro s
    have h1 := key (fun x => s * f x) g
    have e1 : ∑ x, ∑ y, M x y * (s * f x) * g y = s * b := by
      rw [hb, mul_sum]; refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    have e2 : ∑ x, (s * f x) ^ 2 = s ^ 2 * X := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [e1, e2] at h1
    have := (abs_le.1 h1).2
    linarith
  have := discrim_le_zero quad
  unfold discrim at this
  linarith

end Decomp.Thin
