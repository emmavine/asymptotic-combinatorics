module

public import Superposition.Incr.Centred
public import Superposition.Poincare

/-!
# Bounds for `gg`, double centring, fourth moments from the Poincaré inequality
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-! ## Bounds for `gg` -/

theorem gg_unit : ∀ N w : ℕ, w ≤ N → 0 ≤ gg N w ∧ gg N w ≤ 1 := by
  intro N
  induction N with
  | zero => intro w h; rw [Nat.le_zero.1 h, gg_zero]; exact ⟨zero_le_one, le_rfl⟩
  | succ N ih =>
    intro w h
    have N0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rcases Nat.lt_or_ge w (N + 1) with h1 | h1
    · have e := gg_line w (N + 1) h1
      rw [Nat.add_sub_cancel] at e
      obtain ⟨a1, a2⟩ := ih (w - 1) (by omega)
      obtain ⟨b1, b2⟩ := ih w (by omega)
      have wN : (w : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast h1.le
      have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
      constructor
      · have := add_nonneg (mul_nonneg w0 a1) (mul_nonneg (sub_nonneg.2 wN) b1)
        rw [← e] at this; exact nonneg_of_mul_nonneg_right this N0
      · have x := mul_le_mul_of_nonneg_left a2 w0
        have y := mul_le_mul_of_nonneg_left b2 (sub_nonneg.2 wN)
        have : ((N + 1 : ℕ) : ℝ) * gg (N + 1) w ≤ ((N + 1 : ℕ) : ℝ) * 1 := by rw [e]; linarith
        exact le_of_mul_le_mul_left this N0
    · have hw : w = N + 1 := le_antisymm h h1
      have e := gg_cell (w := w) (N := N + 1) (by omega) h
      rw [Nat.add_sub_cancel, hw, sub_self, zero_mul, add_zero] at e
      obtain ⟨a1, a2⟩ := ih (N + 1 - 2) (by omega)
      have n1 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      rw [hw]
      constructor
      · have := mul_nonneg n1 a1
        rw [← e] at this; exact nonneg_of_mul_nonneg_right this N0
      · have x := mul_le_mul_of_nonneg_left a2 n1
        have : ((N + 1 : ℕ) : ℝ) * gg (N + 1) (N + 1) ≤ ((N + 1 : ℕ) : ℝ) * 1 := by rw [e]; linarith
        exact le_of_mul_le_mul_left this N0

theorem gg_two : ∀ N w : ℕ, w ≤ N + 1 → |gg N w| ≤ 2 := by
  intro N
  induction N with
  | zero =>
    intro w h
    have : gg 0 w = 1 := by
      rcases Nat.eq_zero_or_pos w with z | z
      · rw [z, gg_zero]
      · have : w = 0 + 1 := by omega
        rw [this, gg_succ, gg_zero]; simp
    rw [this]; norm_num
  | succ N ih =>
    intro w h
    rcases Nat.lt_or_ge w (N + 2) with h1 | h1
    · obtain ⟨a, b⟩ := gg_unit (N + 1) w (by omega)
      rw [abs_of_nonneg a]; linarith
    · have hw : w = (N + 1) + 1 := by omega
      rw [hw, gg_succ, Nat.add_sub_cancel]
      obtain ⟨a, b⟩ := gg_unit (N + 1) (N + 1) le_rfl
      have c := ih (N + 1) le_rfl
      rcases Nat.eq_zero_or_pos N with z | z
      · subst z
        have x1 : gg (0 + 1) (0 + 1) = 0 := by rw [gg_succ, gg_zero, gg_zero]; norm_num
        have x2 : gg 0 (0 + 1) = 1 := by rw [gg_succ, gg_zero]; norm_num
        rw [x1, x2]; norm_num
      · have N2 : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N + 1 by omega)
        have d : |gg N (N + 1) / ((N + 1 : ℕ) : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos (show (0 : ℝ) < ((N + 1 : ℕ) : ℝ) by linarith), div_le_one (by linarith)]
          linarith
        rw [abs_le] at d ⊢
        constructor <;> linarith [d.1, d.2]

theorem gg_lip {N w : ℕ} (h : w ≤ N) (hN : 0 < N) : |gg N w - gg N (w + 1)| ≤ 2 / N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [gg_succ, show gg N w - (gg N w - gg (N - 1) w / N) = gg (N - 1) w / N by ring, abs_div, abs_of_pos N0]
  exact div_le_div_of_nonneg_right (gg_two (N - 1) w (by omega)) N0.le

/-! ## Fourth powers -/

theorem add_four (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ ≤ _ := by linarith

theorem sum_four {ι : Type*} (s : Finset ι) (f : ι → ℝ) : (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => f i ^ 2)
  have c0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  calc (∑ i ∈ s, f i) ^ 4 = ((∑ i ∈ s, f i) ^ 2) ^ 2 := by ring
    _ ≤ (s.card * ∑ i ∈ s, f i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, f i ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * (s.card * ∑ i ∈ s, (f i ^ 2) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by
        rw [show (fun i => (f i ^ 2) ^ 2) = fun i => f i ^ 4 by funext i; ring]; ring

/-- A doubly centred table is controlled by any table which differs from it by functions of one variable. -/
theorem dc_four {R S : Finset (Fin n)} {N : ℕ} (hR : R.card = N) (hS : S.card = N) (hN : 0 < N)
    {f g : Fin n → Fin n → ℝ} {A0 : ℝ} {A1 A2 : Fin n → ℝ} (e : ∀ y ∈ R, ∀ v ∈ S, f y v = A0 + A1 y + A2 v + g y v)
    (c1 : ∀ v ∈ S, ∑ y ∈ R, f y v = 0) (c2 : ∀ y ∈ R, ∑ v ∈ S, f y v = 0) (μ : ℝ) :
    ∑ y ∈ R, ∑ v ∈ S, f y v ^ 4 ≤ 256 * ∑ y ∈ R, ∑ v ∈ S, (g y v - μ) ^ 4 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  set h : Fin n → Fin n → ℝ := fun y v => g y v - μ with hh
  set r : Fin n → ℝ := fun y => ∑ v ∈ S, h y v with hr
  set c : Fin n → ℝ := fun v => ∑ y ∈ R, h y v with hc
  set m : ℝ := ∑ y ∈ R, ∑ v ∈ S, h y v with hm
  have hR' : (R.card : ℝ) = N := by rw [hR]
  have hS' : (S.card : ℝ) = N := by rw [hS]
  -- the two centrings
  have e' : ∀ y ∈ R, ∀ v ∈ S, f y v = (A0 + μ) + A1 y + A2 v + h y v := fun y hy v hv => by
    rw [e y hy v hv]; simp only [hh]; ring
  have k1 : ∀ v ∈ S, 0 = N * ((A0 + μ) + A2 v) + ∑ y ∈ R, A1 y + c v := fun v hv => by
    rw [← c1 v hv, sum_congr rfl fun y hy => e' y hy v hv]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hR', hc]; ring
  have k2 : ∀ y ∈ R, 0 = N * ((A0 + μ) + A1 y) + ∑ v ∈ S, A2 v + r y := fun y hy => by
    rw [← c2 y hy, sum_congr rfl fun v hv => e' y hy v hv]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hS', hr]; ring
  have k3 : 0 = N * (N * (A0 + μ) + ∑ y ∈ R, A1 y + ∑ v ∈ S, A2 v) + m := by
    have := sum_congr rfl k2
    simp only [sum_const_zero, sum_add_distrib, sum_const, nsmul_eq_mul, hR', ← mul_sum] at this
    simp only [hm, hr] at this ⊢
    linarith
  have formula : ∀ y ∈ R, ∀ v ∈ S, f y v = (h y v + -(r y / N)) + (-(c v / N) + m / N ^ 2) := by
    intro y hy v hv
    have a := k1 v hv
    have b := k2 y hy
    rw [e' y hy v hv]
    have x1 : r y / N = -((A0 + μ) + A1 y) - (∑ v ∈ S, A2 v) / N := by field_simp; linarith
    have x2 : c v / N = -((A0 + μ) + A2 v) - (∑ y ∈ R, A1 y) / N := by field_simp; linarith
    have x3 : m / N ^ 2 = -(A0 + μ) - (∑ y ∈ R, A1 y) / N - (∑ v ∈ S, A2 v) / N := by field_simp; linarith
    rw [x1, x2, x3]; ring
  set T := ∑ y ∈ R, ∑ v ∈ S, h y v ^ 4 with hT
  have rr : ∑ y ∈ R, ∑ _v ∈ S, (r y / N) ^ 4 ≤ T := by
    have : ∀ y ∈ R, ∑ _v ∈ S, (r y / N) ^ 4 ≤ ∑ v ∈ S, h y v ^ 4 := by
      intro y _
      rw [sum_const, nsmul_eq_mul, hS', div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := sum_four S (h y)
      rw [hS'] at this
      have := mul_le_mul_of_nonneg_left this N0.le
      calc (N : ℝ) * r y ^ 4 ≤ N * ((N : ℝ) ^ 3 * ∑ v ∈ S, h y v ^ 4) := this
        _ = _ := by ring
    exact sum_le_sum this
  have cc : ∑ y ∈ R, ∑ v ∈ S, (c v / N) ^ 4 ≤ T := by
    rw [hT, sum_comm, sum_comm (s := R)]
    have : ∀ v ∈ S, ∑ _y ∈ R, (c v / N) ^ 4 ≤ ∑ y ∈ R, h y v ^ 4 := by
      intro v _
      rw [sum_const, nsmul_eq_mul, hR', div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := sum_four R fun y => h y v
      rw [hR'] at this
      have := mul_le_mul_of_nonneg_left this N0.le
      calc (N : ℝ) * c v ^ 4 ≤ N * ((N : ℝ) ^ 3 * ∑ y ∈ R, h y v ^ 4) := this
        _ = _ := by ring
    exact sum_le_sum this
  have mm : ∑ _y ∈ R, ∑ _v ∈ S, (m / N ^ 2) ^ 4 ≤ T := by
    have a := sum_four R r
    rw [hR'] at a
    have b : ∑ y ∈ R, r y ^ 4 ≤ (N : ℝ) ^ 3 * T := by
      rw [hT, mul_sum]
      refine sum_le_sum fun y _ => ?_
      have := sum_four S (h y); rwa [hS'] at this
    simp only [sum_const, nsmul_eq_mul, hR', hS', div_pow]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left b (by positivity)))
      (show (0 : ℝ) ≤ N * N by positivity)
    calc (N : ℝ) * (N * m ^ 4) = N * N * m ^ 4 := by ring
      _ ≤ N * N * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 3 * T)) := this
      _ = _ := by ring
  have pt : ∀ y ∈ R, ∀ v ∈ S, f y v ^ 4 ≤ 64 * (h y v ^ 4 + (r y / N) ^ 4 + (c v / N) ^ 4 + (m / N ^ 2) ^ 4) := by
    intro y hy v hv
    rw [formula y hy v hv]
    have a := add_four (h y v + -(r y / N)) (-(c v / N) + m / N ^ 2)
    have b := add_four (h y v) (-(r y / N))
    have d := add_four (-(c v / N)) (m / N ^ 2)
    rw [show (-(r y / N)) ^ 4 = (r y / N) ^ 4 by ring] at b
    rw [show (-(c v / N)) ^ 4 = (c v / N) ^ 4 by ring] at d
    linarith
  refine (sum_le_sum fun y hy => sum_le_sum fun v hv => pt y hy v hv).trans ?_
  simp only [← mul_sum, sum_add_distrib]
  have : ∑ y ∈ R, ∑ v ∈ S, h y v ^ 4 = T := rfl
  linarith

/-! ## Fourth moments from the moves by transpositions -/

theorem sq_le_four (x : ℝ) : x ^ 2 ≤ (1 + x ^ 4) / 2 := by nlinarith [sq_nonneg (x ^ 2 - 1)]

/-- If the transpositions move `f` by a bounded amount in `L⁴`, then `E (f - E f)⁴ = O(n²)`. -/
theorem fourth_of_moves {f : Perm (Fin n) → ℝ} {D : ℝ} (hn : 0 < n)
    (h : ∀ t j : Fin n, av (fun σ => (f (σ * swap t j) - f σ) ^ 4) ≤ D) :
    av (fun σ => (f σ - av f) ^ 4) ≤ 2 * (((1 + D) / 2) ^ 2 + 8 * D) * (n : ℝ) ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set Y : Perm (Fin n) → ℝ := fun σ => f σ - av f with hY
  set M := av fun σ => Y σ ^ 4 with hM
  have two : av (fun σ => Y σ ^ 2) ≤ n * ((1 + D) / 2) := by
    refine poincare_unif fun t j => ?_
    refine (av_mono fun σ => sq_le_four _).trans ?_
    simp only [add_div, av_add, av_const]
    have e : av (fun σ => (f (σ * swap t j) - f σ) ^ 4 / 2) = 1 / 2 * av fun σ => (f (σ * swap t j) - f σ) ^ 4 := by
      rw [← av_mul]; congr 1; funext σ; ring
    rw [e]; linarith [h t j]
  have sqr := poincare_unif (f := fun σ => Y σ ^ 2) (D := 8 * n * D + M / (2 * n)) fun t j => by
    have pt : ∀ σ : Perm (Fin n), (Y (σ * swap t j) ^ 2 - Y σ ^ 2) ^ 2 ≤
        (8 * n * (f (σ * swap t j) - f σ) ^ 4 + Y σ ^ 4 / (4 * n)) +
          Y (σ * swap t j) ^ 4 / (4 * n) := by
      intro σ
      set d := f (σ * swap t j) - f σ with hd
      have e : Y (σ * swap t j) - Y σ = d := by simp only [hY, hd]; ring
      set a := Y σ
      set b := Y (σ * swap t j)
      have e2 : (b ^ 2 - a ^ 2) ^ 2 = d ^ 2 * (a + b) ^ 2 := by rw [← e]; ring
      have x1 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have x2 : ∀ z : ℝ, 2 * (d ^ 2 * z ^ 2) ≤ 4 * n * d ^ 4 + z ^ 4 / (4 * n) := by
        intro z
        have : 4 * n * d ^ 4 + z ^ 4 / (4 * n) - 2 * (d ^ 2 * z ^ 2) = (4 * n * d ^ 2 - z ^ 2) ^ 2 / (4 * n) := by
          field_simp; ring
        have q : 0 ≤ (4 * n * d ^ 2 - z ^ 2) ^ 2 / (4 * n) := by positivity
        linarith
      rw [e2]
      have := mul_le_mul_of_nonneg_left x1 (sq_nonneg d)
      linarith [x2 a, x2 b]
    refine (av_mono pt).trans ?_
    have s1 : av (fun σ => Y (σ * swap t j) ^ 4 / (4 * n)) = M / (4 * n) := by
      have := av_comp 1 (swap t j) fun σ => Y σ ^ 4 / (4 * (n : ℝ))
      simp only [one_mul] at this
      rw [this]; simp only [div_eq_inv_mul, av_mul, hM]
    have s2 : av (fun σ => Y σ ^ 4 / (4 * n)) = M / (4 * n) := by simp only [div_eq_inv_mul, av_mul, hM]
    rw [av_add, av_add, av_mul, s1, s2]
    have := mul_le_mul_of_nonneg_left (h t j) (show (0 : ℝ) ≤ 8 * n by positivity)
    have q : M / (4 * n) + M / (4 * n) = M / (2 * n) := by field_simp; ring
    linarith
  have var : M = av (fun σ => (Y σ ^ 2 - av fun σ => Y σ ^ 2) ^ 2) + (av fun σ => Y σ ^ 2) ^ 2 := by
    set c := av fun σ => Y σ ^ 2 with hc
    have : (fun σ => (Y σ ^ 2 - c) ^ 2) = fun σ => Y σ ^ 4 - (2 * c * Y σ ^ 2 - c ^ 2) := by funext σ; ring
    rw [this, av_sub, av_sub, av_mul, av_const, ← hc, ← hM]; ring
  have c0 : 0 ≤ av fun σ => Y σ ^ 2 := av_nonneg fun σ => sq_nonneg _
  have csq := pow_le_pow_left₀ c0 two 2
  have half : (n : ℝ) * (8 * n * D + M / (2 * n)) = 8 * (n : ℝ) ^ 2 * D + M / 2 := by field_simp
  rw [half] at sqr
  have : (n * ((1 + D) / 2)) ^ 2 = (n : ℝ) ^ 2 * ((1 + D) / 2) ^ 2 := by ring
  change M ≤ _
  nlinarith

/-! ## Coincidences with a function of one value -/

/-- `#{c : q c ≠ x₀, U (q c) = h c (U x₀)}` has bounded moments. -/
theorem follow_moment (l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 2 * (l + 1), ∀ (x₀ : Fin n) (q : Fin n → Fin n),
    Function.Injective q → ∀ h : Fin n → Fin n → Fin n,
      av (fun U => ((univ.filter fun c => q c ≠ x₀ ∧ U (q c) = h c (U x₀)).card : ℝ) ^ l) ≤ C := by
  classical
  refine ⟨((2 * l : ℕ) : ℝ) ^ l + 2 ^ l * 2 ^ (l + 1), by positivity, fun n hn x₀ q hq h => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set Z : Perm (Fin n) → Finset (Fin n) := fun U => univ.filter fun c => q c ≠ x₀ ∧ U (q c) = h c (U x₀) with hZ
  have desc : av (fun U => ((Z U).card.descFactorial l : ℝ)) ≤ 2 ^ (l + 1) := by
    have count : ∀ U : Perm (Fin n), ((Z U).card.descFactorial l : ℝ) =
        ∑ e : Fin l ↪ Fin n, if ∀ i, e i ∈ Z U then (1 : ℝ) else 0 := by
      intro U
      rw [sum_boole]
      have c : Fintype.card (Fin l ↪ {x // x ∈ Z U}) = (Z U).card.descFactorial l := by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
      rw [← c, ← card_univ]
      congr 1
      refine card_bij' (fun e _ => e.trans (Function.Embedding.subtype _))
        (fun e he => ⟨fun i => ⟨e i, (mem_filter.1 he).2 i⟩, fun i j h => e.injective (Subtype.ext_iff.1 h)⟩)
        (fun e _ => mem_filter.2 ⟨mem_univ _, fun i => (e i).2⟩) (fun _ _ => mem_univ _) (fun _ _ => rfl) fun _ _ => rfl
    simp only [count]
    rw [av_sum]
    have D : ((n : ℝ) / 2) ^ (l + 1) ≤ n.descFactorial (l + 1) := desc_ge (by omega)
    have Dp : (0 : ℝ) < ((n : ℝ) / 2) ^ (l + 1) := by positivity
    have each : ∀ e : Fin l ↪ Fin n, av (fun U => if ∀ i, e i ∈ Z U then (1 : ℝ) else 0) ≤
        n * (1 / ((n : ℝ) / 2) ^ (l + 1)) := by
      intro e
      by_cases ne : ∀ i, q (e i) ≠ x₀
      swap
      · push Not at ne
        obtain ⟨i, hi⟩ := ne
        have : (fun U : Perm (Fin n) => if ∀ i, e i ∈ Z U then (1 : ℝ) else 0) = fun _ => 0 := by
          funext U; exact if_neg fun k => (mem_filter.1 (k i)).2.1 hi
        rw [this, av_const]; positivity
      have inj : Function.Injective (Fin.cons x₀ (fun i => q (e i)) : Fin (l + 1) → Fin n) :=
        Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => ne i hi, hq.comp e.injective⟩
      have le : ∀ U : Perm (Fin n), (if ∀ i, e i ∈ Z U then (1 : ℝ) else 0) ≤ ∑ u : Fin n,
          if ∀ i, U ((Fin.cons x₀ (fun i => q (e i)) : Fin (l + 1) → Fin n) i) =
            (Fin.cons u (fun i => h (e i) u) : Fin (l + 1) → Fin n) i then (1 : ℝ) else 0 := by
        intro U
        have nn : ∀ u ∈ (univ : Finset (Fin n)),
            (0 : ℝ) ≤ if ∀ i, U ((Fin.cons x₀ (fun i => q (e i)) : Fin (l + 1) → Fin n) i) =
              (Fin.cons u (fun i => h (e i) u) : Fin (l + 1) → Fin n) i then (1 : ℝ) else 0 :=
          fun u _ => by split_ifs <;> norm_num
        split_ifs with k
        · refine le_trans ?_ (single_le_sum nn (mem_univ (U x₀)))
          rw [if_pos]
          intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · rfl
          · exact (mem_filter.1 (k i)).2.2
        · exact sum_nonneg nn
      refine (av_mono le).trans ?_
      rw [av_sum]
      refine (sum_le_sum fun u _ => (pre_le inj _).trans (one_div_le_one_div_of_le Dp D)).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (sum_le_sum fun e _ => each e).trans ?_
    rw [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have c : ((n.descFactorial l : ℕ) : ℝ) ≤ (n : ℝ) ^ l := by exact_mod_cast Nat.descFactorial_le_pow n l
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
    rw [div_pow, pow_succ (n : ℝ)]
    field_simp
  refine (av_mono (g := fun U => ((2 * l : ℕ) : ℝ) ^ l + 2 ^ l * ((Z U).card.descFactorial l : ℝ))
    fun U => by exact_mod_cast pow_le_desc l _).trans ?_
  rw [av_add, av_const, av_mul]
  have := mul_le_mul_of_nonneg_left desc (show (0 : ℝ) ≤ 2 ^ l by positivity)
  linarith

end Superposition
