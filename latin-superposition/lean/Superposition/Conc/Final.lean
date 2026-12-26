module

public import Superposition.Conc.Main

/-!
# The conditional variance and the energy; `Concentration`
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- A doubly centred table is the double centring of any table which differs from it by functions of one variable. -/
theorem centred_form {R S : Finset (Fin n)} {N : ℕ} (hR : R.card = N) (hS : S.card = N) (hN : 0 < N)
    {f g : Fin n → Fin n → ℝ} {A0 : ℝ} {A1 A2 : Fin n → ℝ} (e : ∀ y ∈ R, ∀ v ∈ S, f y v = A0 + A1 y + A2 v + g y v)
    (c1 : ∀ v ∈ S, ∑ y ∈ R, f y v = 0) (c2 : ∀ y ∈ R, ∑ v ∈ S, f y v = 0) {y v : Fin n} (hy : y ∈ R) (hv : v ∈ S) :
    f y v = g y v - (∑ v ∈ S, g y v) / N - (∑ y ∈ R, g y v) / N + (∑ y ∈ R, ∑ v ∈ S, g y v) / (N : ℝ) ^ 2 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hR' : (R.card : ℝ) = N := by rw [hR]
  have hS' : (S.card : ℝ) = N := by rw [hS]
  have k1 : 0 = N * (A0 + A2 v) + ∑ y ∈ R, A1 y + ∑ y ∈ R, g y v := by
    rw [← c1 v hv, sum_congr rfl fun y hy => e y hy v hv]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hR']; ring
  have k2 : ∀ y ∈ R, 0 = N * (A0 + A1 y) + ∑ v ∈ S, A2 v + ∑ v ∈ S, g y v := fun y hy => by
    rw [← c2 y hy, sum_congr rfl fun v hv => e y hy v hv]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hS']; ring
  have k3 : 0 = N * (N * A0 + ∑ y ∈ R, A1 y + ∑ v ∈ S, A2 v) + ∑ y ∈ R, ∑ v ∈ S, g y v := by
    have := sum_congr rfl k2
    simp only [sum_const_zero, sum_add_distrib, sum_const, nsmul_eq_mul, hR', ← mul_sum] at this
    linarith
  have x1 : (∑ v ∈ S, g y v) / N = -(A0 + A1 y) - (∑ v ∈ S, A2 v) / N := by
    have := k2 y hy; field_simp; linarith
  have x2 : (∑ y ∈ R, g y v) / N = -(A0 + A2 v) - (∑ y ∈ R, A1 y) / N := by field_simp; linarith
  have x3 : (∑ y ∈ R, ∑ v ∈ S, g y v) / (N : ℝ) ^ 2 = -A0 - (∑ y ∈ R, A1 y) / N - (∑ v ∈ S, A2 v) / N := by
    field_simp; linarith
  rw [e y hy v hv, x1, x2, x3]; ring

/-- The conditional variance is close to the energy of the load. -/
theorem condVar_energy (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t : ℕ} (ht : t < n) {θ : ℝ} (hθ : 0 < θ)
    (μ : ℝ) : |condVar a b U σ τ t - en a b U σ τ t / ((n - t : ℕ) : ℝ) ^ 2| ≤
      (1 + 1 / θ) * freeMean σ τ t (fun y v => rest a b U σ τ t y v ^ 2) +
        θ * freeMean σ τ t fun y v => (load a b U σ τ t y v - μ) ^ 2 := by
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  obtain ⟨A0, A1, A2, e⟩ := martNext_split a b U σ τ t
  obtain ⟨c1, c2⟩ := centred n a b U σ τ t ht
  set R := unused σ t with hR
  set S := unused τ t with hS
  set r : Fin n → Fin n → ℝ := fun y v => rest a b U σ τ t y v - (∑ v ∈ S, rest a b U σ τ t y v) / ((n - t : ℕ) : ℝ) -
    (∑ y ∈ R, rest a b U σ τ t y v) / ((n - t : ℕ) : ℝ) +
      (∑ y ∈ R, ∑ v ∈ S, rest a b U σ τ t y v) / ((n - t : ℕ) : ℝ) ^ 2 with hr
  set d : Fin n → Fin n → ℝ := fun y v => load a b U σ τ t y v - rowm a b U σ τ t y - colm a b U σ τ t v +
    totm a b U σ τ t with hd
  have form : ∀ y ∈ R, ∀ v ∈ S, incr a b U σ τ t y v = r y v - d y v := by
    intro y hy v hv
    have h := centred_form (card_unused σ t) (card_unused τ t) (Nat.sub_pos_of_lt ht) (f := incr a b U σ τ t)
      (g := fun y v => rest a b U σ τ t y v - load a b U σ τ t y v) (A0 := A0 - mart a b U σ τ t) (A1 := A1) (A2 := A2)
      (fun y hy v hv => by unfold incr; rw [e y hy v hv]; ring) c1 c2 hy hv
    rw [h]
    simp only [hr, hd, rowm, colm, totm, sum_sub_distrib, sub_div]
    ring
  have ener : en a b U σ τ t = ∑ y ∈ R, ∑ v ∈ S, d y v ^ 2 := by
    unfold en; exact sum_dcl a b U σ τ t (fun x => x ^ 2) (by norm_num)
  have m1 : ∑ y ∈ R, ∑ v ∈ S, r y v ^ 2 ≤ ∑ y ∈ R, ∑ v ∈ S, rest a b U σ τ t y v ^ 2 := by
    have := dc_min (card_unused σ t) (card_unused τ t) (Nat.sub_pos_of_lt ht) (rest a b U σ τ t) (fun _ => 0) fun _ => 0
    simp only [sub_zero] at this
    exact this
  have m2 : ∑ y ∈ R, ∑ v ∈ S, d y v ^ 2 ≤ ∑ y ∈ R, ∑ v ∈ S, (load a b U σ τ t y v - μ) ^ 2 := by
    have := dc_min (card_unused σ t) (card_unused τ t) (Nat.sub_pos_of_lt ht) (load a b U σ τ t) (fun _ => μ) fun _ => 0
    simp only [sub_zero] at this
    exact this
  unfold condVar freeMean
  rw [ener, ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < ((n - t : ℕ) : ℝ) ^ 2 by positivity), ← mul_div_assoc,
    ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have pt : |∑ y ∈ R, ∑ v ∈ S, incr a b U σ τ t y v ^ 2 - ∑ y ∈ R, ∑ v ∈ S, d y v ^ 2| ≤
      ∑ y ∈ R, ∑ v ∈ S, ((1 + 1 / θ) * r y v ^ 2 + θ * d y v ^ 2) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
    rw [form y hy v hv]
    have sq1 : 0 ≤ (r y v / θ + d y v) ^ 2 * θ := by positivity
    have sq2 : 0 ≤ (r y v / θ - d y v) ^ 2 * θ := by positivity
    have e1 : (r y v / θ + d y v) ^ 2 * θ = 1 / θ * r y v ^ 2 + 2 * (r y v * d y v) + θ * d y v ^ 2 := by field_simp; ring
    have e2 : (r y v / θ - d y v) ^ 2 * θ = 1 / θ * r y v ^ 2 - 2 * (r y v * d y v) + θ * d y v ^ 2 := by field_simp; ring
    rw [e1] at sq1; rw [e2] at sq2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (r y v)]
  refine pt.trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left m1 (by positivity)) (mul_le_mul_of_nonneg_left m2 hθ.le)

theorem condVar_near : ∀ κ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ t < n, av (fun U => av2 fun σ τ =>
      |condVar a b U σ τ t - en a b U σ τ t / ((n - t : ℕ) : ℝ) ^ 2|) ≤ κ * n := by
  intro κ hκ
  obtain ⟨C, C0, n₁, R⟩ := rest_moment
  obtain ⟨D, D0, n₂, L⟩ := load_moment'
  set θ : ℝ := κ / (1 + D) with hθ
  have θ0 : 0 < θ := by positivity
  set B : ℝ := (1 + 1 / θ) * ((1 + C) / 2) with hB
  refine ⟨max (max n₁ n₂) (max 1 ⌈2 * B / κ⌉₊), fun n hn a b ha hb t ht => ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have h3 : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h4 : 2 * B / κ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have n0 : (0 : ℝ) < n := by exact_mod_cast h3
  rw [av_av2]
  refine (av2_mono (g := fun _ _ => κ * n) fun σ τ => ?_).trans_eq (av2_const _)
  obtain ⟨μ, hμ⟩ := L n h2 a b ha hb σ t ht
  refine (av_mono fun U => condVar_energy a b U σ τ ht θ0 μ).trans ?_
  have fm : ∀ (F : Perm (Fin n) → Fin n → Fin n → ℝ) (K : ℝ), (∀ y ∈ unused σ t, ∀ v ∈ unused τ t,
      av (fun U => F U y v) ≤ K) → av (fun U => freeMean σ τ t fun y v => F U y v) ≤ K := by
    intro F K hK
    have e : av (fun U => freeMean σ τ t fun y v => F U y v) = freeMean σ τ t fun y v => av fun U => F U y v := by
      unfold freeMean; simp only [div_eq_inv_mul, av_mul, av_sum]
    rw [e, ← freeMean_const σ τ ht K]
    unfold freeMean
    exact div_le_div_of_nonneg_right (sum_le_sum fun y hy => sum_le_sum fun v hv => hK y hy v hv) (by positivity)
  rw [av_add, av_mul, av_mul]
  have b1 := fm (fun U y v => rest a b U σ τ t y v ^ 2) ((1 + C) / 2) fun y hy v hv => by
    refine (av_mono (g := fun U => 1 / 2 + 1 / 2 * rest a b U σ τ t y v ^ 4) fun U =>
      (sq_le_four _).trans (le_of_eq (by ring))).trans ?_
    rw [av_add, av_const, av_mul]
    linarith [R n h1 a b ha hb σ τ t ht y hy v hv]
  have b2 := fm (fun U y v => (load a b U σ τ t y v - μ) ^ 2) ((1 + D) / 2 * n) fun y hy v hv => by
    have p : ∀ x : ℝ, x ^ 2 ≤ n / 2 + 1 / (2 * n) * x ^ 4 := by
      intro x
      have : n / 2 + 1 / (2 * n) * x ^ 4 - x ^ 2 = (n - x ^ 2) ^ 2 / (2 * n) := by field_simp; ring
      have h : 0 ≤ (n - x ^ 2) ^ 2 / (2 * n) := by positivity
      linarith
    refine (av_mono fun U => p _).trans ?_
    rw [av_add, av_const, av_mul]
    have := mul_le_mul_of_nonneg_left (hμ τ y hy v hv) (show 0 ≤ 1 / (2 * (n : ℝ)) by positivity)
    have e : 1 / (2 * (n : ℝ)) * (D * (n : ℝ) ^ 2) = D / 2 * n := by field_simp
    linarith
  have t1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 1 + 1 / θ by positivity)
  have t2 := mul_le_mul_of_nonneg_left b2 θ0.le
  have e2 : θ * ((1 + D) / 2 * n) = κ / 2 * n := by rw [hθ]; field_simp
  have h : 2 * B ≤ n * κ := by rwa [div_le_iff₀ hκ] at h4
  linarith

theorem concentration : Concentration := by
  intro ε hε δ hδ
  set κ : ℝ := δ / 3 with hκ
  have κ0 : 0 < κ := by positivity
  obtain ⟨n₁, A⟩ := condVar_near κ κ0
  obtain ⟨n₂, V⟩ := energy_var ε hε (κ ^ 2 * ε ^ 4) (by positivity)
  refine ⟨max (max n₁ n₂) 1, fun n hn a b ha hb t htε => ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
  have ht : t < n := by
    have : (t : ℝ) < n := by linarith [mul_pos hε n0]
    exact_mod_cast this
  set N : ℝ := ((n - t : ℕ) : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Nat.sub_pos_of_lt ht
  have Nε : ε * n ≤ N := by rw [hN, Nat.cast_sub ht.le]; linarith
  have near := A n h1 a b ha hb t ht
  have var := V n h2 a b ha hb t ht htε
  -- for each `U`
  have pt : ∀ U : Perm (Fin n), av2 (fun σ τ => |condVar a b U σ τ t - av2 fun σ' τ' => condVar a b U σ' τ' t|) ≤
      2 * av2 (fun σ τ => |condVar a b U σ τ t - en a b U σ τ t / N ^ 2|) +
        (κ * n / 2 + 1 / (2 * κ * n * N ^ 4) * av2 fun σ τ => (en a b U σ τ t - av2 fun σ τ => en a b U σ τ t) ^ 2) := by
    intro U
    obtain ⟨F, hF⟩ : ∃ F : Perm (Fin n) → Perm (Fin n) → ℝ, F = fun σ τ => condVar a b U σ τ t := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : Perm (Fin n) → Perm (Fin n) → ℝ, E = fun σ τ => en a b U σ τ t := ⟨_, rfl⟩
    have f1 : ∀ σ τ, condVar a b U σ τ t = F σ τ := fun σ τ => by rw [hF]
    have f2 : ∀ σ τ, en a b U σ τ t = E σ τ := fun σ τ => by rw [hE]
    simp only [f1, f2]
    set c := av2 fun σ τ => |F σ τ - E σ τ / N ^ 2| with hc
    have mean : |av2 (fun σ τ => E σ τ) / N ^ 2 - av2 fun σ τ => F σ τ| ≤ c := by
      have e : av2 (fun σ τ => E σ τ) / N ^ 2 - av2 (fun σ τ => F σ τ) = -av2 fun σ τ => F σ τ - E σ τ / N ^ 2 := by
        have : (fun σ τ => F σ τ - E σ τ / N ^ 2) = fun σ τ => F σ τ + (-(1 / N ^ 2)) * E σ τ := by
          funext σ τ; ring
        rw [this, av2_add, av2_mul]; ring
      rw [e, abs_neg, hc]
      unfold av2
      exact (abs_av_le _).trans (av_mono fun σ => abs_av_le _)
    have q : ∀ σ τ, |F σ τ - av2 fun σ' τ' => F σ' τ'| ≤ |F σ τ - E σ τ / N ^ 2| +
        (c + (κ * n / 2 + 1 / (2 * κ * n * N ^ 4) * (E σ τ - av2 fun σ τ => E σ τ) ^ 2)) := by
      intro σ τ
      set x := E σ τ - av2 fun σ τ => E σ τ with hx
      have three : F σ τ - av2 (fun σ' τ' => F σ' τ') = (F σ τ - E σ τ / N ^ 2) + x / N ^ 2 +
          (av2 (fun σ τ => E σ τ) / N ^ 2 - av2 fun σ τ => F σ τ) := by rw [hx]; ring
      have y : |x / N ^ 2| ≤ κ * n / 2 + 1 / (2 * κ * n * N ^ 4) * x ^ 2 := by
        have z : κ * n / 2 + 1 / (2 * κ * n * N ^ 4) * x ^ 2 = (κ * n / 2 + (x / N ^ 2) ^ 2 / (2 * (κ * n))) := by
          field_simp
        have k : 0 < κ * n := by positivity
        have w : κ * n / 2 + (x / N ^ 2) ^ 2 / (2 * (κ * n)) - |x / N ^ 2| = (κ * n - |x / N ^ 2|) ^ 2 / (2 * (κ * n)) := by
          rw [← sq_abs (x / N ^ 2)]; field_simp; ring
        have w0 : 0 ≤ (κ * n - |x / N ^ 2|) ^ 2 / (2 * (κ * n)) := by positivity
        rw [z]; linarith
      rw [three]
      refine (abs_add_three _ _ _).trans ?_
      linarith
    refine (av2_mono q).trans (le_of_eq ?_)
    rw [av2_add, av2_add, av2_add, av2_const, av2_const, av2_mul]
    rw [← hc]; ring
  refine (av_mono pt).trans ?_
  rw [av_add, av_add, av_mul, av_mul, av_const]
  have N4 : ε ^ 4 * (n : ℝ) ^ 4 ≤ N ^ 4 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) Nε 4
  have last : 1 / (2 * κ * n * N ^ 4) * av (fun U => av2 fun σ τ => (en a b U σ τ t - av2 fun σ τ => en a b U σ τ t) ^ 2) ≤
      κ * n / 2 := by
    refine (mul_le_mul_of_nonneg_left var (by positivity)).trans ?_
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left N4 (show 0 ≤ κ ^ 2 * (n : ℝ) ^ 2 by positivity)
    linarith [show κ ^ 2 * (n : ℝ) ^ 2 * (ε ^ 4 * (n : ℝ) ^ 4) = κ ^ 2 * ε ^ 4 * (n : ℝ) ^ 6 by ring,
      show 2 * κ * n * N ^ 4 * (κ * n / 2) = κ ^ 2 * (n : ℝ) ^ 2 * N ^ 4 by ring]
  have : δ = 3 * κ := by rw [hκ]; ring
  rw [this]
  linarith

end Superposition
