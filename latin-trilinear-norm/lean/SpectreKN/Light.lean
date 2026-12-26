module

public import SpectreKN.Round
public import Spectre.Light.Main

/-!
# The light triples

`dev F = ∑_l (inc (Phi F T l))`, martingale increments (Bernstein, through the lemma `tower` of `DiscrepancyKN/`) plus a small error
(edge probability, `regular_edge`).
-/

@[expose] public section


namespace SpectreKN

open Finset Equiv DiscrepancyKN Sequential OneFactorizations Filter
open Spectre (along)
open Spectre.Row (nF tot)
open scoped Classical Topology

variable {N T : ℕ}

noncomputable def total (G : Fin N → Fin N → ℝ) : ℝ := ∑ u, ∑ v, G u v

noncomputable def free (G : Fin N → Fin N → ℝ) {k : ℕ} (τ : Fin k → Perm (Fin N)) : ℝ :=
  ∑ u, ∑ v, if host τ u v then G u v else 0

/-- The round `r`. -/
def rnd (σ : Fin T → Perm (Fin N)) (r : ℕ) : Perm (Fin N) := if h : r < T then σ ⟨r, h⟩ else 1

theorem rnd_val (σ : Fin T → Perm (Fin N)) (j : Fin T) : rnd σ j.val = σ j := by
  unfold rnd; rw [dif_pos j.isLt]

/-- The first `l` rounds. -/
def upto (σ : Fin T → Perm (Fin N)) (l : ℕ) : Fin (min l T) → Perm (Fin N) :=
  fun i => σ ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩

theorem isPartial_upto {σ : Fin T → Perm (Fin N)} (hσ : IsPartial σ) (l : ℕ) : IsPartial (upto σ l) := by
  refine ⟨fun i => hσ.1 _, fun i j ne => hσ.2 fun e => ne (Fin.ext ?_)⟩
  simpa [Fin.ext_iff] using e

/-- The sum on the free pairs. -/
theorem free_eq (G : Fin N → Fin N → ℝ) (G0 : ∀ u, G u u = 0) {σ : Fin T → Perm (Fin N)} (hσ : IsPartial σ)
    {k : ℕ} (kT : k ≤ T) (τ : Fin k → Perm (Fin N)) (hτ : ∀ i : Fin k, τ i = rnd σ i.val) (pτ : IsPartial τ) :
    free G τ = total G - ∑ i ∈ range k, along G (rnd σ i) := by
  have e : ∑ i ∈ range k, along G (rnd σ i) = ∑ u, ∑ i : Fin k, G u (τ i u) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => along G (rnd σ i)), sum_comm]
    exact sum_congr rfl fun i _ => by rw [← hτ i]; rfl
  rw [e]
  unfold free total
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  have used : ∑ i : Fin k, G u (τ i u) = ∑ v ∈ univ.image (fun i => τ i u), G u v := by
    rw [sum_image]
    intro i _ j _ q
    by_contra ne
    exact pτ.2 ne u q
  have part : ∑ v, (if host τ u v then G u v else 0) + ∑ v ∈ univ.image (fun i => τ i u), G u v = ∑ v, G u v := by
    rw [← sum_filter]
    have d : Disjoint (univ.filter (host τ u)) (univ.image fun i => τ i u) := by
      rw [disjoint_left]
      intro v hv m
      obtain ⟨i, -, rfl⟩ := mem_image.1 m
      exact ((host_iff pτ u _).1 (mem_filter.1 hv).2).2 i rfl
    rw [← sum_union d]
    refine sum_subset (subset_univ _) fun v _ hv => ?_
    rw [mem_union, not_or] at hv
    have : v = u := by
      by_contra ne
      refine hv.1 (mem_filter.2 ⟨mem_univ _, (host_iff pτ u v).2 ⟨fun q => ne q.symm, fun i q => hv.2 ?_⟩⟩)
      exact mem_image.2 ⟨i, mem_univ _, q⟩
    rw [this, G0]
  rw [used]
  linarith

/-- The mean of a round, from the edge probability. -/
theorem mean_round (hN : 1000 ≤ N) (even : Even N) (hlog : 8 * Nat.clog 2 (N ^ 3) ≤ N) {k : ℕ}
    {τ : Fin k → Perm (Fin N)} (hτ : IsPartial τ) (hk : 1000 * k ≤ N) (G : Fin N → Fin N → ℝ) :
    |mu (host τ) G - free G τ / ((N : ℝ) - 1 - k)| ≤ 22 * (∑ u, ∑ v, |G u v|) / (N : ℝ) ^ 2 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have D := graphHost hτ
  have cu : (univ : Finset (Fin N)).card = N := by rw [card_univ, Fintype.card_fin]
  have P0 : (0 : ℝ) < (pms (host τ) univ).card := pms_pos D (cu.symm ▸ even) hN hk (by omega)
  have d1 : ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have half : (N : ℝ) / 2 ≤ (N : ℝ) - 1 - k := by
    have : (N : ℝ) / 2 ≤ ((N - 1 - k : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (show N ≤ (N - 1 - k) * 2 by omega)
    linarith
  have d0 : (0 : ℝ) < (N : ℝ) - 1 - k := by linarith
  have split : mu (host τ) G = ∑ u, ∑ v, if host τ u v then G u v * pe (host τ) univ u v else 0 := by
    have one : ∀ u, ∑ σ ∈ pms (host τ) univ, G u (σ u) =
        ∑ v ∈ univ.filter (host τ u), G u v * (fib (host τ) univ u v).card := by
      intro u
      rw [sum_partner (mem_univ u)]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_congr rfl (g := fun _ => G u v) fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul,
        mul_comm]
    unfold mu av along
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [one, ← sum_filter, sum_div]
    exact sum_congr rfl fun v _ => by unfold pe; rw [mul_div_assoc]
  have each : ∀ u v, host τ u v → |pe (host τ) univ u v - 1 / ((N : ℝ) - 1 - k)| ≤ 22 / (N : ℝ) ^ 2 := by
    intro u v g
    have h := regular_edge D (regHost hτ) hN hk even hlog g
    rw [d1] at h
    have e1 : pe (host τ) univ u v - 1 / ((N : ℝ) - 1 - k) =
        (((N : ℝ) - 1 - k) * pe (host τ) univ u v - 1) / ((N : ℝ) - 1 - k) := by
      field_simp
    rw [e1, abs_div, abs_of_pos d0, div_le_iff₀ d0]
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left half (show 0 ≤ 22 / (N : ℝ) ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  have diff : mu (host τ) G - free G τ / ((N : ℝ) - 1 - k) =
      ∑ u, ∑ v, if host τ u v then G u v * (pe (host τ) univ u v - 1 / ((N : ℝ) - 1 - k)) else 0 := by
    rw [split]
    unfold free
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [diff]
  have le : ∀ u v, |if host τ u v then G u v * (pe (host τ) univ u v - 1 / ((N : ℝ) - 1 - k)) else 0| ≤
      |G u v| * (22 / (N : ℝ) ^ 2) := by
    intro u v
    split_ifs with g
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (each u v g) (abs_nonneg _)
    · rw [abs_zero]; positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => le u v)).trans (le_of_eq ?_))
  simp only [← sum_mul]
  ring

/-- The deterministic functions. -/
noncomputable def Phi (F : ℕ → Fin N → Fin N → ℝ) (T l : ℕ) : Fin N → Fin N → ℝ :=
  fun u v => F l u v - (∑ r ∈ Ico (l + 1) T, F r u v) / (((N - 1 : ℕ) : ℝ) - l - 1)

/-- `∑_{r < T} (∑_v F_r(v, σ_r v) - (∑ F_r) / (N - 1))`. -/
noncomputable def dev (F : ℕ → Fin N → Fin N → ℝ) (σ : Fin T → Perm (Fin N)) : ℝ :=
  ∑ r ∈ range T, (along (F r) (rnd σ r) - total (F r) / ((N - 1 : ℕ) : ℝ))

noncomputable def inc (G : Fin N → Fin N → ℝ) (σ : Fin T → Perm (Fin N)) (l : ℕ) : ℝ :=
  along G (rnd σ l) - free G (upto σ l) / (((N - 1 : ℕ) : ℝ) - l)

theorem dev_eq (F : ℕ → Fin N → Fin N → ℝ) (F0 : ∀ r u, F r u u = 0) {σ : Fin T → Perm (Fin N)} (hσ : IsPartial σ)
    (hT : T < N - 1) : dev F σ = ∑ l ∈ range T, inc (Phi F T l) σ l := by
  unfold dev
  set n := N - 1 with hn
  have n0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have fe : ∀ G : Fin N → Fin N → ℝ, (∀ u, G u u = 0) → ∀ l < T,
      free G (upto σ l) = total G - ∑ i ∈ range l, along G (rnd σ i) := by
    intro G G0 l hl
    have m : min l T = l := min_eq_left hl.le
    rw [free_eq G G0 hσ (k := min l T) (min_le_right _ _) (upto σ l) (fun i => ?_) (isPartial_upto hσ l), m]
    unfold rnd upto
    rw [dif_pos (lt_of_lt_of_le i.isLt (min_le_right _ _))]
  have one : ∀ r ∈ range T, along (F r) (rnd σ r) - total (F r) / n =
      inc (F r) σ r - ∑ l ∈ range r, inc (F r) σ l / ((n : ℝ) - l - 1) := by
    intro r hr
    have rT := mem_range.1 hr
    set v : ℕ → ℝ := fun i => along (F r) (rnd σ i) - total (F r) / n with hv
    have ha : ∀ l < T, inc (F r) σ l = v l + (∑ i ∈ range l, v i) / ((n : ℝ) - l) := by
      intro l hl
      have d0 : (n : ℝ) - l ≠ 0 := by
        have : (l : ℝ) < n := by exact_mod_cast (show l < n by omega)
        linarith
      unfold inc
      rw [fe (F r) (F0 r) l hl, ← hn]
      simp only [hv]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have := n0.ne'
      field_simp
      ring
    rw [← Spectre.Light.drift (n := n) v (inc (F r) σ) T hT ha r rT.le, ha r rT]
    simp only [hv]; ring
  rw [sum_congr rfl one, sum_sub_distrib]
  have swap : ∑ r ∈ range T, ∑ l ∈ range r, inc (F r) σ l / ((n : ℝ) - l - 1) =
      ∑ l ∈ range T, ∑ r ∈ Ico (l + 1) T, inc (F r) σ l / ((n : ℝ) - l - 1) := by
    refine sum_comm' fun r l => ?_
    simp only [mem_range, mem_Ico]
    omega
  rw [swap, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  have sw : ∀ (I : Finset ℕ) (f : ℕ → Fin N → Fin N → ℝ), ∑ u, ∑ v, ∑ r ∈ I, f r u v = ∑ r ∈ I, ∑ u, ∑ v, f r u v :=
    fun I f => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  have lin : inc (Phi F T l) σ l =
      inc (F l) σ l - (∑ r ∈ Ico (l + 1) T, inc (F r) σ l) / ((n : ℝ) - l - 1) := by
    have al : along (Phi F T l) (rnd σ l) =
        along (F l) (rnd σ l) - (∑ r ∈ Ico (l + 1) T, along (F r) (rnd σ l)) / ((n : ℝ) - l - 1) := by
      unfold along Phi
      rw [sum_sub_distrib, ← sum_div, sum_comm]
    have fr : free (Phi F T l) (upto σ l) =
        free (F l) (upto σ l) - (∑ r ∈ Ico (l + 1) T, free (F r) (upto σ l)) / ((n : ℝ) - l - 1) := by
      have e : ∀ u v : Fin N, (if host (upto σ l) u v then Phi F T l u v else 0) =
          (if host (upto σ l) u v then F l u v else 0) -
            (∑ r ∈ Ico (l + 1) T, if host (upto σ l) u v then F r u v else 0) / ((n : ℝ) - l - 1) := by
        intro u v
        unfold Phi
        rw [← hn]
        split_ifs
        · rfl
        · simp
      unfold free
      rw [sum_congr rfl fun u _ => sum_congr rfl fun v _ => e u v]
      simp only [sum_sub_distrib, ← sum_div]
      rw [sw (Ico (l + 1) T) fun r u v => if host (upto σ l) u v then F r u v else 0]
    unfold inc
    rw [al, fr, ← hn, sum_sub_distrib, ← sum_div]
    ring
  rw [lin, sum_div]

/-- **Lemma 4**: an exponential tail with any rate `A`. -/
theorem lightTail (A : ℝ) : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ T : ℕ, 1000 * T ≤ N →
    ∀ F : ℕ → Fin N → Fin N → ℝ, (∀ r u, F r u u = 0) → (∀ r u v, |F r u v| ≤ 16 / N) →
    ∑ r ∈ range T, ∑ u, ∑ v, F r u v ^ 2 ≤ 1 →
      ∑ σ : Fin T → Perm (Fin N), qW σ * (if C < |dev F σ| then (1 : ℝ) else 0) ≤ 2 * Real.exp (-(A * N)) := by
  obtain ⟨nl, hlg⟩ := Filter.eventually_atTop.1 DiscrepancyKN.eventually_log
  set lam0 : ℝ := 1 / 9 with hlam0
  have l0 : 0 < lam0 := by norm_num [hlam0]
  set K := 3 * C1 * lam0 ^ 2 / 1024 with hK
  have K0 : 0 ≤ K := by have := C1_nonneg; positivity
  set w := 32 * (|A| + K) / lam0 with hw
  have w0 : 0 ≤ w := div_nonneg (by have := abs_nonneg A; positivity) l0.le
  refine ⟨w + 704 + 1, max nl 2000, fun N hN even T T1000 F F0 hF hsq => ?_⟩
  have h1 : nl ≤ N := le_trans (le_max_left _ _) hN
  have h3 : 2000 ≤ N := le_trans (le_max_right _ _) hN
  have hlog : 16 * Nat.clog 2 (N ^ 3) ≤ N := hlg N h1
  set n := N - 1 with hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have nN : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  have T2 : 4 * T ≤ n := by omega
  have Tn : T < n := by omega
  have TR : (500 : ℝ) * T ≤ n := by exact_mod_cast (show 500 * T ≤ n by omega)
  have n2000 : (1999 : ℝ) ≤ n := by exact_mod_cast (show 1999 ≤ n by omega)
  have den : ∀ l < T, (n : ℝ) / 2 ≤ (n : ℝ) - l - 1 := by
    intro l hl
    have : (l : ℝ) + 1 ≤ T := by exact_mod_cast hl
    linarith
  have small : ∀ l < T, ∀ u v, |Phi F T l u v| ≤ 32 / N := by
    intro l hl u v
    have d := den l hl
    have d0 : (0 : ℝ) < (n : ℝ) - l - 1 := by linarith
    have a : |∑ r ∈ Ico (l + 1) T, F r u v| ≤ T * (16 / N) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => hF r u v).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _) (by positivity)
    have b : |(∑ r ∈ Ico (l + 1) T, F r u v) / ((n : ℝ) - l - 1)| ≤ 16 / N := by
      rw [abs_div, abs_of_pos d0, div_le_iff₀ d0]
      refine a.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by have := Nat.cast_nonneg (α := ℝ) T; linarith) (by positivity)
    unfold Phi
    rw [← hn]
    refine (abs_sub _ _).trans ((add_le_add (hF l u v) b).trans (le_of_eq (by ring)))
  have energy : ∑ l ∈ range T, nF (Phi F T l) ≤ 3 := by
    unfold nF
    set E := ∑ r ∈ range T, ∑ u, ∑ v, F r u v ^ 2 with hE
    have point : ∀ l ∈ range T, ∑ u, ∑ v, Phi F T l u v ^ 2 ≤
        2 * (∑ u, ∑ v, F l u v ^ 2) + 8 * T / (n : ℝ) ^ 2 * E := by
      intro l hl
      have lT := mem_range.1 hl
      have d := den l lT
      have d0 : (0 : ℝ) < (n : ℝ) - l - 1 := by linarith
      have cell : ∀ u v, Phi F T l u v ^ 2 ≤
          2 * F l u v ^ 2 + 8 * T / (n : ℝ) ^ 2 * ∑ r ∈ range T, F r u v ^ 2 := by
        intro u v
        set W := ∑ r ∈ Ico (l + 1) T, F r u v with hW
        set Q := ∑ r ∈ range T, F r u v ^ 2 with hQ
        have Q0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
        have cs : W ^ 2 ≤ T * Q := by
          refine (sq_sum_le_card_mul_sum_sq).trans ?_
          refine mul_le_mul (by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _) ?_
            (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
          exact sum_le_sum_of_subset_of_nonneg
            (fun r hr => mem_range.2 (mem_Ico.1 hr).2) fun _ _ _ => sq_nonneg _
        have q : (W / ((n : ℝ) - l - 1)) ^ 2 ≤ 4 * T * Q / (n : ℝ) ^ 2 := by
          rw [div_pow]
          have d2 : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - l - 1) ^ 2 := by
            have := pow_le_pow_left₀ (show (0 : ℝ) ≤ n / 2 by positivity) d 2
            linarith
          refine (div_le_div₀ (by positivity) cs (by positivity) d2).trans (le_of_eq ?_)
          have := n0.ne'
          field_simp
        unfold Phi
        rw [← hn, ← hW]
        have two : (F l u v - W / ((n : ℝ) - l - 1)) ^ 2 ≤
            2 * F l u v ^ 2 + 2 * (W / ((n : ℝ) - l - 1)) ^ 2 := by
          nlinarith [sq_nonneg (F l u v + W / ((n : ℝ) - l - 1))]
        refine two.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left q (by norm_num)).trans (le_of_eq (by ring))))
      refine (sum_le_sum fun u _ => sum_le_sum fun v _ => cell u v).trans (le_of_eq ?_)
      simp only [sum_add_distrib, ← mul_sum]
      have sw : ∑ u, ∑ v, ∑ r ∈ range T, F r u v ^ 2 = E :=
        (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
      rw [sw]
    refine (sum_le_sum point).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, ← hE]
    have E0 : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have c : (T : ℝ) * (8 * T / (n : ℝ) ^ 2) ≤ 1 := by
      have e : (T : ℝ) * (8 * T / (n : ℝ) ^ 2) = 8 * (T : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
      rw [e, div_le_one (pow_pos n0 2)]
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 500 * T by positivity) TR 2
      nlinarith [sq_nonneg (T : ℝ)]
    have := mul_le_mul c hsq E0 zero_le_one
    rw [← mul_assoc]
    linarith
  -- the martingale
  set xi : (Fin T → Perm (Fin N)) → ℕ → ℝ := fun σ l =>
    along (Phi F T l) (rnd σ l) - mu (host (upto σ l)) (Phi F T l) with hxi
  have mgf : ∀ sg : ℝ, |sg| = 1 →
      ∑ σ : Fin T → Perm (Fin N), qW σ * Real.exp (lam0 * N / 32 * sg * ∑ l ∈ range T, xi σ l) ≤
      Real.exp (K * N) := by
    intro sg s1
    set lam := lam0 * N / 32 * sg with hlam
    set M : ∀ j : ℕ, (Fin j → Perm (Fin N)) → Perm (Fin N) → ℝ := fun j τ x =>
      Real.exp (lam * (along (Phi F T j) x - mu (host τ) (Phi F T j))) with hM
    set c : ℕ → ℝ := fun l => Real.exp (C1 * lam0 ^ 2 * N / 1024 * nF (Phi F T l)) with hc
    have tw := tower (N := N) M (fun _ _ _ => (Real.exp_pos _).le) c (fun _ => (Real.exp_pos _).le) T (by
      intro j hj τ hτ
      set G : Fin N → Fin N → ℝ := fun u v => (N : ℝ) / 32 * Phi F T j u v with hG
      have G1 : ∀ u v, |G u v| ≤ 1 := by
        intro u v
        simp only [hG]
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < N / 32 by positivity)]
        refine (mul_le_mul_of_nonneg_left (small j hj u v) (by positivity)).trans (le_of_eq ?_)
        have := N0.ne'
        field_simp
      have al : |lam0 * sg| ≤ 1 / 9 := by rw [abs_mul, s1, mul_one, abs_of_pos l0]
      have b := bernstein G (graphHost hτ) (by omega) (by omega) hlog even G1 al
      have along_G : ∀ x : Perm (Fin N), along G x = (N : ℝ) / 32 * along (Phi F T j) x := by
        intro x; unfold along; rw [mul_sum]
      have muG : mu (host τ) G = (N : ℝ) / 32 * mu (host τ) (Phi F T j) := by
        unfold mu av
        rw [sum_congr rfl fun x _ => along_G x, ← mul_sum, mul_div_assoc]
      have lhs : (fun x => Real.exp (lam0 * sg * (along G x - mu (host τ) G))) = M j τ := by
        funext x
        simp only [hM]
        rw [along_G, muG, hlam]
        congr 1; ring
      rw [lhs] at b
      refine b.trans (Real.exp_le_exp.2 (le_of_eq ?_))
      have sq : (lam0 * sg) ^ 2 = lam0 ^ 2 := by
        rw [mul_pow, ← sq_abs sg, s1]; ring
      have en : nF G = ((N : ℝ) / 32) ^ 2 * nF (Phi F T j) := by
        unfold nF
        simp only [hG, mul_pow, ← mul_sum]
      rw [sq, en]
      have := N0.ne'
      field_simp
      ring)
    have eq : ∀ σ : Fin T → Perm (Fin N), Real.exp (lam * ∑ l ∈ range T, xi σ l) =
        ∏ j : Fin T, M j (pref σ j) (σ j) := by
      intro σ
      rw [← Fin.sum_univ_eq_sum_range (fun l => xi σ l), mul_sum, Real.exp_sum]
      refine prod_congr rfl fun j _ => ?_
      have m : min j.val T = j.val := min_eq_left j.isLt.le
      have p : mu (host (upto σ j.val)) (Phi F T j.val) = mu (host (pref σ j)) (Phi F T j.val) := by
        have key : ∀ (k : ℕ) (hk : k = j.val) (τ : Fin k → Perm (Fin N)),
            (∀ i : Fin k, τ i = pref σ j (Fin.cast hk i)) →
            mu (host τ) (Phi F T j.val) = mu (host (pref σ j)) (Phi F T j.val) := by
          intro k hk τ h
          subst hk
          have : τ = pref σ j := funext fun i => by rw [h i]; rfl
          subst this; rfl
        exact key _ m _ fun i => rfl
      simp only [hxi, hM, rnd_val, p]
    simp only [eq]
    refine tw.trans ?_
    simp only [hc]
    rw [← Real.exp_sum, ← mul_sum]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left energy ?_).trans (le_of_eq ?_))
    · have := C1_nonneg; positivity
    · rw [hK]; ring
  -- the event
  have cover : ∀ σ : Fin T → Perm (Fin N), IsPartial σ → w + 704 + 1 < |dev F σ| →
      w ≤ 1 * (∑ l ∈ range T, xi σ l) ∨ w ≤ (-1) * ∑ l ∈ range T, xi σ l := by
    intro σ hσ big
    have id := dev_eq F F0 hσ Tn
    have err : |∑ l ∈ range T, inc (Phi F T l) σ l - ∑ l ∈ range T, xi σ l| ≤ 704 := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have each : ∀ l ∈ range T, |inc (Phi F T l) σ l - xi σ l| ≤ 704 / N := by
        intro l hl
        have lT := mem_range.1 hl
        have m : min l T = l := min_eq_left lT.le
        have r := mean_round (by omega) even (by omega) (isPartial_upto hσ l) (by omega) (Phi F T l)
        have dn : (N : ℝ) - 1 - ((min l T : ℕ) : ℝ) = (n : ℝ) - l := by
          rw [m, hn, Nat.cast_sub (by omega)]; simp
        rw [dn] at r
        have e : inc (Phi F T l) σ l - xi σ l =
            mu (host (upto σ l)) (Phi F T l) - free (Phi F T l) (upto σ l) / ((n : ℝ) - l) := by
          simp only [hxi, inc, ← hn]; ring
        rw [e]
        refine r.trans ?_
        have s : ∑ u, ∑ v, |Phi F T l u v| ≤ (N : ℝ) ^ 2 * (32 / N) := by
          refine (sum_le_sum fun u _ => sum_le_sum fun v _ => small l lT u v).trans (le_of_eq ?_)
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s (by norm_num)) (by positivity)).trans
          (le_of_eq ?_)
        have := N0.ne'
        field_simp
        ring
      refine (sum_le_sum each).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      have Tle : (T : ℝ) ≤ N := by exact_mod_cast (show T ≤ N by omega)
      refine (mul_le_mul_of_nonneg_right Tle (by positivity)).trans (le_of_eq ?_)
      have := N0.ne'
      field_simp
    rw [id] at big
    have big' : w ≤ |∑ l ∈ range T, xi σ l| := by
      have := abs_sub_abs_le_abs_sub (∑ l ∈ range T, inc (Phi F T l) σ l) (∑ l ∈ range T, xi σ l)
      linarith
    rcases abs_cases (∑ l ∈ range T, xi σ l) with ⟨q, _⟩ | ⟨q, _⟩
    · left; linarith
    · right; linarith
  have lam_pos : 0 ≤ lam0 * N / 32 := by positivity
  have le : ∑ σ : Fin T → Perm (Fin N), qW σ * (if w + 704 + 1 < |dev F σ| then (1 : ℝ) else 0) ≤
      ∑ σ : Fin T → Perm (Fin N), Real.exp (-(lam0 * N / 32 * w)) *
        (qW σ * Real.exp (lam0 * N / 32 * 1 * ∑ l ∈ range T, xi σ l) +
          qW σ * Real.exp (lam0 * N / 32 * (-1) * ∑ l ∈ range T, xi σ l)) := by
    refine sum_le_sum fun σ _ => ?_
    have q0 := qW_nonneg σ
    by_cases hσ : IsPartial σ
    swap
    · rw [show qW σ = 0 by unfold qW; rw [if_neg hσ]]; simp
    split_ifs with q
    swap
    · rw [mul_zero]; positivity
    have one : ∀ sg : ℝ, w ≤ sg * (∑ l ∈ range T, xi σ l) →
        1 ≤ Real.exp (-(lam0 * N / 32 * w)) * Real.exp (lam0 * N / 32 * sg * ∑ l ∈ range T, xi σ l) := by
      intro sg q'
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left q' lam_pos
      rw [mul_assoc (lam0 * N / 32) sg]
      linarith
    have both : 1 ≤ Real.exp (-(lam0 * N / 32 * w)) * (Real.exp (lam0 * N / 32 * 1 * ∑ l ∈ range T, xi σ l) +
        Real.exp (lam0 * N / 32 * (-1) * ∑ l ∈ range T, xi σ l)) := by
      rw [mul_add]
      rcases cover σ hσ q with c | c
      · exact (one 1 c).trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      · exact (one (-1) c).trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    refine (mul_le_mul_of_nonneg_left both q0).trans (le_of_eq (by ring))
  refine le.trans ?_
  rw [← mul_sum, sum_add_distrib]
  have p := mgf 1 abs_one
  have m := mgf (-1) (by rw [abs_neg, abs_one])
  refine (mul_le_mul_of_nonneg_left (add_le_add p m) (Real.exp_pos _).le).trans ?_
  rw [← two_mul, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have e : lam0 * N / 32 * w = |A| * N + K * N := by
    rw [hw]
    have := l0.ne'
    field_simp
  have := mul_le_mul_of_nonneg_right (le_abs_self A) N0.le
  linarith

end SpectreKN
