module

public import TwoFactorizations.Moments

/-!
# The norm tail of uniform regular graphs, odd number of vertices

The step `NormTailRegular`, proved. Adapted from `MeanBound/NormTail.lean` of the library `OneFactorizations`. In the
namespace `NormTail`, `j` is the (even) degree.
-/

@[expose] public section

namespace TwoFactorizations.NormTail

open Finset Filter OneFactorizations OneFactorizations.Inclusion OneFactorizations.CentredMoments
open OneFactorizations.MeanBound hiding NormBoundC sum_trace_le trace_of_not_normBoundC rpow_le_of_bsize normTail normTailRegular

open TwoFactorizations (bsize tendsto_bsize)
open scoped Classical Topology

noncomputable section

variable {N j : ℕ}

/-- The norm bound at the degree `j`, with a constant `c`. -/
def NormBoundC (c : ℝ) (n j : ℕ) (G : SimpleGraph (Fin (2 * n + 1))) : Prop :=
  ∀ x : Fin (2 * n + 1) → ℝ,
    ∑ u, (∑ v, Ymat G (pr (2 * n + 1) j) u v / (2 * n + 1 : ℕ) * x v) ^ 2 ≤
      (c * (j : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2

/-- `E tr B^{2k} ≤ C N j^k`, unnormalised. -/
lemma sum_trace_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧ ∀ n j : ℕ, A ≤ n → 1 ≤ j → j + 2 ≤ 2 * n + 1 → Even j →
      ∑ G ∈ regs (2 * n + 1) j, (Matrix.of (Bm (2 * n + 1) j G) ^ (k + k)).trace ≤
        C * (2 * n + 1 : ℕ) * (j : ℝ) ^ k * (regs (2 * n + 1) j).card := by
  obtain ⟨C, A, hC, hm⟩ := Moments.moment_count (k + k)
  obtain ⟨m, hm'⟩ : ∃ m, k + k = m + 1 := ⟨k + k - 1, by omega⟩
  refine ⟨4 ^ (k + k) * C * ((m + 1).factorial : ℝ), max A 1, by positivity,
    fun n j hn hj1 hj2 hje => ?_⟩
  have hnA : A ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  set N := 2 * n + 1 with hN
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  set p := pr N j with hp
  have hp0 : 0 ≤ p := div_nonneg hj0.le hd.le
  have hp1 : p ≤ 1 := by
    have : (j : ℝ) + 2 ≤ N := by exact_mod_cast hj2
    rw [hp, pr, div_le_one hd]; linarith
  have hNp : (N : ℝ) * p ≤ 2 * j := by
    rw [hp, pr, ← mul_div_assoc, div_le_iff₀ hd]
    nlinarith
  have walk : ∀ G : SimpleGraph (Fin N), (Matrix.of (Bm N j G) ^ (k + k)).trace =
      ∑ z : Fin (m + 1) → Fin N, ∏ t : Fin (m + 1),
        Bm N j G (z t) (Fin.snoc (α := fun _ => Fin N) (Fin.tail z) (z 0) t) := by
    intro G
    rw [hm', Matrix.trace, ← (Fin.consEquiv fun _ : Fin (m + 1) => Fin N).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.diag_apply, pow_apply_walk]
    refine sum_congr rfl fun w _ => ?_
    have e : (Fin.consEquiv fun _ : Fin (m + 1) => Fin N) (u, w) = Fin.cons u w := rfl
    rw [e, Fin.tail_cons, Fin.cons_zero]
    rfl
  set X : ℝ := 4 ^ (k + k) * C * N * (j : ℝ) ^ k * (regs N j).card with hX
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have each : ∀ z : Fin (m + 1) → Fin N,
      ∑ G ∈ regs N j, ∏ t : Fin (m + 1),
          Bm N j G (z t) (Fin.snoc (α := fun _ => Fin N) (Fin.tail z) (z 0) t) ≤
        X * ((N : ℝ) ^ (univ.image z).card)⁻¹ := by
    intro z
    set y : Fin (m + 1) → Fin N := Fin.snoc (α := fun _ => Fin N) (Fin.tail z) (z 0) with hy
    by_cases hl : ∃ t, z t = y t
    · obtain ⟨t, ht⟩ := hl
      have : ∀ G : SimpleGraph (Fin N), ∏ t : Fin (m + 1), Bm N j G (z t) (y t) = 0 :=
        fun G => prod_eq_zero (mem_univ t) (by simp [Bm, ht])
      rw [sum_congr rfl fun G _ => this G, sum_const_zero]
      exact mul_nonneg X0 (by positivity)
    push Not at hl
    set g : Fin (m + 1) → Sym2 (Fin N) := fun t => s(z t, y t) with hg
    set H := univ.image g with hH
    set μ : Sym2 (Fin N) → ℕ := fun e => (univ.filter fun t => g t = e).card with hμ
    have eprod : ∀ G : SimpleGraph (Fin N),
        ∏ t : Fin (m + 1), Bm N j G (z t) (y t) = ∏ e ∈ H, cen j G e ^ μ e := by
      intro G
      have : ∀ t, Bm N j G (z t) (y t) = cen j G (g t) := fun t => by
        simp only [Bm, if_neg (hl t), hg]
      rw [prod_congr rfl fun t _ => this t]
      exact prod_comp (fun e => cen j G e) g
    have nl : NonLoop H := by
      intro e he
      obtain ⟨t, _, rfl⟩ := mem_image.1 he
      simpa [hg] using hl t
    have hcard : H.card ≤ k + k := by
      refine card_image_le.trans ?_
      rw [card_univ, Fintype.card_fin, hm']
    have mpos : ∀ e ∈ H, 1 ≤ μ e := by
      intro e he
      obtain ⟨t, _, rfl⟩ := mem_image.1 he
      exact card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    have total : ∑ e ∈ H, μ e = k + k := by
      rw [hm']
      have := card_eq_sum_card_image g univ
      rw [card_univ, Fintype.card_fin] at this
      exact this.symm
    set s := H.card with hs
    set s1 := (H.filter fun e => μ e = 1).card with hs1
    have half : s ≤ k + (s1 + 1) / 2 := by
      have h : 2 * s ≤ (∑ e ∈ H, μ e) + s1 := by
        rw [hs1, card_filter, ← sum_add_distrib, hs, card_eq_sum_ones, mul_sum]
        refine sum_le_sum fun e he => ?_
        have := mpos e he
        split_ifs <;> omega
      omega
    have vs : (univ.image z).card ≤ s + 1 := by
      have h := card_walk_le m z
      have sub : (univ.image fun t : Fin m => s(z t.castSucc, z t.succ)) ⊆ H := by
        intro e he
        obtain ⟨t, _, rfl⟩ := mem_image.1 he
        refine mem_image.2 ⟨t.castSucc, mem_univ _, ?_⟩
        simp only [hg, hy, Fin.snoc_castSucc, Fin.tail]
      exact h.trans (Nat.add_le_add_right (card_le_card sub) 1)
    have vpos : 1 ≤ (univ.image z).card := card_pos.2 ⟨z 0, mem_image_of_mem _ (mem_univ _)⟩
    set v := (univ.image z).card with hv
    have main := sum_prod_pow (N := N) (j := j) (E := k + k) hC hj1 hp0 hp1
      (fun H' h1 h2 => hm n j hnA hj1 hj2 hje H' h1 h2) H nl hcard μ mpos
    rw [sum_congr rfl fun G _ => eprod G]
    refine (le_abs_self _).trans (main.trans ?_)
    rw [← hs, ← hs1, ← hp]
    -- `N^v p^s ≤ N (2 j)^s`
    have weight : (N : ℝ) ^ v * p ^ s ≤ N * (2 * j) ^ s := by
      obtain ⟨a, ha⟩ : ∃ a, v = a + 1 := ⟨v - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, s = a + b := ⟨s - a, by omega⟩
      have e : (N : ℝ) ^ v * p ^ s = N * ((N : ℝ) * p) ^ a * p ^ b := by
        rw [ha, hb, pow_succ, pow_add, mul_pow]; ring
      rw [e, hb, pow_add, ← mul_assoc]
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hNr.le hp0) hNp _) hNr.le)
        (pow_le_pow_left₀ hp0 (by linarith) _) (pow_nonneg hp0 _) (by positivity)
    have jj : (j : ℝ) ^ s * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2) ≤ (j : ℝ) ^ k := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hj0 _), ← pow_add]
      exact pow_le_pow_right₀ hj1r half
    have two : (2 : ℝ) ^ s * 2 ^ s ≤ 4 ^ (k + k) := by
      rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) hcard
    rw [le_mul_inv_iff₀ (pow_pos hNr _)]
    calc 2 ^ s * C * p ^ s * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2) * (regs N j).card * (N : ℝ) ^ v
        = 2 ^ s * C * ((N : ℝ) ^ v * p ^ s) * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2) * (regs N j).card := by
          ring
      _ ≤ 2 ^ s * C * (N * (2 * j) ^ s) * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2) * (regs N j).card := by
          gcongr
      _ = (2 ^ s * 2 ^ s) * C * N * ((j : ℝ) ^ s * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2)) *
            (regs N j).card := by rw [mul_pow]; ring
      _ ≤ X := by
          rw [hX]
          gcongr
  rw [sum_congr rfl fun G _ => walk G, sum_comm]
  refine (sum_le_sum fun z _ => each z).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_image_weight hN0 (m + 1)) X0).trans_eq ?_
  rw [hX]; ring

lemma trace_of_not_normBoundC {c : ℝ} (hc : 0 < c) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (hjd : j ≤ 2 * n) (m : ℕ) (G : SimpleGraph (Fin (2 * n + 1))) (h : ¬NormBoundC c n j G) :
    (c * (j : ℝ) ^ (2 / 3 : ℝ)) ^ (2 ^ m + 2 ^ m) ≤
      (Matrix.of (Bm (2 * n + 1) j G) ^ (2 ^ m + 2 ^ m)).trace := by
  refine trace_ge hc (by omega) hj ?_ m G h
  have h3 : (j : ℝ) + 1 ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * n + 1)
  linarith

/-- `j ≥ N^{1/200} / 2` when `bsize ≤ j + 1`. -/
lemma rpow_le_of_bsize : ∀ᶠ n in atTop, ∀ j, bsize n ≤ j + 1 →
    ((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * j ∧ 1 ≤ j := by
  filter_upwards [tendsto_bsize.eventually_ge_atTop 4] with n hn j hj
  have h1 : ((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := Nat.lt_floor_add_one _
  have h2 : (bsize n : ℝ) ≤ j + 1 := by exact_mod_cast hj
  have h3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
  exact ⟨by linarith, by omega⟩

set_option linter.constructorNameAsVariable false in
/-- **The norm tail**, with any constant, down to `bsize - 1`. -/
theorem normTail (c : ℝ) (hc : 0 < c) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j + 1 → j ≤ 2 * n → Even j →
      Emu (2 * n + 1) j (fun G => if NormBoundC c n j G then 0 else 1) ≤
        C * (((2 * n + 1 : ℕ) : ℝ) ^ K)⁻¹ := by
  obtain ⟨m, hm⟩ : ∃ m, 600 * (K + 1) ≤ 2 ^ m := ⟨_, Nat.lt_two_pow_self.le⟩
  set k := 2 ^ m with hk
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  obtain ⟨C, A, hC, htr⟩ := sum_trace_le k hk1
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min c 1 := ⟨_, rfl⟩
  have c'0 : 0 < c' := hc' ▸ lt_min hc one_pos
  refine ⟨C * 2 ^ (200 * (K + 1)) / c' ^ (k + k), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max A 2), rpow_le_of_bsize] with n hn hb j hbj hjd hje
  obtain ⟨hNj, hj1⟩ := hb j hbj
  have hnA : A ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  set N := 2 * n + 1 with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have pos : 0 ≤ C * 2 ^ (200 * (K + 1)) / c' ^ (k + k) * ((N : ℝ) ^ K)⁻¹ := by positivity
  set R := regs N j with hR
  have eind : ∀ G : SimpleGraph (Fin N), (if NormBoundC c n j G then (0 : ℝ) else 1) =
      if ¬NormBoundC c n j G then 1 else 0 := fun G => by split_ifs <;> rfl
  -- the complete graph
  rcases (show j = N - 1 ∨ j + 2 ≤ N by omega) with htop | hj2
  · have all : ∀ G ∈ R, NormBoundC c n j G := by
      intro G hG
      by_contra h
      have h1 := trace_of_not_normBoundC hc (by omega) hj1 hjd m G h
      have z : Matrix.of (Bm N j G) = 0 := by
        ext u v
        simp only [Matrix.of_apply, Bm, Matrix.zero_apply]
        split_ifs with huv
        · rfl
        have deg := (mem_filter.1 hG).2 u
        have full : univ.filter (G.Adj u) = univ.erase u := by
          refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
          · exact mem_erase.2 ⟨(mem_filter.1 hx).2.ne', mem_univ _⟩
          · rw [deg, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, htop]
        have adj : G.Adj u v := by
          have : v ∈ univ.filter (G.Adj u) := by
            rw [full]; exact mem_erase.2 ⟨Ne.symm huv, mem_univ _⟩
          exact (mem_filter.1 this).2
        have p1 : pr N j = 1 := by
          have : (j : ℝ) = (N : ℝ) - 1 := by
            rw [htop, Nat.cast_sub (by omega), Nat.cast_one]
          rw [pr, ← this, div_self hj0.ne']
        unfold cen ind
        rw [if_pos (by simpa using adj), p1, sub_self]
      rw [← hk, z, zero_pow (by omega), Matrix.trace_zero] at h1
      exact (not_lt.2 h1) (pow_pos (mul_pos hc (Real.rpow_pos_of_pos hj0 _)) _)
    unfold Emu
    rw [← hR, sum_congr rfl fun G hG => if_pos (all G hG), sum_const_zero, zero_div]
    exact pos
  set t := c * (j : ℝ) ^ (2 / 3 : ℝ) with ht
  have t0 : 0 < t := mul_pos hc (Real.rpow_pos_of_pos hj0 _)
  have even : Even (k + k) := ⟨k, rfl⟩
  have trace0 : ∀ G : SimpleGraph (Fin N), 0 ≤ (Matrix.of (Bm N j G) ^ (k + k)).trace := by
    intro G
    set B := Matrix.of (Bm N j G) with hB
    have sym : B.transpose = B := by
      ext u v
      simp only [Matrix.transpose_apply, hB, Matrix.of_apply, Bm]
      rw [Sym2.eq_swap]
      exact if_congr eq_comm rfl rfl
    have s2 : (B ^ k).transpose = B ^ k := by rw [Matrix.transpose_pow, sym]
    rw [pow_add, Matrix.trace]
    refine sum_nonneg fun u _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_nonneg fun v _ => ?_
    have : (B ^ k) v u = (B ^ k) u v := congrFun (congrFun s2 u) v
    rw [this]
    exact mul_self_nonneg _
  have markov : (∑ G ∈ R, if NormBoundC c n j G then (0 : ℝ) else 1) * t ^ (k + k) ≤
      C * N * (j : ℝ) ^ k * R.card := by
    rw [sum_mul]
    refine le_trans (sum_le_sum fun G _ => ?_) (htr n j hnA hj1 hj2 hje)
    split_ifs with h
    · rw [zero_mul]; exact trace0 G
    · rw [one_mul]
      exact trace_of_not_normBoundC hc (by omega) hj1 hjd m G h
  have low : c' ^ (k + k) * ((j : ℝ) ^ k * (j : ℝ) ^ (200 * (K + 1))) ≤ t ^ (k + k) := by
    rw [ht, mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ c'0.le (hc' ▸ min_le_left _ _) _) ?_
      (by positivity) (by positivity)
    rw [← pow_add, ← Real.rpow_natCast ((j : ℝ) ^ (2 / 3 : ℝ)), ← Real.rpow_mul hj0.le,
      ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hj1r ?_
    have : (600 * ((K : ℝ) + 1)) ≤ k := by exact_mod_cast hm
    push_cast
    linarith
  have big : (N : ℝ) ^ (K + 1) ≤ 2 ^ (200 * (K + 1)) * (j : ℝ) ^ (200 * (K + 1)) := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hNj (200 * (K + 1))
    rw [mul_pow] at h
    refine le_trans (le_of_eq ?_) h
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 200)),
      ← Real.rpow_mul hN0.le]
    congr 1
    push_cast; ring
  unfold Emu
  rw [← hR]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) pos ?_
  set S := ∑ G ∈ R, if NormBoundC c n j G then (0 : ℝ) else 1 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have h1 := (mul_le_mul_of_nonneg_left low S0).trans markov
  have J0 : 0 < (j : ℝ) ^ (200 * (K + 1)) := by positivity
  generalize (j : ℝ) ^ (200 * (K + 1)) = J at h1 J0 big
  have h2 : S * c' ^ (k + k) * J ≤ C * N * R.card := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hj0 k)
    exact le_trans (le_of_eq (by ring)) (h1.trans_eq (by ring))
  have h3 : S * c' ^ (k + k) * (N : ℝ) ^ K ≤ C * 2 ^ (200 * (K + 1)) * R.card := by
    refine le_of_mul_le_mul_right ?_ hN0
    have a := mul_le_mul_of_nonneg_left big (mul_nonneg S0 (pow_nonneg c'0.le (k + k)))
    have b := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ (200 * (K + 1)) by positivity)
    rw [pow_succ] at a
    exact le_trans (le_of_eq (by ring)) (a.trans (le_trans (le_of_eq (by ring))
      (b.trans_eq (by ring))))
  have e : C * 2 ^ (200 * (K + 1)) / c' ^ (k + k) * ((N : ℝ) ^ K)⁻¹ * R.card =
      C * 2 ^ (200 * (K + 1)) * R.card / (c' ^ (k + k) * (N : ℝ) ^ K) := by
    rw [div_mul_eq_div_div]; ring
  rw [e, le_div_iff₀ (mul_pos (pow_pos c'0 _) (pow_pos hN0 _))]
  exact le_trans (le_of_eq (by ring)) h3

end

end TwoFactorizations.NormTail

namespace TwoFactorizations

open Finset Filter
open OneFactorizations (regs Emu Ymat Word)
open scoped Classical Topology

/-- `p = j / n` is the density at the degree `2j`. -/
theorem pdens_eq_pr {n j : ℕ} (hn : 0 < n) : pdens n j = OneFactorizations.Inclusion.pr (2 * n + 1) (2 * j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold pdens OneFactorizations.Inclusion.pr
  push_cast
  rw [add_sub_cancel_right, mul_div_mul_left _ _ two_ne_zero]

theorem normBound_of_normBoundC {c : ℝ} (hc : 0 ≤ c) {n j : ℕ} (hn : 0 < n) (hj : 1 ≤ j)
    {G : SimpleGraph (Fin (2 * n + 1))} (h : NormTail.NormBoundC c n (2 * j) G) : NormBound c n j G := by
  intro x
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 := h x
  rw [← pdens_eq_pr hn] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  refine pow_le_pow_left₀ (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ 2
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine Real.rpow_le_rpow_of_nonpos hj' ?_ (by norm_num)
  push_cast; linarith

/-- The norm tail for uniform `2j`-regular graphs, with every constant `c > 0`. -/
theorem normTailRegular' (c : ℝ) (hc : 0 < c) (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j,
    bsize n ≤ j + 1 → j ≤ n →
      Emu (2 * n + 1) (2 * j) (fun G => if NormBound c n j G then 0 else 1) ≤
        C * (((2 * n + 1 : ℕ) : ℝ) ^ K)⁻¹ := by
  obtain ⟨C, hC, h⟩ := NormTail.normTail c hc K
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, NormTail.rpow_le_of_bsize, eventually_gt_atTop 0] with n h1 h2 hn j hj hjn
  refine le_trans ?_ (h1 (2 * j) (by omega) (by omega) (even_two_mul j))
  unfold Emu
  refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
  by_cases hG : NormTail.NormBoundC c n (2 * j) G
  · rw [if_pos hG, if_pos (normBound_of_normBoundC hc.le hn (h2 j hj).2 hG)]
  · rw [if_neg hG]; split <;> norm_num

/-- **`NormTailRegular`**, proved. -/
theorem normTailRegular : NormTailRegular := fun K => by
  obtain ⟨C, _, h⟩ := normTailRegular' 1 one_pos K
  exact ⟨C, h⟩

end TwoFactorizations
