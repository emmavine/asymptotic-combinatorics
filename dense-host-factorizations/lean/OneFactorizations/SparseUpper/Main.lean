module

public import OneFactorizations.SparseUpper.Switch
public import OneFactorizations.Defs

@[expose] public section

/-!
# The sparse upper bound

The number of `k`-regular graphs on `2n` vertices is at most
`(1 + τ) (2nk-1)!! / (k!)^(2n) * exp (-(k²-1)/4)` for `n` large, uniformly in `1 ≤ k ≤ 2 bsize n`.
-/

namespace OneFactorizations.SparseUpper

open Finset Equiv Filter OneFactorizations OneFactorizations.Common
open scoped Classical Topology

noncomputable section

/-! ## Simple pairings from labelled regular graphs -/

lemma regs_mul_le (N k : ℕ) :
    (regs N k).card * k.factorial ^ N ≤ (cls N k 0 0).card := by
  have en : ∀ (G : regs N k) (v : Fin N), Nonempty (Fin k ≃ {w // G.1.Adj v w}) := by
    intro G v
    refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
    rw [Fintype.card_subtype]
    exact (mem_filter.1 G.2).2 v
  let ε : ∀ (G : regs N k) (v : Fin N), Fin k ≃ {w // G.1.Adj v w} := fun G v =>
    Classical.choice (en G v)
  let f : regs N k × (Fin N → Perm (Fin k)) → HE N k → HE N k := fun p h =>
    let w := ε p.1 h.1 (p.2 h.1 h.2)
    (w.1, (p.2 w.1).symm ((ε p.1 w.1).symm ⟨h.1, w.2.symm⟩))
  have fst : ∀ p h, (f p h).1 = (ε p.1 h.1 (p.2 h.1 h.2)).1 := fun p h => rfl
  have inv : ∀ p, Function.Involutive (f p) := by
    rintro p ⟨v, i⟩
    have key : ∀ (w : Fin N) (hw : p.1.1.Adj v w),
        (⟨(ε p.1 w (p.2 w ((p.2 w).symm ((ε p.1 w).symm ⟨v, hw.symm⟩)))).1,
          (p.2 (ε p.1 w (p.2 w ((p.2 w).symm ((ε p.1 w).symm ⟨v, hw.symm⟩)))).1).symm
            ((ε p.1 (ε p.1 w (p.2 w ((p.2 w).symm ((ε p.1 w).symm ⟨v, hw.symm⟩)))).1).symm
              ⟨w, (ε p.1 w (p.2 w ((p.2 w).symm ((ε p.1 w).symm ⟨v, hw.symm⟩)))).2.symm⟩)⟩ :
                HE N k)
          = (v, (p.2 v).symm ((ε p.1 v).symm ⟨w, hw⟩)) := by
      intro w hw
      have e : ε p.1 w (p.2 w ((p.2 w).symm ((ε p.1 w).symm ⟨v, hw.symm⟩))) = ⟨v, hw.symm⟩ := by
        simp
      have gen : ∀ (z : {z // p.1.1.Adj w z}), z = ⟨v, hw.symm⟩ →
          (⟨z.1, (p.2 z.1).symm ((ε p.1 z.1).symm ⟨w, z.2.symm⟩)⟩ : HE N k)
            = (v, (p.2 v).symm ((ε p.1 v).symm ⟨w, hw⟩)) := by
        rintro z rfl; rfl
      exact gen _ e
    have h := key _ (ε p.1 v (p.2 v i)).2
    refine h.trans ?_
    simp
  let F : regs N k × (Fin N → Perm (Fin k)) → Perm (HE N k) := fun p => (inv p).toPerm (f p)
  have Fapp : ∀ p h, F p h = f p h := fun p h => rfl
  have mem : ∀ p, F p ∈ cls N k 0 0 := by
    intro p
    have ne : ∀ h : HE N k, (F p h).1 ≠ h.1 := by
      intro h
      rw [Fapp, fst]
      exact (ε p.1 h.1 (p.2 h.1 h.2)).2.ne'
    refine mem_filter.2 ⟨mem_mOn.2 ⟨inv p, fun v => ?_⟩, ?_, ?_⟩
    · exact iff_of_true (fun e => ne v (by rw [e])) (mem_univ _)
    · rw [Nat.mul_zero, card_eq_zero, lps, filter_eq_empty_iff]
      exact fun h _ => ne h
    · rw [Nat.mul_zero, card_eq_zero, dts, filter_eq_empty_iff]
      rintro ⟨⟨v, i⟩, ⟨v', j⟩⟩ - ⟨h1, h2, h3, -⟩
      dsimp only at h1 h2 h3
      subst h2
      rw [Fapp, Fapp, fst, fst] at h3
      have := (p.2 v).injective ((ε p.1 v).injective (Subtype.ext h3))
      exact h1 (by rw [show i = j from this])
  have adj : ∀ p u w, p.1.1.Adj u w ↔ ∃ i, (F p (u, i)).1 = w := by
    intro p u w
    constructor
    · intro h
      refine ⟨(p.2 u).symm ((ε p.1 u).symm ⟨w, h⟩), ?_⟩
      rw [Fapp, fst]
      simp
    · rintro ⟨i, rfl⟩
      rw [Fapp, fst]
      exact (ε p.1 u (p.2 u i)).2
  have inj : Function.Injective fun p => (⟨F p, mem p⟩ : cls N k 0 0) := by
    rintro ⟨G, π⟩ ⟨G', π'⟩ h
    have h : F (G, π) = F (G', π') := congrArg Subtype.val h
    have hG : G = G' := by
      refine Subtype.ext ?_
      ext u w
      rw [adj (G, π), adj (G', π'), h]
    subst hG
    have : π = π' := by
      funext v
      refine Equiv.ext fun i => ?_
      have h1 := congrArg (fun σ : Perm (HE N k) => (σ (v, i)).1) h
      simp only [Fapp, fst] at h1
      exact (ε G v).injective (Subtype.ext h1)
    rw [this]
  have := Fintype.card_le_of_injective _ inj
  simpa [Fintype.card_perm] using this

/-! ## The two ratios, in real form -/

lemma loop_ratio {N k l m : ℕ} (hN : 0 < N) (hk : 1 ≤ k) {ρ : ℝ}
    (hρ : ((3 * (2 * l + 4 * m) + 4 + 2 * ((k + 1) * k) + k : ℕ) : ℝ) ≤ ρ) :
    ((cls N k l m).card : ℝ) * (((k : ℝ) - 1) / 2 * (1 - ρ / (N * k : ℕ)))
      ≤ ((l : ℝ) + 1) * (cls N k (l + 1) m).card := by
  have h := loop_step (N := N) (l := l) (m := m) hk
  rw [card_E1] at h
  set c : ℝ := ((cls N k l m).card : ℝ) with hc
  set c' : ℝ := ((cls N k (l + 1) m).card : ℝ)
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  set R : ℝ := ((3 * (2 * l + 4 * m) + 4 + 2 * ((k + 1) * k) + k : ℕ) : ℝ) with hR
  set M : ℝ := ((N * k : ℕ) : ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast Nat.mul_pos hN hk
  have h' : c * (M ^ 2 * ((k : ℝ) - 1)) ≤ c' * (2 * ((l : ℝ) + 1)) * M ^ 2 +
      c * (M * ((k : ℝ) - 1) * R) := by
    have t := (Nat.cast_le (α := ℝ)).2 h
    push_cast [Nat.cast_sub hk] at t
    rw [hc, hM, hR]
    push_cast
    refine le_trans (le_of_eq ?_) (t.trans (le_of_eq ?_)) <;> ring
  have k1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have mono : c * (M * ((k : ℝ) - 1) * R) ≤ c * (M * ((k : ℝ) - 1) * ρ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (mul_nonneg M0.le k1)) c0
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * M ^ 2 by positivity)
  have e : c * (((k : ℝ) - 1) / 2 * (1 - ρ / M)) * (2 * M ^ 2)
      = c * (M ^ 2 * ((k : ℝ) - 1)) - c * (M * ((k : ℝ) - 1) * ρ) := by
    field_simp
  rw [e]
  nlinarith

lemma dbl_ratio {N k l m : ℕ} (hN : 0 < N) (hk : 1 ≤ k) {ρ : ℝ}
    (hρ : ((4 * (2 * l + 4 * m) + 3 * k ^ 2 + 4 * k : ℕ) : ℝ) ≤ ρ) :
    ((cls N k l m).card : ℝ) * ((((k : ℝ) - 1) / 2) ^ 2 * (1 - ρ / (N * k : ℕ)))
      ≤ ((m : ℝ) + 1) * (cls N k l (m + 1)).card := by
  have h := dbl_step (N := N) (k := k) (l := l) (m := m)
  rw [card_E1] at h
  set c : ℝ := ((cls N k l m).card : ℝ) with hc
  set c' : ℝ := ((cls N k l (m + 1)).card : ℝ)
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  set R : ℝ := ((4 * (2 * l + 4 * m) + 3 * k ^ 2 + 4 * k : ℕ) : ℝ) with hR
  set M : ℝ := ((N * k : ℕ) : ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast Nat.mul_pos hN hk
  have h' : c * (M ^ 2 * ((k : ℝ) - 1) ^ 2) ≤ c' * (4 * ((m : ℝ) + 1)) * M ^ 2 +
      c * (M * ((k : ℝ) - 1) ^ 2 * R) := by
    have t := (Nat.cast_le (α := ℝ)).2 h
    push_cast [Nat.cast_sub hk] at t
    rw [hc, hM, hR]
    push_cast
    refine le_trans (le_of_eq ?_) (t.trans (le_of_eq ?_)) <;> ring
  have mono : c * (M * ((k : ℝ) - 1) ^ 2 * R) ≤ c * (M * ((k : ℝ) - 1) ^ 2 * ρ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ
      (mul_nonneg M0.le (sq_nonneg _))) c0
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 4 * M ^ 2 by positivity)
  have e : c * ((((k : ℝ) - 1) / 2) ^ 2 * (1 - ρ / M)) * (4 * M ^ 2)
      = c * (M ^ 2 * ((k : ℝ) - 1) ^ 2) - c * (M * ((k : ℝ) - 1) ^ 2 * ρ) := by
    field_simp; ring
  rw [e]
  nlinarith

/-! ## Summing the ratios -/

lemma ratio_chain (c : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) (L : ℕ)
    (h : ∀ l < L, c l * a ≤ ((l : ℝ) + 1) * c (l + 1)) :
    ∀ l ≤ L, c 0 * (a ^ l / l.factorial) ≤ c l := by
  intro l
  induction l with
  | zero => intro _; simp
  | succ l ih =>
    intro hl
    have h1 := ih (by omega)
    have h2 := h l (by omega)
    have l0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    have e : c 0 * (a ^ (l + 1) / (l + 1).factorial)
        = (c 0 * (a ^ l / l.factorial)) * a / ((l : ℝ) + 1) := by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      have : (l.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e, div_le_iff₀ l0, mul_comm (c (l + 1))]
    exact (mul_le_mul_of_nonneg_right h1 ha).trans h2

lemma double_sum (C : ℕ → ℕ → ℝ) (a b Z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (L : ℕ)
    (h1 : ∀ l < L, C l 0 * a ≤ ((l : ℝ) + 1) * C (l + 1) 0)
    (h2 : ∀ l ≤ L, ∀ m < L, C l m * b ≤ ((m : ℝ) + 1) * C l (m + 1))
    (hZ : ∑ l ∈ range (L + 1), ∑ m ∈ range (L + 1), C l m ≤ Z) :
    C 0 0 * (∑ l ∈ range (L + 1), a ^ l / l.factorial) *
      (∑ m ∈ range (L + 1), b ^ m / m.factorial) ≤ Z := by
  refine le_trans ?_ hZ
  rw [mul_assoc, sum_mul_sum, mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hl' : l ≤ L := by have := mem_range.1 hl; omega
  have hm' : m ≤ L := by have := mem_range.1 hm; omega
  have x := ratio_chain (fun l => C l 0) a ha L h1 l hl'
  have y := ratio_chain (fun m => C l m) b hb L (h2 l hl') m hm'
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right x (div_nonneg (pow_nonneg hb _) (Nat.cast_nonneg _))).trans y

lemma exp_partial {μ : ℝ} (hμ : 0 ≤ μ) (L T : ℕ) (h : 2 * μ + T ≤ L) :
    Real.exp μ * (1 - (1 / 2) ^ T) ≤ ∑ i ∈ range (L + 1), μ ^ i / i.factorial := by
  have ex : ∀ x : ℝ, Real.exp x = ∑' i, x ^ i / i.factorial := fun x => by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have s1 := Real.summable_pow_div_factorial μ
  have s2 := Real.summable_pow_div_factorial (2 * μ)
  have split := s1.sum_add_tsum_nat_add (L + 1)
  rw [← ex] at split
  have tail : ∑' i, μ ^ (i + (L + 1)) / ((i + (L + 1)).factorial : ℝ)
      ≤ (1 / 2) ^ (L + 1) * Real.exp (2 * μ) := by
    have t : ∀ i, μ ^ (i + (L + 1)) / ((i + (L + 1)).factorial : ℝ)
        ≤ (1 / 2) ^ (L + 1) * ((2 * μ) ^ (i + (L + 1)) / ((i + (L + 1)).factorial : ℝ)) := by
      intro i
      have e : (2 * μ) ^ (i + (L + 1)) = 2 ^ i * 2 ^ (L + 1) * μ ^ (i + (L + 1)) := by
        rw [mul_pow, ← pow_add]
      have e2 : (1 / 2 : ℝ) ^ (L + 1) * ((2 * μ) ^ (i + (L + 1)) / ((i + (L + 1)).factorial : ℝ))
          = 2 ^ i * (μ ^ (i + (L + 1)) / ((i + (L + 1)).factorial : ℝ)) := by
        rw [e, div_pow, one_pow]; field_simp
      rw [e2]
      exact le_mul_of_one_le_left (div_nonneg (pow_nonneg hμ _) (Nat.cast_nonneg _))
        (one_le_pow₀ one_le_two)
    have s3 := (summable_nat_add_iff (L + 1)).2 s2
    have s4 := (summable_nat_add_iff (L + 1)).2 s1
    refine (Summable.tsum_le_tsum t s4 (s3.mul_left _)).trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [ex (2 * μ), ← s2.sum_add_tsum_nat_add (L + 1)]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
      div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
  have small : (1 / 2 : ℝ) ^ (L + 1) * Real.exp μ ≤ (1 / 2) ^ T := by
    have h1 : Real.exp μ ≤ (2 : ℝ) ^ (2 * μ) := by
      rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
      have := Real.log_two_gt_d9
      nlinarith
    have h2 : (2 : ℝ) ^ (2 * μ) ≤ (2 : ℝ) ^ ((L : ℝ) - T) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h3 : (2 : ℝ) ^ ((L : ℝ) - T) = 2 ^ L / 2 ^ T := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
    have h4 := (h1.trans h2).trans_eq h3
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    have : (1 / 2 : ℝ) ^ (L + 1) * (2 ^ L / 2 ^ T) = (1 / 2) ^ T * (1 / 2) := by
      rw [div_pow, div_pow, one_pow, one_pow, pow_succ 2 L]; field_simp
    rw [this]
    have : (0 : ℝ) ≤ (1 / 2) ^ T := by positivity
    linarith
  have : (1 / 2 : ℝ) ^ (L + 1) * Real.exp (2 * μ) ≤ Real.exp μ * (1 / 2) ^ T := by
    have e : Real.exp (2 * μ) = Real.exp μ * Real.exp μ := by rw [two_mul, Real.exp_add]
    rw [e, mul_left_comm]
    exact mul_le_mul_of_nonneg_left small (Real.exp_pos _).le
  nlinarith

lemma sum_cls_le (N k L : ℕ) :
    ∑ l ∈ range (L + 1), ∑ m ∈ range (L + 1), (cls N k l m).card ≤ (Om N k).card := by
  rw [← sum_product' (range (L + 1)) (range (L + 1)) fun l m => (cls N k l m).card,
    ← card_biUnion]
  · refine card_le_card fun σ hσ => ?_
    obtain ⟨z, -, hz⟩ := mem_biUnion.1 hσ
    exact (mem_filter.1 hz).1
  · rintro ⟨l, m⟩ - ⟨l', m'⟩ - hne
    refine disjoint_left.2 fun σ h h' => hne ?_
    obtain ⟨-, a, b⟩ := mem_filter.1 h
    obtain ⟨-, a', b'⟩ := mem_filter.1 h'
    dsimp only at a b a' b'
    exact Prod.ext (show l = l' by omega) (show m = m' by omega)

/-! ## The bound -/

def Asc (n : ℕ) : ℝ := ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200)

lemma tendsto_Asc : Tendsto Asc atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id))

lemma Asc_pow (n : ℕ) : Asc n ^ 200 = ((2 * n : ℕ) : ℝ) := by
  unfold Asc
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- **Sparse upper bound** for the number of labelled regular graphs, with no hypothesis. -/
theorem card_regs_le_sparse {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ 2 * bsize n →
      ((regs (2 * n) k).card : ℝ) ≤ (1 + τ) *
        (((2 * n * k - 1).doubleFactorial : ℝ) / (k.factorial : ℝ) ^ (2 * n) *
          Real.exp (-(((k : ℝ) ^ 2 - 1) / 4))) := by
  set δ : ℝ := Real.log (1 + τ) / 2 with hδ
  have δ0 : 0 < δ := by
    have := Real.log_pos (show 1 < 1 + τ by linarith)
    positivity
  have e1 : Real.exp (-δ / 2) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - Real.exp (-δ / 2) by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set q : ℝ := (1 / 2) ^ T with hq
  have q0 : 0 ≤ q := by positivity
  set K : ℝ := 228 + 24 * T with hK
  have K0 : 0 < K := by positivity
  have ev : ∀ᶠ n in atTop, K / Asc n ≤ min δ 1 :=
    (tendsto_Asc.const_div_atTop K).eventually_le_const (lt_min δ0 one_pos)
  filter_upwards [ev, tendsto_Asc.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with n hn hA hn1 k hk1 hk2
  set A := Asc n with hAdef
  have A0 : 0 < A := by linarith
  set N := 2 * n with hNdef
  have N0 : 0 < N := by omega
  have kA : (k : ℝ) ≤ 2 * A := by
    have h1 : (bsize n : ℝ) ≤ A := Nat.floor_le A0.le
    have h2 : (k : ℝ) ≤ 2 * (bsize n : ℝ) := by exact_mod_cast hk2
    linarith
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set L : ℕ := 2 * k ^ 2 + T with hL
  set ρ : ℝ := 24 * (L : ℝ) + 3 * (k : ℝ) ^ 2 + 4 * k + 4 with hρ
  set M : ℝ := ((N * k : ℕ) : ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast Nat.mul_pos N0 hk1
  have NM : (N : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast Nat.le_mul_of_pos_right N hk1
  have ρ0 : 0 ≤ ρ := by positivity
  have k2 : (k : ℝ) ^ 2 ≤ 4 * A ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ k) kA 2
    nlinarith
  have A2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have ρA : ρ ≤ K * A ^ 2 := by
    have eL : (L : ℝ) = 2 * (k : ℝ) ^ 2 + T := by rw [hL]; push_cast; ring
    have h1 : 4 * (k : ℝ) ≤ 8 * A ^ 2 := by
      have : A ≤ A ^ 2 := le_self_pow₀ hA (by norm_num)
      linarith
    have h2 : (24 * (T : ℝ) + 4) ≤ (24 * T + 4) * A ^ 2 :=
      le_mul_of_one_le_right (by positivity) A2
    rw [hρ, eL, hK]
    nlinarith
  have main : K * A ^ 4 / M ≤ K / A := by
    have h1 : A ^ 5 ≤ M := by
      refine le_trans ?_ NM
      rw [← Asc_pow n]
      exact pow_le_pow_right₀ hA (by norm_num)
    rw [div_le_div_iff₀ M0 A0, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left h1 K0.le
  set ε : ℝ := ρ / M with hε
  have ε0 : 0 ≤ ε := div_nonneg ρ0 M0.le
  have εle : A ^ 2 * ε ≤ min δ 1 := by
    refine le_trans ?_ (main.trans hn)
    rw [hε, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ M0.le
    have := mul_le_mul_of_nonneg_left ρA (sq_nonneg A)
    nlinarith
  have ε1 : ε ≤ 1 := by
    have := le_mul_of_one_le_left ε0 A2
    exact this.trans (εle.trans (min_le_right _ _))
  set lam : ℝ := ((k : ℝ) - 1) / 2 with hlam
  have lam0 : 0 ≤ lam := by rw [hlam]; linarith
  set a : ℝ := lam * (1 - ε) with ha
  set b : ℝ := lam ^ 2 * (1 - ε) with hb
  have a0 : 0 ≤ a := mul_nonneg lam0 (by linarith)
  have b0 : 0 ≤ b := mul_nonneg (sq_nonneg _) (by linarith)
  have lamk : lam ≤ (k : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ k1 (by norm_num)
    rw [hlam]; linarith
  have lam2k : lam ^ 2 ≤ (k : ℝ) ^ 2 := by
    refine pow_le_pow_left₀ lam0 ?_ 2
    rw [hlam]; linarith
  have aL : 2 * a + T ≤ L := by
    have : a ≤ lam := mul_le_of_le_one_right lam0 (by linarith)
    have eL : (L : ℝ) = 2 * (k : ℝ) ^ 2 + T := by rw [hL]; push_cast; ring
    rw [eL]; linarith
  have bL : 2 * b + T ≤ L := by
    have : b ≤ lam ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith)
    have eL : (L : ℝ) = 2 * (k : ℝ) ^ 2 + T := by rw [hL]; push_cast; ring
    rw [eL]; linarith
  have bound : ∀ l ≤ L, ∀ m ≤ L,
      ((3 * (2 * l + 4 * m) + 4 + 2 * ((k + 1) * k) + k : ℕ) : ℝ) ≤ ρ ∧
      ((4 * (2 * l + 4 * m) + 3 * k ^ 2 + 4 * k : ℕ) : ℝ) ≤ ρ := by
    intro l hl m hm
    have hl' : (l : ℝ) ≤ L := by exact_mod_cast hl
    have hm' : (m : ℝ) ≤ L := by exact_mod_cast hm
    have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have kk : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
    constructor <;> · rw [hρ]; push_cast; linarith only [hl', hm', L0, kk, k1]
  have S := double_sum (fun l m => ((cls N k l m).card : ℝ)) a b ((Om N k).card : ℝ) a0 b0 L
    (fun l hl => loop_ratio N0 hk1 (bound l hl.le 0 (Nat.zero_le _)).1)
    (fun l hl m hm => dbl_ratio N0 hk1 (bound l hl m hm.le).2)
    (by exact_mod_cast sum_cls_le N k L)
  have Ta := exp_partial a0 L T aL
  have Tb := exp_partial b0 L T bL
  have q1 : Real.exp (-δ / 2) ≤ 1 - q := by linarith
  have q2 : 0 ≤ 1 - q := le_trans (Real.exp_pos _).le q1
  set c : ℝ := ((cls N k 0 0).card : ℝ) with hc
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have S' : c * (Real.exp a * (1 - q)) * (Real.exp b * (1 - q)) ≤ (Om N k).card := by
    refine le_trans ?_ S
    exact mul_le_mul (mul_le_mul_of_nonneg_left Ta c0) Tb
      (mul_nonneg (Real.exp_pos _).le q2)
      (mul_nonneg c0 (sum_nonneg fun i _ => div_nonneg (pow_nonneg a0 _) (Nat.cast_nonneg _)))
  set Λ : ℝ := ((k : ℝ) ^ 2 - 1) / 4 with hΛ
  have sumlam : lam + lam ^ 2 = Λ := by rw [hlam, hΛ]; ring
  have expo : Λ - δ ≤ a + b := by
    have e : a + b = Λ - Λ * ε := by rw [ha, hb, ← sumlam]; ring
    have : Λ * ε ≤ A ^ 2 * ε := by
      refine mul_le_mul_of_nonneg_right ?_ ε0
      rw [hΛ]; linarith
    have := this.trans (εle.trans (min_le_left _ _))
    linarith
  have low : Real.exp (Λ - 2 * δ) ≤ Real.exp a * (1 - q) * (Real.exp b * (1 - q)) := by
    have e : Real.exp (Λ - 2 * δ)
        = Real.exp (Λ - δ) * (Real.exp (-δ / 2) * Real.exp (-δ / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp a * (1 - q) * (Real.exp b * (1 - q))
        = Real.exp (a + b) * ((1 - q) * (1 - q)) := by rw [Real.exp_add]; ring
    rw [e, e2]
    exact mul_le_mul (Real.exp_le_exp.2 expo) (mul_le_mul q1 q1 (Real.exp_pos _).le q2)
      (by positivity) (Real.exp_pos _).le
  have c1 : c * Real.exp (Λ - 2 * δ) ≤ (Om N k).card := by
    refine le_trans (mul_le_mul_of_nonneg_left low c0) ?_
    rw [← mul_assoc]; exact S'
  have c2 : c ≤ (1 + τ) * (Om N k).card * Real.exp (-Λ) := by
    have e2 : Real.exp (2 * δ) = 1 + τ := by
      rw [hδ, show 2 * (Real.log (1 + τ) / 2) = Real.log (1 + τ) by ring,
        Real.exp_log (by linarith)]
    have e : (1 + τ) * ((Om N k).card : ℝ) * Real.exp (-Λ)
        = (Om N k).card / Real.exp (Λ - 2 * δ) := by
      rw [← e2, Real.exp_sub, Real.exp_neg]
      field_simp
    rw [e, le_div_iff₀ (Real.exp_pos _)]
    exact c1
  have cOm : (Om N k).card = (N * k - 1).doubleFactorial := by
    have h : (univ : Finset (HE N k)).card = N * k := by simp
    rw [Om, card_mOn, h, if_pos]
    rw [hNdef, mul_assoc]; exact even_two_mul _
  have f0 : (0 : ℝ) < (k.factorial : ℝ) ^ N := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have r : ((regs N k).card : ℝ) * (k.factorial : ℝ) ^ N ≤ c := by
    rw [hc]; exact_mod_cast regs_mul_le N k
  have := r.trans c2
  rw [← le_div_iff₀ f0, cOm] at this
  refine this.trans_eq ?_
  ring

end

end OneFactorizations.SparseUpper
