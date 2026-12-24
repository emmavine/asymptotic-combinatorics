module

public import TwoFactorizations.ComparisonCycle

/-!
# The comparison of the Taylor polynomials

Adapted from `Sequential/Templates.lean` of the library `OneFactorizations`. The two main terms of the colour computation
agree with the expansion of the inclusion probabilities; the other copies have a cycle with repeated colours.
-/

@[expose] public section

namespace TwoFactorizations.Cmp

open Finset Filter
open OneFactorizations (regs Emu Word)
open OneFactorizations.Sequential (inj Cyc cedge letters word incl word_surj word_letters_le Del Dpairs
  card_Dpairs Del_nonneg Del_antitone Del_le_pow main_terms Emu_inj npat sum_inv_sq rot_val)
open scoped Classical Topology

noncomputable section

/-- The comparison of the two averages of the Taylor polynomial. -/
def TaylorComparison : Prop :=
  ∀ L : ℕ, ∃ (U : Finset Word) (C : ℝ), (∀ w ∈ U, Admissible w) ∧ 0 ≤ C ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ T ∈ facts (2 * n + 1) n,
      ∑ j ∈ Ioc (bsize n) n,
          (avgSub j T (Ptaylor L n j) - Emu (2 * n + 1) (2 * j) (Ptaylor L n j)) ≤
        ε + C / bsize n * ∑ w ∈ U, Xw w T

/-! ## The two main terms -/

/-- The two main terms of the colour computation agree with the expansion of `InclusionExpansion`. -/
lemma main_terms_two {n j e : ℕ} [NeZero n] (he : 1 ≤ e) (hje : 2 * e + 4 ≤ j) (hjn : j ≤ n) {D ι : ℝ}
    (hD : 0 ≤ D) (hι : 0 ≤ ι) (hDι : D + 2 * ι = (e : ℝ) * (e - 1)) :
    |Del n j e + (ι + D) / (((2 * n + 1 : ℕ) : ℝ) - 2) * (Del n j (e - 1) - Del n j e) -
        ((j : ℝ) / n) ^ e * (1 - ι * (1 / (2 * j) - 1 / (2 * n)))| ≤
      35 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * ((j : ℝ) / n) ^ e := by
  have hjr : (6 : ℝ) ≤ j := by exact_mod_cast (by omega : 6 ≤ j)
  have hj0 : (0 : ℝ) < j := by linarith
  have hnr : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hn0 : (0 : ℝ) < n := by linarith
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he
  set D' : ℝ := ι / 2 + D / 2 with hD'
  have hD0 : 0 ≤ D' := by positivity
  have hDe : D' ≤ (e : ℝ) ^ 2 := by nlinarith
  have hc : D' + ι / 2 = (e.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two, hD']; linarith
  have h1 := main_terms he hje hjn hD0 hDe hc
  set p : ℝ := (j : ℝ) / n with hp
  have hp0 : 0 < p := by positivity
  set Q : ℝ := Del n j (e - 1) - Del n j e with hQ
  have hQ0 : 0 ≤ Q := sub_nonneg.2 (Del_antitone hjn (Nat.sub_le _ _))
  have hQp : Q ≤ p ^ e * (n / j) := by
    have a1 := Del_le_pow (d := n) hjn (by omega) (e - 1) (by omega)
    have a2 := Del_nonneg n j e
    have a3 : p ^ (e - 1) = p ^ e * (n / j) := by
      have : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
      rw [this, hp]; field_simp
    rw [← a3]; linarith
  have hN : ((2 * n + 1 : ℕ) : ℝ) - 2 = 2 * n - 1 := by push_cast; ring
  have b1 : (0 : ℝ) < 2 * n - 1 := by linarith
  have b2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have e1 : (ι + D) / (2 * (n : ℝ) - 1) = D' / ((n : ℝ) - 2) - D' * (3 / ((2 * n - 1) * ((n : ℝ) - 2))) := by
    rw [hD']; field_simp; ring
  have h2 : D' * (3 / ((2 * (n : ℝ) - 1) * ((n : ℝ) - 2))) * Q ≤ 6 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * p ^ e := by
    have c1 : 3 / ((2 * (n : ℝ) - 1) * ((n : ℝ) - 2)) ≤ 6 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have c2 : D' * (3 / ((2 * (n : ℝ) - 1) * ((n : ℝ) - 2))) ≤ (e : ℝ) ^ 6 * (6 / (n : ℝ) ^ 2) :=
      mul_le_mul (hDe.trans (pow_le_pow_right₀ her (by norm_num))) c1 (by positivity) (by positivity)
    refine (mul_le_mul c2 hQp hQ0 (by positivity)).trans ?_
    have e2 : (e : ℝ) ^ 6 * (6 / (n : ℝ) ^ 2) * (p ^ e * (n / j)) = 6 * (e : ℝ) ^ 6 / (n * j) * p ^ e := by
      field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  have h3 : 0 ≤ D' * (3 / ((2 * (n : ℝ) - 1) * ((n : ℝ) - 2))) * Q := by positivity
  have e3 : ι * (1 / (2 * (j : ℝ)) - 1 / (2 * n)) = ι / 2 * (1 / j - 1 / n) := by field_simp
  have e4 : 35 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * p ^ e
      = 29 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * p ^ e + 6 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * p ^ e := by ring
  rw [hN, e1, e3, e4, sub_mul]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

/-! ## One graph of the family -/

variable {v : ℕ} (F : SimpleGraph (Fin v))

/-- The admissible words attached to the patterns of the cycle `γ`. -/
def Uw (γ : Cyc F) : Finset Word :=
  ((range (F.edgeFinset.card - 1)).biUnion fun ν =>
    (univ : Finset (F.edgeFinset → Fin ν)).image (word γ)).filter Admissible

lemma two_le_edges (γ : Cyc F) : 2 ≤ F.edgeFinset.card := by
  have hm := γ.hm
  have h0 : 0 < γ.m := by omega
  have h1' : 1 < γ.m := by omega
  have : cedge γ ⟨0, h0⟩ ≠ cedge γ ⟨1, h1'⟩ := by
    intro h'
    have h'' := congrArg Subtype.val h'
    have r0 : finRotate γ.m ⟨0, h0⟩ = ⟨1, h1'⟩ := Fin.ext (by rw [rot_val]; exact Nat.mod_eq_of_lt h1')
    have r1 : finRotate γ.m ⟨1, h1'⟩ = ⟨2, by omega⟩ :=
      Fin.ext (by rw [rot_val]; exact Nat.mod_eq_of_lt (by omega : 2 < γ.m))
    simp only [cedge, r0, r1] at h''
    rcases Sym2.eq_iff.1 h'' with ⟨k, -⟩ | ⟨k, -⟩
    · exact absurd (Fin.mk.inj (γ.γ.injective k)) (by omega)
    · exact absurd (Fin.mk.inj (γ.γ.injective k)) (by omega)
  have := Fintype.one_lt_card_iff.2 ⟨_, _, this⟩
  rw [Fintype.card_coe] at this
  omega

/-- The constant of the bracket. -/
def Pw (γ : Cyc F) : ℝ := 2 ^ (v * v) * (npat F * (4 * 2 ^ γ.m))

set_option maxHeartbeats 1000000 in
/-- The copies with repeated colours. -/
lemma bracket_bound (γ : Cyc F) {n j : ℕ} [NeZero n] (Φ : Fac (2 * n + 1) n)
    (hjm : F.edgeFinset.card + 2 * γ.m + 4 ≤ j) (hjd : j ≤ n) :
    |∑ φ : Fin v ↪ Fin (2 * n + 1), brk Φ F j φ| ≤ (1 + (F.edgeFinset.card : ℝ) ^ 2) *
      (((2 * n + 1 : ℕ) : ℝ) ^ (Nat.card F.ConnectedComponent - 1) * (j : ℝ) ^ (F.edgeFinset.card - 2) *
        (Pw F γ * (1 + ∑ w ∈ Uw F γ, Xw w Φ.T))) := by
  have hn0 : 0 < n := by omega
  set e := F.edgeFinset.card with he
  set χ := Nat.card F.ConnectedComponent with hχ
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hNdef
  set p : ℝ := (j : ℝ) / n with hp
  set kw : ℝ := 4 * 2 ^ γ.m with hkw
  have hkw1 : 1 ≤ kw := by
    have : (1 : ℝ) ≤ 2 ^ γ.m := one_le_pow₀ (by norm_num)
    linarith
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hj0 : (0 : ℝ) < j := by linarith
  have hd0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hN0 : (0 : ℝ) < N := by positivity
  have hp0 : 0 < p := div_pos hj0 hd0
  set SX : ℝ := ∑ w ∈ Uw F γ, Xw w Φ.T with hSX
  have hSX0 : 0 ≤ SX := sum_nonneg fun w _ => Xw_nonneg _ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h5 : ∑ φ : Fin v ↪ Fin (2 * n + 1), |brk Φ F j φ| ≤ (1 + (e : ℝ) ^ 2) *
      ∑ ν ∈ range (e - 1),
        ((univ.filter fun φ : Fin v ↪ Fin (2 * n + 1) => (used Φ F φ).card = ν).card : ℝ) * p ^ ν := by
    rw [mul_sum]
    have e1 : ∀ ν, (1 + (e : ℝ) ^ 2) *
        (((univ.filter fun φ : Fin v ↪ Fin (2 * n + 1) => (used Φ F φ).card = ν).card : ℝ) * p ^ ν)
        = ∑ φ : Fin v ↪ Fin (2 * n + 1), if (used Φ F φ).card = ν then (1 + (e : ℝ) ^ 2) * p ^ ν else 0 := by
      intro ν
      rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    simp only [e1]
    rw [sum_comm]
    refine sum_le_sum fun φ _ => ?_
    rw [sum_ite_eq (range (e - 1))]
    refine (abs_brk_le Φ F hjd φ).trans ?_
    rw [← he]
    by_cases h : (used Φ F φ).card + 2 ≤ e
    · rw [if_pos h, if_pos (mem_range.2 (by omega))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Del_le_pow hjd hn0 _ ?_
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    · rw [if_neg h, if_neg (fun h' => h (by rw [mem_range] at h'; omega))]
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h6 : ∀ ν ∈ range (e - 1),
      ((univ.filter fun φ : Fin v ↪ Fin (2 * n + 1) => (used Φ F φ).card = ν).card : ℝ) * p ^ ν ≤
        N ^ (χ - 1) * (j : ℝ) ^ (e - 2) * 2 ^ (v * v) *
          ((Fintype.card (F.edgeFinset → Fin ν) : ℝ) * (kw + SX)) := by
    intro ν hν
    rw [mem_range] at hν
    have h7 := card_used_le (ν := ν) γ Φ
    rw [← hχ, ← hNdef] at h7
    have h8 : ∑ π : F.edgeFinset → Fin ν, Xw (word γ π) Φ.T
        ≤ (Fintype.card (F.edgeFinset → Fin ν) : ℝ) * (kw + SX) := by
      have h9 : ∀ π ∈ (univ : Finset (F.edgeFinset → Fin ν)), Xw (word γ π) Φ.T ≤ kw + SX := by
        intro π _
        by_cases ha : Admissible (word γ π)
        · have : Xw (word γ π) Φ.T ≤ SX := by
            refine single_le_sum (f := fun w => Xw w Φ.T) (fun w _ => Xw_nonneg _ _) ?_
            refine mem_filter.2 ⟨mem_biUnion.2 ⟨ν, mem_range.2 (by rw [← he]; omega),
              mem_image_of_mem _ (mem_univ π)⟩, ha⟩
          linarith
        · have h10 : Xw (word γ π) Φ.T ≤ kw := Xw_le_const Φ.partl (word γ π) rfl γ.hm (word_surj γ π) ha
            (word_letters_le γ π) (by change 2 * γ.m + 1 ≤ n; omega)
          linarith
      refine (sum_le_card_nsmul _ _ _ h9).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, card_univ]
    have h10 : (n : ℝ) ^ ν * p ^ ν = (j : ℝ) ^ ν := by
      rw [← mul_pow, hp, mul_div_cancel₀ _ hd0.ne']
    have h11 : (j : ℝ) ^ ν ≤ (j : ℝ) ^ (e - 2) := pow_le_pow_right₀ hjr (by omega)
    have hks : 0 ≤ kw + SX := by linarith
    refine (mul_le_mul_of_nonneg_right (h7.trans (mul_le_mul_of_nonneg_left h8 (by positivity)))
      (pow_nonneg hp0.le ν)).trans ?_
    have e1 : (n : ℝ) ^ ν * N ^ (χ - 1) * 2 ^ (v * v) *
        ((Fintype.card (F.edgeFinset → Fin ν) : ℝ) * (kw + SX)) * p ^ ν = N ^ (χ - 1) * (j : ℝ) ^ ν * 2 ^ (v * v) *
          ((Fintype.card (F.edgeFinset → Fin ν) : ℝ) * (kw + SX)) := by
      rw [← h10]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h11 (by positivity)) (by positivity)) (by positivity)
  refine (sum_le_sum h6).trans ?_
  rw [← mul_sum, ← sum_mul]
  have e1 : ∑ ν ∈ range (e - 1), (Fintype.card (F.edgeFinset → Fin ν) : ℝ) = (npat F : ℝ) := by
    unfold npat; rw [Nat.cast_sum]
  rw [e1]
  unfold Pw
  have hnp : (0 : ℝ) ≤ npat F := Nat.cast_nonneg _
  have h12 : kw + SX ≤ kw * (1 + SX) := by nlinarith
  rw [← hkw]
  have e2 : N ^ (χ - 1) * (j : ℝ) ^ (e - 2) * (2 ^ (v * v) * (npat F * kw) * (1 + SX))
      = N ^ (χ - 1) * (j : ℝ) ^ (e - 2) * 2 ^ (v * v) * (npat F * (kw * (1 + SX))) := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 hnp) (by positivity)

set_option maxHeartbeats 1000000 in
lemma per_graph (γ : Cyc F) (hF : v + 1 ≤ F.edgeFinset.card + Nat.card F.ConnectedComponent)
    (inc : InclusionExpansion) {C0 : ℝ} (hC0 : 0 ≤ C0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ T ∈ facts (2 * n + 1) n, ∀ c : ℝ,
        |c| * ((2 * n + 1 : ℕ) : ℝ) ^ Nat.card F.ConnectedComponent *
          ((2 * j : ℕ) : ℝ) ^ F.edgeFinset.card ≤ C0 * (2 * n + 1 : ℕ) →
        |c| * |avgSub j T (inj F) - Emu (2 * n + 1) (2 * j) (inj F)| ≤
          D * (((j : ℝ) ^ 2)⁻¹ * (1 + ∑ w ∈ Uw F γ, Xw w T) + ((2 * n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨CI, hI⟩ := inc v F
  set e := F.edgeFinset.card with he
  set χ := Nat.card F.ConnectedComponent with hχ
  have he2 : 2 ≤ e := two_le_edges F γ
  have he1 : 1 ≤ e := by omega
  have hχ1 : 1 ≤ χ := by
    have : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk (γ.γ ⟨0, by have := γ.hm; omega⟩)⟩
    exact Nat.card_pos
  set P0 : ℝ := Pw F γ with hP0
  have hP00 : 0 ≤ P0 := by rw [hP0]; unfold Pw; positivity
  set A : ℝ := C0 * 2 ^ e * (35 * (e : ℝ) ^ 6 + max CI 0) with hA
  set B : ℝ := C0 * (1 + (e : ℝ) ^ 2) * P0 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B, by positivity, ?_⟩
  filter_upwards [hI, tendsto_bsize.eventually_ge_atTop (2 * e + 2 * γ.m + 4)] with n hn hb
  intro j hbj hjd T hT c hc
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hTp : IsPartial T := mem_facts.1 hT
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fac (2 * n + 1) n, Φ.T = T := ⟨⟨T, hTp, fun x y h => exists_colour hTp h⟩, rfl⟩
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hNdef
  set p : ℝ := (j : ℝ) / n with hp
  have hje : 2 * e + 4 ≤ j := by omega
  have hN4 : 4 ≤ 2 * n + 1 := by omega
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hj0 : (0 : ℝ) < j := by linarith
  have hd0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hN0 : (0 : ℝ) < N := by positivity
  have hNd : N = 2 * n + 1 := by rw [hNdef]; push_cast; ring
  have hN1 : 1 ≤ N := by rw [hNd]; linarith
  have hp0 : 0 < p := div_pos hj0 hd0
  have hpd : pdens n j = p := rfl
  have hιA : ((Apairs F).card : ℝ) / 2 = ∑ x, ((F.degree x).choose 2 : ℝ) := by rw [card_Apairs]; ring
  have hιD : ((Dpairs F).card : ℝ) + 2 * ∑ x, ((F.degree x).choose 2 : ℝ) = (e : ℝ) * (e - 1) := card_Dpairs F
  set ι : ℝ := ∑ x, ((F.degree x).choose 2 : ℝ) with hι
  have hι0 : 0 ≤ ι := sum_nonneg fun _ _ => Nat.cast_nonneg _
  set cnt : ℝ := (Fintype.card (Fin v ↪ Fin (2 * n + 1)) : ℝ) with hcnt
  have hcntN : cnt ≤ N ^ v := by
    rw [hcnt, hNdef, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  set err : ℝ := ((j : ℝ) ^ 2)⁻¹ + N ^ (-(3 / 2 : ℝ)) with herr
  have herr0 : 0 ≤ err := by positivity
  -- the two sides
  set M : ℝ := Del n j e + (ι + (Dpairs F).card) / (N - 2) * (Del n j (e - 1) - Del n j e) with hM
  have h1 : avgSub j T (inj F) = cnt * M + ∑ φ : Fin v ↪ Fin (2 * n + 1), brk Φ F j φ := by
    have h := avgSub_inj_decomp Φ F hjd hN4
    rw [hΦ, hιA] at h
    exact h
  set lim : ℝ := p ^ e * (1 - ι * (1 / (2 * j) - 1 / (2 * n))) with hlim
  have h2 : |cnt * M - cnt * lim| ≤ cnt * (35 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * p ^ e) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hcnt0]
    refine mul_le_mul_of_nonneg_left ?_ hcnt0
    exact main_terms_two he1 hje hjd (Nat.cast_nonneg _) hι0 hιD
  have h3 : |Emu (2 * n + 1) (2 * j) (inj F) - cnt * lim| ≤ cnt * (max CI 0 * err * p ^ e) := by
    have e1 : cnt * lim = ∑ _φ : Fin v ↪ Fin (2 * n + 1), lim := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [Emu_inj, e1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e2 : cnt * (max CI 0 * err * p ^ e)
        = ∑ _φ : Fin v ↪ Fin (2 * n + 1), max CI 0 * err * p ^ e := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [e2]
    refine sum_le_sum fun φ _ => ?_
    have h := hn j hbj hjd φ
    rw [hpd] at h
    have hpe := pow_pos hp0 e
    set E := Emu (2 * n + 1) (2 * j) (fun G => if F.map φ ≤ G then 1 else 0) with hE
    have e3 : E - lim = (E / p ^ e - (1 - ι * (1 / (2 * j) - 1 / (2 * n)))) * p ^ e := by
      rw [hlim, sub_mul, div_mul_cancel₀ _ hpe.ne', mul_comm (p ^ e)]
    rw [e3, abs_mul, abs_of_pos hpe]
    refine mul_le_mul_of_nonneg_right (h.trans ?_) hpe.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) herr0
  -- the bracket
  set SX : ℝ := ∑ w ∈ Uw F γ, Xw w T with hSX
  have hSX0 : 0 ≤ SX := sum_nonneg fun w _ => Xw_nonneg _ _
  have h4 : |∑ φ : Fin v ↪ Fin (2 * n + 1), brk Φ F j φ| ≤
      (1 + (e : ℝ) ^ 2) * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2) * (P0 * (1 + SX))) := by
    have h := bracket_bound F γ Φ (j := j) (by omega) hjd
    rw [hΦ] at h
    exact h
  -- collect
  have h12 : |avgSub j T (inj F) - Emu (2 * n + 1) (2 * j) (inj F)| ≤
      cnt * p ^ e * ((35 * (e : ℝ) ^ 6 + max CI 0) * err) +
        (1 + (e : ℝ) ^ 2) * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2) * (P0 * (1 + SX))) := by
    have h13 : cnt * (35 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * p ^ e) + cnt * (max CI 0 * err * p ^ e)
        ≤ cnt * p ^ e * ((35 * (e : ℝ) ^ 6 + max CI 0) * err) := by
      have h14 : 35 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 ≤ 35 * (e : ℝ) ^ 6 * err := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_add_of_nonneg_right (by positivity)
      have h15 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h14 (pow_nonneg hp0.le e)) hcnt0
      linarith
    rw [h1]
    rw [abs_le] at h2 h3 h4 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  -- the coefficient
  have hNχ : N ^ χ = N ^ (χ - 1) * N := by rw [← pow_succ, Nat.sub_add_cancel hχ1]
  have hc2 : |c| * (N ^ (χ - 1) * ((2 * j : ℕ) : ℝ) ^ e) ≤ C0 := by
    rw [hNχ] at hc
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) hc) hN0
    ring
  have h2j : ((2 * j : ℕ) : ℝ) = 2 * j := by push_cast; ring
  have hc'' : |c| * (N ^ (χ - 1) * (j : ℝ) ^ e) ≤ C0 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj0.le ?_ e)
      (by positivity)) (abs_nonneg c)) hc2
    rw [h2j]; linarith
  have h16 : |c| * (cnt * p ^ e) ≤ C0 * 2 ^ e := by
    have h17 : p ^ e * (N ^ e) ≤ ((2 * j : ℕ) : ℝ) ^ e * 2 ^ e := by
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg hp0.le hN0.le) ?_ e
      rw [hp, div_mul_eq_mul_div, div_le_iff₀ hd0, h2j, hNd]
      nlinarith
    have h18 : N ^ v ≤ N ^ (χ - 1) * N ^ e := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hN1 (by omega)
    have h19 : cnt * p ^ e ≤ N ^ (χ - 1) * ((2 * j : ℕ) : ℝ) ^ e * 2 ^ e := by
      refine (mul_le_mul_of_nonneg_right (hcntN.trans h18) (pow_nonneg hp0.le e)).trans ?_
      have e1 : N ^ (χ - 1) * N ^ e * p ^ e = N ^ (χ - 1) * (p ^ e * N ^ e) := by ring
      rw [e1, mul_assoc]
      exact mul_le_mul_of_nonneg_left h17 (by positivity)
    refine (mul_le_mul_of_nonneg_left h19 (abs_nonneg c)).trans ?_
    have e2 : |c| * (N ^ (χ - 1) * ((2 * j : ℕ) : ℝ) ^ e * 2 ^ e)
        = |c| * (N ^ (χ - 1) * ((2 * j : ℕ) : ℝ) ^ e) * 2 ^ e := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right hc2 (by positivity)
  have h20 : |c| * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2)) ≤ C0 * ((j : ℝ) ^ 2)⁻¹ := by
    have e2 : (j : ℝ) ^ (e - 2) = (j : ℝ) ^ e * ((j : ℝ) ^ 2)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, Nat.sub_add_cancel he2]
    rw [e2, ← mul_assoc (N ^ (χ - 1)), ← mul_assoc |c|]
    exact mul_le_mul_of_nonneg_right hc'' (by positivity)
  refine (mul_le_mul_of_nonneg_left h12 (abs_nonneg c)).trans ?_
  have h21 : |c| * (cnt * p ^ e * ((35 * (e : ℝ) ^ 6 + max CI 0) * err)) ≤ A * err := by
    have := mul_le_mul_of_nonneg_right h16
      (show 0 ≤ (35 * (e : ℝ) ^ 6 + max CI 0) * err by positivity)
    rw [hA]
    linarith
  have h22 : |c| * ((1 + (e : ℝ) ^ 2) * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2) * (P0 * (1 + SX)))) ≤
      B * (((j : ℝ) ^ 2)⁻¹ * (1 + SX)) := by
    have := mul_le_mul_of_nonneg_right h20
      (show 0 ≤ (1 + (e : ℝ) ^ 2) * (P0 * (1 + SX)) by positivity)
    rw [hB]
    linarith
  rw [mul_add]
  refine (add_le_add h21 h22).trans ?_
  rw [herr]
  have h23 : 0 ≤ N ^ (-(3 / 2 : ℝ)) := by positivity
  have h24 : 0 ≤ ((j : ℝ) ^ 2)⁻¹ := by positivity
  have h25 := mul_nonneg hA0 (mul_nonneg h24 hSX0)
  have h26 := mul_nonneg hB0 h23
  nlinarith

/-! ## All the graphs, summed over the degrees -/

theorem taylorComparison (inc : InclusionExpansion) (tpl : Templates) : TaylorComparison := by
  intro L
  obtain ⟨K, v, F, hcyc, hF, C0, hC⟩ := tpl L
  have γ : ∀ i, Cyc (F i) := fun i => Classical.choice (hcyc i)
  have hpg := fun i => per_graph (F i) (γ i) (hF i) inc (le_max_right C0 0)
  choose D hD0 hD using hpg
  set U : Finset Word := univ.biUnion fun i => Uw (F i) (γ i) with hU
  set C : ℝ := ∑ i, D i with hCdef
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => hD0 i
  refine ⟨U, C, ?_, hC0, ?_⟩
  · intro w hw
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hw
    exact (mem_filter.1 hi).2
  intro ε hε
  have hN : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have hsmall : Tendsto (fun n => C / (bsize n : ℝ) + C * ((2 * n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => C / (bsize n : ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp tendsto_bsize).const_div_atTop _
    have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp hN).const_mul C
    simpa using h1.add h2
  filter_upwards [hC, eventually_all.2 hD, hsmall.eventually_le_const hε,
    tendsto_bsize.eventually_ge_atTop 1, mul_bsize_le 1] with n hn hDn hsm hb hbn
  intro T hT
  have hTp : IsPartial T := mem_facts.1 hT
  set b := bsize n with hbdef
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hNdef
  set X : ℝ := ∑ w ∈ U, Xw w T with hX
  have hX0 : 0 ≤ X := sum_nonneg fun w _ => Xw_nonneg _ _
  have hbd : b ≤ n := by omega
  have hN0 : (0 : ℝ) < N := by positivity
  have hstep : ∀ j ∈ Ioc b n,
      avgSub j T (Ptaylor L n j) - Emu (2 * n + 1) (2 * j) (Ptaylor L n j) ≤
        C * (((j : ℝ) ^ 2)⁻¹ * (1 + X) + N ^ (-(3 / 2 : ℝ))) := by
    intro j hj
    rw [mem_Ioc] at hj
    obtain ⟨κ, c, hc, hP⟩ := hn j hj.1.le hj.2
    have hcard : (0 : ℝ) < (powersetCard j (univ : Finset (Fin n))).card := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_pos hj.2
    have hR : (0 : ℝ) < (regs (2 * n + 1) (2 * j)).card := by exact_mod_cast card_pos.2 (regs_nonempty hj.2)
    have h1 : avgSub j T (Ptaylor L n j) = κ + ∑ i, c i * avgSub j T (inj (F i)) := by
      have h : ∀ S ∈ powersetCard j (univ : Finset (Fin n)),
          Ptaylor L n j (unionOn T S) = κ + ∑ i, c i * inj (F i) (unionOn T S) := fun S hS => by
        refine hP _ ?_
        have := unionOn_mem_regs hTp S
        rwa [(mem_powersetCard.1 hS).2] at this
      unfold avgSub
      rw [sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hcard.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    have h2 : Emu (2 * n + 1) (2 * j) (Ptaylor L n j) = κ + ∑ i, c i * Emu (2 * n + 1) (2 * j) (inj (F i)) := by
      unfold Emu
      rw [sum_congr rfl hP, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hR.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    rw [h1, h2, add_sub_add_left_eq_sub, ← sum_sub_distrib, hCdef, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hci : |c i| * N ^ Nat.card (F i).ConnectedComponent * ((2 * j : ℕ) : ℝ) ^ (F i).edgeFinset.card
        ≤ max C0 0 * N :=
      (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le)
    have h3 := hDn i j hj.1.le hj.2 T hT (c i) hci
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) (by positivity)) le_rfl) (hD0 i))
    refine sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => Xw_nonneg _ _
    exact subset_biUnion_of_mem (fun i => Uw (F i) (γ i)) (mem_univ i)
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have h4 := sum_inv_sq (b := b) (d := n) (by omega) hbd
  have h5 : ((n - b : ℕ) : ℝ) * N ^ (-(3 / 2 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) := by
    have h6 : ((n - b : ℕ) : ℝ) ≤ N := by
      rw [hNdef]; exact_mod_cast (by omega : n - b ≤ 2 * n + 1)
    refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq ?_
    conv_lhs => arg 1; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]; norm_num
  have h7 := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 1 + X)) h5) hC0
  refine h7.trans ?_
  have e1 : C * ((b : ℝ)⁻¹ * (1 + X) + N ^ (-(1 / 2 : ℝ)))
      = (C / (b : ℝ) + C * N ^ (-(1 / 2 : ℝ))) + C / b * X := by ring
  rw [e1]
  exact add_le_add hsm le_rfl

end

end TwoFactorizations.Cmp
