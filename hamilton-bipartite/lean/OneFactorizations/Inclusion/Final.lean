module

public import OneFactorizations.Inclusion.Main

@[expose] public section

/-!
# Two passes, all the edges, complements: `InclusionExpansion`
-/

namespace OneFactorizations.Inclusion

open Finset Filter
open scoped Classical Topology

noncomputable section

variable {N j : ℕ}

lemma eventually_log :
    ∀ᶠ N : ℕ in atTop, 10 * (N : ℝ) * Real.log N ≤ (N : ℝ) ^ (11 / 10 : ℝ) / 1024 := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).def
    (show (0 : ℝ) < 1 / 10240 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with N hN h1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast h1
  have h2 := (le_abs_self _).trans hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)] at h2
  have e : (N : ℝ) ^ (11 / 10 : ℝ) = N * (N : ℝ) ^ (1 / 10 : ℝ) := by
    conv_lhs => rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num, Real.rpow_add hN0, Real.rpow_one]
  have := mul_le_mul_of_nonneg_left h2 hN0.le
  rw [e]; linarith

/-- The error term `j^{-2} + N^{-3/2}`. -/
def er (N j : ℕ) : ℝ := ((j : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 2 : ℝ))

lemma er_nonneg (N j : ℕ) : 0 ≤ er N j :=
  add_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

set_option maxHeartbeats 2000000 in
/-- All chords, up to `j^{-2} + N^{-3/2}` (two passes of `improve`). -/
lemma chords_sharp (M0 : ℕ) : ∃ K : ℝ, ∃ A : ℕ, 0 ≤ K ∧ ∀ N j : ℕ, A ≤ N → A ≤ j →
    j + 1 ≤ N → Even (N * j) → pr N j ≤ 1 / 2 →
    10 * (N : ℝ) * Real.log N ≤ (N : ℝ) ^ (11 / 10 : ℝ) / 1024 →
    ∀ (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))) (u v : Fin N), V.card ≤ M0 → Good V E →
      u ∈ V → v ∈ V → u ≠ v → s(u, v) ∉ E →
      |W j (insert s(u, v) E) - pr N j * (1 - ((dg' E u : ℝ) + dg' E v) * de N j) * W j E|
        ≤ pr N j * (K * er N j) * W j E := by
  set M1 := M0 + 16 with hM1
  obtain ⟨K1, A1, K10, h1⟩ := improve M1
  obtain ⟨K0, A0, K00, h0⟩ := improve M0
  set M2 := M1 + 16 with hM2
  set b : ℝ := 2 * M1 + 1 + K1 * (264 * (M2 : ℝ) ^ 2 + 2) with hb
  set K : ℝ := K0 * (8 * (M1 : ℝ) ^ 2 * b + 1) with hK
  have b0 : 0 ≤ b := by positivity
  obtain ⟨A2, hA2⟩ := exists_nat_ge (8 * (M2 : ℝ) + 48 + 8 * M1)
  refine ⟨K, max A2 (max A0 A1), by positivity, ?_⟩
  intro N j hAN hAj hjN hpar hp2 hlog V E u v hV hG hu hv huv hE
  have A2N : A2 ≤ N := (le_max_left _ _).trans hAN
  have A2j : A2 ≤ j := (le_max_left _ _).trans hAj
  have A0N : A0 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hAN
  have A0j : A0 ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hAj
  have A1N : A1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hAN
  have A1j : A1 ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hAj
  have AN : (8 * (M2 : ℝ) + 48 + 8 * M1) ≤ N := hA2.trans (by exact_mod_cast A2N)
  have Aj : (8 * (M2 : ℝ) + 48 + 8 * M1) ≤ j := hA2.trans (by exact_mod_cast A2j)
  have M20 : (0 : ℝ) ≤ M2 := Nat.cast_nonneg _
  have M10 : (0 : ℝ) ≤ M1 := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) < N := by linarith
  have hj1 : (1 : ℝ) ≤ j := by linarith
  have hj0 : (0 : ℝ) < j := by linarith
  have hjnat : 1 ≤ j := by exact_mod_cast hj1
  have hMN : 8 * (M2 + 4) + 8 ≤ N := by
    have : ((8 * (M2 + 4) + 8 : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  have hB : Big N j (M2 + 4) := ⟨hjnat, hjN, hMN, by omega⟩
  have hB1 : Big N j M1 := ⟨hjnat, hjN, by omega, by omega⟩
  have hδ := hB.de_nonneg
  have hde : de N j ≤ 1 / j := hB.de_le
  have hp := hB.p_pos
  -- first pass
  have crude : ChordBound N j (M1 + 16) 65 := chordBound_crude hB
  have P1 := h1 N j A1N A1j hjN hpar hp2 hlog 65 (by norm_num) le_rfl crude
  set Λ1 := al N j (M1 + 16) 65 + ((j : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 2 : ℝ)) with hΛ1
  have al0 : 0 ≤ al N j (M1 + 16) 65 := by unfold al; positivity
  have inv0 : 0 ≤ ((j : ℝ) ^ 2)⁻¹ := by positivity
  have rp0 : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
  have Λ10 : 0 ≤ Λ1 := by positivity
  set η1 := K1 * Λ1 with hη1
  have η10 : 0 ≤ η1 := mul_nonneg K10 Λ10
  set ε2 := 2 * (M1 : ℝ) * de N j + η1 with hε2
  have ε20 : 0 ≤ ε2 := by positivity
  have Mde : 2 * (M1 : ℝ) * de N j ≤ 1 := by
    have h2 : 2 * (M1 : ℝ) ≤ j := by linarith
    refine (mul_le_mul_of_nonneg_left hde (by positivity)).trans ?_
    rw [mul_one_div, div_le_one hj0]
    exact h2
  have ε265 : ε2 ≤ 65 := by
    have := P1.1
    linarith
  have C2 : ChordBound N j M1 ε2 := by
    intro V' E' u' v' hV' hG' hu' hv' huv' hE'
    have r := ((P1.2 V' E' hV' hG').2 u' v' hu' hv' huv' hE').2
    have d1 := dg'_lt hG' hu'
    have d2 := dg'_lt hG' hv'
    have d : (dg' E' u' : ℝ) + dg' E' v' ≤ 2 * M1 := by
      exact_mod_cast (by omega : dg' E' u' + dg' E' v' ≤ 2 * M1)
    have w0 := W_nonneg (j := j) E'
    have pw := mul_nonneg hp.le w0
    set D : ℝ := (dg' E' u' : ℝ) + dg' E' v' with hD
    have D0 : 0 ≤ D := by positivity
    have e : W j (insert s(u', v') E') - pr N j * W j E'
        = (W j (insert s(u', v') E') - pr N j * (1 - D * de N j) * W j E')
          - pr N j * W j E' * (D * de N j) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h2 : |pr N j * W j E' * (D * de N j)| ≤ pr N j * W j E' * (2 * M1 * de N j) := by
      rw [abs_of_nonneg (mul_nonneg pw (mul_nonneg D0 hδ))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d hδ) pw
    refine (add_le_add r h2).trans_eq ?_
    rw [hε2, hη1]; ring
  -- second pass
  have P2 := h0 N j A0N A0j hjN hpar hp2 hlog ε2 ε20 ε265 C2
  have r := ((P2.2 V E hV hG).2 u v hu hv huv hE).2
  refine r.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hp.le) (W_nonneg _))
  -- the size of the final error
  rw [← hM1]
  have inv1 : ((j : ℝ) ^ 2)⁻¹ ≤ 1 / j := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hj0 (by nlinarith)
  have rp1 : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / N := by
    have : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (N : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have Λ1b : Λ1 ≤ (264 * (M2 : ℝ) ^ 2 + 2) * (1 / j + 1 / N) := by
    have h2 : al N j (M1 + 16) 65 ≤ 264 * (M2 : ℝ) ^ 2 * (1 / N) := by
      rw [← hM2, mul_one_div]; unfold al
      refine div_le_div_of_nonneg_right ?_ hN0.le
      have h3 : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one hj0]; exact hj1
      have := mul_le_mul_of_nonneg_left (show (65 : ℝ) + 1 / j ≤ 66 by linarith)
        (show (0 : ℝ) ≤ 4 * (M2 : ℝ) ^ 2 by positivity)
      linarith
    have a : (0 : ℝ) ≤ 1 / j := by positivity
    have c : (0 : ℝ) ≤ 1 / N := by positivity
    have h4 : 0 ≤ 264 * (M2 : ℝ) ^ 2 * (1 / j) := by positivity
    rw [hΛ1]; linarith
  have sum1 : ε2 + 1 / j ≤ b * (1 / j + 1 / N) := by
    have a : (0 : ℝ) ≤ 1 / j := by positivity
    have c : (0 : ℝ) ≤ 1 / N := by positivity
    have h2 := mul_le_mul_of_nonneg_left hde (show (0 : ℝ) ≤ 2 * M1 by positivity)
    have h3 := mul_le_mul_of_nonneg_left Λ1b K10
    have h4 : 0 ≤ (2 * (M1 : ℝ) + 1) * (1 / N) := by positivity
    rw [hε2, hη1, hb]; linarith
  have al2 : al N j M1 ε2 ≤ 8 * (M1 : ℝ) ^ 2 * b * er N j := by
    have h2 : al N j M1 ε2 ≤ 4 * (M1 : ℝ) ^ 2 * b * ((1 / j + 1 / N) * (1 / N)) := by
      have h3 := mul_le_mul_of_nonneg_left sum1 (show (0 : ℝ) ≤ 4 * (M1 : ℝ) ^ 2 by positivity)
      have h4 := div_le_div_of_nonneg_right h3 hN0.le
      unfold al
      refine h4.trans_eq ?_
      ring
    have h5 : (1 / (j : ℝ) + 1 / N) * (1 / N) ≤ 2 * er N j := by
      have e1 : ((j : ℝ) ^ 2)⁻¹ = (1 / j) ^ 2 := by rw [div_pow, one_pow, one_div]
      have e2 : (1 / (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have : (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [Real.rpow_neg hN0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] at this
        rwa [div_pow, one_pow, one_div]
      unfold er
      rw [e1]
      nlinarith [sq_nonneg (1 / (j : ℝ) - 1 / N), sq_nonneg (1 / (j : ℝ))]
    have := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 4 * (M1 : ℝ) ^ 2 * b by positivity)
    linarith
  rw [hK, mul_assoc K0]
  refine mul_le_mul_of_nonneg_left ?_ K00
  have : al N j M1 ε2 + ((j : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 2 : ℝ)) = al N j M1 ε2 + er N j := by
    unfold er; ring
  rw [this]; linarith

set_option maxHeartbeats 1000000 in
/-- The expansion for every edge set, in the sparse half. -/
lemma sparse (M0 : ℕ) : ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧ 1 ≤ A ∧ ∀ N j : ℕ, A ≤ N → A ≤ j →
    j + 1 ≤ N → Even (N * j) → pr N j ≤ 1 / 2 →
    10 * (N : ℝ) * Real.log N ≤ (N : ℝ) ^ (11 / 10 : ℝ) / 1024 →
    ∀ (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))), V.card ≤ M0 → Good V E →
      |W j E - pr N j ^ E.card * (1 - (iota E : ℝ) * de N j)
          * W j (∅ : Finset (Sym2 (Fin N)))|
        ≤ pr N j ^ E.card * (C * er N j) * W j (∅ : Finset (Sym2 (Fin N))) := by
  obtain ⟨K, A, K0, h⟩ := chords_sharp M0
  set c : ℝ := 4 * (M0 : ℝ) ^ 4 + 2 * K with hc
  set C : ℝ := (M0 : ℝ) ^ 2 * c with hC
  have c0 : 0 ≤ c := by positivity
  have C0 : 0 ≤ C := by positivity
  obtain ⟨A', hA'⟩ := exists_nat_ge (4 * C + 4 * (M0 : ℝ) ^ 3 + 4 * M0 + 4 * K + 2)
  refine ⟨C, max A A', C0, ?_, ?_⟩
  · have : (1 : ℝ) ≤ A' := by
      have : 0 ≤ 4 * C + 4 * (M0 : ℝ) ^ 3 + 4 * M0 + 4 * K := by positivity
      linarith
    have : 1 ≤ A' := by exact_mod_cast this
    exact this.trans (le_max_right _ _)
  intro N j hAN hAj hjN hpar hp2 hlog V E hV hG
  have AN : (4 * C + 4 * (M0 : ℝ) ^ 3 + 4 * M0 + 4 * K + 2) ≤ N :=
    hA'.trans (by exact_mod_cast (le_max_right _ _).trans hAN)
  have Aj : (4 * C + 4 * (M0 : ℝ) ^ 3 + 4 * M0 + 4 * K + 2) ≤ j :=
    hA'.trans (by exact_mod_cast (le_max_right _ _).trans hAj)
  have M30 : 0 ≤ 4 * (M0 : ℝ) ^ 3 := by positivity
  have M00 : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ N := by linarith
  have hj1 : (1 : ℝ) ≤ j := by linarith
  have hj0 : (0 : ℝ) < j := by linarith
  have hjnat : 1 ≤ j := by exact_mod_cast hj1
  have hN0 : (0 : ℝ) < N := by linarith
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hp : 0 < pr N j := div_pos hj0 hd
  have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  have hδ : 0 ≤ de N j := by
    rw [de, sub_nonneg]
    exact one_div_le_one_div_of_le hj0 (by linarith)
  have hde : de N j ≤ 1 / j := by
    rw [de]
    have : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
    linarith
  set e := er N j with he
  have e0 : 0 ≤ e := er_nonneg _ _
  have δ2 : de N j ^ 2 ≤ e := by
    have h1 : de N j ^ 2 ≤ ((j : ℝ) ^ 2)⁻¹ := by
      rw [← inv_pow, ← one_div]
      exact pow_le_pow_left₀ hδ hde 2
    have : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
    rw [he, er]; linarith
  have e2 : e ≤ 1 / j + 1 / j := by
    have h1 : ((j : ℝ) ^ 2)⁻¹ ≤ 1 / j := by
      rw [← one_div]; exact one_div_le_one_div_of_le hj0 (by nlinarith)
    have h2 : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / j := by
      have : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (N : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_neg_one, ← one_div] at this
      exact this.trans (one_div_le_one_div_of_le hj0 (by linarith))
    rw [he, er]; linarith
  have small : ∀ a : ℝ, 0 ≤ a → 2 * a ≤ j → a * (1 / j) ≤ 1 / 2 := by
    intro a _ h2
    rw [mul_one_div, div_le_iff₀ hj0]; linarith
  have Ce : C * e ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left e2 C0
    have h2 := small (2 * C) (by positivity) (by linarith)
    linarith
  have Ke : K * e ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left e2 K0
    have h2 := small (2 * K) (by positivity) (by linarith)
    linarith
  set R := W j (∅ : Finset (Sym2 (Fin N))) with hR
  have R0 : 0 ≤ R := W_nonneg _
  have all : ∀ n, ∀ E : Finset (Sym2 (Fin N)), Good V E → E.card = n → n ≤ M0 ^ 2 →
      iota E ≤ n * (2 * M0) ∧
      |W j E - pr N j ^ n * (1 - (iota E : ℝ) * de N j) * R| ≤ pr N j ^ n * (n * c * e) * R := by
    intro n
    induction n with
    | zero =>
      intro E _ hn _
      rw [card_eq_zero] at hn
      subst hn
      have : iota (∅ : Finset (Sym2 (Fin N))) = 0 := by
        simp [iota, dg', Nat.choose]
      rw [this]
      exact ⟨Nat.zero_le _, by simp [hR]⟩
    | succ n ih =>
      intro E hG hn hnM
      obtain ⟨f, hf⟩ := card_pos.1 (by omega : 0 < E.card)
      have hg := hG f hf
      induction f using Sym2.inductionOn with
      | hf u v =>
        have huv : u ≠ v := by simpa using hg.1
        have hu := hg.2 u (Sym2.mem_mk_left _ _)
        have hv := hg.2 v (Sym2.mem_mk_right _ _)
        set F := E.erase s(u, v) with hF
        have hEF : E = insert s(u, v) F := (insert_erase hf).symm
        have hFn : F.card = n := by
          have := card_erase_add_one hf
          rw [← hF] at this
          omega
        have gF : Good V F := fun x hx => hG x (mem_of_mem_erase hx)
        have IH := ih F gF hFn (by omega)
        have nF : s(u, v) ∉ F := notMem_erase _ _
        have ch := h N j ((le_max_left _ _).trans hAN) ((le_max_left _ _).trans hAj) hjN hpar hp2
          hlog V F u v hV gF hu hv huv nF
        have d1 := dg'_lt gF hu
        have d2 := dg'_lt gF hv
        have dd : dg' F u + dg' F v ≤ 2 * M0 := by omega
        have io : iota E = iota F + (dg' F u + dg' F v) := by
          rw [hEF, iota_chord huv nF, add_assoc]
        have iob : iota E ≤ (n + 1) * (2 * M0) := by
          rw [io, add_mul, one_mul]
          exact Nat.add_le_add IH.1 dd
        refine ⟨iob, ?_⟩
        set p := pr N j with hpd
        set D : ℝ := (dg' F u : ℝ) + dg' F v with hD
        set i : ℝ := (iota F : ℝ) with hi
        have D0 : 0 ≤ D := by positivity
        have i0 : 0 ≤ i := Nat.cast_nonneg _
        have DM : D ≤ 2 * M0 := by rw [hD]; exact_mod_cast dd
        have nM : (n : ℝ) ≤ (M0 : ℝ) ^ 2 := by exact_mod_cast (by omega : n ≤ M0 ^ 2)
        have iM : i ≤ 2 * (M0 : ℝ) ^ 3 := by
          have h1 : i ≤ n * (2 * M0) := by rw [hi]; exact_mod_cast IH.1
          have h2 := mul_le_mul_of_nonneg_right nM (show (0 : ℝ) ≤ 2 * M0 by positivity)
          have e3 : (M0 : ℝ) ^ 2 * (2 * M0) = 2 * (M0 : ℝ) ^ 3 := by ring
          linarith
        obtain ⟨θ, hθ, e1⟩ := theta hp (W_nonneg (j := j) F) (mul_nonneg K0 e0) ch
        obtain ⟨φ, hφ, e2'⟩ := theta (pow_pos hp n) R0
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) c0) e0) IH.2
        have ncC : (n : ℝ) * c * e ≤ C * e := by
          refine mul_le_mul_of_nonneg_right ?_ e0
          rw [hC]; exact mul_le_mul_of_nonneg_right nM c0
        have iδ : i * de N j ≤ 1 / 2 := by
          refine (mul_le_mul iM hde hδ (by positivity)).trans (small _ (by positivity) ?_)
          linarith
        have Dδ : D * de N j ≤ 1 / 2 := by
          refine (mul_le_mul DM hde hδ (by positivity)).trans (small _ (by positivity) ?_)
          linarith
        have ecast : (iota E : ℝ) = i + D := by rw [io, hi, hD]; push_cast; ring
        have main : W j E - p ^ (n + 1) * (1 - (iota E : ℝ) * de N j) * R
            = p ^ (n + 1) * (D * i * de N j ^ 2 + θ * (1 - i * de N j + φ)
              + φ * (1 - D * de N j)) * R := by
          rw [ecast]
          conv_lhs => rw [hEF]
          rw [e1, e2']; ring
        rw [main, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp.le _), abs_of_nonneg R0]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le _)) R0
        have t1 : |D * i * de N j ^ 2| ≤ 4 * (M0 : ℝ) ^ 4 * e := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg D0 i0) (sq_nonneg _))]
          have h1 := mul_le_mul DM iM i0 (by positivity)
          have e3 : (2 * (M0 : ℝ)) * (2 * (M0 : ℝ) ^ 3) = 4 * (M0 : ℝ) ^ 4 := by ring
          exact mul_le_mul (h1.trans_eq e3) δ2 (sq_nonneg _) (by positivity)
        have t2 : |θ * (1 - i * de N j + φ)| ≤ 2 * (K * e) := by
          rw [abs_mul, mul_comm 2]
          refine mul_le_mul hθ ?_ (abs_nonneg _) (mul_nonneg K0 e0)
          have b := abs_le.1 (hφ.trans (ncC.trans Ce))
          have := mul_nonneg i0 hδ
          rw [abs_le]; constructor <;> linarith [b.1, b.2]
        have t3 : |φ * (1 - D * de N j)| ≤ n * c * e := by
          rw [abs_mul]
          refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hφ
          have := mul_nonneg D0 hδ
          rw [abs_le]; constructor <;> linarith
        have h1 := abs_add_le (D * i * de N j ^ 2 + θ * (1 - i * de N j + φ))
          (φ * (1 - D * de N j))
        have h2 := abs_add_le (D * i * de N j ^ 2) (θ * (1 - i * de N j + φ))
        have en : ((n + 1 : ℕ) : ℝ) * c * e = n * c * e + (4 * (M0 : ℝ) ^ 4 * e + 2 * (K * e)) := by
          rw [hc]; push_cast; ring
        rw [en]; linarith
  have nM : E.card ≤ M0 ^ 2 := by
    have sub : E ⊆ V.sym2 := by
      intro x hx
      exact mem_sym2_iff.2 fun y hy => (hG x hx).2 y hy
    rcases E.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · rw [h0]; simp
    have V1 : 1 ≤ V.card := by
      induction x using Sym2.inductionOn with
      | hf a b => exact card_pos.2 ⟨a, (hG _ hx).2 a (Sym2.mem_mk_left _ _)⟩
    have h1 := card_le_card sub
    rw [card_sym2, Nat.choose_two_right, Nat.add_sub_cancel] at h1
    refine h1.trans ((Nat.div_le_of_le_mul ?_).trans (Nat.pow_le_pow_left hV 2))
    nlinarith
  refine (all E.card E hG rfl nM).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le _)) R0)
  refine mul_le_mul_of_nonneg_right ?_ e0
  rw [hC]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nM) c0

end

end OneFactorizations.Inclusion
