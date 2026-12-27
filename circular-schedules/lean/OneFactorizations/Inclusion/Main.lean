module

public import OneFactorizations.Inclusion.Spectral

@[expose] public section

/-!
# Prescribed edges: the recursion on chords
-/

namespace OneFactorizations.Inclusion

open Finset Filter
open scoped Classical Topology

noncomputable section

variable {N j M : ℕ}

lemma chordBound_crude (hB : Big N j (M + 4)) : ChordBound N j M 65 := by
  intro V E u v hV h hu hv huv hE
  have c := chord_crude (j := j) hB (by omega : V.card + 4 ≤ M + 4) h hu hv huv hE
  have x0 := W_nonneg (j := j) (insert s(u, v) E)
  have w0 := W_nonneg (j := j) E
  have hp := hB.p_pos
  have := mul_nonneg hp.le w0
  rw [abs_le]; constructor <;> nlinarith

set_option maxHeartbeats 4000000 in
/-- One pass: from a rough bound on the chords of sets with `M0 + 16` vertices to the first order
expansion of the chords of sets with `M0` vertices. -/
lemma improve (M0 : ℕ) : ∃ K : ℝ, ∃ A : ℕ, 0 ≤ K ∧ ∀ N j : ℕ, A ≤ N → A ≤ j → j + 1 ≤ N →
    Even (N * j) → pr N j ≤ 1 / 2 → 10 * (N : ℝ) * Real.log N ≤ (N : ℝ) ^ (11 / 10 : ℝ) / 1024 →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 65 → ChordBound N j (M0 + 16) ε →
      K * (al N j (M0 + 16) ε + ((j : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 1 / 2 ∧
      ∀ (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))), V.card ≤ M0 → Good V E →
        (pr N j / 4) ^ E.card * W j (∅ : Finset (Sym2 (Fin N))) ≤ W j E ∧
        ∀ u v, u ∈ V → v ∈ V → u ≠ v → s(u, v) ∉ E →
          Rb (M := M0 + 16) N j V E u v
            (K * (al N j (M0 + 16) ε + ((j : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 2 : ℝ)))) := by
  set M := M0 + 16 with hM
  set c : ℝ := 24 + 144 * (M : ℝ) ^ 2 with hc
  set K12 : ℝ := 2 * (25 ^ 12 + 1 + 8193 * c + 12 * (M : ℝ) ^ 2) with hK12
  set K1 : ℝ := 65 * 4096 + K12 with hK1
  set K : ℝ := K1 + 6 * (1100 + 20 * (M : ℝ) ^ 2) with hK
  have c0 : 0 ≤ c := by positivity
  have K120 : 0 ≤ K12 := by positivity
  have K10 : 0 ≤ K1 := by positivity
  have K0 : 0 ≤ K := by positivity
  obtain ⟨A, hA⟩ := exists_nat_ge (2 * K * (264 * (M : ℝ) ^ 2 + 2) + 8 * M + 600
    + 2 * (M : ℝ) ^ 2 + 48 * M)
  refine ⟨K, A, K0, fun N j hAN hAj hjN hpar hp2 hlog ε hε hε65 hC => ?_⟩
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have Mnn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have KK : 0 ≤ 2 * K * (264 * (M : ℝ) ^ 2 + 2) := by positivity
  have M2 : 0 ≤ 2 * (M : ℝ) ^ 2 := by positivity
  have AN : (A : ℝ) ≤ N := by exact_mod_cast hAN
  have Aj : (A : ℝ) ≤ j := by exact_mod_cast hAj
  have hN600 : (600 : ℝ) ≤ N := by linarith
  have hNnat : 600 ≤ N := by exact_mod_cast hN600
  have hj1 : (1 : ℝ) ≤ j := by linarith
  have hjnat : 1 ≤ j := by exact_mod_cast hj1
  have hMN : 8 * M + 8 ≤ N := by
    have : ((8 * M + 8 : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  have hB : Big N j M := ⟨hjnat, hjN, hMN, by omega⟩
  have hδ := hB.de_nonneg
  have hp := hB.p_pos
  have hN0 : (0 : ℝ) < N := by linarith
  have hj0 : (0 : ℝ) < j := by linarith
  have hde : de N j ≤ 1 / j := hB.de_le
  set α := al N j M ε with hα
  set Λ := α + ((j : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 2 : ℝ)) with hΛ
  have α0 : 0 ≤ α := by rw [hα]; unfold al; positivity
  have inv0 : 0 ≤ ((j : ℝ) ^ 2)⁻¹ := by positivity
  have rp0 : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
  have Λ0 : 0 ≤ Λ := by positivity
  have αΛ : α ≤ Λ := by linarith
  have δ2 : de N j ^ 2 ≤ ((j : ℝ) ^ 2)⁻¹ := by
    rw [← inv_pow, ← one_div]
    exact pow_le_pow_left₀ hδ hde 2
  have δ2Λ : de N j ^ 2 ≤ Λ := by linarith
  have rpΛ : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ Λ := by linarith
  have KΛ : K * Λ ≤ 1 / 2 := by
    have h1 : α ≤ 264 * (M : ℝ) ^ 2 / N := by
      rw [hα]; unfold al
      refine div_le_div_of_nonneg_right ?_ hN0.le
      have h2 : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one hj0]; exact hj1
      have := mul_le_mul_of_nonneg_left (show ε + 1 / j ≤ 66 by linarith)
        (show (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 by positivity)
      linarith
    have A0 : (0 : ℝ) < A := by linarith
    have h3 : α ≤ 264 * (M : ℝ) ^ 2 / A :=
      h1.trans (div_le_div_of_nonneg_left (by positivity) A0 AN)
    have h4 : ((j : ℝ) ^ 2)⁻¹ ≤ 1 / A := by
      rw [← one_div]
      refine one_div_le_one_div_of_le A0 (Aj.trans ?_)
      nlinarith
    have h5 : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / A := by
      have : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (N : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_neg_one, ← one_div] at this
      exact this.trans (one_div_le_one_div_of_le A0 AN)
    have h6 : Λ ≤ (264 * (M : ℝ) ^ 2 + 2) / A := by
      have e : (264 * (M : ℝ) ^ 2 + 2) / A = 264 * (M : ℝ) ^ 2 / A + 1 / A + 1 / A := by ring
      rw [e]; linarith
    refine (mul_le_mul_of_nonneg_left h6 K0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ A0]
    linarith
  have hmd : (M : ℝ) * de N j ≤ 1 / 48 := by
    have h48 : 48 * (M : ℝ) ≤ j := by linarith
    refine (mul_le_mul_of_nonneg_left hde Mnn).trans ?_
    rw [mul_one_div, div_le_iff₀ hj0]
    linarith
  set κ := 12 * (2 * α + 12 * (M : ℝ) ^ 2 * de N j ^ 2) with hκ
  set κ' := 1100 * α + 20 * (M : ℝ) ^ 2 * de N j ^ 2 with hκ'
  have κ0 : 0 ≤ κ := by positivity
  have κ'0 : 0 ≤ κ' := by positivity
  have κc : κ ≤ c * Λ := by
    have h1 := mul_le_mul_of_nonneg_left δ2Λ (show (0 : ℝ) ≤ 144 * (M : ℝ) ^ 2 by positivity)
    rw [hκ, hc]; nlinarith
  have κ'c : κ' ≤ (1100 + 20 * (M : ℝ) ^ 2) * Λ := by
    have h1 := mul_le_mul_of_nonneg_left δ2Λ (show (0 : ℝ) ≤ 20 * (M : ℝ) ^ 2 by positivity)
    rw [hκ']; nlinarith
  have cK : 4 * c ≤ K := by
    have : 0 ≤ 6 * (1100 + 20 * (M : ℝ) ^ 2) := by positivity
    rw [hK, hK1, hK12]; nlinarith [sq_nonneg (M : ℝ)]
  have κ4 : κ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right cK Λ0
    linarith
  have αle : α ≤ 1 := by
    have h1 : 1 ≤ K := by
      have : 0 ≤ 20 * (M : ℝ) ^ 2 := by positivity
      rw [hK]; linarith
    have := mul_le_mul_of_nonneg_right h1 Λ0
    linarith
  have k'1 : κ' ≤ 1 / 2 := by
    have : (1100 + 20 * (M : ℝ) ^ 2) * Λ ≤ K * Λ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; have := sq_nonneg (M : ℝ); linarith) Λ0
    linarith
  refine ⟨KΛ, ?_⟩
  -- the chords, once the lower bound is known
  have chords : ∀ (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))), V.card ≤ M0 → Good V E →
      (pr N j / 4) ^ E.card * W j (∅ : Finset (Sym2 (Fin N))) ≤ W j E →
      ∀ u v, u ∈ V → v ∈ V → u ≠ v → s(u, v) ∉ E →
        Rb (M := M) N j V E u v (K * Λ) := by
    intro V E hV hG hLB u v hu hv huv hE
    obtain ⟨g⟩ : Nonempty (Fin 12 ↪ (Vᶜ : Finset (Fin N))) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_fin, Fintype.card_coe, card_compl, Fintype.card_fin]; omega
    set a : ℕ → Fin N := fun i => if h : i < 12 then (g ⟨i, h⟩ : Fin N) else u with ha
    have P : Path V E u v a := by
      refine ⟨hG, hu, hv, huv, hE, fun i hi k hk h => ?_, fun i hi => ?_⟩
      · simp only [ha, dif_pos hi, dif_pos hk] at h
        exact congrArg Fin.val (g.injective (Subtype.ext h))
      · simp only [ha, dif_pos hi]
        exact mem_compl.1 (g _).2
    set B : ℕ → ℝ → Prop := fun m η =>
      Rb (M := M) N j (Vm V a m) (Em E u v a m) (pt u a m) v η with hBd
    have cardm : ∀ m ≤ 12, (Vm V a m).card + 4 ≤ M := by
      intro m hm
      have := Path.card_Vm V a m
      omega
    have stepm : ∀ m, m ≤ 10 → ∀ η, 0 ≤ η → η ≤ 80 → B (m + 2) η →
        B m (2 * pr N j * η + κ') := by
      intro m hm η η0 η80 h
      have e1 : Vm V a (m + 2) = insert (a m) (insert (a (m + 1)) (Vm V a m)) := by
        unfold Vm
        rw [range_add_one, range_add_one, image_insert, image_insert, union_insert,
          union_insert, Finset.insert_comm]
      have em : eP u v a m = s(pt u a m, a m) := by rw [eP, if_pos (by omega)]; rfl
      have em1 : eP u v a (m + 1) = s(a m, a (m + 1)) := by rw [eP, if_pos (by omega)]; rfl
      have e2 : Em E u v a (m + 2)
          = insert s(a m, a (m + 1)) (insert s(pt u a m, a m) (Em E u v a m)) := by
        unfold Em
        rw [range_add_one, range_add_one, image_insert, image_insert, union_insert,
          union_insert, em, em1]
      have new : ∀ i, i < 12 → m ≤ i → a i ∉ Vm V a m := by
        intro i hi hmi h
        rcases mem_union.1 h with h | h
        · exact P.out i hi h
        · obtain ⟨k, hk, e⟩ := mem_image.1 h
          rw [mem_range] at hk
          have := P.inj k (by omega) i hi e
          omega
      have h' : Rb (M := M) N j (insert (a m) (insert (a (m + 1)) (Vm V a m)))
          (insert s(a m, a (m + 1)) (insert s(pt u a m, a m) (Em E u v a m))) (a (m + 1)) v η := by
        rw [← e1, ← e2]; exact h
      have := step (j := j) (M := M) (η := η) hB hε hC αle (hmd.trans (by norm_num)) hp2
        (cardm m (by omega)) (P.good_m (by omega)) (u := pt u a m) (v := v) (a := a m)
        (b := a (m + 1)) (P.pt_mem le_rfl) (P.v_mem m) (P.v_ne (by omega))
        (P.chord_new (by omega))
        (fun e => by have := P.inj m (by omega) (m + 1) (by omega) e; omega)
        (new m (by omega) le_rfl) (new (m + 1) (by omega) (by omega)) η0 η80 h'
      change B m _
      refine ⟨this.1, ?_⟩
      have e : 2 * pr N j * η + κ'
          = 2 * pr N j * η + 1100 * al N j M ε + 20 * (M : ℝ) ^ 2 * de N j ^ 2 := by
        rw [hκ', hα]; ring
      rw [e]; exact this.2
    have six : ∀ η, 0 ≤ η → η ≤ 70 → B 12 η → B 0 ((2 * pr N j) ^ 6 * η + 6 * κ') := by
      intro η η0 η70 h
      set q := 2 * pr N j with hq
      have q0 : 0 ≤ q := by positivity
      have q1 : q ≤ 1 := by rw [hq]; linarith
      have down : ∀ k ≤ 6, B (12 - 2 * k) (q ^ k * η + (∑ i ∈ range k, q ^ i) * κ') := by
        intro k
        induction k with
        | zero => intro _; simpa using h
        | succ k ih =>
          intro hk
          have prev := ih (by omega)
          have s0 : 0 ≤ ∑ i ∈ range k, q ^ i := sum_nonneg fun _ _ => pow_nonneg q0 _
          have sk : (∑ i ∈ range k, q ^ i) ≤ k := by
            refine (sum_le_sum fun i _ => pow_le_one₀ q0 q1).trans ?_
            simp
          have k5 : (k : ℝ) ≤ 5 := by exact_mod_cast (by omega : k ≤ 5)
          have bound : q ^ k * η + (∑ i ∈ range k, q ^ i) * κ' ≤ 80 := by
            have h1 : q ^ k * η ≤ 70 := (mul_le_of_le_one_left η0 (pow_le_one₀ q0 q1)).trans η70
            have h2 := mul_le_mul (sk.trans k5) k'1 κ'0 (by norm_num : (0 : ℝ) ≤ 5)
            linarith
          have e : 12 - 2 * k = (12 - 2 * (k + 1)) + 2 := by omega
          rw [e] at prev
          have := stepm _ (by omega) _
            (add_nonneg (mul_nonneg (pow_nonneg q0 _) η0) (mul_nonneg s0 κ'0)) bound prev
          have es : q * (q ^ k * η + (∑ i ∈ range k, q ^ i) * κ') + κ'
              = q ^ (k + 1) * η + (∑ i ∈ range (k + 1), q ^ i) * κ' := by
            rw [geom_sum_succ (x := q) (n := k)]; ring
          rwa [es] at this
      have res := down 6 le_rfl
      refine ⟨res.1, res.2.trans ?_⟩
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hp.le) (W_nonneg _)
      have : (∑ i ∈ range 6, q ^ i) ≤ 6 := by
        refine (sum_le_sum fun i _ => pow_le_one₀ q0 q1).trans ?_
        simp
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this κ'0)
    have fin : ∀ η, 0 ≤ η → η ≤ 70 → B 12 η → (2 * pr N j) ^ 6 * η ≤ K1 * Λ →
        Rb (M := M) N j V E u v (K * Λ) := by
      intro η η0 η70 h h6
      have res := six η η0 η70 h
      have e0 : Vm V a 0 = V := by simp [Vm]
      have e1 : Em E u v a 0 = E := by simp [Em]
      simp only [hBd, e0, e1] at res
      refine ⟨res.1, res.2.trans ?_⟩
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hp.le) (W_nonneg _)
      have : K * Λ = K1 * Λ + 6 * ((1100 + 20 * (M : ℝ) ^ 2) * Λ) := by rw [hK]; ring
      rw [this]
      exact add_le_add h6 (mul_le_mul_of_nonneg_left κ'c (by norm_num))
    by_cases hreg : j ^ 4 ≤ N ^ 3
    · refine fin 65 (by norm_num) (by norm_num) ?_ ?_
      · change Rb (M := M) N j (Vm V a 12) (Em E u v a 12) (pt u a 12) v 65
        refine ⟨by have := cardm 12 le_rfl; omega, ?_⟩
        have gm := P.good_m (m := 12) le_rfl
        have crude := chord_crude (j := j) hB (cardm 12 le_rfl) gm (P.pt_mem le_rfl) (P.v_mem 12)
          (P.v_ne le_rfl) (P.chord_new le_rfl)
        have x0 := W_nonneg (j := j) (insert s(pt u a 12, v) (Em E u v a 12))
        have w0 := mul_nonneg hp.le (W_nonneg (j := j) (Em E u v a 12))
        have d1 := dg'_lt gm (P.pt_mem (i := 12) le_rfl)
        have d2 := dg'_lt gm (P.v_mem 12)
        have cm := cardm 12 le_rfl
        set μ := 1 - ((dg' (Em E u v a 12) (pt u a 12) : ℝ) + dg' (Em E u v a 12) v) * de N j
          with hμ
        have μ1 : μ ≤ 1 := by
          have := mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ)
            (dg' (Em E u v a 12) (pt u a 12))) (Nat.cast_nonneg (dg' (Em E u v a 12) v))) hδ
          rw [hμ]; linarith
        have μ0 : 0 ≤ μ := by
          have : (dg' (Em E u v a 12) (pt u a 12) : ℝ) + dg' (Em E u v a 12) v ≤ 2 * M := by
            exact_mod_cast (by omega : dg' (Em E u v a 12) (pt u a 12)
              + dg' (Em E u v a 12) v ≤ 2 * M)
          have := mul_le_mul_of_nonneg_right this hδ
          rw [hμ]; linarith
        have h1 := mul_le_mul_of_nonneg_left μ1 w0
        have h2 := mul_nonneg w0 μ0
        rw [abs_le]; constructor <;> nlinarith
      · have hpN : pr N j ≤ 2 * j / N := by
          rw [pr, div_le_div_iff₀ hB.d_pos hN0]
          have := mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ 2 * (N - 1) by linarith) hj0.le
          linarith
        have h1 : (2 * pr N j) ^ 6 ≤ 4096 * ((j : ℝ) / N) ^ 6 := by
          have : 2 * pr N j ≤ 4 * ((j : ℝ) / N) := by
            have e : 4 * ((j : ℝ) / N) = 2 * (2 * j / N) := by ring
            rw [e]; linarith
          refine (pow_le_pow_left₀ (by positivity) this 6).trans_eq ?_
          ring
        have h2 : ((j : ℝ) / N) ^ 6 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have j4 : (j : ℝ) ^ 4 ≤ (N : ℝ) ^ 3 := by exact_mod_cast hreg
          have sqb : (((j : ℝ) / N) ^ 6) ^ 2 ≤ ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 := by
            have e : ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = ((N : ℝ) ^ 3)⁻¹ := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hN0.le,
                show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg hN0.le, Real.rpow_natCast]
            have j12 : (j : ℝ) ^ 12 ≤ (N : ℝ) ^ 9 := by
              have := pow_le_pow_left₀ (by positivity) j4 3
              rwa [← pow_mul, ← pow_mul] at this
            rw [e, ← pow_mul, div_pow, ← one_div, div_le_div_iff₀ (by positivity)
              (by positivity), one_mul]
            have := mul_le_mul_of_nonneg_right j12 (pow_nonneg hN0.le 3)
            rwa [← pow_add] at this
          have a0 : 0 ≤ ((j : ℝ) / N) ^ 6 := by positivity
          have := abs_le_of_sq_le_sq sqb rp0
          rwa [abs_of_nonneg a0] at this
        have h3 : (2 * pr N j) ^ 6 * 65 ≤ 65 * 4096 * Λ := by
          have := h1.trans (mul_le_mul_of_nonneg_left (h2.trans rpΛ) (by norm_num))
          linarith
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ Λ0)
        rw [hK1]; linarith
    · set η := 2 * ((25 ^ 12 + 1) * (N : ℝ) ^ (-(3 / 2 : ℝ)) + 8193 * κ
        + 12 * (M : ℝ) ^ 2 * de N j ^ 2) with hη
      have η0 : 0 ≤ η := by positivity
      have ηK : η ≤ K12 * Λ := by
        have h1 := mul_le_mul_of_nonneg_left rpΛ (show (0 : ℝ) ≤ 25 ^ 12 + 1 by positivity)
        have h2 := mul_le_mul_of_nonneg_left κc (show (0 : ℝ) ≤ 8193 by norm_num)
        have h3 := mul_le_mul_of_nonneg_left δ2Λ (show (0 : ℝ) ≤ 12 * (M : ℝ) ^ 2 by positivity)
        have e : K12 * Λ = 2 * ((25 ^ 12 + 1) * Λ + 8193 * (c * Λ) + 12 * (M : ℝ) ^ 2 * Λ) := by
          rw [hK12]; ring
        rw [e, hη]
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (by norm_num)
      have η70 : η ≤ 70 := by
        have : K12 * Λ ≤ K * Λ := by
          refine mul_le_mul_of_nonneg_right ?_ Λ0
          have : 0 ≤ 6 * (1100 + 20 * (M : ℝ) ^ 2) := by positivity
          rw [hK, hK1]; linarith
        linarith
      refine fin η η0 η70 ?_ ?_
      swap
      · have q1 : (2 * pr N j) ^ 6 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
        refine (mul_le_of_le_one_left η0 q1).trans (ηK.trans ?_)
        exact mul_le_mul_of_nonneg_right (by rw [hK1]; linarith) Λ0
      -- the dense regime
      set x : ℝ := (N : ℝ) ^ (1 / 20 : ℝ) with hx
      have x1 : 1 ≤ x := Real.one_le_rpow (by linarith) (by norm_num)
      have x0 : 0 < x := by linarith
      have xN : x ^ 20 = (N : ℝ) := by
        rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        norm_num
      have xr : (N : ℝ) ^ (-(3 / 2 : ℝ)) = (x ^ 30)⁻¹ := by
        rw [hx, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 20 : ℝ)) 30, ← Real.rpow_mul hN0.le,
          show (1 / 20 : ℝ) * ((30 : ℕ) : ℝ) = 3 / 2 by norm_num, Real.rpow_neg hN0.le]
      have x11 : (x ^ 11) ^ 2 = (N : ℝ) ^ (11 / 10 : ℝ) := by
        rw [← pow_mul, hx, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 20 : ℝ)) (11 * 2),
          ← Real.rpow_mul hN0.le]
        norm_num
      have t16 : 16 ≤ x ^ 11 := by
        have h1 : (600 : ℝ) ≤ x ^ 20 := by rw [xN]; exact hN600
        have h2 : (16 : ℝ) ^ 20 ≤ (x ^ 11) ^ 20 := by
          have h3 := pow_le_pow_left₀ (by norm_num) h1 11
          rw [← pow_mul] at h3 ⊢
          have h4 : (16 : ℝ) ^ 20 ≤ 600 ^ 11 := by norm_num
          exact h4.trans (h3.trans_eq (by ring))
        exact le_of_pow_le_pow_left₀ (by norm_num) (pow_nonneg x0.le _) h2
      have pN : 1 / (N : ℝ) ≤ pr N j := by
        rw [pr, div_le_div_iff₀ hN0 hB.d_pos]
        have := mul_le_mul_of_nonneg_right hj1 hN0.le
        linarith
      have px : (x ^ 5)⁻¹ ≤ pr N j := by
        have h1 : (j : ℝ) / N ≤ pr N j := by
          rw [pr]; exact div_le_div_of_nonneg_left hj0.le hB.d_pos (by linarith)
        refine le_trans ?_ h1
        have j4 : (N : ℝ) ^ 3 ≤ (j : ℝ) ^ 4 := by exact_mod_cast (not_le.1 hreg).le
        refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
        rw [inv_pow, ← pow_mul, div_pow, show 5 * 4 = 20 from rfl, xN, ← one_div,
          div_le_div_iff₀ hN0 (by positivity), one_mul]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right j4 hN0.le)
        rw [← pow_succ]
      set s := N / 24 with hs
      have hs12 : 12 * s + M ≤ N := by omega
      have hs0 : 0 < s := by omega
      have sN : x ^ 20 / 25 ≤ (s : ℝ) := by
        have : N ≤ 25 * s := by omega
        have : (N : ℝ) ≤ 25 * s := by exact_mod_cast this
        rw [xN]; linarith
      have bound := P.cyc_bound (j := j) (M := M) hB (by omega) hs12 hs0 (t := x ^ 11) (by positivity)
      set w := W j E with hw
      set bad := (regs N j).filter fun G => ¬Nice (pr N j) (x ^ 11) G.edgeFinset with hbad
      have w0 : 0 ≤ w := W_nonneg _
      have main : (x ^ 11) ^ 13 / (s : ℝ) ^ 12 ≤ 25 ^ 12 * (x ^ 30)⁻¹ * pr N j ^ 13 := by
        have h1 : (x ^ 20 / 25) ^ 12 ≤ (s : ℝ) ^ 12 := pow_le_pow_left₀ (by positivity) sN 12
        have h2 : ((x ^ 5)⁻¹) ^ 13 ≤ pr N j ^ 13 := pow_le_pow_left₀ (by positivity) px 13
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
        have e1 : (x ^ 11) ^ 13 / (x ^ 20 / 25) ^ 12 = 25 ^ 12 * (x ^ 97)⁻¹ := by
          have : x ^ 240 = x ^ 143 * x ^ 97 := by rw [← pow_add]
          rw [div_pow, ← pow_mul, ← pow_mul, show 11 * 13 = 143 from rfl,
            show 20 * 12 = 240 from rfl, this]
          field_simp
        have e2 : 25 ^ 12 * (x ^ 30)⁻¹ * ((x ^ 5)⁻¹) ^ 13 = 25 ^ 12 * (x ^ 95)⁻¹ := by
          rw [inv_pow, ← pow_mul, mul_assoc, ← mul_inv, ← pow_add]
        rw [e1, e2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ x1 (by norm_num))
      have tail : (bad.card : ℝ) ≤ (x ^ 30)⁻¹ * pr N j ^ 13 * w := by
        have nt := norm_tail (N := N) (j := j) (by omega) hjnat (by omega) hpar t16
        change (bad.card : ℝ) ≤ _ at nt
        set R := W j (∅ : Finset (Sym2 (Fin N))) with hR
        have R0 : 0 ≤ R := W_nonneg _
        have RR : ((regs N j).card : ℝ) = R := by rw [hR, W_empty]
        rw [RR] at nt
        set n := E.card with hn
        have nM : n ≤ M ^ 2 := by
          have sub : E ⊆ V.sym2 := by
            intro e he
            exact mem_sym2_iff.2 fun y hy => (hG e he).2 y hy
          have h1 := card_le_card sub
          rw [card_sym2, Nat.choose_two_right] at h1
          have h2 : (V.card + 1) * (V.card + 1 - 1) / 2 ≤ M ^ 2 := by
            rw [Nat.add_sub_cancel]
            refine Nat.div_le_of_le_mul ?_
            have : V.card + 1 ≤ M := by omega
            have := Nat.mul_le_mul this (show V.card ≤ M by omega)
            nlinarith
          exact h1.trans h2
        have expo : 9 * N + (15 + 2 * n) ≤ 10 * N := by
          have h2 : ((2 * M ^ 2 + 15 : ℕ) : ℝ) ≤ N := by
            push_cast
            have : 0 ≤ 48 * (M : ℝ) := by positivity
            linarith
          have : 2 * M ^ 2 + 15 ≤ N := by exact_mod_cast h2
          omega
        have key : (N : ℝ) ^ (9 * N) * Real.exp (-((x ^ 11) ^ 2 / 1024))
            ≤ ((N : ℝ) ^ (15 + 2 * n))⁻¹ := by
          rw [← one_div, le_div_iff₀ (by positivity), mul_right_comm, ← pow_add]
          have h1 : (N : ℝ) ^ (9 * N + (15 + 2 * n)) ≤ (N : ℝ) ^ (10 * N) :=
            pow_le_pow_right₀ (by linarith) expo
          have h2 : (N : ℝ) ^ (10 * N) = Real.exp (10 * N * Real.log N) := by
            have := Real.exp_nat_mul (Real.log N) (10 * N)
            rw [Real.exp_log hN0] at this
            rw [← this]; push_cast; ring_nf
          refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
          rw [h2, ← Real.exp_add]
          refine Real.exp_le_one_iff.2 ?_
          rw [x11]; linarith
        have small : ((N : ℝ) ^ (15 + 2 * n))⁻¹
            ≤ (x ^ 30)⁻¹ * pr N j ^ 13 * (pr N j / 4) ^ n := by
          have e : ((N : ℝ) ^ (15 + 2 * n))⁻¹
              = ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ)⁻¹) ^ 13 * (((N : ℝ) ^ 2)⁻¹) ^ n := by
            rw [inv_pow, inv_pow, ← pow_mul, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
          rw [e]
          have h1 : ((N : ℝ) ^ 2)⁻¹ ≤ (x ^ 30)⁻¹ := by
            rw [← xr, ← Real.rpow_natCast, ← Real.rpow_neg hN0.le]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have h2 : (N : ℝ)⁻¹ ≤ pr N j := by rw [← one_div]; exact pN
          have h3 : ((N : ℝ) ^ 2)⁻¹ ≤ pr N j / 4 := by
            have h4 : ((N : ℝ) ^ 2)⁻¹ ≤ (N : ℝ)⁻¹ / 4 := by
              rw [inv_eq_one_div, inv_eq_one_div, div_div,
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            exact h4.trans (div_le_div_of_nonneg_right h2 (by norm_num))
          refine mul_le_mul (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 13)
            (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) h3 n)
            (by positivity) (by positivity)
        refine nt.trans ?_
        refine (mul_le_mul_of_nonneg_right (key.trans small) R0).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hLB (by positivity)
      have cycle : |cyc j E u v a| ≤ (25 ^ 12 + 1) * (N : ℝ) ^ (-(3 / 2 : ℝ))
          * pr N j ^ 13 * W j E := by
        refine bound.trans ?_
        rw [← hw, xr]
        have h1 := mul_le_mul_of_nonneg_right main w0
        refine (add_le_add h1 tail).trans_eq ?_
        ring
      exact P.close hB hε hC hα (by omega) hmd (hκ ▸ κ4) (by positivity) cycle
  intro V E hV hG
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    have LB : (pr N j / 4) ^ n * W j (∅ : Finset (Sym2 (Fin N))) ≤ W j E := by
      rcases E.eq_empty_or_nonempty with h0 | ⟨e, he⟩
      · subst h0
        rw [card_empty] at hn
        subst hn
        simp
      have hg := hG e he
      induction e using Sym2.inductionOn with
      | hf u v =>
        have huv : u ≠ v := by simpa using hg.1
        have hu := hg.2 u (Sym2.mem_mk_left _ _)
        have hv := hg.2 v (Sym2.mem_mk_right _ _)
        set E' := E.erase s(u, v) with hE'
        have hEE : E = insert s(u, v) E' := (insert_erase he).symm
        have hc : E'.card + 1 = n := by rw [hE', card_erase_add_one he, hn]
        have G' : Good V E' := fun e he' => hG e (mem_of_mem_erase he')
        have IH := ih E'.card (by omega) E' G' rfl
        have ch := (IH.2 u v hu hv huv (notMem_erase _ _)).2
        have d1 := dg'_lt G' hu
        have d2 := dg'_lt G' hv
        set μ := 1 - ((dg' E' u : ℝ) + dg' E' v) * de N j with hμ
        have μ34 : 3 / 4 ≤ μ := by
          have : (dg' E' u : ℝ) + dg' E' v ≤ 2 * M := by
            exact_mod_cast (by omega : dg' E' u + dg' E' v ≤ 2 * M)
          have := mul_le_mul_of_nonneg_right this hδ
          rw [hμ]; linarith
        have w0 := W_nonneg (j := j) E'
        have low : pr N j / 4 * W j E' ≤ W j E := by
          have h1 := (abs_le.1 ch).1
          rw [← hEE] at h1
          have h2 := mul_le_mul_of_nonneg_left (show 1 / 4 ≤ μ - K * Λ by linarith)
            (mul_nonneg hp.le w0)
          linarith
        refine le_trans ?_ low
        rw [← hc, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left IH.1 (by positivity)
    exact ⟨LB, fun u v hu hv huv hE => chords V E hV hG (hn ▸ LB) u v hu hv huv hE⟩

end

end OneFactorizations.Inclusion
