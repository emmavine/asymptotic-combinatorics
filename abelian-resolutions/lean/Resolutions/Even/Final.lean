module

public import Resolutions.Even.Main

/-!
# `StepEven`
-/

@[expose] public section

namespace Resolutions.EvenP

open Finset
open scoped Classical

/-- From `n = |W| = N + 1` to `N`, with an error `log q!`, `q ≤ N`. -/
theorem shift {c C0 : ℝ} (c0 : 0 < c) (c4 : c ≤ 1 / 4) (C00 : 0 ≤ C0) (N q n R : ℕ) (N3 : 3 ≤ N) (qN : q ≤ N)
    (q1 : 1 ≤ q) (nN : n = N + 1)
    (est : |Real.log R - (N : ℝ) * (N - 1) / 6 * (Real.log (n / 2) - 3)| ≤
      C0 * (n : ℝ) ^ (2 - c) + Real.log q.factorial) :
    Estimate c (4 * C0 + 3) N R := by
  have N3R : (3 : ℝ) ≤ N := by exact_mod_cast N3
  have N0 : (0 : ℝ) < N := by linarith
  have N1 : (1 : ℝ) ≤ N := by linarith
  have nR : (n : ℝ) = N + 1 := by exact_mod_cast nN
  set P := (N : ℝ) ^ (2 - c) with hP
  have NP : (N : ℝ) ≤ P := by
    have := Real.rpow_le_rpow_of_exponent_le N1 (show (1 : ℝ) ≤ 2 - c by linarith)
    rwa [Real.rpow_one] at this
  have P0 : 0 ≤ P := by positivity
  have fle : Real.log (q.factorial : ℝ) ≤ 2 * P := by
    have h : (q.factorial : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast q.factorial_le_pow
    have a := Real.log_le_log (by exact_mod_cast q.factorial_pos) h
    rw [Real.log_pow] at a
    have q1' : (1 : ℝ) ≤ q := by exact_mod_cast q1
    have qN' : (q : ℝ) ≤ N := by exact_mod_cast qN
    have l : Real.log q ≤ Real.log N := Real.log_le_log (by linarith) qN'
    have r : Real.log N ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) :=
      (Real.log_le_rpow_div N0.le (show (0 : ℝ) < 1 / 2 by norm_num)).trans (le_of_eq (by ring))
    have b : (q : ℝ) * Real.log q ≤ N * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul qN' (l.trans r) (Real.log_nonneg q1') N0.le
    have P32 : (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ P := by
      have e : (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 + 1 / 2 : ℝ) := by
        rw [Real.rpow_add N0, Real.rpow_one]
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le N1 (by linarith)
    have e : (N : ℝ) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) = 2 * (N * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
    linarith
  have n0 : (0 : ℝ) < n := by rw [nR]; linarith
  have ln1 : Real.log (N / 2) ≤ Real.log (n / 2) :=
    Real.log_le_log (by positivity) (by rw [nR]; linarith)
  have ln2 : Real.log (n / 2) - Real.log (N / 2) ≤ 1 / N := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have e : (n / 2 : ℝ) / (N / 2) = n / N := by field_simp
    rw [e]
    refine (Real.log_le_sub_one_of_pos (div_pos n0 N0)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ N0, add_mul, one_div_mul_cancel N0.ne', nR]
    linarith
  set B : ℝ := (N : ℝ) * (N - 1) / 6 with hB
  have B0 : 0 ≤ B := by
    have : (0 : ℝ) ≤ N - 1 := by linarith
    positivity
  have shift : B * (Real.log (n / 2) - Real.log (N / 2)) ≤ P := by
    refine (mul_le_mul_of_nonneg_left ln2 B0).trans (le_trans ?_ NP)
    rw [mul_one_div, div_le_iff₀ N0, hB]
    nlinarith
  have shift0 : 0 ≤ B * (Real.log (n / 2) - Real.log (N / 2)) := mul_nonneg B0 (by linarith)
  have pw : (n : ℝ) ^ (2 - c) ≤ 4 * P := by
    have b : (n : ℝ) ^ (2 - c) ≤ (2 * N : ℝ) ^ (2 - c) :=
      Real.rpow_le_rpow n0.le (by rw [nR]; linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) N0.le] at b
    have d : (2 : ℝ) ^ (2 - c) ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show 2 - c ≤ ((2 : ℕ) : ℝ) by
        push_cast; linarith)
      rw [Real.rpow_natCast] at this
      norm_num at this ⊢
      exact this
    exact b.trans (mul_le_mul_of_nonneg_right d P0)
  have C0P := mul_le_mul_of_nonneg_left pw C00
  unfold Estimate
  rw [← hB, ← hP]
  rw [abs_le] at est
  have split : B * (Real.log (n / 2) - 3) =
      B * (Real.log (N / 2) - 3) + B * (Real.log (n / 2) - Real.log (N / 2)) := by ring
  rw [abs_le]
  constructor <;> linarith [est.1, est.2]

theorem stepEven : StepEven := by
  intro upper main
  obtain ⟨c, c0, main⟩ := main
  obtain ⟨C1, n1, lo⟩ := main 7
  obtain ⟨C2, n2, hi⟩ := upper 7
  refine ⟨min c (1 / 4), lt_min c0 (by norm_num), 4 * max (max C1 C2) 0 + 3, n1 + n2 + 3, fun d hd => ?_⟩
  have d3 : 3 ≤ d := by omega
  set W := Fin (2 * d + 1) → ZMod 2 with hW
  set V := pgPoints (2 * d + 1) with hV
  set E := pgLines (2 * d + 1) with hE
  have cW : Fintype.card W = 2 ^ (2 * d + 1) := by
    show Fintype.card (Fin (2 * d + 1) → ZMod 2) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  set D : ℕ := 2 ^ (2 * d) - 1 with hD
  set q : ℕ := 2 ^ (2 * d) + 2 with hq
  have big : 64 ≤ 2 ^ (2 * d) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 6 ≤ 2 * d by omega)
    simpa using this
  have dbl : 2 ^ (2 * d + 1) = 2 * 2 ^ (2 * d) := by rw [pow_succ, mul_comm]
  have large : n1 + n2 ≤ 2 ^ (2 * d) := by
    have a := (2 * d).lt_two_pow_self
    omega
  have cV : V.card = 2 * D + 1 := by
    rw [hV]
    unfold pgPoints
    rw [card_erase_of_mem (mem_univ _), card_univ]
    have : Fintype.card (Fin (2 * d + 1) → ZMod 2) = 2 ^ (2 * d + 1) := cW
    omega
  have mod3 : 2 ^ (2 * d) % 3 = 1 := by
    have h1 : (2 ^ 2) ^ d % 3 = 1 := by rw [Nat.pow_mod]; simp
    rw [pow_mul]; exact h1
  have two : ∀ w : W, w + w = 0 := fun w => funext fun i => CharTwo.add_self_eq_zero (w i)
  have mV : ∀ w : W, w ∈ V ↔ w ≠ 0 := fun w => by simp [hV, pgPoints, W]
  have degs : ∀ v ∈ V, deg E v = D := by
    intro v hv
    refine FinalP.deg_lines V v hv _ cV rfl fun w hw => ?_
    obtain ⟨wv, wV⟩ := mem_erase.1 hw
    have v0 := (mV v).1 hv
    have w0 := (mV w).1 wV
    have neg : -(v + w) = v + w := neg_eq_of_add_eq_zero_left (two _)
    rw [neg, mV]
    refine ⟨fun a => wv ?_, fun a => w0 (add_left_cancel (a.trans (add_zero v).symm)),
      fun a => v0 (add_right_cancel (a.trans (zero_add w).symm))⟩
    have : v + w = v + v := a.trans (two v).symm
    exact add_left_cancel this
  have trip : ∀ t ∈ E, t ⊆ V ∧ t.card = 3 ∧ ∑ x ∈ t, x = 0 := by
    intro t ht
    obtain ⟨a, b⟩ := mem_filter.1 ht
    exact ⟨(mem_powersetCard.1 a).1, (mem_powersetCard.1 a).2, b⟩
  have sW : ∑ w : W, w = 0 := by
    have : Nontrivial (Fin (2 * d + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    funext i
    rw [Finset.sum_apply, Pi.zero_apply]
    obtain ⟨j, ji⟩ := exists_ne i
    refine sum_involution (fun w _ => w + Pi.single j 1) (fun w _ => ?_) (fun w _ _ a => ?_)
      (fun _ _ => mem_univ _) (fun w _ => ?_)
    · rw [Pi.add_apply, Pi.single_eq_of_ne ji.symm, add_zero]
      exact CharTwo.add_self_eq_zero _
    · have := congrFun a j
      rw [Pi.add_apply, Pi.single_eq_same] at this
      exact one_ne_zero (add_left_cancel (this.trans (add_zero _).symm))
    · rw [add_assoc, two, add_zero]
  have sV : ∑ v ∈ V, v = 0 := by
    have e := sum_erase (univ : Finset W) (f := fun w : W => w) (a := 0) rfl
    exact e.trans sW
  have z : (0 : W) ∉ V := fun h => (mV 0).1 h rfl
  have cE : E.card * 3 = V.card * D := by
    have s : ∑ v ∈ V, deg E v = ∑ e ∈ E, e.card := by
      unfold Resolutions.deg
      have a : ∀ v : W, (E.filter fun t => v ∈ t).card = ∑ e ∈ E, if v ∈ e then 1 else 0 := fun v => card_filter _ _
      rw [sum_congr rfl fun v _ => a v, sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 (trip e he).1]
      rfl
    rw [sum_congr rfl degs, sum_congr rfl fun e he => (trip e he).2.1, sum_const, sum_const, smul_eq_mul,
      smul_eq_mul] at s
    exact s.symm
  have first : ∀ P, IsColouring E P → q ≤ P.card := by
    intro P hP
    have h := many_classes (V := V) (E := E) (D := D) cV (by omega) (by omega) z sV trip cE hP
    omega
  refine ⟨first, ?_⟩
  -- the sets of gaps
  set H := Fin (2 * d - 1) → ZMod 2 with hH
  have cH : Fintype.card H = 2 ^ (2 * d - 1) := by
    show Fintype.card (Fin (2 * d - 1) → ZMod 2) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have half : 2 * Fintype.card H = 2 ^ (2 * d) := by
    rw [cH, ← pow_succ']
    congr 1
    omega
  obtain ⟨U', U0, Uc, Us, Ucnt⟩ := gaps_exist H (fun h => funext fun i => CharTwo.add_self_eq_zero (h i))
    (by omega) (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e⟩ : Nonempty ((H × Q) ≃+ W) := by
    have f : Module.finrank (ZMod 2) (H × Q) = Module.finrank (ZMod 2) W := by
      show Module.finrank (ZMod 2) ((Fin (2 * d - 1) → ZMod 2) × (ZMod 2 × ZMod 2)) =
        Module.finrank (ZMod 2) (Fin (2 * d + 1) → ZMod 2)
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_self]
      omega
    exact ⟨(LinearEquiv.ofFinrankEq _ _ f).toAddEquiv⟩
  have qc : 2 * Fintype.card H + 2 = q := by omega
  set num : Fin q ≃ Fin (2 * Fintype.card H + 2) := finCongr qc.symm with hnum
  set U : Fin q → Finset W := fun i => (U' (num i)).image e with hU
  have Ucard : ∀ i, (U i).card = 4 ∨ (U i).card = 7 := fun i => by
    simp only [hU, card_image_of_injective _ e.injective]; exact Uc _
  have Usub : ∀ i, U i ⊆ V := by
    intro i w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
    rw [mV, Ne, AddEquiv.map_eq_zero_iff]
    exact fun h => U0 (num i) (h ▸ hu)
  have Usum : ∀ i, ∑ w ∈ U i, w = 0 := fun i => by
    simp only [hU]
    rw [sum_image fun a _ b _ h => e.injective h, ← map_sum, Us, map_zero]
  have cnt : ∀ v ∈ V, (univ.filter fun i => v ∈ U i).card = 3 := by
    intro v hv
    have v0 : e.symm v ≠ 0 := by
      rw [Ne, AddEquiv.map_eq_zero_iff]; exact (mV v).1 hv
    rw [← Ucnt (e.symm v) v0]
    refine card_equiv num fun i => ?_
    have key : v ∈ U i ↔ e.symm v ∈ U' (num i) := by
      simp only [hU, mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩; rwa [AddEquiv.symm_apply_apply]
      · exact fun h => ⟨_, h, e.apply_symm_apply v⟩
    simp only [mem_filter, mem_univ, true_and]
    exact key
  have SV : ∀ i, (V \ U i).card + (U i).card = V.card := fun i => card_sdiff_add_card_eq_card (Usub i)
  have bal : ∀ i, Balanced (V \ U i) := by
    intro i
    refine ⟨?_, ?_⟩
    · have a := SV i
      rcases Ucard i with h | h <;> omega
    · have h := sum_sdiff (f := fun w : W => w) (Usub i)
      rw [Usum i, add_zero, sV] at h
      exact h
  have sys : ZeroSumSystem 7 V E := by
    refine ⟨trip, ?_, fun v hv => ?_, Or.inr two⟩
    · rw [card_compl, cW, cV]; omega
    · rw [cW, degs v hv]; omega
  have qD : q = D + 3 := by omega
  have gaps : Gaps 7 V E U := by
    refine ⟨Usub, fun i => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rcases Ucard i with h | h <;> omega
    · rw [cnt v hv, degs v hv, Fintype.card_fin]; omega
    · rw [cnt v hv]; omega
  obtain ⟨pos, est⟩ := lo W (Fin q) V E U (by omega) sys gaps bal
  -- the two bounds
  have ne : ∀ i, (V \ U i).Nonempty := by
    intro i
    refine card_pos.1 ?_
    have a := SV i
    rcases Ucard i with h | h <;> omega
  have low := families_le (E := E) (fun i => V \ U i) ne
  have up := colourings_le (E := E) (q := q) (K := 7) (D := D) degs (by omega)
  have numpos : 0 < numColourings E q := Nat.pos_of_mul_pos_right (lt_of_lt_of_le pos low)
  have packpos := lt_of_lt_of_le (Nat.mul_pos numpos (Nat.factorial_pos q)) up
  have high := hi W (Fin q) V E (by omega) sys (by rw [Fintype.card_fin, cW]; omega) packpos
  -- logarithms
  have fpos : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  have npos : (0 : ℝ) < numColourings E q := by exact_mod_cast numpos
  have l1 : Real.log (numFamilies E fun i => V \ U i) ≤ Real.log (numColourings E q) + Real.log q.factorial := by
    rw [← Real.log_mul npos.ne' fpos.ne']
    exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast low)
  have l2 : Real.log (numColourings E q) + Real.log q.factorial ≤
      Real.log (Nat.card {f : {e // e ∈ E} → Fin q // IsPacking 7 V E f}) := by
    rw [← Real.log_mul npos.ne' fpos.ne']
    exact Real.log_le_log (mul_pos npos fpos) (by exact_mod_cast up)
  set N : ℕ := 2 ^ (2 * d + 1) - 1 with hN
  set n := Fintype.card W with hn
  have nN : n = N + 1 := by omega
  have NV : V.card = N := by omega
  have cER : (E.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 6 := by
    have h : (E.card : ℝ) * 3 = (N : ℝ) * D := by
      rw [← NV]; exact_mod_cast cE
    have DR : 2 * (D : ℝ) + 1 = N := by
      rw [← NV]; exact_mod_cast cV.symm
    have : (D : ℝ) = ((N : ℝ) - 1) / 2 := by linarith
    rw [this] at h
    linear_combination h / 3
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set C0 := max (max C1 C2) 0 with hC0
  have a1 : C1 * (n : ℝ) ^ (2 - c) ≤ C0 * (n : ℝ) ^ (2 - min c (1 / 4)) :=
    mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le n1' (by linarith [min_le_left c (1 / 4)])) (by positivity) (le_max_right _ _)
  have a2 : C2 * (n : ℝ) ^ (2 - 1 / 4 : ℝ) ≤ C0 * (n : ℝ) ^ (2 - min c (1 / 4)) :=
    mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le n1' (by linarith [min_le_right c (1 / 4)])) (by positivity) (le_max_right _ _)
  have lf : 0 ≤ Real.log (q.factorial : ℝ) := Real.log_natCast_nonneg _
  refine shift (lt_min c0 (by norm_num)) (min_le_right _ _) (le_max_right _ _) N q n (numColourings E q) (by omega)
    (by omega) (by omega) nN ?_
  rw [← cER, abs_le]
  rw [abs_le] at est
  constructor <;> linarith [est.1, est.2]

end Resolutions.EvenP
