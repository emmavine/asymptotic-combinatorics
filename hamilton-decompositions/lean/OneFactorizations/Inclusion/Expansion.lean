module

public import OneFactorizations.Inclusion.Final

@[expose] public section

/-!
# Prescribed edges: the dense half, by complements
-/

namespace OneFactorizations.Inclusion

open Finset Filter
open scoped Classical Topology

noncomputable section

variable {N j : ℕ}

lemma iota_eq {E S : Finset (Sym2 (Fin N))} (h : S ⊆ E) :
    (iota S : ℝ) = ∑ x, ∑ Q ∈ (E.filter fun e => x ∈ e).powersetCard 2,
      if Q ⊆ S then (1 : ℝ) else 0 := by
  unfold iota
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [choose_dg' h x, sum_boole]

/-- The sum over the subsets containing a given set. -/
lemma sum_supset {α : Type*} [DecidableEq α] {E Q : Finset α} (h : Q ⊆ E) (q : ℝ) :
    ∑ S ∈ E.powerset, (-q) ^ S.card * (if Q ⊆ S then (1 : ℝ) else 0)
      = (-q) ^ Q.card * (1 - q) ^ (E.card - Q.card) := by
  have e : ∑ S ∈ E.powerset, (-q) ^ S.card * (if Q ⊆ S then (1 : ℝ) else 0)
      = ∑ T ∈ (E \ Q).powerset, (-q) ^ (Q.card + T.card) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_bij' (fun S _ => S \ Q) (fun T _ => Q ∪ T) (fun S hS => ?_) (fun T hT => ?_)
      (fun S hS => ?_) (fun T hT => ?_) fun S hS => ?_
    · rw [mem_filter, mem_powerset] at hS
      exact mem_powerset.2 (sdiff_subset_sdiff hS.1 Subset.rfl)
    · rw [mem_powerset] at hT
      exact mem_filter.2 ⟨mem_powerset.2 (union_subset h (hT.trans sdiff_subset)),
        subset_union_left⟩
    · exact union_sdiff_of_subset (mem_filter.1 hS).2
    · rw [mem_powerset] at hT
      refine union_sdiff_cancel_left ?_
      exact disjoint_sdiff.mono_right hT
    · rw [add_comm, card_sdiff_add_card_eq_card (mem_filter.1 hS).2]
  have total := sum_pow_mul_eq_add_pow (-q) 1 (E \ Q)
  simp only [one_pow, mul_one] at total
  rw [e, sum_congr rfl fun T _ => pow_add (-q) Q.card T.card, ← mul_sum, total,
    card_sdiff_of_subset h, neg_add_eq_sub]

/-- The first order term is preserved by inclusion-exclusion. -/
lemma sum_first_order {E : Finset (Sym2 (Fin N))} (q δ δ' : ℝ)
    (hrel : δ' * q ^ 2 = δ * (1 - q) ^ 2) :
    ∑ S ∈ E.powerset, (-q) ^ S.card * (1 - (iota S : ℝ) * δ')
      = (1 - q) ^ E.card * (1 - (iota E : ℝ) * δ) := by
  have z : ∑ S ∈ E.powerset, (-q) ^ S.card = (1 - q) ^ E.card := by
    have := sum_pow_mul_eq_add_pow (-q) 1 E
    simp only [one_pow, mul_one] at this
    rw [this, neg_add_eq_sub]
  have o : (∑ S ∈ E.powerset, (-q) ^ S.card * (iota S : ℝ)) * δ'
      = (iota E : ℝ) * (1 - q) ^ E.card * δ := by
    have e : ∑ S ∈ E.powerset, (-q) ^ S.card * (iota S : ℝ)
        = ∑ x, ∑ Q ∈ (E.filter fun e => x ∈ e).powersetCard 2,
          q ^ 2 * (1 - q) ^ (E.card - 2) := by
      rw [sum_congr rfl fun S hS => by rw [iota_eq (mem_powerset.1 hS), mul_sum], sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun Q hQ => ?_
      rw [mem_powersetCard] at hQ
      rw [sum_supset (hQ.1.trans (filter_subset _ _)), hQ.2, neg_sq]
    have count : (iota E : ℝ) = ∑ x, ∑ _Q ∈ (E.filter fun e => x ∈ e).powersetCard 2, (1 : ℝ) := by
      rw [iota_eq (Subset.refl E)]
      refine sum_congr rfl fun x _ => sum_congr rfl fun Q hQ => ?_
      rw [if_pos ((mem_powersetCard.1 hQ).1.trans (filter_subset _ _))]
    rw [e, count]
    simp only [sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun Q hQ => ?_
    rw [mem_powersetCard] at hQ
    have h2 : 2 ≤ E.card := by
      have := card_le_card (hQ.1.trans (filter_subset _ _))
      omega
    have : (1 - q) ^ E.card = (1 - q) ^ (E.card - 2) * (1 - q) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel h2]
    rw [this]
    linear_combination (1 - q) ^ (E.card - 2) * hrel
  have e : ∀ S ∈ E.powerset, (-q) ^ S.card * (1 - (iota S : ℝ) * δ')
      = (-q) ^ S.card - ((-q) ^ S.card * (iota S : ℝ)) * δ' := fun _ _ => by ring
  rw [sum_congr rfl e, sum_sub_distrib, ← sum_mul, z, o]
  ring

lemma iota_small {S : Finset (Sym2 (Fin N))} (h : S.card ≤ 1) : iota S = 0 := by
  unfold iota
  refine sum_eq_zero fun x _ => Nat.choose_eq_zero_of_lt ?_
  have : dg' S x ≤ S.card := card_filter_le _ _
  omega

set_option maxHeartbeats 2000000 in
/-- The expansion for every edge set, all densities. -/
lemma all_densities (M0 : ℕ) : ∃ C : ℝ, ∃ A : ℕ, ∀ᶠ N : ℕ in atTop, Even N →
    ∀ j : ℕ, A ≤ j → j + 1 ≤ N →
    ∀ (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))), V.card ≤ M0 → Good V E →
      |W j E - pr N j ^ E.card * (1 - (iota E : ℝ) * de N j)
          * W j (∅ : Finset (Sym2 (Fin N)))|
        ≤ pr N j ^ E.card * (C * er N j) * W j (∅ : Finset (Sym2 (Fin N))) := by
  obtain ⟨C, A, C0, A1, h⟩ := sparse M0
  set m := M0 ^ 2 with hm
  set K : ℝ := 2 * C + 4 * (64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4) with hK
  have K0 : 0 ≤ K := by positivity
  set C' : ℝ := max C (2 ^ m * 2 ^ m * K) with hC'
  refine ⟨C', A, ?_⟩
  filter_upwards [eventually_log, eventually_ge_atTop (max (A ^ 4) (max A (16 + 8 * M0 ^ 3)))]
    with N hlog hN hpar j hAj hjN V E hV hG
  have NA4 : A ^ 4 ≤ N := (le_max_left _ _).trans hN
  have NA : A ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have N16 : 16 + 8 * M0 ^ 3 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast (by omega : 16 ≤ N)
  have hN8 : 8 * (M0 : ℝ) ^ 3 ≤ N := by
    exact_mod_cast (by omega : 8 * M0 ^ 3 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hj1 : 1 ≤ j := A1.trans hAj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  have hp : 0 < pr N j := div_pos hj0 hd
  have R0 : 0 ≤ W j (∅ : Finset (Sym2 (Fin N))) := W_nonneg _
  have e0 := er_nonneg N j
  rcases le_or_gt (pr N j) (1 / 2) with hp2 | hp2
  · refine (h N j NA hAj hjN (hpar.mul_right _) hp2 hlog V E hV hG).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le _)) R0
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) e0
  -- the dense half
  set j' := N - 1 - j with hj'
  have jj : j' + j + 1 = N := by omega
  have jj' : (j' : ℝ) + j + 1 = N := by exact_mod_cast jj
  set q := pr N j' with hq
  set p := pr N j with hpd
  have pq : p = 1 - q := by
    rw [hpd, hq, pr, pr, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hd.ne']
    linarith
  have q0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hd.le
  have q2 : q ≤ 1 / 2 := by linarith
  have j'N : j' + 1 ≤ N := by omega
  have par' : Even (N * j') := hpar.mul_right _
  set R := W j (∅ : Finset (Sym2 (Fin N))) with hR
  have RR : W j' (∅ : Finset (Sym2 (Fin N))) = R := by
    have := W_compl (N := N) (j := j) hjN (E := ∅) (by simp)
    rw [← hj'] at this
    simp only [powerset_empty, sum_singleton, card_empty, pow_zero, one_mul] at this
    exact this.symm
  set δ := de N j with hδd
  set δ' := de N j' with hδ'
  have rel : δ' * q ^ 2 = δ * (1 - q) ^ 2 ∨ j' = 0 := by
    rcases eq_or_ne j' 0 with h0 | h0
    · exact Or.inr h0
    left
    have h0' : (j' : ℝ) ≠ 0 := by exact_mod_cast h0
    have ej : (j' : ℝ) = (N : ℝ) - 1 - j := by linarith
    rw [← pq, hδ', hδd, hq, hpd, de, de, pr, pr]
    field_simp
    rw [ej]; ring
  have nM : E.card ≤ m := by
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
  have rp0 : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
  have inv0 : 0 ≤ ((j : ℝ) ^ 2)⁻¹ := by positivity
  have rpe : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ er N j := by unfold er; linarith
  -- `q² ≤ 4 N^{-3/2}` when `j'` is small, and `(q/j')² ≤ N^{-3/2}`
  set x : ℝ := (N : ℝ) ^ (1 / 4 : ℝ) with hx
  have x1 : 1 ≤ x := Real.one_le_rpow (by linarith) (by norm_num)
  have x0 : 0 < x := by linarith
  have xN : x ^ 4 = (N : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have xr : (N : ℝ) ^ (-(3 / 2 : ℝ)) = (x ^ 6)⁻¹ := by
    rw [hx, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hN0.le,
      show (1 / 4 : ℝ) * ((6 : ℕ) : ℝ) = 3 / 2 by norm_num, Real.rpow_neg hN0.le]
  have half : x ^ 4 / 2 ≤ (N : ℝ) - 1 := by rw [xN]; linarith
  have each : ∀ S ∈ E.powerset,
      |W j' S - q ^ S.card * (1 - (iota S : ℝ) * δ') * R| ≤ K * er N j * R := by
    intro S hS
    rw [mem_powerset] at hS
    have gS : Good V S := fun e he => hG e (hS he)
    have RHS0 : 0 ≤ K * er N j * R := mul_nonneg (mul_nonneg K0 e0) R0
    have Sm : S.card ≤ m := (card_le_card hS).trans nM
    rcases Nat.lt_or_ge S.card 2 with h2 | h2
    · rw [iota_small (by omega : S.card ≤ 1), Nat.cast_zero, zero_mul, sub_zero, mul_one]
      rcases Nat.lt_or_ge S.card 1 with h1 | h1
      · have : S = ∅ := card_eq_zero.1 (by omega)
        rw [this, card_empty, pow_zero, one_mul, RR, sub_self, abs_zero]
        exact RHS0
      · obtain ⟨f, rfl⟩ := card_eq_one.1 (by omega : S.card = 1)
        have hg := gS f (mem_singleton_self _)
        induction f using Sym2.inductionOn with
        | hf a b =>
          have hab : a ≠ b := by simpa using hg.1
          have one := W_single (j := j') (N := N) (by omega) hab
          rw [RR] at one
          have : W j' {s(a, b)} = q * R := by
            rw [hq, pr, div_mul_eq_mul_div, eq_div_iff hd.ne', mul_comm]; exact one
          rw [card_singleton, pow_one, this, sub_self, abs_zero]
          exact RHS0
    have qS : q ^ S.card ≤ q ^ 2 := pow_le_pow_of_le_one q0 (by linarith) h2
    have ioS : iota S ≤ M0 ^ 3 * 4 := by
      have out : ∀ y ∉ V, (dg' S y).choose 2 = 0 := by
        intro y hy
        rw [dg'_out gS hy]; rfl
      unfold iota
      rw [← sum_subset (subset_univ V) fun y _ hy => out y hy]
      have : ∀ y ∈ V, (dg' S y).choose 2 ≤ M0 ^ 2 := by
        intro y hy
        refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ 2)
        have := dg'_lt gS hy
        omega
      refine (sum_le_sum this).trans ?_
      rw [sum_const, smul_eq_mul]
      have := Nat.mul_le_mul_right (M0 ^ 2) hV
      have e : M0 * M0 ^ 2 = M0 ^ 3 := by ring
      omega
    have iob : (iota S : ℝ) ≤ (M0 : ℝ) ^ 3 * 4 := by exact_mod_cast ioS
    by_cases hbig : N ≤ j' ^ 4
    · -- the sparse expansion for the complement
      have Aj' : A ≤ j' := (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).1 (NA4.trans hbig)
      have j'0 : (0 : ℝ) < j' := by exact_mod_cast (A1.trans Aj')
      have sp := h N j' NA Aj' j'N par' q2 hlog V S hV gS
      rw [RR, ← hq, ← hδ'] at sp
      refine sp.trans (mul_le_mul_of_nonneg_right ?_ R0)
      have t1 : q ^ S.card * ((j' : ℝ) ^ 2)⁻¹ ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine (mul_le_mul_of_nonneg_right qS (by positivity)).trans ?_
        have e1 : q ^ 2 * ((j' : ℝ) ^ 2)⁻¹ = (((N : ℝ) - 1) ^ 2)⁻¹ := by
          rw [hq, pr]; field_simp
        rw [e1, xr]
        refine inv_anti₀ (by positivity) ?_
        have h1 := pow_le_pow_left₀ (by positivity) half 2
        have x2 : 4 ≤ x ^ 2 := by
          refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
          rw [← pow_mul, show 2 * 2 = 4 from rfl, xN]; linarith
        refine le_trans ?_ h1
        have := mul_le_mul_of_nonneg_left x2 (pow_nonneg x0.le 6)
        have e2 : (x ^ 4 / 2) ^ 2 = x ^ 6 * x ^ 2 / 4 := by ring
        rw [e2]; linarith
      have t2 : q ^ S.card * (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) :=
        mul_le_of_le_one_left rp0 (pow_le_one₀ q0 (by linarith))
      have : q ^ S.card * (C * er N j') ≤ C * (2 * (N : ℝ) ^ (-(3 / 2 : ℝ))) := by
        have e : q ^ S.card * (C * er N j') = C * (q ^ S.card * ((j' : ℝ) ^ 2)⁻¹
            + q ^ S.card * (N : ℝ) ^ (-(3 / 2 : ℝ))) := by unfold er; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (by linarith) C0
      refine this.trans ?_
      have h1 := mul_le_mul_of_nonneg_left rpe (show 0 ≤ 2 * C by positivity)
      have h2' : 2 * C * er N j ≤ K * er N j := by
        refine mul_le_mul_of_nonneg_right ?_ e0
        have : 0 ≤ 4 * (64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4) := by positivity
        rw [hK]; linarith
      linarith
    · -- the complement is very sparse: trivial bounds
      rw [not_le] at hbig
      have j'x : (j' : ℝ) ≤ x := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) x0.le ?_
        rw [xN]; exact_mod_cast hbig.le
      have q4 : q ^ 2 ≤ 4 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have h1 : q ≤ x / (x ^ 4 / 2) := by
          rw [hq, pr]
          exact div_le_div₀ x0.le j'x (by positivity) half
        refine (pow_le_pow_left₀ q0 h1 2).trans_eq ?_
        rw [xr]; field_simp; ring
      have δ'1 : |δ'| ≤ 1 := by
        have d1 : 1 / ((N : ℝ) - 1) ≤ 1 := by rw [div_le_one hd]; linarith
        have d0 : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
        have a : 0 ≤ 1 / (j' : ℝ) ∧ 1 / (j' : ℝ) ≤ 1 := by
          refine ⟨by positivity, ?_⟩
          rcases Nat.eq_zero_or_pos j' with h0 | h0
          · rw [h0]; simp
          have : (1 : ℝ) ≤ j' := by exact_mod_cast h0
          rw [div_le_one (by linarith)]; exact this
        rw [hδ', de, abs_le]; constructor <;> linarith [a.1, a.2]
      have small : W j' S ≤ 64 ^ m * q ^ 2 * R := by
        rcases Nat.eq_zero_or_pos j' with h0 | h0
        · obtain ⟨f, hf⟩ := card_pos.1 (by omega : 0 < S.card)
          have hg := gS f hf
          induction f using Sym2.inductionOn with
          | hf a b =>
            have hab : a ≠ b := by simpa using hg.1
            have one := W_single (j := j') (N := N) (by omega) hab
            have z : W j' {s(a, b)} = 0 := by
              rw [h0, Nat.cast_zero, zero_mul] at one
              rw [h0]
              exact (mul_eq_zero.1 one).resolve_left hd.ne'
            have le : W j' S ≤ W j' {s(a, b)} := by
              refine sum_le_sum fun G _ => ?_
              have e : has G S = ind G s(a, b) * has G (S.erase s(a, b)) := by
                rw [← has_insert, insert_erase hf]
              have e1 : has G {s(a, b)} = ind G s(a, b) := by simp [has]
              rw [e, e1]
              exact mul_le_of_le_one_right (ind_nonneg _ _) (has_le_one _ _)
            rw [z] at le
            exact le.trans (mul_nonneg (by positivity) R0)
        have hB : Big N j' (M0 + 4) := by
          refine ⟨h0, j'N, ?_, by omega⟩
          have : M0 ≤ M0 ^ 3 := Nat.le_self_pow (by norm_num) _
          have : 8 * (M0 + 4) + 8 ≤ 40 + 8 * M0 := by omega
          rcases Nat.lt_or_ge M0 2 with h | h
          · interval_cases M0 <;> omega
          have : 4 * M0 ≤ M0 ^ 3 := by
            have := Nat.mul_le_mul_right M0 (Nat.mul_le_mul h h)
            have e : M0 * M0 * M0 = M0 ^ 3 := by ring
            omega
          omega
        have crude : ∀ T : Finset (Sym2 (Fin N)), Good V T → W j' T ≤ (64 * q) ^ T.card * R := by
          intro T
          induction T using Finset.induction with
          | empty => intro _; simp [RR]
          | insert f T hfT ih =>
            intro gT
            have gT' : Good V T := fun e he => gT e (mem_insert_of_mem he)
            have hg := gT f (mem_insert_self _ _)
            induction f using Sym2.inductionOn with
            | hf a b =>
              have hab : a ≠ b := by simpa using hg.1
              have c := chord_crude (j := j') hB (by omega : V.card + 4 ≤ M0 + 4) gT'
                (hg.2 a (Sym2.mem_mk_left _ _)) (hg.2 b (Sym2.mem_mk_right _ _)) hab hfT
              rw [card_insert_of_notMem hfT, pow_succ', mul_assoc]
              exact c.trans (mul_le_mul_of_nonneg_left (ih gT') (by positivity))
        refine (crude S gS).trans (mul_le_mul_of_nonneg_right ?_ R0)
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) Sm) qS (pow_nonneg q0 _)
          (by positivity)
      have W0 : 0 ≤ W j' S := W_nonneg _
      have mainb : |q ^ S.card * (1 - (iota S : ℝ) * δ') * R|
          ≤ q ^ 2 * (1 + (M0 : ℝ) ^ 3 * 4) * R := by
        rw [abs_mul, abs_mul, abs_of_nonneg R0, abs_of_nonneg (pow_nonneg q0 _)]
        refine mul_le_mul_of_nonneg_right (mul_le_mul qS ?_ (abs_nonneg _) (sq_nonneg _)) R0
        refine (abs_sub _ _).trans ?_
        rw [abs_one, abs_mul, Nat.abs_cast]
        have := mul_le_mul iob δ'1 (abs_nonneg _) (by positivity)
        linarith
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg W0]
      refine (add_le_add small mainb).trans ?_
      have e : 64 ^ m * q ^ 2 * R + q ^ 2 * (1 + (M0 : ℝ) ^ 3 * 4) * R
          = (64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4) * q ^ 2 * R := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ R0
      have h1 := mul_le_mul_of_nonneg_left (q4.trans (mul_le_mul_of_nonneg_left rpe
        (by norm_num : (0 : ℝ) ≤ 4)))
        (show (0 : ℝ) ≤ 64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4 by positivity)
      refine h1.trans ?_
      have : (64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4) * (4 * er N j)
          = 4 * (64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4) * er N j := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ e0
      rw [hK]; linarith
  have first : ∑ S ∈ E.powerset, (-q) ^ S.card * (1 - (iota S : ℝ) * δ')
      = p ^ E.card * (1 - (iota E : ℝ) * δ) := by
    rcases rel with r | r
    · rw [pq]; exact sum_first_order q δ δ' r
    have q00 : q = 0 := by rw [hq, r, pr, Nat.cast_zero, zero_div]
    have δ0 : δ = 0 := by
      have : (j : ℝ) = (N : ℝ) - 1 := by
        rw [r, Nat.cast_zero] at jj'; linarith
      rw [hδd, de, this, sub_self]
    rw [pq, q00, δ0, sum_eq_single ∅]
    · simp [iota_small (S := (∅ : Finset (Sym2 (Fin N)))) (by simp)]
    · intro S _ hS
      rw [neg_zero, zero_pow (card_pos.2 (nonempty_iff_ne_empty.2 hS)).ne', zero_mul]
    · exact fun h => absurd (empty_mem_powerset _) h
  have expand : W j E = ∑ S ∈ E.powerset, (-1) ^ S.card * W j' S :=
    W_compl hjN fun e he => (hG e he).1
  have diff : W j E - p ^ E.card * (1 - (iota E : ℝ) * δ) * R
      = ∑ S ∈ E.powerset, (-1) ^ S.card
          * (W j' S - q ^ S.card * (1 - (iota S : ℝ) * δ') * R) := by
    rw [expand, ← first, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [neg_pow q]; ring
  have total : |W j E - p ^ E.card * (1 - (iota E : ℝ) * δ) * R|
      ≤ 2 ^ m * (K * er N j * R) := by
    rw [diff]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ S ∈ E.powerset, |(-1) ^ S.card
        * (W j' S - q ^ S.card * (1 - (iota S : ℝ) * δ') * R)| ≤ K * er N j * R := by
      intro S hS
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact each S hS
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_powerset, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg K0 e0) R0)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) nM
  refine total.trans ?_
  have pm : 1 ≤ 2 ^ m * p ^ E.card := by
    have h1 : (1 : ℝ) / 2 ^ m ≤ p ^ E.card := by
      rw [← one_div_pow]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hp2.le E.card)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) nM
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h2 := mul_le_mul_of_nonneg_left pm
    (show 0 ≤ 2 ^ m * K * er N j * R from
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) K0) e0) R0)
  have h3 : p ^ E.card * (2 ^ m * 2 ^ m * K * er N j) * R
      ≤ p ^ E.card * (C' * er N j) * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_right _ _) e0) (pow_nonneg hp.le _)) R0
  refine le_trans ?_ h3
  refine le_of_eq_of_le (by ring) (h2.trans_eq (by ring))

/-! ## The statement -/

set_option maxHeartbeats 1000000 in
/-- **`InclusionExpansion`**. -/
theorem inclusionExpansion : InclusionExpansion := by
  intro v H
  obtain ⟨C, A, h⟩ := all_densities v
  refine ⟨C, ?_⟩
  have two : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp; omega) tendsto_id
  filter_upwards [two.eventually h, tendsto_bsize.eventually_ge_atTop (max A 1),
    eventually_gt_atTop 0] with n hn hb hn0 j hbj hjd
  have Aj : A ≤ j := ((le_max_left _ _).trans hb).trans hbj
  have j1 : 1 ≤ j := ((le_max_right _ _).trans hb).trans hbj
  have jN : j + 1 ≤ 2 * n := by unfold dg at hjd; omega
  set N := 2 * n with hN
  intro φ
  set E : Finset (Sym2 (Fin N)) := H.edgeFinset.image (Sym2.map φ) with hE
  set V : Finset (Fin N) := univ.image φ with hV
  have Vv : V.card ≤ v := card_image_le.trans (by simp)
  have G : Good V E := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    rw [SimpleGraph.mem_edgeFinset] at hf
    refine ⟨fun hd => H.not_isDiag_of_mem_edgeSet hf
      ((Sym2.isDiag_map φ.injective).1 hd), fun x hx => ?_⟩
    obtain ⟨a, _, rfl⟩ := Sym2.mem_map.1 hx
    exact mem_image_of_mem φ (mem_univ a)
  have Ec : E.card = H.edgeFinset.card :=
    card_image_of_injective _ (Sym2.map.injective φ.injective)
  have deg : ∀ y, dg' E (φ y) = H.degree y := by
    intro y
    have : E.filter (fun e => φ y ∈ e)
        = (H.edgeFinset.filter fun e => y ∈ e).image (Sym2.map φ) := by
      rw [hE, filter_image]
      congr 1
      refine filter_congr fun e _ => ?_
      rw [Sym2.mem_map]
      exact ⟨fun ⟨a, ha, h⟩ => φ.injective h ▸ ha, fun h => ⟨y, h, rfl⟩⟩
    rw [dg', this, card_image_of_injective _ (Sym2.map.injective φ.injective),
      ← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]
  have io : iota E = ∑ y, (H.degree y).choose 2 := by
    unfold iota
    rw [← sum_subset (subset_univ V) fun x _ hx => by rw [dg'_out G hx]; rfl, hV,
      sum_image fun a _ b _ h => φ.injective h]
    exact sum_congr rfl fun y _ => by rw [deg]
  have sub : ∀ Gr : SimpleGraph (Fin N), (if H.map φ ≤ Gr then (1 : ℝ) else 0) = has Gr E := by
    intro Gr
    have iff : H.map φ ≤ Gr ↔ ∀ e ∈ E, e ∈ Gr.edgeSet := by
      rw [SimpleGraph.map_le_iff_le_comap]
      constructor
      · intro h e he
        obtain ⟨f, hf, rfl⟩ := mem_image.1 he
        induction f using Sym2.inductionOn with
        | hf a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hf
          exact h hf
      · intro h a b hab
        exact h s(φ a, φ b) (mem_image.2 ⟨s(a, b), SimpleGraph.mem_edgeFinset.2 hab, rfl⟩)
    by_cases h : H.map φ ≤ Gr
    · rw [if_pos h]
      exact (prod_eq_one fun e he => if_pos (iff.1 h e he)).symm
    · rw [if_neg h]
      have : ∃ e ∈ E, e ∉ Gr.edgeSet := by
        by_contra hc
        push Not at hc
        exact h (iff.2 hc)
      obtain ⟨e, he, hne⟩ := this
      exact (prod_eq_zero he (if_neg hne)).symm
  have hR : (0 : ℝ) < (regs N j).card := by
    have := zbar_pos hn0 j1 (by omega : j ≤ 2 * n - 1)
    unfold zbar Emu at this
    rcases (Nat.cast_nonneg (regs N j).card : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
    · rw [← hN, ← h0, div_zero] at this; exact absurd this (lt_irrefl 0)
    · exact h0
  have key := hn (even_two_mul n) j Aj jN V E Vv G
  rw [W_empty, Ec] at key
  have emu : Emu N j (fun Gr => if H.map φ ≤ Gr then 1 else 0) = W j E / (regs N j).card := by
    unfold Emu W
    exact congrArg (· / _) (sum_congr rfl fun Gr _ => sub Gr)
  have dgc : (dg n : ℝ) = (N : ℝ) - 1 := by
    have : dg n + 1 = N := by unfold dg; omega
    have : (dg n : ℝ) + 1 = N := by exact_mod_cast this
    linarith
  have pd : pdens n j = pr N j := by rw [pdens, pr, dgc]
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  have hp : 0 < pr N j := div_pos (by exact_mod_cast j1) hd
  have cast : (∑ x, ((H.degree x).choose 2 : ℝ)) = (iota E : ℝ) := by
    rw [io, Nat.cast_sum]
  have dde : (1 / (j : ℝ) - 1 / (dg n : ℝ)) = de N j := by rw [de, dgc]
  rw [pd, cast, dde]
  have goal : |W j E / (regs N j).card / pr N j ^ H.edgeFinset.card
      - (1 - (iota E : ℝ) * de N j)| ≤ C * er N j := by
    set R : ℝ := ((regs N j).card : ℝ) with hRd
    set pe := pr N j ^ H.edgeFinset.card with hpe
    have pe0 : 0 < pe := pow_pos hp _
    have e : W j E / R / pe - (1 - (iota E : ℝ) * de N j)
        = (W j E - pe * (1 - (iota E : ℝ) * de N j) * R) / (R * pe) := by
      field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hR pe0), div_le_iff₀ (mul_pos hR pe0)]
    refine key.trans_eq ?_
    ring
  rw [← emu] at goal
  exact goal

end

end OneFactorizations.Inclusion
